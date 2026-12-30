import Gln.AutomorphicForms.GeneralLinear.InducedParameters.Statement

open NumberField IsDedekindDomain Complex RamanujanSelberg Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedProjectionFormula
open GeneralLinearForms.SatakeSystemBackground

theorem roots_mul (f : ℕ) (z c : ℂ) (hc : c ≠ 0) : (nthRoots f z).map (· * c) = nthRoots f (z * c ^ f) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp
  by_cases hz : z = 0
  · subst hz
    simp [nthRoots_zero_right]
  · have hn : ((f : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    have h1 : (nthRoots f z).Nodup := nodup_roots (separable_X_pow_sub_C z hn hz)
    have h2 : (nthRoots f (z * c ^ f)).Nodup := nodup_roots (separable_X_pow_sub_C _ hn (mul_ne_zero hz (pow_ne_zero _ hc)))
    refine (Multiset.Nodup.ext (h1.map (mul_left_injective₀ hc)) h2).mpr fun x => ?_
    rw [mem_nthRoots hf, Multiset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_nthRoots hf] at hy
      rw [mul_pow, hy]
    · intro hx
      refine ⟨x * c⁻¹, ?_, by field_simp⟩
      rw [mem_nthRoots hf, mul_pow, hx, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one]

theorem roots_conj (f : ℕ) (z : ℂ) : (nthRoots f z).map conj = nthRoots f (conj z) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp
  by_cases hz : z = 0
  · subst hz
    simp [nthRoots_zero_right]
  · have hn : ((f : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    have hz' : conj z ≠ 0 := by simpa using hz
    have h1 : (nthRoots f z).Nodup := nodup_roots (separable_X_pow_sub_C z hn hz)
    have h2 : (nthRoots f (conj z)).Nodup := nodup_roots (separable_X_pow_sub_C _ hn hz')
    refine (Multiset.Nodup.ext (h1.map (starRingEnd ℂ).injective) h2).mpr fun x => ?_
    rw [mem_nthRoots hf, Multiset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_nthRoots hf] at hy
      rw [← map_pow, hy]
    · intro hx
      refine ⟨conj x, ?_, by simp⟩
      rw [mem_nthRoots hf, ← map_pow, hx]; simp

theorem card_nth (f : ℕ) (z : ℂ) : Multiset.card (nthRoots f z) = f := by
  unfold nthRoots
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]

theorem card_bind_nth (f : ℕ) (A : Multiset ℂ) : (A.bind (nthRoots f)).card = A.card * f := by
  rw [Multiset.card_bind]
  simp [Function.comp_def, card_nth]

theorem sum_bind' {ι α β : Type} (T : Finset ι) (A : ι → Multiset α) (g : α → Multiset β) :
    (∑ w ∈ T, A w).bind g = ∑ w ∈ T, (A w).bind g := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

theorem bind_sum' {ι α β : Type} (T : Finset ι) (m : Multiset α) (g : ι → α → Multiset β) :
    (m.bind fun x => ∑ w ∈ T, g w x) = ∑ w ∈ T, m.bind (g w) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Multiset.bind_add, ih]

theorem map_sum' {ι α β : Type} (T : Finset ι) (A : ι → Multiset α) (g : α → β) :
    (∑ w ∈ T, A w).map g = ∑ w ∈ T, (A w).map g := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

theorem bind_nthRoots_tensor_map_pow (f : ℕ) (A β : Multiset ℂ) (hβ : (0 : ℂ) ∉ β) :
    (ten A (β.map (· ^ f))).bind (nthRoots f) = ten (A.bind (nthRoots f)) β := by
  unfold ten
  rw [Multiset.bind_assoc, Multiset.bind_assoc]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.map_map, Multiset.bind_map]
  have : (β.bind fun b => nthRoots f (((fun x => z * x) ∘ fun x => x ^ f) b))
      = β.bind fun b => (nthRoots f z).map fun r => r * b :=
    Multiset.bind_congr fun b hb => (roots_mul f z b (fun h => hβ (h ▸ hb))).symm
  rw [this, Multiset.bind_map_comm]

theorem bind_nthRoots_bind_map_mul_pow {X : Type} (f : ℕ) (m : Multiset X) (B : X → Multiset ℂ) (c : X → ℂ) (hc : ∀ x, c x ≠ 0) :
    (m.bind fun x => (B x).map (· * c x ^ f)).bind (nthRoots f)
      = m.bind fun x => ((B x).bind (nthRoots f)).map (· * c x) := by
  rw [Multiset.bind_assoc]
  refine Multiset.bind_congr fun x _ => ?_
  rw [Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun z _ => (roots_mul f z (c x) (hc x)).symm

theorem unram (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (w : Pl K)
    (hw : ((discr K : ℤ) : 𝓞 K) ∉ w.asIdeal) : w.asIdeal.ramificationIdx (𝓞 k) = 1 := by
  set p0 : Ideal ℤ := w.asIdeal.under ℤ with hp0
  have hp0p : p0.IsPrime := Ideal.IsPrime.under ℤ w.asIdeal
  have hp0b : p0 ≠ ⊥ := Ideal.under_ne_bot ℤ w.ne_bot
  set g : ℤ := Submodule.IsPrincipal.generator p0 with hg
  have hgp : Prime g := Submodule.IsPrincipal.prime_generator_of_isPrime p0 hp0b
  have hspan : Ideal.span {g} = p0 := Ideal.span_singleton_generator p0
  have hnd : ¬ g ∣ discr K := by
    intro h
    apply hw
    have : discr K ∈ p0 := by rw [← hspan]; exact Ideal.mem_span_singleton.2 h
    simpa [hp0] using Ideal.mem_comap.1 this
  have hlo : w.asIdeal.LiesOver (Ideal.span {g}) := ⟨by rw [hspan]⟩
  have hU : Algebra.IsUnramifiedAt ℤ w.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K) hgp).1 hnd w.asIdeal w.isMaximal hlo
  have hU' : Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal := Algebra.IsUnramifiedAt.of_restrictScalars ℤ w.asIdeal
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

theorem unram' (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (w : Pl K)
    (hw : ((discr K : ℤ) : 𝓞 k) ∉ (w.under (𝓞 k)).asIdeal) : w.asIdeal.ramificationIdx (𝓞 k) = 1 := by
  apply unram
  intro h
  apply hw
  show _ ∈ w.asIdeal.under (𝓞 k)
  rw [Ideal.mem_comap]
  simpa using h

end GeneralLinearForms.Proofs₂.InducedProjectionFormula
