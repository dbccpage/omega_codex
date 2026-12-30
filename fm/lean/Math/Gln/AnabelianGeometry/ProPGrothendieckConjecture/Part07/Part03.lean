import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Polynomial

def DL' : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (V : ValuationSubring Ω) (_ : V ≠ ⊤),
  ∃ (q : ℕ) (_ : Fact q.Prime) (j : algebraicClosure ℚ Ω →+* PadicAlgCl q),
    (∀ x : algebraicClosure ℚ Ω, (x : Ω) ∈ V ↔ ‖j x‖ ≤ 1) ∧ ∀ g : Ω ≃ₐ[ℚ] Ω, (∀ x, x ∈ V → V.valuation (g x - x) < 1) →
      ∃ σ : PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q, (∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1) ∧
        ∀ x y : algebraicClosure ℚ Ω, (y : Ω) = g x → j y = σ (j x)

example : DL' ↔ DL := by
  unfold DL' DL In IsInducedByPadicInertia
  simp only [iff_comm]

theorem exists_algHom_comp_eq_of_injective {K R S M : Type} [Field K] [CommRing R] [Field S] [Field M] [Algebra K R] [Algebra K S] [Algebra K M]
    [Algebra.IsAlgebraic K S] [IsAlgClosed M] (f : R →ₐ[K] S) (f' : R →ₐ[K] M) (hf : Function.Injective f)
    (hf' : Function.Injective f') : ∃ σ : S →ₐ[K] M, ∀ r, σ (f r) = f' r := by
  letI := f.toRingHom.toAlgebra
  letI := f'.toRingHom.toAlgebra
  haveI : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  haveI : IsScalarTower K R M := IsScalarTower.of_algebraMap_eq fun c => (f'.commutes c).symm
  haveI : IsDomain R := hf.isDomain f.toRingHom
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hf
  haveI : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).2 hf'
  haveI : Algebra.IsAlgebraic R S := Algebra.IsAlgebraic.extendScalars (algebraMap K R).injective
  let τ : S →ₐ[R] M := IsAlgClosed.lift
  exact ⟨τ.restrictScalars K, fun r => τ.commutes r⟩

theorem exists_padicAlgCl_algEquiv_of_norm_eq {Ω : Type} [Field Ω] [CharZero Ω] {q : ℕ} [Fact q.Prime] (j j' : Ω →+* PadicAlgCl q) (h : ∀ x, ‖j' x‖ = ‖j x‖) :
    ∃ σ : PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q, ∀ x, σ (j x) = j' x := by
  let R₀ := (j.prod j').range.topologicalClosure
  have hn : ∀ z ∈ R₀, ‖z.2‖ = ‖z.1‖ := by
    intro z hz
    have hc : IsClosed {z : PadicAlgCl q × PadicAlgCl q | ‖z.2‖ = ‖z.1‖} := isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal (t := {z : PadicAlgCl q × PadicAlgCl q | ‖z.2‖ = ‖z.1‖}) ?_ hc hz
    rintro _ ⟨x, rfl⟩
    exact h x
  have hm : ∀ x, (j x, j' x) ∈ R₀ := fun x => Subring.le_topologicalClosure _ ⟨x, rfl⟩
  have ha : ∀ c : ℚ_[q], algebraMap ℚ_[q] (PadicAlgCl q × PadicAlgCl q) c ∈ R₀ := by
    intro c
    refine (Padic.denseRange_ratCast q).induction_on c ?_ fun r => ?_
    · exact (Subring.isClosed_topologicalClosure _).preimage (continuous_algebraMap _ _)
    · convert hm r <;> simp
  let R : Subalgebra ℚ_[q] (PadicAlgCl q × PadicAlgCl q) := { R₀ with algebraMap_mem' := ha }
  obtain ⟨σ, hσ⟩ := exists_algHom_comp_eq_of_injective ((AlgHom.fst _ _ _).comp R.val) ((AlgHom.snd _ _ _).comp R.val)
    ((injective_iff_map_eq_zero _).2 fun z hz => by
      have h1 : z.1.1 = 0 := hz
      have h2 := hn z.1 z.2
      rw [h1, norm_zero, norm_eq_zero] at h2
      exact Subtype.ext (Prod.ext h1 h2))
    ((injective_iff_map_eq_zero _).2 fun z hz => by
      have h1 : z.1.2 = 0 := hz
      have h2 := (hn z.1 z.2).symm
      rw [h1, norm_zero, norm_eq_zero] at h2
      exact Subtype.ext (Prod.ext h2 h1))
  exact ⟨AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ), fun x => hσ ⟨_, hm x⟩⟩

theorem exists_norm_sub_embedding_lt_one {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {q : ℕ} [Fact q.Prime] (j : Ω →+* PadicAlgCl q)
    (z : PadicAlgCl q) (hz : ‖z‖ ≤ 1) : ∃ y, ‖z - j y‖ < 1 := by
  have hi : IsIntegral ℚ_[q] z := Algebra.IsIntegral.isIntegral z
  set f := minpoly ℚ_[q] z
  have hp : (0 : ℝ) < (f.natDegree + 1 : ℝ) := by positivity
  obtain ⟨g, hg, hd, hc⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
    (Padic.denseRange_ratCast q) (minpoly.monic hi) (inv_pos.2 hp)
  obtain ⟨b, hb, hl⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt (inv_pos.2 hp) (minpoly.aeval ℚ_[q] z)
    (minpoly.monic hi) (hg.map _) (by rw [natDegree_map]; exact hd.symm) hc (IsAlgClosed.splits _)
  rw [mul_inv_cancel₀ hp.ne', Real.one_rpow, one_mul, max_eq_right hz] at hl
  have he : (g.map (algebraMap ℚ ℚ_[q])).map (algebraMap ℚ_[q] (PadicAlgCl q)) = (g.map (algebraMap ℚ Ω)).map j := by
    rw [map_map, map_map]; congr 1; exact Subsingleton.elim _ _
  rw [aroots, he, (IsAlgClosed.splits _).roots_map j] at hb
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hb
  exact ⟨y, hl⟩

theorem valuation_intCast_eq_one_of_not_dvd₂ {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {q : ℕ} (hq : q.Prime) (hv : V.valuation q < 1)
    (n : ℤ) (hn : ¬ (q : ℤ) ∣ n) : V.valuation n = 1 := by
  have h1 : ∀ m : ℤ, V.valuation m ≤ 1 := fun m => (V.valuation_le_one_iff _).2 (intCast_mem V m)
  obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.1 hq).irreducible.coprime_iff_not_dvd).2 hn
  by_contra h
  have h2 := lt_of_le_of_ne (h1 n) h
  have h3 : (a : Ω) * q + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Ω) hab
  have h4 : V.valuation ((a : Ω) * q + b * n) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (h1 a)) hv
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (h1 b)) h2
  simp [h3] at h4

theorem ratCast_mem_valuationSubring_iff_not_dvd_den {Ω : Type} [Field Ω] [CharZero Ω] (V : ValuationSubring Ω) {q : ℕ} (hq : q.Prime) (hv : V.valuation q < 1)
    (r : ℚ) : (r : Ω) ∈ V ↔ ¬ q ∣ r.den := by
  have h1 : ∀ m : ℤ, V.valuation m ≤ 1 := fun m => (V.valuation_le_one_iff _).2 (intCast_mem V m)
  have he : V.valuation (r : Ω) * V.valuation (r.den : Ω) = V.valuation (r.num : Ω) := by
    rw [← map_mul]; congr 1; exact_mod_cast Rat.mul_den_eq_num r
  rw [← V.valuation_le_one_iff]
  constructor
  · rintro h ⟨c, hc⟩
    have hn : ¬ (q : ℤ) ∣ r.num := fun hd => hq.one_lt.ne' <|
      Nat.eq_one_of_dvd_coprimes r.reduced (Int.natCast_dvd.1 hd) ⟨c, hc⟩
    rw [valuation_intCast_eq_one_of_not_dvd₂ V hq hv _ hn, hc, Nat.cast_mul, map_mul] at he
    have h2 := h1 c
    rw [Int.cast_natCast] at h2
    exact (lt_of_le_of_lt ((mul_le_of_le_one_left' h).trans (mul_le_of_le_one_right' h2)) hv).ne he
  · intro h
    have h2 := valuation_intCast_eq_one_of_not_dvd₂ V hq hv r.den (by exact_mod_cast h)
    rw [Int.cast_natCast] at h2
    rw [h2, mul_one] at he
    exact he ▸ h1 _

theorem ratCast_mem_valuationSubring_of_forall_prime {Ω : Type} [Field Ω] [CharZero Ω] (V : ValuationSubring Ω) (h : ∀ q : ℕ, q.Prime → ¬ V.valuation q < 1)
    (r : ℚ) : (r : Ω) ∈ V := by
  have h1 : ∀ n : ℕ, n ≠ 0 → V.valuation n = 1 := by
    intro n
    induction n using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p a hp ih =>
      intro hne
      rw [Nat.cast_mul, map_mul, ih (right_ne_zero_of_mul hne), mul_one]
      exact le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V p)) (not_lt.1 (h p hp))
  rw [← V.valuation_le_one_iff, Rat.cast_def, map_div₀, h1 _ r.den_nz, div_one, V.valuation_le_one_iff]
  exact intCast_mem V _

theorem map_mem_valuationSubring_iff_of_inertia {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (g : Ω ≃+* Ω) (h : In V g) (x : Ω) : g x ∈ V ↔ x ∈ V := by
  constructor
  · intro hg
    by_contra hx
    have h0 : x ≠ 0 := by rintro rfl; exact hx V.zero_mem
    have h1 : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 fun h => hx ((V.valuation_le_one_iff _).1 h))
    have h2 := Valuation.map_add_lt _ (h _ ((V.valuation_le_one_iff _).1 h1.le)) h1
    rw [sub_add_cancel] at h2
    have h3 := lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hg)) h2
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0] at h3
    simp at h3
  · intro hx
    simpa using V.add_mem _ _ ((V.valuation_le_one_iff _).1 (h x hx).le) hx

theorem dl : PlaceExtensionsConjugate → DL := by
  intro hC Ω _ _ _ V hV
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
  have hC := hC ℚ Ω
  obtain ⟨q, hq, hv⟩ : ∃ q : ℕ, q.Prime ∧ V.valuation q < 1 := by
    by_contra h
    obtain ⟨g, hg⟩ := (hC V ⊤).1 (by
      ext r
      simpa using ratCast_mem_valuationSubring_of_forall_prime V (fun q hq hv => h ⟨q, hq, hv⟩) r)
    exact hV (top_unique fun x _ => (hg x).1 trivial)
  haveI : Fact q.Prime := ⟨hq⟩
  let j₀ : Ω →ₐ[ℚ] PadicAlgCl q := IsAlgClosed.lift
  let w := (NormedField.valuation (K := PadicAlgCl q)).comap j₀.toRingHom
  have hw : w.valuationSubring.valuation q < 1 := by
    rw [← w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
    have : ‖(q : PadicAlgCl q)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)), norm_algebraMap']
      exact Padic.norm_p_lt_one
    simpa [w, NormedField.valuation_apply, ← NNReal.coe_lt_coe] using this
  obtain ⟨g₀, hg₀⟩ := (hC V w.valuationSubring).1 (by
    ext r
    exact (ratCast_mem_valuationSubring_iff_not_dvd_den V hq hv r).trans (ratCast_mem_valuationSubring_iff_not_dvd_den _ hq hw r).symm)
  let j : Ω →+* PadicAlgCl q := j₀.toRingHom.comp g₀.toRingEquiv.toRingHom
  have hj : ∀ x, ‖j x‖ ≤ 1 ↔ x ∈ V := fun x => hg₀ x
  let u := (NormedField.valuation (K := PadicAlgCl q)).comap j
  have hu : u.IsEquiv V.valuation := Valuation.isEquiv_iff_val_le_one.2 fun {x} => (hj x).trans (V.valuation_le_one_iff x).symm
  refine ⟨q, inferInstance, j.comp (algebraMap _ Ω), fun x => hj x, fun g hg => ?_⟩
  have hn := (hC V V).2 g (map_mem_valuationSubring_iff_of_inertia V g.toRingEquiv hg)
  obtain ⟨σ, hσ⟩ := exists_padicAlgCl_algEquiv_of_norm_eq j (j.comp g.toRingEquiv.toRingHom) fun x => congrArg NNReal.toReal (hu.eq_iff.2 (hn x))
  refine ⟨σ, fun z hz => ?_, fun x y h => (congrArg j h).trans (hσ x).symm⟩
  obtain ⟨y, hy⟩ := exists_norm_sub_embedding_lt_one j z hz
  have hy' : ‖j y - z‖ < 1 := by rwa [norm_sub_rev]
  have h1 : ‖j y‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (j y - z) z).trans (max_le hy'.le hz)
  have h2 : ‖j (g y - y)‖ < 1 := hu.lt_one_iff_lt_one.2 (hg y ((hj y).1 h1))
  have h3 : ‖σ (z - j y)‖ < 1 := (spectralNorm_eq_of_equiv σ (z - j y)).symm.trans_lt hy
  have h4 : σ z - z = σ (z - j y) + (j (g y - y) + (j y - z)) := by
    have h5 : σ (j y) = j (g y) := hσ y
    rw [map_sub, map_sub, h5]; ring
  rw [h4]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt h3 ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 hy')))

end FinitelyGeneratedFields
end ProPGrothendieck
