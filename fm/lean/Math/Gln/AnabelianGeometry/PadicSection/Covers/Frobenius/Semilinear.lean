import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part01

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Frobenius

variable {p : ℕ} [Fact p.Prime] {κ M : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [AddCommGroup M]
  [Module κ M] [Module.Finite κ M] (φ : M →ₛₗ[frobenius κ p] M)

theorem le_span_fixed (U : Submodule κ M) (h : Set.BijOn φ U U) :
    U ≤ Submodule.span κ {v | φ v = v} := by
  let e : U ≃+ U := { h.equiv with map_add' := fun a b => Subtype.ext (map_add φ a.1 b.1) }
  have he (a : κ) (u : U) : e (a • u) = a ^ p • e u := Subtype.ext (φ.map_smulₛₗ a u.1)
  intro v hv
  have := ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar.mem_span_fixed_vectors (p := p) (k := κ) e.symm.toAddMonoidHom
    (fun a u => e.injective (by simp [he])) (fun u hu => by simpa using hu) ⟨v, hv⟩
  refine (Submodule.span_le (p := (Submodule.span κ {v | φ v = v}).comap U.subtype)).2
    (fun u hu => Submodule.subset_span ?_) this
  exact congrArg Subtype.val (e.symm_apply_eq.1 hu).symm

theorem exists_iterate_mem_span : ∃ n, ∀ v, φ^[n] v ∈ Submodule.span κ {v | φ v = v} := by
  have : RingHomSurjective (frobenius κ p) := ⟨surjective_frobenius κ p⟩
  let R (n : ℕ) : Submodule κ M := (Submodule.map φ)^[n] ⊤
  let K (n : ℕ) : Submodule κ M := (Submodule.comap φ)^[n] ⊥
  have hR (n : ℕ) : ∀ v, v ∈ R n ↔ ∃ w, φ^[n] w = v := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      simp only [R] at ih
      simp only [R, Function.iterate_succ_apply', Submodule.mem_map, ih, exists_exists_eq_and,
        implies_true]
  have hK (n : ℕ) : ∀ v, v ∈ K n ↔ φ^[n] v = 0 := by
    induction n with
    | zero => simp [K]
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply, ← ih]
      simp only [K, Function.iterate_succ_apply', Submodule.mem_comap]
  obtain ⟨a, ha⟩ := WellFoundedLT.antitone_chain_condition (f := R)
    (Monotone.antitone_iterate_of_map_le (fun _ _ => Submodule.map_mono) le_top)
  obtain ⟨b, hb⟩ := WellFoundedGT.monotone_chain_condition
    ⟨K, Monotone.monotone_iterate_of_le_map (fun _ _ => Submodule.comap_mono) bot_le⟩
  have hmap : (R (a + b)).map φ = R (a + b) :=
    (Function.iterate_succ_apply' ..).symm.trans ((ha (a + b + 1) (by omega)).symm.trans (ha _ (by omega)))
  have hker : K (a + b + 1) = K (a + b) :=
    (hb (a + b + 1) (by omega)).symm.trans (hb (a + b) (by omega))
  refine ⟨a + b, fun v => le_span_fixed φ (R (a + b))
    ⟨fun u hu => hmap.le ⟨u, hu, rfl⟩, fun u hu u' hu' h => ?_, hmap.ge⟩ ((hR _ _).2 ⟨v, rfl⟩)⟩
  obtain ⟨w, hw⟩ := (hR _ _).1 (sub_mem hu hu')
  rw [← sub_eq_zero, ← hw, ← hK, ← hker, hK, Function.iterate_succ_apply', hw, map_sub, h, sub_self]

theorem exists_apply_sub_eq (v : M) : ∃ w, φ w - w = v := by
  have hp : p.Prime := Fact.out
  let S : AddSubgroup M := (φ.toAddMonoidHom - AddMonoidHom.id M).range
  obtain ⟨n, hn⟩ := exists_iterate_mem_span φ
  have h : φ^[n] v ∈ S := by
    obtain ⟨m, c, u, hu⟩ := Submodule.mem_span_set'.1 (hn v)
    refine hu ▸ sum_mem fun i _ => ?_
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (.X ^ p - .X - Polynomial.C (c i)) fun h =>
      hp.ne_zero (by
        rw [← FiniteField.X_pow_card_sub_X_natDegree_eq κ hp.one_lt,
          ← Polynomial.natDegree_sub_C (a := c i)]
        exact Polynomial.natDegree_eq_of_degree_eq_some h)
    have hr : r ^ p - r = c i := by simpa [sub_eq_zero] using hr
    have hfix : φ (u i).1 = (u i).1 := (u i).2
    exact ⟨r • (u i).1, by simp [← hr, hfix, frobenius_def, sub_smul]⟩
  clear hn
  change v ∈ S
  induction n generalizing v with
  | zero => exact h
  | succ n ih => simpa using sub_mem (ih (φ v) h) (show φ v - v ∈ S from ⟨v, rfl⟩)

theorem eq_one_of_fixed {γ : Module.End κ M} {l : ℕ} (hl : (l : κ) ≠ 0) (hγ : γ ^ l = 1)
    (hcomm : ∀ v, φ (γ v) = γ (φ v)) (hker : ∀ v, φ v = 0 → γ v = v)
    (hfix : ∀ v, φ v = v → γ v = v) : γ = 1 := by
  have key (v : M) (h : γ (φ v) = φ v) : γ v = v := by
    have hw := hker (γ v - v) (by rw [map_sub, hcomm, h, sub_self])
    have hpow (n : ℕ) : (γ ^ n) v = v + (n : κ) • (γ v - v) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, hw]
        module
    simpa [hγ, hl, sub_eq_zero] using hpow l
  obtain ⟨n, hn⟩ := exists_iterate_mem_span φ
  ext v
  have h : γ (φ^[n] v) = φ^[n] v := LinearMap.eqOn_span (f := γ) (g := 1) hfix (hn v)
  clear hn
  induction n generalizing v with
  | zero => exact h
  | succ n ih => exact key v (ih (φ v) h)

omit [IsAlgClosed κ] [Module.Finite κ M] in
theorem exists_independent_fixed {ι : Type} [Finite ι] {u : ι → M} (hu : Function.Injective u)
    (hfix : ∀ i, φ (u i) = u i) {n : ℕ} (hn : p ^ n < Nat.card ι) :
    ∃ w : Fin (n + 1) → M, (∀ i, φ (w i) = w i) ∧
      ∀ c : Fin (n + 1) → ℕ, ∑ i, c i • w i = 0 → ∀ i, p ∣ c i := by
  let _ : Module (ZMod p) M := Module.compHom M (ZMod.castHom dvd_rfl κ)
  let W := Submodule.span (ZMod p) (Set.range u)
  have : Module.Finite (ZMod p) W := Module.Finite.span_of_finite _ (Set.finite_range u)
  have : Finite W := Module.finite_of_finite (ZMod p)
  have hcard := hn.trans_le (Nat.card_le_card_of_injective
    (fun i => (⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ : W)) fun i j h => hu (congrArg Subtype.val h))
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt] at hcard
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank (n := n + 1) hcard
  refine ⟨fun i => w i, fun i => ?_, fun c hc i => (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
  · exact LinearMap.eqOn_span (f := φ.toAddMonoidHom.toZModLinearMap p) (g := .id)
      (Set.forall_mem_range.2 hfix) (w i).2
  · refine Fintype.linearIndependent_iff.1 hw (fun i => c i) (Subtype.ext ?_) i
    simpa [Nat.cast_smul_eq_nsmul] using hc

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Frobenius
