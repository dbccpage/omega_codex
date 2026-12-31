import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial in
theorem isGalois_of_adjoin_roots_eq_top {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} (hn : (n : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (S : Set L)
    (hS : ∀ y ∈ S, ∃ a, algebraMap K L a = y ^ n) (top : IntermediateField.adjoin K S = ⊤) : IsGalois K L := by
  have n0 : 0 < n := Nat.pos_of_ne_zero fun e => hn (by rw [e, Nat.cast_zero])
  have key : ∀ y ∈ S, IsIntegral K y ∧ (minpoly K y).Separable ∧ ((minpoly K y).map (algebraMap K L)).Splits := fun y hy => by
    obtain ⟨a, ha⟩ := hS y hy
    have mon : (X ^ n - C a : K[X]).Monic := monic_X_pow_sub_C a n0.ne'
    have rt : aeval y (X ^ n - C a : K[X]) = 0 := by simp [ha]
    have dv := minpoly.dvd K y rt
    refine ⟨⟨_, mon, rt⟩, ?_, ?_⟩
    · by_cases a0 : a = 0
      · have y0 : y = 0 := by
          rw [a0, map_zero] at ha
          exact (pow_eq_zero_iff n0.ne').1 ha.symm
        rw [y0, minpoly.zero]
        exact separable_X
      · exact (separable_X_pow_sub_C a hn a0).of_dvd dv
    · refine Splits.of_dvd (g := (X ^ n - C a : K[X]).map (algebraMap K L)) ?_ ((mon.map _).ne_zero) (Polynomial.map_dvd _ dv)
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap K L).injective) ha.symm
  have sep : Algebra.IsSeparable K L := (separableClosure.eq_top_iff K L).1 (top_le_iff.1 (top ▸ IntermediateField.adjoin_le_iff.2 fun y hy => mem_separableClosure_iff.2 (key y hy).2.1))
  exact isGalois_iff.2 ⟨sep, normal_iff.2 fun x => ⟨(Algebra.IsSeparable.isSeparable K x).isIntegral,
    IntermediateField.splits_of_mem_adjoin K L (fun y hy => ⟨(key y hy).1, (key y hy).2.2⟩) (top ▸ IntermediateField.mem_top)⟩⟩
section
variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] (ψ : F →ₐ[k] L)
def deckMapEquiv : {γ : L ≃ₐ[k] L // ∀ a, γ (ψ a) = ψ a} ≃ (L ≃ₐ[ψ.fieldRange] L) where
  toFun γ := AlgEquiv.ofRingEquiv (f := γ.1.toRingEquiv) fun r => by
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 r.2
    show γ.1 r.1 = r.1
    rw [← ha, γ.2]
  invFun σ := ⟨σ.restrictScalars k, fun a => σ.commutes ⟨ψ a, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩⟩⟩
  left_inv γ := Subtype.ext (AlgEquiv.ext fun x => rfl)
  right_inv σ := AlgEquiv.ext fun x => rfl
theorem adjoin_eq_top_of_adjoin_base_eq_top (R : IntermediateField k L) {S : Set L} (h : IntermediateField.adjoin k S = ⊤) : IntermediateField.adjoin R S = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  have : IntermediateField.adjoin k S ≤ (IntermediateField.adjoin R S).restrictScalars k := IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin R S)
  exact this (h ▸ IntermediateField.mem_top)
theorem isGalois_fieldRange_of_coveringFullness [IsAlgClosed k] {n : ℕ} (hn : (n : k) ≠ 0) (fu : CoveringFullnessCondition ψ n) : IsGalois ψ.fieldRange L := by
  have : NeZero (n : k) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  refine isGalois_of_adjoin_roots_eq_top (n := n) (fun e => hn ((algebraMap k ψ.fieldRange).injective (by rw [map_natCast, e, map_zero]))) (hζ.map_of_injective (algebraMap k ψ.fieldRange).injective) _
    (fun y hy => ?_) (adjoin_eq_top_of_adjoin_base_eq_top _ fu.2)
  obtain ⟨f, -, e⟩ := hy
  exact ⟨⟨ψ f, AlgHom.mem_fieldRange.2 ⟨f, rfl⟩⟩, e.symm⟩
theorem isGaloisCovering_of_isGalois_fieldRange [IsGalois ψ.fieldRange L] [FiniteDimensional ψ.fieldRange L] : IsGaloisCovering ψ := (Nat.card_congr (deckMapEquiv ψ)).trans (IsGalois.card_aut_eq_finrank _ _)
theorem mem_range_of_fixed_by_deck [IsGalois ψ.fieldRange L] [FiniteDimensional ψ.fieldRange L] {x : L} (h : ∀ γ : L ≃ₐ[k] L, (∀ a, γ (ψ a) = ψ a) → γ x = x) : ∃ b, ψ b = x := by
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed (F := ψ.fieldRange) x).2 fun f => h ((deckMapEquiv ψ).symm f).1 ((deckMapEquiv ψ).symm f).2)
  obtain ⟨b, hb⟩ := AlgHom.mem_fieldRange.1 r.2
  exact ⟨b, hb.trans hr⟩
omit [Field F] [Algebra k F] in
theorem algEquiv_eq_one_of_fixes_generators (γ : L ≃ₐ[k] L) {S : Set L} (top : IntermediateField.adjoin k S = ⊤) (h : ∀ y ∈ S, γ y = y) : γ = 1 := by
  let K0 : IntermediateField k L := (AlgHom.equalizer (γ : L →ₐ[k] L) (AlgHom.id k L)).toIntermediateField fun x hx => by
    have e : γ x = x := hx
    show γ x⁻¹ = x⁻¹
    rw [map_inv₀, e]
  have le : IntermediateField.adjoin k S ≤ K0 := IntermediateField.adjoin_le_iff.2 fun y hy => h y hy
  exact AlgEquiv.ext fun x => le (top ▸ IntermediateField.mem_top)
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
