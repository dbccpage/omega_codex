import Gln.AnabelianGeometry.PadicSection.Basic.Padic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open IsLocalRing Curve Polynomial
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {v : ValuationSubring X.Ω}

theorem isIntegral_residue {E : Type} [Field E] [Algebra ℚ_[p] E] [Algebra.IsAlgebraic ℚ_[p] E]
    {A : ValuationSubring E} [Algebra (ZMod p) (ResidueField A)]
    (hA : ∀ c : ℚ_[p], algebraMap ℚ_[p] E c ∈ A ↔ ‖c‖ ≤ 1) (a : A) :
    IsIntegral (ZMod p) (residue A a) := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a.1)
  have hl : minpoly ℚ_[p] a.1 ∈ lifts (algebraMap ℤ_[p] ℚ_[p]) := (lifts_iff_coeff_lifts _).2 fun n =>
    ⟨⟨_, (spectralValue_le_one_iff hm).1 ((mem_iff_spectralNorm_le hA _).1 a.2) n⟩, rfl⟩
  obtain ⟨P, hP, -, hPm⟩ := lifts_and_degree_eq_and_monic hl hm
  let φ : ℤ_[p] →+* A :=
    ((algebraMap ℚ_[p] E).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict A fun c => (hA _).2 c.2
  have hφ : (algebraMap (ZMod p) _).comp PadicInt.toZMod = (residue A).comp φ := by
    ext c
    obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range c
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
    obtain ⟨b, hb⟩ := hn
    have := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueField A)).injective p
    simp [eq_add_of_sub_eq hb]
  have h0 : P.eval₂ φ a = 0 := A.subtype_injective <| by
    rw [hom_eval₂, map_zero, ← minpoly.aeval ℚ_[p] a.1, ← hP, aeval_def, eval₂_map]
    rfl
  exact ⟨P.map PadicInt.toZMod, hPm.map _, by rw [eval₂_map, hφ, ← hom_eval₂, h0, map_zero]⟩

theorem exists_isCyclic_of_action (G : Type) {κ : Type} [Group G] [Field κ] [Algebra (ZMod p) κ]
    [MulSemiringAction G κ] {T : Set κ} (hT : T.Finite) (h : ∀ a ∈ T, IsIntegral (ZMod p) a) :
    ∃ (C : Type) (_ : Group C) (_ : IsCyclic C) (f : G →* C), ∀ σ, f σ = 1 → ∀ a ∈ T, σ • a = a := by
  have := hT.to_subtype
  have := IntermediateField.finiteDimensional_adjoin h
  have : Finite (IntermediateField.adjoin (ZMod p) T) := Module.finite_of_finite (ZMod p)
  have : SMulCommClass G (ZMod p) κ := ⟨fun σ => ZMod.map_smul (MulSemiringAction.toRingHom G κ σ)⟩
  refine ⟨_, _, inferInstance, (AlgEquiv.restrictNormalHom (IntermediateField.adjoin (ZMod p) T)).comp
    (MulSemiringAction.toAlgAut G (ZMod p) κ), fun σ hσ a ha => ?_⟩
  have := congrArg Subtype.val (AlgEquiv.congr_fun hσ ⟨a, IntermediateField.subset_adjoin _ _ ha⟩)
  rwa [MonoidHom.comp_apply, AlgEquiv.restrictNormalHom_apply] at this

theorem exists_isCyclic (hv : X.IsPadic v) (T : Finset (v.comap (algebraMap X.constants X.Ω))) :
    ∃ (C : Type) (_ : Group C) (_ : IsCyclic C) (f : X.Galois →* C),
      ∀ σ, f σ = 1 → ∀ a ∈ T, σ a.1.1 - a.1.1 ∈ v.nonunits := by
  let := ((algebraMap X.k X.constants).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.constants := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic ℚ_[p] X.constants := .trans ℚ_[p] X.k _
  let A := v.comap (algebraMap X.constants X.Ω)
  have zero (a : A) : residue A a = 0 ↔ a.1.1 ∈ v.nonunits := by
    rw [residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
    exact or_congr Subtype.ext_iff Iff.rfl
  have : CharP (ResidueField A) p :=
    ⟨fun n => by rw [← map_natCast (residue A), zero]; exact hv.natCast_mem_nonunits⟩
  let := ZMod.algebra (ResidueField A) p
  let : MulSemiringAction X.Galois A :=
    { smul σ a := ⟨⟨σ a.1.1, mem_algebraicClosure_iff.2
          ((isAlgebraic_apply_iff σ).2 (mem_algebraicClosure_iff.1 a.1.2))⟩,
        v.mem_of_valuation_le_one _ ((hv.valuation_apply σ (mem_algebraicClosure_iff.1 a.1.2)).trans_le
          ((v.valuation_le_one_iff _).2 a.2))⟩
      one_smul _ := rfl
      mul_smul _ _ _ := rfl
      smul_zero σ := Subtype.ext (Subtype.ext (map_zero σ))
      smul_one σ := Subtype.ext (Subtype.ext (map_one σ))
      smul_add σ a b := Subtype.ext (Subtype.ext (map_add σ a.1.1 b.1.1))
      smul_mul σ a b := Subtype.ext (Subtype.ext (map_mul σ a.1.1 b.1.1)) }
  obtain ⟨C, _, hC, f, hf⟩ := exists_isCyclic_of_action (p := p) X.Galois
    (T.finite_toSet.image (residue A))
    (by rintro _ ⟨a, -, rfl⟩; exact isIntegral_residue (p := p) (A := A) hv a)
  refine ⟨C, _, hC, f, fun σ hσ (a : A) ha => (zero (σ • a - a)).1 ?_⟩
  rw [map_sub, ResidueField.residue_smul, hf σ hσ _ ⟨a, ha, rfl⟩, sub_self]

theorem index_dvd_of_isCyclic {G C : Type} [Group G] [Group C] [IsCyclic C] (f : G →* C)
    {S : Subgroup G} (h : f.ker ≤ S) {N : ℕ} (hN : ∀ σ, σ ^ N ∈ S) : S.index ∣ N := by
  rw [← S.index_map_eq f.rangeRestrict_surjective (by rwa [MonoidHom.ker_rangeRestrict])]
  have : (S.map f.rangeRestrict).Normal := Subgroup.normal_of_isMulCommutative _
  have := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective (S.map f.rangeRestrict))
  rw [Subgroup.index, ← IsCyclic.exponent_eq_card]
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun q => ?_
  obtain ⟨σ, rfl⟩ := (QuotientGroup.mk_surjective.comp f.rangeRestrict_surjective) q
  exact (QuotientGroup.eq_one_iff (f.rangeRestrict σ ^ N)).2 ⟨_, hN σ, map_pow _ _ _⟩

theorem relIndex_dvd_of_inertia_le (hv : X.IsPadic v) {D S : Subgroup X.Galois} {N : ℕ}
    (hD : IsClosed (D : Set X.Galois)) (hS : IsOpen (S : Set X.Galois))
    (hI : ∀ δ ∈ D, (∀ a ∈ v, IsAlgebraic X.k a → δ a - a ∈ v.nonunits) → δ ∈ S)
    (hN : ∀ δ ∈ D, δ ^ N ∈ S) : S.relIndex D ∣ N := by
  obtain ⟨T, hT⟩ := (hD.sdiff hS).isCompact.elim_finite_subcover
    (fun a : v.comap (algebraMap X.constants X.Ω) => {σ : X.Galois | σ a.1.1 - a.1.1 ∉ v.nonunits})
    (fun a => isLocallyConstant_apply a.1.1 {b | b - a.1.1 ∉ v.nonunits}) fun δ hδ => by
      by_contra h
      exact hδ.2 (hI δ hδ.1 fun a ha hk => not_not.1 fun hn =>
        h (Set.mem_iUnion.2 ⟨⟨⟨a, mem_algebraicClosure_iff.2 hk⟩, ha⟩, hn⟩))
  obtain ⟨C, _, _, f, hf⟩ := exists_isCyclic hv T
  refine index_dvd_of_isCyclic (f.comp D.subtype) (fun δ hδ => ?_) fun δ => hN δ.1 δ.2
  by_contra h
  obtain ⟨a, ha, hn⟩ := Set.mem_iUnion₂.1 (hT ⟨δ.2, h⟩)
  exact hn (hf δ.1 hδ a ha)

end MainClauses.AnabelianReciprocity.PadicSection.Covers
