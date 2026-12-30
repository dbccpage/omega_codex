import Gln.AnabelianGeometry.PadicSection.Basic.Genus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.CanonicalMap.GenerationByDifferentials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Config
open SectionsAndComplements.FunctionField₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place dx)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen WW Dv)
open scoped IntermediateField

variable {k F K M : Type} [Field k] [Field F] [Field K] [Field M] [Algebra k F] [Algebra k K]
  [Algebra K M] [Algebra F M] [Algebra k M] [IsScalarTower k F M] [IsScalarTower k K M]
  [Algebra.IsAlgebraic k K] [Algebra.IsAlgebraic F M]

theorem exists_algebra_ratFunc (hF : IsCurve k F)
    (hM : IntermediateField.adjoin F (Set.range (algebraMap K M)) = ⊤) :
    ∃ _ : Algebra (RatFunc K) M, IsScalarTower K (RatFunc K) M ∧ FiniteDimensional (RatFunc K) M := by
  obtain ⟨t, ht, hfin⟩ := hF.finite
  have ht' : Transcendental K (algebraMap F M t) :=
    ((transcendental_algebraMap_iff (algebraMap F M).injective).2 ht).extendScalars _
  let L := K⟮algebraMap F M t⟯
  have hL : FiniteDimensional L M := by
    have h : k⟮t⟯ ≤ (L.restrictScalars k).comap (IsScalarTower.toAlgHom k F M) :=
      IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.mem_adjoin_simple_self K (algebraMap F M t))
    let : Algebra k⟮t⟯ L := ((algebraMap k⟮t⟯ M).codRestrict L fun a => h a.2).toAlgebra
    have : IsScalarTower k⟮t⟯ L M := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic k⟮t⟯ M := .trans k⟮t⟯ F M
    obtain ⟨s, hs⟩ := hfin.fg_top
    let A := IntermediateField.adjoin L (algebraMap F M '' s)
    have : FiniteDimensional L A := IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsIntegral.isIntegral (R := k⟮t⟯) x).tower_top
    have hFA : Submodule.span k⟮t⟯ s ≤ ((A.restrictScalars k⟮t⟯).comap
        (IsScalarTower.toAlgHom k⟮t⟯ F M)).toSubalgebra.toSubmodule :=
      Submodule.span_le.2 fun x hx => IntermediateField.subset_adjoin L _ ⟨x, hx, rfl⟩
    have hA := IntermediateField.adjoin_le_subfield F (Set.range (algebraMap K M)) (K := A.toSubfield)
      (Set.range_subset_iff.2 fun x => hFA (hs.ge (Submodule.mem_top (x := x))))
      (Set.range_subset_iff.2 fun c => A.algebraMap_mem (algebraMap K L c))
    exact .of_surjective A.val.toLinearMap fun x => ⟨⟨x, hA (hM.ge IntermediateField.mem_top)⟩, rfl⟩
  let e := RatFunc.algEquivOfTranscendental _ ht'
  let := (L.val.comp e.toAlgHom).toAlgebra
  exact ⟨this, .of_algHom _, .of_equiv_equiv e.symm.toRingEquiv (.refl M)
    (RingHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply x))⟩

variable [CharZero K] [IsAlgClosed K] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
  [FiniteDimensional (RatFunc K) M]

theorem coefficient_mem_of_mem_regular {ω : Ω[M⁄K]} (h : ω ∈ regular K M) :
    (dx K M).liftKaehlerDifferential ω ∈ WW (0 : Dv K M) := by
  refine or_iff_not_imp_left.2 fun h0 V => ?_
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_isUnif_thm V
  rw [((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.primitivePartOrderPPoint_holds (k := K) (F := M)).1 V t _ ht h0).2, Finsupp.zero_apply, ← AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord]
  simp only [regular, Submodule.mem_iInf] at h
  replace h := h V.1 ⟨V.2.2, V.2.1⟩
  clear h0
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, mul_div_assoc]
    exact mul_mem ha
      (AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx_div_dx_mem_of_isUnif V t ht (AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx_ne_zero_of_uniformiser V ht) b hb)
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [map_add, add_div]
    exact add_mem hx hy
  | smul c _ _ hx =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_div_assoc]
    exact mul_mem (V.2.1 c) hx

variable (K M) in
theorem two_le_gen [CharZero k] (hF : IsCurve k F) (hg : 2 ≤ genus k F) : 2 ≤ gen K M := by
  obtain ⟨t, ht, _⟩ := hF.finite
  have ht' : dx K M (algebraMap F M t) ≠ 0 := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dx_ne_zero_of_transcendental
    (((transcendental_algebraMap_iff (algebraMap F M).injective).2 ht).extendScalars _)
  obtain ⟨e, he⟩ := Basic.exists_linearEquiv_kaehlerDifferential ht
  obtain ⟨ω, hω⟩ := exists_linearIndependent_of_le_rank (n := 2) (R := k) (M := regular k F) hg
  have h₁ : LinearIndependent k fun i => e.symm (ω i) :=
    (hω.map' _ (regular k F).ker_subtype).map' (e.symm.restrictScalars k).toLinearMap
      (LinearEquiv.ker _)
  have hmem (a : F) (ha : e a ∈ regular k F) :
      algebraMap F M a * dx K M (algebraMap F M t) ∈ Submodule.span K (WW (0 : Dv K M)) := by
    have h := coefficient_mem_of_mem_regular (Basic.map_mem_regular K M ha)
    rw [show e a = a • e 1 by rw [← map_smul, smul_eq_mul, mul_one], he, map_smul,
      KaehlerDifferential.map_D, LinearMap.map_smul_of_tower,
      Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def] at h
    exact Submodule.subset_span h
  have h₂ : LinearIndependent K fun i =>
      algebraMap F M (e.symm (ω i)) * dx K M (algebraMap F M t) := by
    rw [linearIndependent_fin2] at h₁ ⊢
    have h0 := (map_ne_zero (algebraMap F M)).2 h₁.1
    refine ⟨mul_ne_zero h0 ht', fun c hc => ?_⟩
    rw [Algebra.smul_def, ← mul_assoc, mul_left_inj' ht', ← eq_div_iff h0, ← map_div₀] at hc
    obtain ⟨d, hd⟩ := hF.const _ ((isAlgebraic_algebraMap_iff (algebraMap F M).injective).1
      (hc ▸ (Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap))
    exact h₁.2 d (by rw [Algebra.smul_def, hd, div_mul_cancel₀ _ h₁.1])
  have := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.rr (0 : Dv K M)).2.1
  rw [gen, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm, ← Fintype.card_fin 2, ← finrank_span_eq_card h₂]
  refine Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => hmem _ ?_))
  rw [e.apply_symm_apply]
  exact (ω i).2

end MainClauses.AnabelianReciprocity.PadicSection.Point.Config
