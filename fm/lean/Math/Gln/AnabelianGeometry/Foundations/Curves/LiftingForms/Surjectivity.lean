import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.LiftRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

theorem exists_kaehlerDifferential_D_ne_zero (hUS : UniformizerDifferentialNeZero)
    (k Fb : Type) [Field k] [IsAlgClosed k] [Field Fb] [Algebra k Fb] (hF : IsFunField k Fb) :
    ∃ s : Fb, KaehlerDifferential.D k Fb s ≠ 0 := by
  have hB := CBaseT_base k Fb hF
  obtain ⟨W⟩ : Nonempty (HPlace k Fb) := @Infinite.nonempty _ hB.2.2.2.2.1
  obtain ⟨s, hs⟩ := hB.2.1 W
  exact ⟨s, hUS k Fb hF W s hs⟩

theorem exists_eq_smul_kaehlerDifferential_D {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (t : F)
    (hder : ∀ f : F, f ∈ G.A → ∃ g : F, KaehlerDifferential.D E F f = g • KaehlerDifferential.D E F t)
    (ω : KaehlerDifferential E F) : ∃ g : F, ω = g • KaehlerDifferential.D E F t := by
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D E F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨c, hc⟩ := G.val_surj x
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hc
      exact hx ((Valuation.zero_iff _).1 hc)
    have hcF : algebraMap E F c ≠ 0 := (map_ne_zero _).2 hc0
    have hyA : (algebraMap E F c)⁻¹ * x ∈ G.A := by
      rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, ← hc,
        inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 hx)]
    obtain ⟨g, hg⟩ := hder _ hyA
    refine ⟨algebraMap E F c * g, ?_⟩
    have hxe : x = c • ((algebraMap E F c)⁻¹ * x) := by
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hcF, one_mul]
    rw [hxe, Derivation.map_smul, hg, ← smul_assoc, Algebra.smul_def]
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨g', rfl⟩ := hb
    exact ⟨g + g', (add_smul _ _ _).symm⟩
  | smul a b _ hb =>
    obtain ⟨g, rfl⟩ := hb
    exact ⟨a * g, (smul_smul _ _ _)⟩

theorem formReductionSurjective_of_finiteDimensional (hI : IntegralFormsReduceInto) (hT : SeparatingDerivationReduction) (hFD : FormSpaceFiniteDimensional)
    (hUS : UniformizerDifferentialNeZero) (hDim : PadicSections.K.RCore0_DimRed.{0}) : FormReductionSurjectiveOfDimEq := by
  intro E _ O F _ _ Fb _ _ hC hP G hN h D hD hfr ωb hωb
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  obtain ⟨s, hs⟩ := exists_kaehlerDifferential_D_ne_zero hUS _ Fb G.isFunField_reduction
  obtain ⟨a, ha⟩ := G.res_surj s
  obtain ⟨t, htA, rfl⟩ : ∃ t ∈ G.A, G.red t = s := ⟨a, a.2, (Defs_red_mem G a.2).trans ha⟩
  obtain ⟨hdt, hder⟩ := hT E O F Fb hC hP G hN t htA hs
  have hall := exists_eq_smul_kaehlerDifferential_D G t (fun f hf => by
    obtain ⟨g, -, hg, -⟩ := hder f hf
    exact ⟨g, hg⟩)
  let φ : F →ₗ[E] KaehlerDifferential E F :=
    { toFun := fun f => f • KaehlerDifferential.D E F t
      map_add' := fun x y => add_smul x y _
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        exact smul_assoc c f _ }
  have hφi : Function.Injective φ := by
    intro x y hxy
    have h0 : (x - y) • KaehlerDifferential.D E F t = 0 := by
      rw [sub_smul]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hdt)
  have hφs : Function.Surjective φ := fun ω => by
    obtain ⟨g, hg⟩ := hall ω
    exact ⟨g, hg.symm⟩
  let L : Submodule E F := (PadicSections.O.BoundedPoleForms E F D).comap φ
  have hmap : L.map φ = PadicSections.O.BoundedPoleForms E F D := Submodule.map_comap_eq_of_surjective hφs _
  let eL := Submodule.equivMapOfInjective φ hφi L
  have : FiniteDimensional E (PadicSections.O.BoundedPoleForms E F D) := hFD E F G.fun_F D
  have : FiniteDimensional E (L.map φ) := by rw [hmap]; infer_instance
  have : FiniteDimensional E L := LinearEquiv.finiteDimensional eL.symm
  have hrL : Module.finrank E L = Module.finrank E (PadicSections.O.BoundedPoleForms E F D) := by
    rw [eL.finrank_eq, hmap]
  have hD2 := hDim E O F Fb hC.1 G hN L inferInstance
  let ψ : Fb →ₗ[IsLocalRing.ResidueField O] KaehlerDifferential (IsLocalRing.ResidueField O) Fb :=
    { toFun := fun f => f • KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t)
      map_add' := fun x y => add_smul x y _
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        exact smul_assoc c f _ }
  have hψi : Function.Injective ψ := by
    intro x y hxy
    have h0 : (x - y) • KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t) = 0 := by
      rw [sub_smul]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hs)
  have hle : (PadicSections.K.ReductionSpan G L).map ψ ≤
      PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D) := by
    unfold PadicSections.K.ReductionSpan
    rw [Submodule.map_span_le]
    rintro _ ⟨f, ⟨hfL, hfA⟩, rfl⟩
    exact hI E O F Fb hC hP G hN h D hD _ hfL _ ⟨f, t, hfA, htA, hs, rfl, rfl⟩
  have : FiniteDimensional (IsLocalRing.ResidueField O)
      (PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D)) := hFD _ Fb G.isFunField_reduction _
  let eR := Submodule.equivMapOfInjective ψ hψi (PadicSections.K.ReductionSpan G L)
  have hfr2 : Module.finrank (IsLocalRing.ResidueField O) ((PadicSections.K.ReductionSpan G L).map ψ) =
      Module.finrank (IsLocalRing.ResidueField O)
        (PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D)) := by
    rw [← eR.finrank_eq, hD2, hrL, hfr]
  have heq := Submodule.eq_of_le_of_finrank_eq hle hfr2
  rw [← heq] at hωb
  obtain ⟨x, hx, rfl⟩ := hωb
  obtain ⟨f, hfL, hfA, rfl⟩ := PadicSections.G.K.exists_red_eq_of_mem_reductionSpan G L hx
  exact ⟨φ f, hfL, f, t, hfA, htA, hs, rfl, rfl⟩

end Z
end G
end PadicSections
