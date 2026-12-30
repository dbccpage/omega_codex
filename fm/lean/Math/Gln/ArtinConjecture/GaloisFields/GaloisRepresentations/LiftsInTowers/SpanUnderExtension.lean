import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.CoefficientExtension
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData
open AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem span_top_ext {E E' : Cf p} (h : E ≤ E') (T : Set (Matrix (Fin n) (Fin n) E))
    (T' : Set (Matrix (Fin n) (Fin n) E')) (hT : Submodule.span E T = ⊤)
    (hsub : ∀ x ∈ T, x.map (IntermediateField.inclusion h) ∈ T') : Submodule.span E' T' = ⊤ := by
  have key : ∀ x ∈ Submodule.span E T, x.map (IntermediateField.inclusion h) ∈ Submodule.span E' T' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hsub x hx)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Matrix.map_add (IntermediateField.inclusion h) (map_add _)]; exact add_mem hx hy
    | smul c x _ hx =>
      have : (c • x).map (IntermediateField.inclusion h) =
          (IntermediateField.inclusion h c) • x.map (IntermediateField.inclusion h) := by
        ext i j; simp
      rw [this]; exact Submodule.smul_mem _ _ hx
  refine eq_top_iff.2 fun Y _ => ?_
  rw [Y.matrix_eq_sum_single]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have : Matrix.single i j (Y i j) = Y i j • (Matrix.single i j (1 : E)).map (IntermediateField.inclusion h) := by
    ext a b; simp [Matrix.single_apply]
  rw [this]
  exact Submodule.smul_mem _ _ (key _ (hT ▸ Submodule.mem_top))

theorem incl_inj {E E' : Cf p} (h : E ≤ E') : Function.Injective (incl h) := fun a b hab => by
  apply Subtype.ext; have := congrArg Subtype.val hab; exact this

theorem projs_push {E E' : Cf p} (h : E ≤ E') (H : Subgroup AbsGaloisRat) (r : Rep n (OE E))
    {e : Matrix (Fin n) (Fin n) (OE E)} (he : e ∈ InvolutionProjectors H r) : e.map (incl h) ∈ InvolutionProjectors H (LocalLiftingRing.push (incl h) r) := by
  obtain ⟨g, hg, h1, h2, h3⟩ := he
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · simp only [LocalLiftingRing.push]; rw [← map_mul, h1, map_one]
  · intro h4; apply h2
    refine Units.ext (Matrix.ext fun i j => ?_)
    have := congrArg (fun X : GL (Fin n) (OE E') => X.val i j) h4
    simp only [LocalLiftingRing.push, Matrix.GeneralLinearGroup.map_apply, Units.val_one] at this
    apply incl_inj h
    rw [this, Units.val_one]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have e2 : (2 : OE E') • e.map (incl h) = ((2 : OE E) • e).map (incl h) := by ext i j; simp [map_ofNat]
    rw [e2, h3]
    ext i j
    by_cases hij : i = j <;> simp [LocalLiftingRing.push, hij]

theorem spansE_incl {E E' : Cf p} (h : E ≤ E') {H : Subgroup AbsGaloisRat} {r : Rep n (OE E)} (hs : SpansE H r) :
    SpansE H (LocalLiftingRing.push (incl h) r) := by
  refine span_top_ext h _ _ hs ?_
  rintro x ⟨e, he, rfl⟩
  refine ⟨e.map (incl h), projs_push h H r he, ?_⟩
  ext i j; rfl

end ArtinGaloisProofs.B3pre2
