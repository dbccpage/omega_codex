import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulCohomologyStatements
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.CoefficientFunctionModel

variable {T 𝒢 : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] {K₀ : Subgroup 𝒢}
  {a : (ArithmeticGroupCohomology.Level.triv ℂ K₀).Act T} {N N' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']

theorem transl_comp (u : N →ₗ[ℂ] N') (t : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => u (f y)) g = u (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

def invariantFnComp (g : N → N') (F : ArithmeticGroupCohomology.Fn a N) : ArithmeticGroupCohomology.Fn a N' :=
  ⟨fun x => g (F.val x), fun k x => by
    show g (F.val (x * k)) = _ • g (F.val x)
    have h : F.val (x * k) = ((ArithmeticGroupCohomology.Level.triv ℂ K₀).χ k).val • F.val x := F.2 k x
    have h1 : ((ArithmeticGroupCohomology.Level.triv ℂ K₀).χ k).val = 1 := rfl
    rw [h, h1, one_smul, one_smul]⟩

theorem invariantFnComp_val (g : N → N') (F : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) : (invariantFnComp g F).val x = g (F.val x) := rfl

def mapL (u : N →ₗ[ℂ] N') : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun F := invariantFnComp u F
  map_add' F G := ArithmeticGroupCohomology.Fn.ext fun x => u.map_add (F.val x) (G.val x)
  map_smul' t F := ArithmeticGroupCohomology.Fn.ext fun x => (transl_comp u (a.op t) F.val x).symm

theorem mapL_val (u : N →ₗ[ℂ] N') (F : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) : (mapL u F).val x = u (F.val x) := rfl

open scoped Classical in
theorem lift_fn {P : N → Prop} (g : N → N') (F : ArithmeticGroupCohomology.Fn a N') (h : ∀ x, ∃ v, P v ∧ g v = F.val x) :
    ∃ H : ArithmeticGroupCohomology.Fn a N, ∀ x, P (H.val x) ∧ g (H.val x) = F.val x := by
  refine ⟨invariantFnComp (fun w => if hw : ∃ v, P v ∧ g v = w then hw.choose else 0) F, fun x => ?_⟩
  rw [invariantFnComp_val, dif_pos (h x)]
  exact (h x).choose_spec

end ArtinAllFieldsLemmas.CoefficientFunctionModel

namespace ArtinAllFieldsProofs.P3_11
open KosQ ArithmeticGroupCohomology ArtinAllFieldsLemmas.CoefficientFunctionModel

theorem fnModel_holds : ArtinAllFieldsProofs.P3_11.FnModel := by
  unfold ArtinAllFieldsProofs.P3_11.FnModel
  intro T M ℳ κ δ δ' _ _ _ _ _ _ _ _ _ _ ι' K₀ a' U W' i W'' z hM
  obtain ⟨hsurj, hker, heqv⟩ := hM
  refine ⟨(mapL (a := a') z : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) →ₗ[T] ArithmeticGroupCohomology.Fn a' (δ' → ℂ)), fun F x => ?_, ?_, ?_, ?_⟩
  · exact mapL_val (a := a') z F x
  · intro G
    obtain ⟨H, hH⟩ := lift_fn (a := a') (P := fun v => Deg i v ∧ (koszulDifferentialMatrix U).mulVec v = 0) z G (fun x => by
      obtain ⟨v, h1, h2, h3⟩ := hsurj (ArithmeticGroupCohomology.Fn.val (a := a') G x)
      exact ⟨v, ⟨h1, h2⟩, h3⟩)
    exact ⟨H, fun x => (hH x).1, ArithmeticGroupCohomology.Fn.ext (a := a') fun x => (hH x).2⟩
  · intro F hF
    constructor
    · intro h0
      have h1 : ∀ x, z (F.val x) = 0 := fun x => by
        have h2 := congrArg (fun G : ArithmeticGroupCohomology.Fn a' (δ' → ℂ) => ArithmeticGroupCohomology.Fn.val (a := a') G x) h0
        exact h2
      obtain ⟨H, hH⟩ := lift_fn (P := fun _ => True) (fun u => (koszulDifferentialMatrix U).mulVec u) F (fun x => by
        obtain ⟨u, hu⟩ := (hker _ (hF x).1 (hF x).2).1 (h1 x)
        exact ⟨u, trivial, hu⟩)
      exact ⟨H, fun x => (hH x).2⟩
    · rintro ⟨H, hH⟩
      exact ArithmeticGroupCohomology.Fn.ext (a := a') fun x => (hker _ (hF x).1 (hF x).2).2 ⟨H.val x, hH x⟩
  · intro m F hF
    refine ArithmeticGroupCohomology.Fn.ext (a := a') fun x => ?_
    exact heqv m (F.val ((ι' m)⁻¹ * x)) (hF _).1 (hF _).2

end ArtinAllFieldsProofs.P3_11
