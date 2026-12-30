import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit
open ArtinAllFields CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  (C : Ctx F W) {𝔯 : Rings p W} (f : 𝔯.Λ →+* A) (B : Blk n M C.D.K)

set_option maxHeartbeats 2000000 in
theorem low_zetaOperator_eq [NeZero n] (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (V : Ctx.StageRepresentationFamily n M C 𝔯) {T : F.Lev} (le : C.S ≤ T) (κ : ∀ i : StageIndex₂, C.D.X.KroneckerData (𝔯.R i.1))
    (hκ : ∀ i N₁ N₂ s U, ArtinAllFields.Zeta.kernel (κ i) N₁ N₂ s U = algebraMap W _ (ArtinAllFields.Zeta.kernel (C.D.kr C.th i.2) N₁ N₂ s U))
    {l : ClassGroupModTorsion T → 𝔯.Λ} {la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1} (h : C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) la) :
    C.katzLetterEndomorphism f B δ V l = ((onComplexes (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).F).map (ArtinAllFields.OperatorCalculus.piMap fun i =>
      (Oper.nat (torRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i) B id)
        (Oper.zeta C.D.X (C.D.lev C.S i.2) (C.D.lev T i.2) (ArtinAllFields.Zeta.kernel (κ i) n n) (la i)) ∅).app (V i)) :
        (C.low f B δ).obj V ⟶ (C.low f B δ).obj V) := by
  have hk : ∀ i : StageIndex₂, (fun s U => algebraMap W (𝔯.R i.1) (ArtinAllFields.Zeta.kernel (C.D.kr C.th i.2) n n s U)) = ArtinAllFields.Zeta.kernel (κ i) n n :=
    fun i => funext₂ fun s U => (hκ i n n s U).symm
  have hs := (C.same_katz (N := n) le h).lowOp f B δ
  show (C.lowOp f B δ (C.katz 𝔯 n l)).app V = _
  rw [hs]
  simp only [Ctx.lowOp, Num.katz, hk]
  rfl

end ArtinAllFieldsProofs.ClassFunctionLimit
