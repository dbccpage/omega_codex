import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedLaws.Existence
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.Patching
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  (C : Ctx F W) {𝔯 : Rings p W} (f : 𝔯.Λ →+* A) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

theorem Ctx.exists_core (pos : n ≠ 0) (ch : (p : A) = 0) {y : Datum n (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) {T : F.Lev} (m : IsDeepModulus C.S T) (ψ : ClassGroupModTorsion T →* StageRingProduct 𝔯.R) (small : ∀ g i, ¬ IsUnit (ψ g i - 1))
    {χ : F.G →* 𝔯.Λˣ} (hχ : ∀ g, χ g = 𝔯.x (ψ (toG T g))) {V} (hV : C.IsBasic 𝔫 V) :
    ∃ (r : ℕ) (B' W X : CyclicPatchedModules.Cx A) (i : B' ⟶ W) (π : W ⟶ X) (Φ : Maps r ⟨(C.low f B y.δ).obj V, _, _, _, i, π⟩) (dZ : _) (op : LocallyConstant (ClassGroupModTorsion T) ℤ → _),
      Φ.Core p ⊥ (deg C.D.K * n : ℕ) (C.katzLetterEndomorphism f B y.δ V (derivativeLetter T χ 1)) dZ op .univ ∧ (∀ l, (op l).E = C.katzLetterEndomorphism f B y.δ V fun g => (l g : 𝔯.Λ)) ∧
      ∀ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), ∃ c : Fin (r + 1) → A, ∑ a, c a • dZ a = C.katzLetterEndomorphism f B y.δ V (derivativeLetter T χ fun g => (η (toG T g)).toAdd) :=
  ArtinAllFieldsProofs.ClassFunctionLimit.exists_core C f 𝔫 pos ch ok m ψ small hχ hV

theorem Ctx.exists_laws (pos : n ≠ 0) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) {χ} (hχ : χ = lastChr (y.map 𝔯.x))
    {𝔟 : Ideal A} (ch : (p : A) ∈ 𝔟) (glob : ∀ a ∈ C.S.U, f (𝔯.x (y.δ (.last n) a)) - 1 ∈ 𝔟) {a} (ha : a ∈ C.S.U₀) (ind : ∀ c : ZMod p, C.S.kummerClass a ≠ c • F.σ) :
    ∃ (r : ℕ) (u : Fin r → C.S.U) (a₀ : Fin r) (φ : ∀ V, Finset (Fin r) → CyclicPatchedModules.Mat (C.patchedBoundarySequence f B y V).B (C.patchedBoundarySequence f B y V).E), u a₀ = a ∧
      (∀ V, IsKos (deg C.D.K * n : ℕ) (fun b => f (𝔯.x (y.δ (.last n) (u b))) - 1) (φ V)) ∧
      (∀ V V' (e : V ⟶ V') J i j v, φ V' J i j ((((C.edge f B y).map e).f i).hom v) = (((C.low f B (Fin.init y.δ)).map e).f j).hom (φ V J i j v)) ∧
      ∀ V, C.IsBasic 𝔫 V → ∃ (Φ : Maps r (C.patchedBoundarySequence f B y V)) (dZ b : _) (op : DeepModulusLetter C.S 𝔯.Λ → _),
        Φ.Laws p 𝔟 (deg C.D.K * n : ℕ) (C.katzLetterEndomorphism f B _ V (derivativeLetter C.S χ 1)) dZ op {ν | ν.T = C.S} {ν | ν.Polar χ} b (φ V) ∧
        dZ 0 = C.katzLetterEndomorphism f B _ V (derivativeLetter C.S χ F.σ) ∧ dZ a₀.succ = C.katzLetterEndomorphism f B _ V (derivativeLetter C.S χ (C.S.kummerClass a)) ∧
        ∀ ν, (op ν).E = C.katzLetterEndomorphism f B _ V (C.bd 𝔯 χ ν.l) ∧ (op ν).W = (C.highOp f B y _ (C.katz 𝔯 _ ν.l)).app V := PatchedLaws.laws C f 𝔫 pos ok tors hχ ch glob ha ind

end ArtinAllFields.EF.BlockStep₂
