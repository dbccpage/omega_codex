import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.OrdinaryComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.KatzMeasure
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.StageLetters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open IsLocalRing Filter MC ArtinSoluble.Iwasawa
open Pat (OO StageIndex₂ StageUltrafilter₃)
open Sh (TruncatedStageRing StageRingProduct)
open scoped RankInduction₂.Fr
variable {p : ℕ} [Fact p.Prime] {W B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {S T : D.K.Lev} {𝔱 : ComplexChoices W D} [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱)
  [CommRing B] [ArtinSoluble.CA.IsCNL B] {g : 𝕋 (OO W) D.K 0 →+* B} [IsLocalHom g] {val : (𝔱.fr 0 S).Ops 𝔱.𝔫 → B}
  (dp : S.IsDeep) (full : S.Full) (l : S.DeepLE T) (h : (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) g val)
include dp full l h
seal Scal Sh.Oper.zeta Sh.Oper.flip

theorem residue_katz {κ : ∀ i : StageIndex₂, 𝔱.𝔫.X.KroneckerData (TruncatedStageRing (𝔱.fr 0 S).Λ i.1)} (hκ : ∀ i : StageIndex₂, Zeta.kernel (κ i) 1 1 = Sh.StageRingComparison.ker 1 (TruncatedStageRing (𝔱.fr 0 S).Λ i.1) (𝔱.𝔫.kr 𝔷.𝒪 i.2)) (s U a k) :
    residue B (val (𝔷.op 0 S ((none, s), ⟨T, U, a, k⟩))) =
      residue B (g ((𝔱.fr 0 S).x fun i => Zeta.zetaOne (κ i) (𝔱.𝔫.lev T i.2) fun b => if k = 0 ∧ Th.cls 𝔱.𝔫 U i.2 b = a then 1 else 0)) := by
  obtain ⟨ρ⟩ := nonempty_root (𝔱.fr 0 S) dp
  obtain ⟨ψ, sec⟩ := MC.MainConjecturePropagation.KatzOperator.exists_sec 𝔱.𝔫 (ρ.ok dp) 0
  have : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ c, IsNilpotent (c - Zeta.zetaOne (κ i) (𝔱.𝔫.lev T i.2) fun b => if k = 0 ∧ Th.cls 𝔱.𝔫 U i.2 b = a then 1 else 0) ∧
      Scal (𝔱.𝔫.stageCharacter₂ ρ.y.st i) (𝔷.op 0 S ((none, s), ⟨T, U, a, k⟩) i) c := by
    filter_upwards [sec.isGlob (ρ.ok dp) full, op_katz 𝔷 0 S T U a k] with i g e
    have cl := Pat.cls_comp (Th.cls_fn 𝔱.𝔫 U i.2) fun q => (if k = 0 ∧ q = a then 1 else 0 : TruncatedStageRing (𝔱.fr 0 S).Λ i.1)
    cases s <;> simp only [ZetaOperatorFamily.op, cond_true, cond_false, e]
    exacts [scal_zeta g (κ i) (hκ i) (𝔱.𝔫.lev_mono _ l.le _) (𝔱.𝔫.isLev T _) cl, scal_flip_zeta g (κ i) (hκ i) (𝔱.𝔫.lev_mono _ l.le _) (𝔱.𝔫.isLev T _) cl]
  obtain ⟨c, k⟩ := Filter.skolem.1 this
  rw [ρ.val_scal dp full h (c := c) (k.mono fun _ => And.right), ← ResidueField.map_residue g, ← ResidueField.map_residue g]
  exact congrArg _ (residue_x _ _ _ (k.mono fun _ => And.left))

theorem primitive_katz [ArtinSoluble.PComplete p B] (z : IsPrimitive T.zeta) {s} {μ : 𝔸 B T.LevelClassGroup} (e : ∀ U a k, co μ U a k = val (𝔷.op 0 S ((none, s), ⟨T, U, a, k⟩))) : IsPrimitive μ := by
  have st := Sh.isSt_st (MC.LValueAlgebra.p_Λ (𝔱.fr 0 S))
  choose κ hκ using fun i : StageIndex₂ => MC.MainConjecturePropagation.KatzOperator.exists_zetaKernel_eq_of_isNilpotent (𝔱.𝔫.kr 𝔷.𝒪 i.2) (st i.1).nil
  have : ArtinSoluble.CA.IsCNL (OO (𝔱.fr 0 S).Λ) := show ArtinSoluble.CA.IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing (𝔱.fr 0 S).Λ)) from {}
  obtain ⟨ζ, pr, c⟩ := exists_katz (A := OO (𝔱.fr 0 S).Λ) 𝔱.𝔫 (x := Sh.lim (𝔱.fr 0 S).Λ) (by exact Sh.isLim_lim _) 𝔷.𝒪 st (nilradical_st (MC.LValueAlgebra.p_Λ _))
    (fun w m => if k : w ∈ S then dp w k else .inr (l.deep w m k)) (full.ample.mono l) z hκ
  have : ArtinSoluble.PComplete p (OO (𝔱.fr 0 S).Λ) := .of_mem (maximalIdeal _) fun u => ArtinSoluble.PComplete.mem_maximalIdeal p B (map_natCast (g.comp (𝔱.fr 0 S).ι) p ▸ u.map _)
  refine primitive_co ((isPrimitive_mapCoeff (g.comp (𝔱.fr 0 S).ι)).2 pr) fun U a k => ?_
  rw [e, residue_katz 𝔷 dp full l h hκ]
  by_cases z : k = 0
  · simp only [z, true_and, if_true, coeff_proj_mapCoeff, c, Frame.x, RingHom.comp_apply]
  · have o (i : StageIndex₂) := Pat.ClsLin.zero (Z := Zeta.zetaOne (κ i) (𝔱.𝔫.lev T i.2)) fun _ _ => Zeta.zetaOne_lin _ (𝔱.𝔫.isLev T _) (st _).nil
    simp only [z, false_and, if_false, o]; simp only [← Pi.zero_def, RingHom.map_zero]

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
