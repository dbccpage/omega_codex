import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneReciprocity
open NumberField Matrix DworkFamily.St
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq_of_rIso)
open BaseChangeAndInduction (Chr ch)
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ irred_of)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.l3b

theorem llc : LocalCorrespondence.LLC := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal

variable {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k}

theorem one_of (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) 1) : ∃ μ : Chr (WeilDeligneTheory.ptV k v), Continuous μ ∧
    cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ σ) = ch μ ∧ (underlyingRep₂ σ).Good ∧ σ.IsCentralCharacter μ := by
  have g : (underlyingRep₂ σ).Good := ⟨σ.smooth, irred_of σ⟩
  obtain ⟨μ, hμ, h⟩ := LocalCoefficients.BaseChangeRankOne.ex_one g
  refine ⟨μ, hμ, cl_eq_of_rIso g (h.iso (LocalCoefficients.BaseChangeRankOne.one_chr μ)), g, fun z a => ?_⟩
  refine (h.act (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 z) a).trans ?_
  have e : GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 z) = z := by
    ext; simp [RamanujanSelberg.blockScalarDiagonal]
  rw [e]

theorem iso_sc {x : LocalCorrespondence.LF} {U V : LocalCorrespondence.WD x 1} (h : LocalCorrespondence.WD.Iso U V) (w : x.W) : sc V w = sc U w := by
  obtain ⟨X, -, hX⟩ := h
  have h0 : X.val 0 0 ≠ 0 := by
    simpa [Matrix.det_unique] using X.det_ne_zero
  have := congrFun (congrFun (hX w) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one] at this
  unfold sc
  exact mul_right_cancel₀ h0 (by rw [this, mul_comm])

theorem par_chr {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {U : LocalCorrespondence.WD (LocalCorrespondence.lf v) 1}
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) 1} (h : LocalCorrespondence.WD.Iso (r _ 1 σ) U) {μ : Chr (WeilDeligneTheory.ptV k v)} (hμ : σ.IsCentralCharacter μ) (w : (LocalCorrespondence.lf v).W) :
    sc U w = μ (a (LocalCorrespondence.lf v) w) := by
  have := hL.2.2.cc _ 1 σ μ hμ w
  rw [Matrix.det_unique] at this
  rw [iso_sc h]; exact this

theorem isSum_of_iso₂ {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {U : ∀ i, LocalCorrespondence.WD x (d i)} {V V' : LocalCorrespondence.WD x n}
    (h : LocalCorrespondence.WD.IsSum U 0 V) (e : LocalCorrespondence.WD.Iso V V') : LocalCorrespondence.WD.IsSum U 0 V' := by
  obtain ⟨hd, j, hj, hi⟩ := h
  obtain ⟨X, hN, hX⟩ := e
  refine ⟨hd, fun i => X.val * j i, ?_, fun i => ⟨by rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, (hi i).1, Matrix.mul_assoc],
    fun w => ?_⟩⟩
  · simp only [Matrix.mulVecLin_mul, LinearMap.range_comp]
    rw [← Submodule.map_iSup, hj, Submodule.map_top, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit
  · rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, (hi i).2 w, Matrix.mul_smul, Matrix.mul_assoc]

theorem isSum_congr_summands {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {U U' : ι → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n}
    (h : LocalCorrespondence.WD.IsSum U 0 V) (e : ∀ i, LocalCorrespondence.WD.Iso (U' i) (U i)) : LocalCorrespondence.WD.IsSum U' 0 V := by
  obtain ⟨hd, j, hj, hi⟩ := h
  choose X hN hX using e
  refine ⟨hd, fun i => j i * (X i).val, ?_, fun i => ⟨by rw [← Matrix.mul_assoc, (hi i).1, Matrix.mul_assoc, hN, Matrix.mul_assoc],
    fun w => ?_⟩⟩
  · rw [← hj]
    refine iSup_congr fun i => ?_
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_eq_top.2
      (Matrix.mulVec_surjective_iff_isUnit.2 (X i).isUnit), Submodule.map_top]
  · rw [← Matrix.mul_assoc, (hi i).2 w, Matrix.smul_mul, Matrix.mul_assoc, hX, Matrix.mul_assoc]

theorem isSum_of_reindex {x : LocalCorrespondence.LF} {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {U : ι → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n}
    (f : κ ≃ ι) (h : LocalCorrespondence.WD.IsSum (fun i => U (f i)) 0 V) : LocalCorrespondence.WD.IsSum U 0 V := by
  obtain ⟨hd, j, hj, hi⟩ := h
  refine ⟨hd.trans (by simp [Fintype.card_congr f]), fun i => j (f.symm i), ?_, fun i => ?_⟩
  · rw [← hj]; exact f.symm.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin)
  · have := hi (f.symm i)
    simpa using this

end ArtinGaloisProofs.l3b
