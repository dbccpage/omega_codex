import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FrobeniusEigenvalues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.UnramifiedWeilDeligne
import Gln.Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part03
set_option autoImplicit false
open scoped Classical
open Matrix Complex
noncomputable section
namespace ArtinGaloisProofs.ConductorExponentInduction
open LocalCorrespondence LocalCorrespondence.LF
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)

variable {x y : LocalCorrespondence.LF} {n m : ℕ}

def IsExponentialMonomial (G : ℂ → ℂ) (g : ℝ) : Prop := ∃ b : ℂ, b ≠ 0 ∧ ∀ s : ℂ, G s = b * Complex.exp (-((g : ℂ) * s))

theorem exponent_unique_of_expo {G : ℂ → ℂ} {g g' : ℝ} (h : IsExponentialMonomial G g) (h' : IsExponentialMonomial G g') : g = g' := by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨b', hb', e'⟩ := h'
  have e0 : b = b' := by simpa using (e 0).symm.trans (e' 0)
  have e1 := (e 1).symm.trans (e' 1)
  subst e0
  have e2 := mul_left_cancel₀ hb e1
  simp only [mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_inj, Real.exp_eq_exp] at e2
  linarith

def lq (x : LocalCorrespondence.LF) : ℝ := Real.log x.q

theorem lq_pos (x : LocalCorrespondence.LF) : 0 < lq x := Real.log_pos (ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt x)

theorem q_cpow (x : LocalCorrespondence.LF) (z : ℂ) : (x.q : ℂ) ^ z = Complex.exp ((lq x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (LocalCorrespondence.LocalFieldBasicFacts.q_ne x), lq, Complex.natCast_log]

theorem nrm_exp (s : ℂ) (w : x.W) : nrm s w = Complex.exp ((lq x : ℂ) * (deg w * s)) := q_cpow x _

theorem nrm_add (a b : ℂ) : (nrm (a + b) : x.W → ℂ) = nrm a * nrm b := by
  funext w
  simp only [Pi.mul_apply, nrm_exp, ← Complex.exp_add]
  congr 1; ring

def imG (e : Ext x y) : Subgroup (y.W × x.W) where
  carrier := {p | e.Im p.1 p.2}
  one_mem' := fun z => rfl
  mul_mem' := by
    intro p q hp hq z
    show e.b (p.2.1.1 (q.2.1.1 z)) = p.1.1.1 (q.1.1.1 (e.b z))
    rw [hp, hq]
  inv_mem' := by
    intro p hp z
    show e.b (p.2.1.1.symm z) = p.1.1.1.symm (e.b z)
    apply p.1.1.1.injective
    rw [AlgEquiv.apply_symm_apply, ← hp, AlgEquiv.apply_symm_apply]

set_option maxHeartbeats 400000 in
theorem nrm_im (h : LocalCorrespondence.LLC) (e : Ext x y) : ∃ σ : ℝ, ∀ w' w, e.Im w' w → ∀ s : ℂ, nrm s w = nrm ((σ : ℂ) * s) w' := by
  obtain ⟨Φ', hΦ⟩ := (h.2.1.1 y).2.2
  obtain ⟨u, hu, -⟩ := h.2.1.2.1 x y e Φ'
  refine ⟨(-(deg u : ℝ)) * lq x / lq y, fun w' w hw s => ?_⟩
  have hp : ((Φ', u) : y.W × x.W) ^ deg w' ∈ imG e := Subgroup.zpow_mem _ (show (Φ', u) ∈ imG e from hu) (deg w')
  have hm : e.Im (w' * Φ' ^ deg w') (w * u ^ deg w') := by
    have h2 := Subgroup.mul_mem _ (show ((w', w) : y.W × x.W) ∈ imG e from hw) hp
    rw [Prod.pow_def, Prod.mk_mul_mk] at h2
    exact h2
  have hd : deg (w' * Φ' ^ deg w') = 0 := by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_zpow, hΦ]; ring
  have h0 := ArtinGaloisProofs.DegreeOneTowerBaseChange.im_deg0 h e hm hd
  rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_zpow] at h0
  have hc : (deg w : ℂ) = -((deg w' : ℂ) * (deg u : ℂ)) := by
    rw [← eq_neg_iff_add_eq_zero] at h0; rw [h0]; push_cast; rfl
  have hy : (lq y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lq_pos y).ne'
  rw [nrm_exp, nrm_exp, hc]
  congr 1
  push_cast
  field_simp

theorem iso_refl (V : WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem sum_ex {ι : Type} [Fintype ι] {d : ι → ℕ} (V : ∀ i, WD x (d i)) :
    ∃ U : WD x (∑ i, d i), WD.IsSum V 0 U ∧ U.tr = ∑ i, (V i).tr := by
  obtain ⟨U, hU⟩ := (WeilDeligneDictionary.ops x).1 ι d V 0
  have hs : WD.IsSum V 0 U := (hU U).2 (iso_refl U)
  refine ⟨U, hs, ?_⟩
  obtain ⟨hn, j, hj, hr⟩ := hs
  exact ArtinGaloisProofs.WeilDeligneDecomposition.tr_dec (j := j) ⟨hn, hj, fun i w => by simpa [nrm] using (hr i).2 w⟩

theorem tr_iso {U U' : WD x n} (h : U.Iso U') : U'.tr = U.tr := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.tr_iso h

theorem ind_tr {ι : Type} [Fintype ι] {z : ι → LF} {e : ∀ i, Ext x (z i)} {V : ∀ i, WD (z i) m} {n' : ℕ}
    {U : WD x n} {U' : WD x n'} (h : WD.IsInd e V U) (h' : WD.IsInd e V U') : U.tr = U'.tr := by
  obtain rfl := h.1
  obtain rfl := h'.1
  obtain ⟨U0, h0⟩ := (WeilDeligneDictionary.ops x).2.2.2.2.2.2 ι z e m V
  rw [tr_iso ((h0 U).1 h), tr_iso ((h0 U').1 h')]

theorem ind_split {ι : Type} [Fintype ι] {z : ι → LF} {e : ∀ i, Ext x (z i)} {V : ∀ i, WD (z i) m} {U : WD x n}
    (h : WD.IsInd e V U) : ∃ (d : ι → ℕ) (W : ∀ i, WD x (d i)),
      (∀ i, WD.IsInd (fun _ : Unit => e i) (fun _ => V i) (W i)) ∧ U.tr = ∑ i, (W i).tr := by
  choose W hW using fun i => (WeilDeligneDictionary.ops x).2.2.2.2.2.2 Unit (fun _ => z i) (fun _ => e i) m (fun _ => V i)
  have hI : ∀ i, WD.IsInd (fun _ : Unit => e i) (fun _ => V i) (W i) := fun i => (hW i (W i)).2 (iso_refl _)
  refine ⟨_, W, hI, ?_⟩
  obtain ⟨U', hS, htr⟩ := sum_ex W
  rw [← htr]
  refine ind_tr h ?_
  obtain ⟨-, J, hJ, hr⟩ := hS
  choose j hj hj' using fun i => (hI i).2
  refine ⟨by simp, fun i => J i * j i (), ?_, fun i => ⟨?_, fun w' w hw => ?_⟩⟩
  · rw [← hJ]
    refine iSup_congr fun i => ?_
    have e1 : ∀ w, LinearMap.range (U'.ρ w * (J i * j i ())).mulVecLin =
        Submodule.map (J i).mulVecLin (LinearMap.range ((W i).ρ w * j i ()).mulVecLin) := by
      intro w
      rw [← Matrix.mul_assoc, show U'.ρ w * J i = J i * (W i).ρ w by simpa [nrm] using (hr i).2 w, Matrix.mul_assoc,
        Matrix.mulVecLin_mul, LinearMap.range_comp]
    have e2 : ⨆ w, LinearMap.range ((W i).ρ w * j i ()).mulVecLin = ⊤ := by
      simpa using hj i
    simp only [e1, ← Submodule.map_iSup, e2, Submodule.map_top]
  · rw [← Matrix.mul_assoc, (hr i).1, Matrix.mul_assoc, (hj' i ()).1, ← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, show U'.ρ w * J i = J i * (W i).ρ w by simpa [nrm] using (hr i).2 w, Matrix.mul_assoc,
      (hj' i ()).2 w' w hw, ← Matrix.mul_assoc]

theorem ind_tw (e : Ext x y) {σ : ℝ} (hσ : ∀ w' w, e.Im w' w → ∀ s : ℂ, nrm s w = nrm ((σ : ℂ) * s) w')
    {V : WD y m} {U : WD x n} (h : WD.IsInd (fun _ : Unit => e) (fun _ => V) U) (s : ℂ) :
    WD.IsInd (fun _ : Unit => e) (fun _ => twistWeilDeligne₂ V ((σ : ℂ) * s)) (twistWeilDeligne₂ U s) := by
  obtain ⟨hn, j, hj, hr⟩ := h
  refine ⟨hn, j, ?_, fun i => ⟨(hr i).1, fun w' w hw => ?_⟩⟩
  · rw [← hj]
    refine iSup_congr fun i => iSup_congr fun w => ?_
    show LinearMap.range ((nrm s w • U.ρ w) * j i).mulVecLin = _
    rw [Matrix.smul_mul]
    have : (nrm s w • (U.ρ w * j i)).mulVecLin = nrm s w • (U.ρ w * j i).mulVecLin := by ext1; simp
    rw [this, LinearMap.range_smul _ _ (LocalCorrespondence.LocalFieldBasicFacts.nrm_ne s w)]
  · show (nrm s w • U.ρ w) * j i = j i * (nrm ((σ : ℂ) * s) w' • V.ρ w')
    rw [Matrix.smul_mul, Matrix.mul_smul, (hr i).2 w' w hw, hσ w' w hw]

end ArtinGaloisProofs.ConductorExponentInduction
