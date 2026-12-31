import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConductorOnSupport.Reduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.UnramifiedProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConductorCarrier
open LocalCorrespondence (lf WD)
open ArtinGalois.AutomorphicAnalyticInputs

theorem isCond_uniq {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} {f f' : ℕ} (h : WeilDeligneDictionary.IsCond V f) (h' : WeilDeligneDictionary.IsCond V f') :
    f = f' := by
  obtain ⟨⟨L, hL⟩, h1⟩ := h
  exact_mod_cast (h1 L hL).symm.trans (h'.2 L hL)

theorem cpow_prod (q : ℂ) (hq : q ≠ 0) {ι : Type} (s : Finset ι) (z : ι → ℂ) :
    ∏ i ∈ s, q ^ z i = q ^ (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Complex.cpow_add _ _ hq]

theorem q_gt_one (x : LocalCorrespondence.LF) : (1 : ℝ) < (x.q : ℝ) := by
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  have : 1 < Ideal.absNorm x.v.asIdeal := by omega
  unfold LocalCorrespondence.LF.q
  exact_mod_cast this

theorem sum : ArtinGalois.AutomorphicHeckeAnalysis.ConductorOfSumBound := by
  intro hAw hC hLLC a ε rec hL x n m d U V hS
  obtain ⟨D⟩ := (hLLC.2.1.1 x).1
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 x).2.2
  obtain ⟨dl, hdl⟩ := hC.2.1 x D
  have hCond := (hC.2.2 a ε rec hL).1
  have hE : LocalCorrespondence.IsEps a ε := hL.2.1
  have key : ∀ {l : ℕ} (W : WD x l), ∃ c : ℂ, c ≠ 0 ∧ ∀ s, W.eps ε Φ D.ψ s =
      c * (x.q : ℂ) ^ (-(((weilDeligneArtinConductor ε W : ℂ) + (l : ℂ) * (dl : ℂ)) * s)) := by
    intro l W
    obtain ⟨f, c, hf, hc, he⟩ := hCond x D l W Φ dl hΦ hdl
    have := isCond_uniq hf (hAw a ε rec hL x l W).1
    subst this
    exact ⟨c, hc, fun s => by rw [he s]⟩
  obtain ⟨cV, hcV, heV⟩ := key V
  choose c hc he using fun i => key (U i)
  have hR := ArtinGaloisProofs.FunctionalFamilySums.tr_sum hS (fun i => rfl)
  have hsum := fun s => ArtinGaloisProofs.e_s4.eps_isSum (Φ := Φ) hE D hS hR s
  have hq0 : (x.q : ℂ) ≠ 0 := by
    have := q_gt_one x; exact_mod_cast (by positivity : (x.q : ℝ) ≠ 0)
  have hprod : ∀ s, cV * (x.q : ℂ) ^ (-(((weilDeligneArtinConductor ε V : ℂ) + (n : ℂ) * (dl : ℂ)) * s)) =
      (∏ i, c i) * (x.q : ℂ) ^ (∑ i, -(((weilDeligneArtinConductor ε (U i) : ℂ) + (d i : ℂ) * (dl : ℂ)) * s)) := by
    intro s
    rw [← heV s, hsum s, ← cpow_prod _ hq0, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => he i s
  have h0 := hprod 0
  simp only [mul_zero, neg_zero, Finset.sum_const_zero, Complex.cpow_zero, mul_one] at h0
  have h1 := hprod 1
  rw [h0, mul_right_inj' (h0 ▸ hcV)] at h1
  have hq1 := q_gt_one x
  have hn : (x.q : ℂ) = ((x.q : ℝ) : ℂ) := by push_cast; rfl
  rw [hn] at h1
  have h2 := congrArg norm h1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)] at h2
  have h3 : (-(((weilDeligneArtinConductor ε V : ℂ) + (n : ℂ) * (dl : ℂ)) * 1)).re = (∑ i, -(((weilDeligneArtinConductor ε (U i) : ℂ) + (d i : ℂ) * (dl : ℂ)) * 1)).re :=
    le_antisymm ((Real.rpow_le_rpow_left_iff hq1).1 h2.le) ((Real.rpow_le_rpow_left_iff hq1).1 h2.ge)
  simp only [mul_one, Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.natCast_im,
    Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero, Complex.re_sum] at h3
  have hnd : (n : ℝ) = ∑ i, (d i : ℝ) := by exact_mod_cast hS.1
  rw [hnd, Finset.sum_mul] at h3
  have h4 : (weilDeligneArtinConductor ε V : ℝ) = ∑ i, (weilDeligneArtinConductor ε (U i) : ℝ) := by
    have := h3
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib] at this
    linarith
  have h5 : weilDeligneArtinConductor ε V = ∑ i, weilDeligneArtinConductor ε (U i) := by exact_mod_cast h4
  exact h5.ge

end ArtinGaloisProofs.ConductorCarrier
