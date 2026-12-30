import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.Convolution
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.OperatorBound
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.DimensionBound
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem ArtinGalois.MeanValueTheory.kernLoc_holds : ArtinGalois.MeanValueTheory.KernLoc := by
  intro M ς hς
  obtain ⟨K, hK⟩ := ArtinGaloisProofs.LocalKernelBound.exists_card_sq_sum_le_rpow M ς hς
  refine ⟨K, ?_⟩
  intro G _ _ _ _ _ _ _ _ μ _ _ q E nq hG L
  haveI := ArtinGaloisProofs.LocalKernelBound.haar μ
  have hc : ∀ k, ∀ f ∈ E k, Continuous f := fun k f hf => hG.cont () k f hf
  have hE : Monotone E := hG.mono ()
  have hd : ∀ k, Module.Finite ℂ (E k) := fun k => (hG.dim () k).1
  have hinv : ∀ k, ∀ f ∈ E k, ∀ a b, (fun x => f (a * x * b)) ∈ E k := fun k f hf => (hG.inv () k f hf).1
  obtain ⟨d, e, j, hj, hon, hsp⟩ := ArtinGaloisProofs.LocalKernelBound.exists_orthonormal_basis_adapted_filtration μ E hE hc hd L
  have hce : ∀ a, Continuous (e a) := fun a => hc _ _ (hj a).2
  have hlev := ArtinGaloisProofs.LocalKernelBound.lev μ E hE hinv e hce hon j L hj hsp
  refine ⟨d, e, j, hj, hon, hsp, fun k x => by convert hlev k x, ?_, ?_⟩
  · intro g
    obtain ⟨U, hU, hb, hx⟩ := ArtinGaloisProofs.LocalKernelBound.exists_unitary_translation_matrix μ E hE hinv e hce hon j L hj hsp g g⁻¹
    exact ⟨U, by convert hU, hb, hx⟩
  · set w : ℕ → ℝ := fun l => (q : ℝ) ^ (-(l : ℝ) * ς / 2) with hwdef
    have hκ : ∀ x x', (fun y => ∑ a, ((w (j a) : ℝ) : ℂ) * conj (e a 1) * e a y) (x⁻¹ * x') =
        ∑ a, (((q : ℝ) ^ (-(j a : ℝ) * ς / 2) : ℝ) : ℂ) * conj (e a x) * e a x' := by
      intro x x'
      have := ArtinGaloisProofs.LocalKernelBound.kern_move μ E hE hinv e hce hon j L hj hsp (fun l => ((w l : ℝ) : ℂ)) x 1 (x⁻¹ * x')
      simp only [mul_one, mul_inv_cancel_left] at this
      simp only [mul_assoc]
      exact this.symm
    refine ⟨fun y => ∑ a, ((w (j a) : ℝ) : ℂ) * conj (e a 1) * e a y, hκ, ?_, ?_⟩
    · intro k f hf
      have hκc : Continuous (fun y => ∑ a, ((w (j a) : ℝ) : ℂ) * conj (e a 1) * e a y) := by
        refine continuous_finset_sum _ (fun a _ => ?_)
        have := hce a; fun_prop
      exact ArtinGaloisProofs.LocalKernelBound.conv_mem μ E hE hc hd hinv
        (fun y => (((‖∑ a, ((w (j a) : ℝ) : ℂ) * conj (e a 1) * e a y‖ ^ 2 : ℝ)) : ℂ))
        (Complex.continuous_ofReal.comp (hκc.norm.pow 2)) k f hf
    · intro k h hh horth
      simp_rw [hκ]
      set N : ℕ → ℝ := fun l => ((Finset.univ.filter (j · = l)).card : ℝ) with hNdef
      have hN : ∀ a x, ‖e a x‖ ≤ N (j a) := by
        intro a x
        have hmem : a ∈ Finset.univ.filter (j · = j a) := by simp
        have h1 : ‖e a x‖ ^ 2 ≤ N (j a) := by
          rw [hNdef]; simp only; rw [← hlev (j a) x]
          exact Finset.single_le_sum (f := fun b => ‖e b x‖ ^ 2) (fun b _ => sq_nonneg _) hmem
        have h2 : (1 : ℝ) ≤ N (j a) := by
          rw [hNdef]; simp only
          exact_mod_cast Finset.card_pos.mpr ⟨a, hmem⟩
        nlinarith [norm_nonneg (e a x)]
      have hNdim : ∀ l, ((Finset.univ.filter (j · = l)).card : ℝ) ≤ M * (1 + (l : ℝ)) ^ M := by
        intro l
        have h1 := ArtinGaloisProofs.LocalKernelBound.card_le μ E hd e hce hon j (fun a => (hj a).2) l
        have h2 := (hG.dim () l).2
        have h3 : (Finset.univ.filter (j · = l)).card ≤ M * (1 + l) ^ M := h1.trans h2
        exact_mod_cast h3
      have hC := hK q (hG.two ()) d j hNdim k
      exact ArtinGaloisProofs.LocalKernelBound.integral_kernel_operator_sq_le μ E hE (hG.mul ()) (hG.cj ()) e hce j (fun a => (hj a).2) N hN w
        (fun l => by positivity) k h hh horth _ hC
