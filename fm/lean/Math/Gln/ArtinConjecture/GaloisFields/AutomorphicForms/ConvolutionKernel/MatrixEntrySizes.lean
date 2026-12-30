import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.GeneralisedEigenfunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Matrix
namespace ArtinGaloisProofs.AutomorphicKernelBound
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def mx (w : InfinitePlace k) (g : RamanujanSelberg.G k r) : ℝ := ∑ i, ∑ j, ‖RamanujanSelberg.evI w (g.val i j)‖

theorem entrySize_nonneg (w : InfinitePlace k) (g : RamanujanSelberg.G k r) : 0 ≤ mx w g := by
  unfold mx; positivity

theorem entrySize_mul_le (w : InfinitePlace k) (g h : RamanujanSelberg.G k r) : mx w (g * h) ≤ mx w g * mx w h := by
  unfold mx
  have e : ∀ i j, RamanujanSelberg.evI w ((g * h).val i j) = ∑ l, RamanujanSelberg.evI w (g.val i l) * RamanujanSelberg.evI w (h.val l j) := by
    intro i j; rw [Units.val_mul, Matrix.mul_apply, map_sum]; simp only [map_mul]
  simp_rw [e]
  set A : Fin r → Fin r → ℝ := fun i l => ‖RamanujanSelberg.evI w (g.val i l)‖
  set B : Fin r → Fin r → ℝ := fun l j => ‖RamanujanSelberg.evI w (h.val l j)‖
  calc ∑ i, ∑ j, ‖∑ l, RamanujanSelberg.evI w (g.val i l) * RamanujanSelberg.evI w (h.val l j)‖ ≤ ∑ i, ∑ j, ∑ l, A i l * B l j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun l _ => (norm_mul_le _ _))
    _ = ∑ i, ∑ l, A i l * ∑ j, B l j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ i, ∑ l, A i l * ∑ l', ∑ j, B l' j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun l' => ∑ j, B l' j) (fun l' _ => by positivity) (Finset.mem_univ l))
          (by positivity)
    _ = (∑ i, ∑ l, A i l) * ∑ l', ∑ j, B l' j := by simp [Finset.sum_mul]

theorem continuous_entrySize (w : InfinitePlace k) : Continuous fun g : RamanujanSelberg.G k r => mx w g := by
  unfold mx
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply w).comp continuous_fst).comp (SymplecticTransfer.gl_entry_cont i j)).norm

theorem mx_le_htI_and_mx_inv_le_htI [IsTotallyComplex k] (w : InfinitePlace k) (g : RamanujanSelberg.G k r) : mx w g ≤ htI g ∧ mx w g⁻¹ ≤ htI g := by
  have hs : ∑ i, ∑ j, (‖(g.val i j).1 w‖ + ‖((g⁻¹).val i j).1 w‖) ≤
      ∑ w' : InfinitePlace k, ∑ i, ∑ j, (‖(g.val i j).1 w'‖ + ‖((g⁻¹).val i j).1 w'‖) :=
    Finset.single_le_sum (f := fun w' => ∑ i, ∑ j, (‖(g.val i j).1 w'‖ + ‖((g⁻¹).val i j).1 w'‖))
      (fun _ _ => by positivity) (Finset.mem_univ w)
  have h1 : htI g = 1 + ∑ w' : InfinitePlace k, ∑ i, ∑ j, (‖(g.val i j).1 w'‖ + ‖((g⁻¹).val i j).1 w'‖) := rfl
  constructor
  · have : mx w g ≤ ∑ i, ∑ j, (‖(g.val i j).1 w‖ + ‖((g⁻¹).val i j).1 w‖) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _)
    linarith
  · have : mx w g⁻¹ ≤ ∑ i, ∑ j, (‖(g.val i j).1 w‖ + ‖((g⁻¹).val i j).1 w‖) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (norm_nonneg _)
    linarith

theorem one_le_ht [IsTotallyComplex k] (g : RamanujanSelberg.G k r) : 1 ≤ htI g := by
  have h1 : htI g = 1 + ∑ w' : InfinitePlace k, ∑ i, ∑ j, (‖(g.val i j).1 w'‖ + ‖((g⁻¹).val i j).1 w'‖) := rfl
  rw [h1]; exact le_add_of_nonneg_right (by positivity)

variable (k r) in
def pf : RamanujanSelberg.G k r →* GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k) :=
  GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing k) (AutomorphicRepresentationsGL.FiniteAdeles₄ k) : RamanujanSelberg.Ad k →+* AutomorphicRepresentationsGL.FiniteAdeles₄ k)

theorem continuous_finitePart₄ : Continuous (pf k r) :=
  SymplecticTransfer.cont_gl (fun i j => continuous_snd.comp (SymplecticTransfer.gl_entry_cont i j)) fun i j => by
    simp only [← map_inv]; exact continuous_snd.comp (SymplecticTransfer.gl_inv_entry_cont i j)

theorem finitePart_eq_one_of_archimedean [IsTotallyComplex k] {g : RamanujanSelberg.G k r} (h : IsArchimedeanElement g) : pf k r g = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  apply RestrictedProduct.ext
  intro v
  have := congrArg (fun x : GL (Fin r) (v.adicCompletion k) => x.val i j) (h v)
  have e1 : ((pf k r g).val i j) v = (g.val i j).2 v := rfl
  have e2 : (g.val i j).2 v = ((1 : GL (Fin r) (v.adicCompletion k)).val i j) := this
  refine e1.trans (e2.trans ?_)
  simp only [Units.val_one, Matrix.one_apply]
  split_ifs <;> rfl

abbrev ιQ : GL (Fin r) k →* RamanujanSelberg.G k r := GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))

theorem ev_rat (w : InfinitePlace k) (γ : GL (Fin r) k) (i j : Fin r) :
    ‖RamanujanSelberg.evI w ((ιQ γ).val i j)‖ = w (γ.val i j) := by
  change ‖((γ.val i j : k) : w.Completion)‖ = _
  exact InfinitePlace.Completion.norm_coe w _

theorem finitePart_rational₂ (χ : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k →ₐ[ℝ] ℂ) (γ : GL (Fin r) k) :
    LocalHarmonicAnalysis.FlathNumberField.pF ((LocalHarmonicAnalysis.FlathNumberField.adK χ).rat γ) = pf k r (ιQ γ) := Units.ext (Matrix.ext fun i j => rfl)

theorem norm_archimedeanMatrix_rational_le (χ : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k →ₐ[ℝ] ℂ) (γ : GL (Fin r) k) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ w : InfinitePlace k, ∀ i j, w (γ.val i j) ≤ T) : ‖LocalHarmonicAnalysis.FlathNumberField.matL ((LocalHarmonicAnalysis.FlathNumberField.adK χ).rat γ)‖ ≤ T := by
  refine (pi_norm_le_iff_of_nonneg hT).2 fun i => (pi_norm_le_iff_of_nonneg hT).2 fun j => ?_
  change ‖(LocalHarmonicAnalysis.FlathNumberField.φK k (γ.val i j)).1‖ ≤ T
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hT).2 fun w => ?_, (pi_norm_le_iff_of_nonneg hT).2 fun w => ?_⟩
  · change ‖AutomorphicRepresentationsGL.reE w (γ.val i j)‖ ≤ T
    rw [AutomorphicRepresentationsGL.reE, InfinitePlace.norm_embedding_of_isReal]; exact h _ i j
  · change ‖AutomorphicRepresentationsGL.coE w (γ.val i j)‖ ≤ T
    rw [AutomorphicRepresentationsGL.coE, InfinitePlace.norm_embedding_eq]; exact h _ i j

end ArtinGaloisProofs.AutomorphicKernelBound
