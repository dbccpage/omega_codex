import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.FrobeniusReciprocity
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.piloc

theorem span_left {n : ℕ} (χ : Fin n → ℂ → ℂ) {F : GL (Fin n) ℂ → ℂ}
    (hF : F ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite χ)) (b g : GL (Fin n) ℂ) (hb : b.val.BlockTriangular id) :
    F (b * g) = (∏ a, χ a (b.val a a) *
      (‖b.val a a‖ : ℂ) ^ ((Module.finrank ℝ ℂ : ℂ) * AutomorphicRepresentationsGL.rhoB n a)) * F g := by
  induction hF using Submodule.span_induction with
  | mem x h => exact h.2.2 b g hb
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]; ring
  | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, hx]; ring

theorem norm_diag {n : ℕ} {t : GL (Fin n) ℂ} (ht : t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n))
    (hd : ∀ a b, a ≠ b → t.val a b = 0) (a : Fin n) : ‖t.val a a‖ = 1 := by
  have h := congrFun (congrFun (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 ht) a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single a
    (fun b _ hb => by simp [hd b a hb]) (by simp), Matrix.conjTranspose_apply] at h
  have h' := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at h'
  nlinarith [norm_nonneg (t.val a a)]

end ArtinGaloisProofs.piloc

theorem ArtinGalois.HarmonicFormComparison.piLoc_holds : ArtinGalois.HarmonicFormComparison.PiLoc := by
  unfold ArtinGalois.HarmonicFormComparison.PiLoc
  intro n k u
  refine ⟨fun t ht hd F hF => ?_, fun W hW _ hK hne => ?_⟩
  · have hb : t.val.BlockTriangular id := fun a b h => hd a b (ne_of_gt h)
    have h := ArtinGaloisProofs.piloc.span_left _ hF t 1 hb
    rw [mul_one] at h
    rw [h]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [AutomorphicRepresentationsGL.chC, ArtinGaloisProofs.piloc.norm_diag ht hd a]
  · by_contra hno
    push Not at hno
    refine hne ((Submodule.eq_bot_iff W).2 fun F hF => funext fun g => ?_)
    obtain ⟨b, κ, hκ, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
    have h1 : F κ = 0 := by simpa using hno _ (hK κ hκ F hF)
    rw [ArtinGaloisProofs.piloc.span_left _ (hW hF) b κ hb, h1, mul_zero]
    rfl
