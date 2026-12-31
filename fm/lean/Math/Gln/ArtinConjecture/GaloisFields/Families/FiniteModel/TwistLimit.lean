import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.ValuesAsLimit
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistLimit
open ArtinGaloisProofs.InverseLimitCochains

theorem eq_of_forall_reduction_eq {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j : ℕ) (x y : MM D c W0 n (aFree D c n j))
    (h : ∀ k, coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) x = coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) y) : x = y :=
  (existsUnique_lim D c W0 n j (fun k => coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) x)
    (fun k => (moduleReduction_trans D c W0 n (freeIdeal_le_indexedIdeal D c n j (k + 1)) (aK_succ_le_aK D c n j k) x).symm)).unique
    (fun _ => rfl) h

theorem twLim_at : TwLim := by
  intro B D c W0 n j cc h
  refine ⟨(h 0).1, LinearMap.ext fun m => eq_of_forall_reduction_eq D c W0 n j _ _ fun k => ?_,
    fun u v => LinearMap.ext fun m => eq_of_forall_reduction_eq D c W0 n j _ _ fun k => ?_⟩
  · have e := LinearMap.congr_fun (h k).2.1 (coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) m)
    rw [Module.End.one_apply] at e ⊢
    exact (qM_tA_comm D c W0 n cc (freeIdeal_le_indexedIdeal D c n j k) 1 m).trans e
  · have e := LinearMap.congr_fun ((h k).2.2 u v) (coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) m)
    rw [Module.End.mul_apply] at e ⊢
    refine (qM_tA_comm D c W0 n cc (freeIdeal_le_indexedIdeal D c n j k) (u * v) m).trans (e.trans ?_)
    refine Eq.symm ((qM_tA_comm D c W0 n cc (freeIdeal_le_indexedIdeal D c n j k) u _).trans ?_)
    exact congrArg _ (qM_tA_comm D c W0 n cc (freeIdeal_le_indexedIdeal D c n j k) v m)

end ArtinGaloisProofs.TwistLimit

theorem ArtinGalois.Fam.twLimN_holds : ArtinGalois.Fam.TwLimN := by
  unfold ArtinGalois.Fam.TwLimN
  exact fun _ _ => ArtinGaloisProofs.TwistLimit.twLim_at
