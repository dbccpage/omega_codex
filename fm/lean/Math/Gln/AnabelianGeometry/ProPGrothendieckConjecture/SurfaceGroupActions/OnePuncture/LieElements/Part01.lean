import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.HomogeneousTensors

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (matrixConstantCoeff gc_0)
open scoped PowerSeries
theorem onePunctureLie_FM_of_AN_RP (_ : LogarithmConvergenceBounds₂) (rp : FamiliesFromGenerators₂) : GradedRingFree := by
  intro p _ X m δ d s
  obtain ⟨n, _, _, Y, b, k⟩ := gc_sh (X := X) (m + 1)
  let A : X.I → Matrix n n ℂ_[p]⟦X⟧ := fun i => 1 + (PowerSeries.X : ℂ_[p]⟦X⟧) • (Y i).map PowerSeries.C
  have c : ∀ i k l j, (A i k l).coeff j = if j = 0 then (1 : Matrix n n ℂ_[p]) k l else if j = 1 then Y i k l else 0 := fun i k l j => by
    rcases j with _ | _ | j <;> simp [A, one_apply, apply_ite, PowerSeries.coeff_one, PowerSeries.coeff_X]
  have c0 : ∀ i, matrixConstantCoeff (A i) = 1 := fun i => Matrix.ext fun k l => (gc_0 ..).symm.trans (c i k l 0)
  obtain ⟨α, ⟨f, e⟩, -⟩ := rp.1 p X Unit n A fun i k l I => ⟨by
    rw [Finsupp.unique_single I]
    refine (congrArg _ (c i k l _)).trans_le ?_
    rw [one_apply]; split_ifs <;> simp [b], by
    rw [show (A i - 1) k l 0 = matrixConstantCoeff (A i - 1) k l from rfl, map_sub, c0, map_one]; simp⟩
  have h : ∀ q, matrixConstantCoeff (α q) = 1 := mem_closed_submonoid_of_generators₂ X.pro X.fr (MonoidHom.mker ((matrixConstantCoeff : _ →ₐ[ℚ_[p]] Matrix n n ℂ_[p]).toMonoidHom.comp α))
    (isClosed_eq (X := n → n → ℂ_[p]) (continuous_pi fun k => continuous_pi fun l => (f k l 0).1) continuous_const) fun i => (congrArg matrixConstantCoeff (congrFun e i)).trans (c0 i)
  refine funext fun i => k _ (d i) (Matrix.ext fun a a' => ?_)
  obtain ⟨u, v⟩ := gc_fam α (fun k l I => (f k l I).1) (fun q k l => by
    rw [show (α q - 1) k l 0 = matrixConstantCoeff (α q - 1) k l from rfl, map_sub, h, map_one]; simp) a a' (m + 1)
  rw [show (fun i => (of fun l m => α (X.z i) l m (.single () 1) : Matrix n n ℂ_[p])) = Y from funext fun i => Matrix.ext fun l m => by
    rw [show α (X.z i) = A i from congrFun e i]; exact c i l m 1] at v
  exact ((s _ u i).trans ((v _ le_rfl _ (d i)).trans (if_pos rfl))).symm
end ProPGrothendieck.SurfaceGroupOuterActions.K
