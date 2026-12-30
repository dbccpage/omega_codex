import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.MarkedCuspVector.FoxDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.MarkedCuspVector.Orthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.OpenSubgroupForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.AbelianizationFactoring
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.DualBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.MarkedCuspVector
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (Src)
open AbsoluteGrothendieck.L0 (form toV beta)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gamma_eq_zero_of_plane_pairing_eq_zero (hE : ClosedGroupDataExist₂ p) {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z.up)
    (hfull : ∀ v : M.V, M.ab (v : X.F) = 0 → ∀ φ ∈ HomsOfWeight₂ p X.ρ M.V 1, φ v = 0) {g : ℕ} {a b : Fin g → M.V}
    (hS : SurfSys p M.V g a b)
    (h0 : ∑ i, (s.β (M.ab (a i)) * s.γ (M.ab (b i)) - s.β (M.ab (b i)) * s.γ (M.ab (a i))) = 0) : s.γ = 0 := by
  classical
  have hP := Q.pair_of_pair_cover M s.act s.pair
  have hV := Q.isOpen_moduleSubgroup M
  choose v hv using fun l : Fin M.e => (s.O.memIffMemRangeEmbedding _).1 (s.S.K'_le_C (s.S.vr'_mem (Fin.cast s.O.he.symm l)))
  rw [s.io_eq] at hv
  have hv0 : ∀ l, v l ≠ 0 := fun l h => s.S.vr'_ne _ (by rw [← hv l, h, map_zero])
  let C : Fin (M.d + 1) → M.V → ℂ_[p] := fun j u => s.c j (toV p (M.ab u))
  let Φ : Fin M.e → M.V → ℂ_[p] := fun l u => s.up l (toV p (M.ab u))
  have h1 : ∀ j l, intersectionFormCp p a b (C j) (Φ l) = 0 := fun j l =>
    (mul_eq_zero.1 (eq_zero_of_sum_theta_mul_theta_eq_zero s.G (fun j l => v l * intersectionFormCp p a b (C j) (Φ l)) (by
      rw [← h0]
      simp only [intersectionFormCp, Src.β, Src.γ, beta, map_mul, map_sum, map_sub, hv, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, C, Φ]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm) (Finset.sum_comm.trans ?_)
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      ring) j l)).resolve_left (hv0 l)
  have h2 : ∀ l, Φ l = 0 := fun l => by
    refine eq_zero_of_orthogonal_weight_one X.toBase hV hS ⟨s.act.G, s.act.G_open, hP.1, ?_, fun σ hσ u hu => ?_⟩ fun ψ hψ => ?_
    · have e : Φ l = fun u : M.V => form (fun i => s.up l (Pi.single i 1)) (M.ab u) :=
        funext fun u => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (s.up l) (s.ht.2.2.2.1 l) _
      rw [e]
      exact OpenSubgroupModule.OpenSubgroupAbelianisation.ab_form_hom hP.2.2.1 _
    · have e : toV p (M.ab (X.ρ σ u)) = s.act σ (toV p (M.ab u)) := funext (hP.2.2.2.2 σ hσ u u.2)
      show s.up l (toV p (M.ab (X.ρ σ u))) = _
      rw [e, s.ht.2.2.2.2.2.2.1 _ hσ, zpow_zero, Units.val_one, map_one, one_mul]
    · obtain ⟨c', hc'⟩ := HodgeTateAction.ht_factor hV hP.2.2.1 hP.2.2.2.1 hψ.choose_spec.2.2.1 fun u hu => hfull u hu ψ hψ
      have e : ψ = fun u : M.V => form c' (M.ab u) := funext fun u => by
        rw [hc' u, form, W71.Ch.rankOneBaseCp_iota_eq_zc]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hm := (((hE.2.2.2 X).2.2 M).2.2.2.2 z).1 c' (show (fun u : M.V => form c' (M.ab u)) ∈ _ from e ▸ hψ)
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
      rw [intersectionFormCp_sum_left p a b ψ (Φ l) r C fun u => by
        rw [e, ← hr]
        exact (W71.Ex.form_sum_smul₂ r z.c _).trans (Finset.sum_congr rfl fun j _ => congrArg _ (s.c_eq j _).symm)]
      exact Finset.sum_eq_zero fun j _ => by rw [h1, mul_zero]
  funext x
  obtain ⟨u, hu, rfl⟩ := hP.2.2.2.1 x
  exact Finset.sum_eq_zero fun l _ => by
    rw [show s.up l (toV p (M.ab u)) = 0 from congrFun (h2 l) ⟨u, hu⟩, map_zero, mul_zero]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.MarkedCuspVector
