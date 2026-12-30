import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenMatrixAtOrigin.Idempotent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspMarking
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenMatrixAtOrigin.CuspVector

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ConstantClassPlane.Lft AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses MvPowerSeries Matrix Topology Filter
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (SrcAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z.up)

include s in
theorem constantCoeff_D_mul_atEveryPrime (u v : M.up.V) (r : Fin M.FreeModuleRank₂) :
    constantCoeff (M.D (u * v : M.up.V) r) = constantCoeff (M.D u r) + constantCoeff (M.D v r) := by
  have h1 := congrFun (s.fox.1 u u.2 v v.2) r
  rw [Subgroup.coe_mul, ModAtEveryPrime.D, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, one_mul]

include s in
theorem constantCoeff_D_eq_zero_of_mem_rad_atEveryPrime (hn : X.P.n = 1) (hV : M.V = ⊤) (y : X.P.F) (hy : y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x) (r : Fin M.FreeModuleRank₂) :
    constantCoeff (M.D y r) = 0 := by
  have hm : ∀ u : X.P.F, u ∈ M.up.V := fun u => (M.hV u).2 (hV ▸ trivial)
  let F : X.P.F →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun u => Multiplicative.ofAdd (constantCoeff (M.D u r)))
    fun u v => by rw [← ofAdd_add]; exact congrArg _ (constantCoeff_D_mul_atEveryPrime s ⟨u, hm u⟩ ⟨v, hm v⟩ r)
  have hc : Continuous fun u : X.P.F => constantCoeff (M.D u r) :=
    (continuous_constantCoeff_of_isLocallyConstant (fun y : M.up.V => M.D y r) fun k => s.fox.2.2.2.1 k r).comp (continuous_id.subtype_mk hm)
  have hR : ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x ≤ F.ker := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_)
      (isClosed_eq (continuous_ofAdd.comp hc) continuous_const)
    rintro _ ⟨c, rfl⟩
    obtain ⟨α', β', y', hM, -, c', hc'⟩ := exists_markSys_one_cusp hn M.up.V (eq_top_iff.mpr fun u _ => hm u) X.P.hyp.2.1
    have := constantCoeff_D_cusp_eq_zero_atEveryPrime s hM.2.2.1 r
    have hcc : c = c' := Fin.ext (by have := c.2; have := c'.2; omega)
    show Multiplicative.ofAdd (constantCoeff (M.D (X.P.x c) r)) = 1
    rw [hcc, ← hc']
    exact congrArg _ this
  exact hR hy

include s in
theorem senMatrixAtOrigin_recovered_from_image_atEveryPrime (hn : X.P.n = 1) (hV : M.V = ⊤)
    (hf0 : ∀ v : M.V, M.ab (v : X.F) = 0 → ∀ φ ∈ AbsoluteGrothendieck.SenOperatorTraceBound.HomsOfWeight₂ p X.ρ M.V 1, φ v = 0)
    (T0 : Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) ℂ_[p]) (hT0 : T0 = M.T.map (constantCoeff (σ := Fin M.h) (R := ℂ_[p]))) :
    T0 * T0 = T0 ∧ ∃ L : Matrix (Fin M.FreeModuleRank₂) (Fin M.h) ℂ_[p],
      L * (Matrix.of fun (i : Fin M.h) (r : Fin M.FreeModuleRank₂) => GaussFieldAbelConverse.zc p (s.δ r i)) * T0 = T0 := by
  classical
  subst hT0
  have hVo : IsOpen (M.up.V : Set X.P.F) := M.up.ex.1
  obtain ⟨hG0, -, hab, honto, -⟩ := s.pair
  obtain ⟨hD1, hD2, -, hD4, hD5⟩ := s.fox
  obtain ⟨H, N, v, w, hHo, hHle, hw, hsp, hv, hT⟩ := exists_spanning_eigenvectors_weight_le_one ⟨s.ht, s.H0, s.H1, s.n1, s.c', s.gal, s.sen⟩
    (by rintro _ ⟨y, hy, rfl⟩ r; exact constantCoeff_D_eq_zero_of_mem_rad_atEveryPrime s hn hV y hy r)
  refine ⟨mul_self_eq_of_spanning_eigenvectors v w hw hsp _ hT, ?_⟩
  refine exists_mul_mul_eq_idempotent (Γ := H) (fun σ => MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
    (fun σ => GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ)) (fun σ => constantTermMatrix (s.U σ)) v w hw hsp (fun σ l => hv σ σ.2 l) _
    hT _ fun f hf => ?_
  let ε : X.P.F → Fin M.FreeModuleRank₂ → ℂ_[p] := fun y r => GaussFieldAbelConverse.zc p (constantCoeff (M.D y r))
  let φ : M.up.V → ℂ_[p] := fun y => f (ε y)
  have hφc : Continuous φ :=
    f.continuous_of_finiteDimensional.comp (continuous_pi fun r =>
      latticeFactorisation_continuous_zc.comp (continuous_constantCoeff_of_isLocallyConstant (fun y : M.up.V => M.D y r) fun k => hD4 k r))
  have hφa : ∀ u y : M.up.V, φ (u * y) = φ u + φ y := fun u y => by
    have : ε (u * y : M.up.V) = ε u + ε y := funext fun r => (congrArg _ (constantCoeff_D_mul_atEveryPrime s u y r)).trans (map_add _ _ _)
    show f _ = f _ + f _
    rw [this, map_add]
  have hφw : φ ∈ AbsoluteGrothendieck.SenOperatorTraceBound.HomsOfWeight₂ p X.P.ρ M.up.V 1 := by
    refine ⟨H, hHo, hHle.trans hG0, ⟨hφc, hφa⟩, fun σ hσ u hu => ?_⟩
    have e : ε (X.P.ρ σ u) = constantTermMatrix (s.U σ) *ᵥ fun r => (σ : padicInertiaSubgroup p) • ε u r := by
      funext r
      have h1 := congrFun (hD5 σ (hHle hσ) u u.2) r
      show GaussFieldAbelConverse.zc p (constantCoeff (M.up.D (X.P.ρ σ u) r)) = _
      rw [h1]
      simp only [ε, inertia_smul_zc₂]
      exact constantCoeff_mulVec_substAction s.act σ (s.U σ) (M.D u) r
    show f (ε (X.P.ρ σ u)) = _
    rw [e, zpow_one]
    exact hf ⟨σ, hσ⟩ (ε u)
  have : CompactSpace M.up.V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen M.up.V hVo).isCompact
  obtain ⟨lam, hlam⟩ := exists_linearForm_of_continuous_additive (fun y : M.up.V => M.up.ab y)
    (continuous_pi fun i => (hab i).1.restrict)
    (fun u y => funext fun i => (hab i).2 u u.2 y y.2)
    (fun a => by obtain ⟨y, hy, rfl⟩ := honto a; exact ⟨⟨y, hy⟩, rfl⟩) φ hφc hφa
    (fun y hy => weight_one_form_eq_zero_of_one_cusp_atEveryPrime M hn hV hf0 y hy φ hφw)
  have hb : ∀ r, f (Pi.single r 1) = ∑ i, lam i * GaussFieldAbelConverse.zc p (s.δ r i) := fun r => by
    refine Eq.trans ?_ (hlam (M.up.b r))
    show _ = f (ε (M.up.b r))
    congr 1
    funext r'
    have h1 : M.D (M.up.b r) = Pi.single r 1 := hD2 r
    show _ = GaussFieldAbelConverse.zc p (constantCoeff (M.D (M.up.b r) r'))
    rw [h1]
    by_cases hr : r' = r
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr]
  refine ⟨lam, fun u => ?_⟩
  have hu : u = ∑ r, u r • (Pi.single r 1 : Fin M.FreeModuleRank₂ → ℂ_[p]) := by
    conv_lhs => rw [← Finset.univ_sum_single u]
    exact Finset.sum_congr rfl fun r _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hu, map_sum]
  simp only [map_smul, hb, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
