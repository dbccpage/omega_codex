import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.Recovery
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantTermLift.ConstantTermEigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ConstantClassPlane.Lft MvPowerSeries Matrix Topology Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def w1_Y_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : Matrix (Fin (M.d + 1)) (Fin M.R) ℂ_[p] :=
  Matrix.of fun j r => form (z.c j) (M.ab (M.b r))

theorem two_le_prime_of_context_atEveryPrime₃ (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h2 := (Fact.out : p.Prime).two_le
  have h3 : 2 ≤ p := X.hyp.1.1
  omega

theorem exists_matrix_recovering_constant_terms_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (hfull : M.IsFull) :
    ∃ L : Matrix (Fin M.R) (Fin (M.d + 1)) ℂ_[p],
      L * w1_Y_atEveryPrime z * M.T.map (constantCoeff (σ := Fin M.h) (R := ℂ_[p])) =
        M.T.map (constantCoeff (σ := Fin M.h) (R := ℂ_[p])) := by
  classical
  have hp3 := two_le_prime_of_context_atEveryPrime₃ X
  obtain ⟨hVo, -, act, c, up, U, ⟨hG0, -, hab, honto, -⟩, ⟨hD1, hD2, -, hD4, hD5⟩, hB⟩ := M.ex
  obtain ⟨-, H0, H1, n1, c', hG, -⟩ := id hB
  obtain ⟨H, N, v, w, hHo, hHle, hw, hsp, hv⟩ := exists_spanning_eigenvectors_weight_zero_one hG
  refine exists_mul_mul_eq_idempotent (Γ := H) (fun σ => MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
    (fun σ => GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ)) (fun σ => constantTermMatrix (U σ)) v w hw hsp (fun σ l => hv σ σ.2 l) _
    (fun l => senOperator_origin_on_eigenvector_atEveryPrime hp3 h.jet hB H hHo (v l) (w l) fun σ hσ => hv σ hσ l) _ fun f hf => ?_
  let ε : X.F → Fin M.R → ℂ_[p] := fun y r => GaussFieldAbelConverse.zc p (constantCoeff (M.D y r))
  let φ : M.V → ℂ_[p] := fun y => f (ε y)
  have hφc : Continuous φ :=
    f.continuous_of_finiteDimensional.comp (continuous_pi fun r =>
      latticeFactorisation_continuous_zc.comp (continuous_constantCoeff_of_isLocallyConstant (fun y : M.V => M.D y r) fun k => hD4 k r))
  have hφa : ∀ u y : M.V, φ (u * y) = φ u + φ y := fun u y => by
    have : ε (u * y : M.V) = ε u + ε y := by
      funext r
      have h1 := congrFun (hD1 u u.2 y y.2) r
      show GaussFieldAbelConverse.zc p (constantCoeff (M.D ((u : X.F) * y) r)) =
        GaussFieldAbelConverse.zc p (constantCoeff (M.D u r)) + GaussFieldAbelConverse.zc p (constantCoeff (M.D y r))
      rw [h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, one_mul,
        map_add]
    show f _ = f _ + f _
    rw [this, map_add]
  have hφw : φ ∈ AbsoluteGrothendieck.SenOperatorTraceBound.HomsOfWeight₂ p X.ρ M.V 1 := by
    refine ⟨H, hHo, hHle.trans hG0, ⟨hφc, hφa⟩, fun σ hσ u hu => ?_⟩
    have e : ε (X.ρ σ u) = constantTermMatrix (U σ) *ᵥ fun r => (σ : padicInertiaSubgroup p) • ε u r := by
      funext r
      have h1 := congrFun (hD5 σ (hHle hσ) u u.2) r
      show GaussFieldAbelConverse.zc p (constantCoeff (M.D (X.ρ σ u) r)) = _
      rw [h1]
      simp only [ε, inertia_smul_zc₂]
      exact constantCoeff_mulVec_substAction act σ (U σ) (M.D u) r
    show f (ε (X.ρ σ u)) = _
    rw [e, zpow_one]
    exact hf ⟨σ, hσ⟩ (ε u)
  have : CompactSpace M.V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen M.V hVo).isCompact
  obtain ⟨lam, hlam⟩ := exists_linearForm_of_continuous_additive (fun y : M.V => M.ab y)
    (continuous_pi fun i => (hab i).1.domRestrict)
    (fun u y => funext fun i => (hab i).2 u u.2 y y.2)
    (fun a => by obtain ⟨y, hy, rfl⟩ := honto a; exact ⟨⟨y, hy⟩, rfl⟩) φ hφc hφa
    (fun y hy => (hfull y).1 hy φ hφw)
  have hwt : M.FormHasWeight 1 lam := by
    have e : (fun v : M.V => form lam (M.ab v)) = φ := funext fun v => by
      rw [hlam v]; simp only [form, mul_comm]
    show (fun v : M.V => form lam (M.ab v)) ∈ _
    rw [e]; exact hφw
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp
    ((((h.w.ex.2.2.2 X).2.2 M).2.2.2.2 z).1 lam hwt)
  have hb : ∀ r, f (Pi.single r 1) = ∑ i, lam i * GaussFieldAbelConverse.zc p (M.ab (M.b r) i) := fun r => by
    rw [← hlam (M.b r)]
    show _ = f (ε (M.b r))
    congr 1
    funext r'
    have h1 : M.D (M.b r) = Pi.single r 1 := hD2 r
    show _ = GaussFieldAbelConverse.zc p (constantCoeff (M.D (M.b r) r'))
    rw [h1]
    by_cases hr : r' = r
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr]
  refine ⟨μ, fun u => ?_⟩
  have hu : u = ∑ r, u r • (Pi.single r 1 : Fin M.R → ℂ_[p]) := by
    conv_lhs => rw [← Finset.univ_sum_single u]
    exact Finset.sum_congr rfl fun r _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hu, map_sum]
  simp only [map_smul, hb, ← hμ, smul_eq_mul, Matrix.mulVec, dotProduct, w1_Y_atEveryPrime, Matrix.of_apply, form,
    Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

end

end AbsoluteGrothendieck.W83.Du
