import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Adjoint.PairingAdjointness
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.EigenRelationSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem aJ_tr_eq_comp_mul_jFin (x : GL (Fin n) (v.adicCompletion k)) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) :
    aJ v (tr x m) Φ = fun g => aJ v m Φ (g * finitePlaceEmbedding v x) := by
  unfold aJ; rw [map_tr, act_tr]

theorem aJ_cv_eq_aJ_aJ (μ ν : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) : aJ v (cv μ ν) Φ = aJ v μ (aJ v ν Φ) := by
  unfold aJ; rw [mapDomain_convolution, act_convolution₃]

variable (v) in
def localMeasureActionLinear (Φ : G k n → ℂ) : (GL (Fin n) (v.adicCompletion k) →₀ ℂ) →ₗ[ℂ] (G k n → ℂ) := (measureActionLinear Φ).comp (Finsupp.lmapDomain ℂ ℂ (finitePlaceEmbedding v))

@[simp] theorem localMeasureActionLinear_apply (Φ : G k n → ℂ) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) : localMeasureActionLinear v Φ m = aJ v m Φ := rfl

theorem aJ_single_eq_mul (x : GL (Fin n) (v.adicCompletion k)) (c : ℂ) (Φ : G k n → ℂ) : aJ v (Finsupp.single x c) Φ = fun g => c * Φ (g * finitePlaceEmbedding v x) := by
  unfold aJ; rw [Finsupp.mapDomain_single, act_single]

theorem localMeasureAction_apply (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) (g : G k n) : aJ v m Φ g = m.sum fun x c => c * Φ (g * finitePlaceEmbedding v x) := by
  show (m.mapDomain (finitePlaceEmbedding v)).sum (fun y c => c * Φ (g * y)) = _
  exact Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)

theorem aJ_mem_spn_singleton (hc : AdelicAnalysis.St_cmp) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (ξ : G k n → ℂ) : aJ v m ξ ∈ spn {v} ξ := by
  rw [← localMeasureActionLinear_apply]
  induction m using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single x c =>
    rw [localMeasureActionLinear_apply, aJ_single_eq_mul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨finitePlaceEmbedding v x, GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton hc v x, rfl⟩)

theorem exists_localMeasureAction_eq_of_mem_span (hc : AdelicAnalysis.St_cmp) {ξ u : G k n → ℂ} (hu : u ∈ spn {v} ξ) : ∃ m, aJ v m ξ = u := by
  unfold spn at hu
  induction hu using Submodule.span_induction with
  | mem x h =>
    obtain ⟨y, hy, rfl⟩ := h
    refine ⟨Finsupp.single (gv v y) 1, ?_⟩
    rw [aJ_single_eq_mul, ← GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation.onJ hc v y hy]
    simp
  | zero => exact ⟨0, (localMeasureActionLinear v ξ).map_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (localMeasureActionLinear v ξ).map_add a b⟩
  | smul c x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, (localMeasureActionLinear v ξ).map_smul c a⟩

variable [AdeleTopologyProperties k]

theorem act_eq_zero_of_localMeasureAction_eq_zero {f : Form k} {α : List ℂ} {ξ : G k f.n → ℂ} {F₀ : GL (Fin f.n) (v.adicCompletion k) → ℂ} (h : IwahoriForms.Ell v f α ξ F₀)
    (m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ) (hm : aJ v m ξ = 0) : act m F₀ = 0 := by
  funext g
  show m.sum (fun x c => c * F₀ (g * x)) = 0
  rw [← sum_tr g m F₀]
  refine h.rel (tr g m) fun g' => ?_
  rw [← localMeasureAction_apply, aJ_tr_eq_comp_mul_jFin, hm]
  rfl

theorem act_eq_of_localMeasureAction_eq {f : Form k} {α : List ℂ} {ξ : G k f.n → ℂ} {F₀ : GL (Fin f.n) (v.adicCompletion k) → ℂ} (h : IwahoriForms.Ell v f α ξ F₀)
    {m m' : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ} (hm : aJ v m ξ = aJ v m' ξ) : act m F₀ = act m' F₀ := by
  have := act_eq_zero_of_localMeasureAction_eq_zero h (m - m') (by rw [← localMeasureActionLinear_apply, map_sub, localMeasureActionLinear_apply, localMeasureActionLinear_apply, hm, sub_self])
  rw [← measureActionLinear_apply, map_sub, sub_eq_zero] at this
  exact this

def ell (ξ : G k n → ℂ) (F₀ E : GL (Fin n) (v.adicCompletion k) → ℂ) (u : G k n → ℂ) : ℂ :=
  if h : ∃ m, aJ v m ξ = u then P v (act h.choose F₀) E else 0

theorem ell_eq {f : Form k} {α : List ℂ} {ξ : G k f.n → ℂ} {F₀ : GL (Fin f.n) (v.adicCompletion k) → ℂ} (h : IwahoriForms.Ell v f α ξ F₀)
    (E : GL (Fin f.n) (v.adicCompletion k) → ℂ) (m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ) : ell ξ F₀ E (aJ v m ξ) = P v (act m F₀) E := by
  have hex : ∃ m', aJ v m' ξ = aJ v m ξ := ⟨m, rfl⟩
  unfold ell
  rw [dif_pos hex, act_eq_of_localMeasureAction_eq h hex.choose_spec]

theorem isSmoothInducedLocal_of_functional (A : AdjointnessHypotheses v) {f : Form k} {α : List ℂ} {ξ : G k f.n → ℂ} {F₀ : GL (Fin f.n) (v.adicCompletion k) → ℂ} (h : IwahoriForms.Ell v f α ξ F₀) : IsSmoothInducedLocal v α F₀ := by
  obtain ⟨t₁, t0, t1⟩ := A.sm
  refine ⟨h.ind, IsRightSmoothLocal.of t0 fun κ hκ g => h.rt κ hκ.1 (fun a b hab => ?_) g⟩
  have e : (κ.val - 1) a b = κ.val a b := by simp [Matrix.one_apply_ne hab.ne']
  have h1 : ‖κ.val a b‖ < 1 := by rw [← e]; exact (hκ.2 a b).trans_lt t1
  by_contra hn
  have := (((A.hb k).nrm v 1).2.2 (κ.val a b)).1.2 (by rw [map_one]; exact not_lt.1 hn)
  rw [norm_one] at this
  exact absurd h1 (not_lt.2 this)

theorem ell_key (A : AdjointnessHypotheses v) (hpk : PrincipalSeriesPairingInvariant) {f : Form k} {α : List ℂ} (h0 : (0 : ℂ) ∉ α) {ξ : G k f.n → ℂ} {F₀ E : GL (Fin f.n) (v.adicCompletion k) → ℂ}
    (h : IwahoriForms.Ell v f α ξ F₀) (hE : IsSmoothInducedLocal v (α.map fun z => (conj z)⁻¹) E) (μ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ) :
    ell ξ F₀ E (aJ v (ClassAdmissibility.ad μ) (aJ v m ξ)) = P v (act m F₀) (act μ E) := by
  rw [← aJ_cv_eq_aJ_aJ, ell_eq h, act_convolution₃, adj A hpk h0 ((isSmoothInducedLocal_of_functional A h).act A m) hE]

end GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
