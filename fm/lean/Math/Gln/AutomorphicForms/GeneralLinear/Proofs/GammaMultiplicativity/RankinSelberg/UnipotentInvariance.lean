import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem unipotentCompact_unipotent_mul (hm : St_mat) (v : Pl k) (y h : G k m) (hy : Uni y) (hh : NK v h) : NK v (y * h) := by
  obtain ⟨y', hy', hk⟩ := hh
  have A := hm (v.adicCompletion k) m
  refine ⟨y' * (gv v y)⁻¹, ?_, by rw [map_mul, mul_assoc, inv_mul_cancel_left]; exact hk⟩
  exact ((A.z0 _).2.1).2 ((A.zs 0).2.1 _ _ (((A.z0 _).2.1).1 hy') (((A.z0 _).2.1).1 (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_inv A (unipotent_localComponent₅ hm v hy))))

theorem unipotentCompact_unipotent_mul_iff (hm : St_mat) (v : Pl k) (y h : G k m) (hy : Uni y) : NK v (y * h) ↔ NK v h :=
  ⟨fun hh => by
    have := unipotentCompact_unipotent_mul hm v y⁻¹ _ (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_inv (hm _ m) hy) hh
    rwa [inv_mul_cancel_left] at this, unipotentCompact_unipotent_mul hm v y h hy⟩

theorem unipotentCompact_mul_localEmbedding_iff (hc : St_cmp) (u v : Pl k) (hv : v ≠ u) (x) (h : G k m) : NK v (h * finitePlaceEmbedding u x) ↔ NK v h := by
  unfold NK
  rw [map_mul, ((hc k m).jF u x).2.2 v hv, mul_one]

def UnipotentCompactOffPlaces (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) : Set (G k m) := {h | ∀ v ∉ T, NK v h}

theorem measurableSet_BT [AdeleTopologyProperties k] (h1 : St_eu1) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (hϖ : ∀ u, Unif u (ϖ u)) (T : Finset (Pl k)) : MeasurableSet (UnipotentCompactOffPlaces k m T) := by
  have : UnipotentCompactOffPlaces k m T = ⋂ v : Pl k, ⋂ _ : v ∉ T, {h : G k m | NK v h} := by ext h; simp [UnipotentCompactOffPlaces]
  rw [this]
  exact (isClosed_iInter fun v => isClosed_iInter fun _ => (GeneralLinearForms.Proofs₂.EulerProductAllPlaces.isClopen_unipotentCompact h1 v (ϖ v) (hϖ v)).1).measurableSet

theorem whittaker_upperBlock (hm : St_mat) (u : Pl k) (c : k) (W : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (h : IsLocalWhittakerType u c W) : IsLocalWhittakerType u c fun x : GL (Fin m) _ => W (up m.le_succ x) := by
  intro y g hy
  show W (up m.le_succ (y * g)) = _ * W (up m.le_succ g)
  rw [map_mul, h _ _ (uni_up hm hy), ((hm _ (m + 1)).up m m.le_succ y).2.2.2.1 0]

theorem fp_up [AdeleTopologyProperties k] (hm : St_mat) {c : k} {P : Finset (Pl k)} {Φ : G k (m + 1) → ℂ} {W κ} (h : FactorsOverPlaces P (co c 0 Φ) W κ) :
    FactorsOverPlaces P (wH c Φ) (fun u x => W u (up m.le_succ x)) fun h => κ (up m.le_succ h) := by
  refine ⟨fun g => ?_, fun u hu x g => ?_⟩
  · unfold wH
    rw [h.1]
    congr 1
    exact Finset.prod_congr rfl fun u _ => by rw [localComponent_upperBlock_eq hm]
  · show κ (up m.le_succ (g * finitePlaceEmbedding u x)) = _
    rw [map_mul, blockEmbedding_localEmbedding_comm, h.2 u hu]

theorem remainder_product_unipotent_invariant (hc : St_cmp) (hm : St_mat) (hp : St_psi) {c : k} {P : Finset (Pl k)} {A A' κ κ' : G k m → ℂ} {w w'} (hF : FactorsOverPlaces P A w κ) (hF' : FactorsOverPlaces P A' w' κ')
    (hA : IsUnipotentEquivariant₃ c A) (hA' : IsUnipotentEquivariant₃ (-c) A') (hw : ∀ u ∈ P, IsLocalWhittakerType u c (w u)) (hw' : ∀ u ∈ P, IsLocalWhittakerType u (-c) (w' u))
    (hx : ∀ u ∈ P, ∃ x, w u x ≠ 0) (hx' : ∀ u ∈ P, ∃ x, w' u x ≠ 0) (y g : G k m) (hy : Uni y) : κ (y * g) * κ' (y * g) = κ g * κ' g := by
  have e1 := eqv hc hm hF hA hw hx y g hy
  have e2 := eqv hc hm hF' hA' hw' hx' y g hy
  have p : (∏ u ∈ P, psi (algebraMap k _ c * ev u (sup 0 (gv u y)))) * ∏ u ∈ P, psi (algebraMap k _ (-c) * ev u (sup 0 (gv u y))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun u _ => psi_cancel hp c _
  have p' := psi_cancel hp c (sup 0 y)
  calc κ (y * g) * κ' (y * g) = ((∏ u ∈ P, psi (algebraMap k _ c * ev u (sup 0 (gv u y)))) * κ (y * g)) *
        ((∏ u ∈ P, psi (algebraMap k _ (-c) * ev u (sup 0 (gv u y)))) * κ' (y * g)) := by
        linear_combination (-(κ (y * g) * κ' (y * g))) * p
    _ = κ g * κ' g := by rw [e1, e2]; linear_combination (κ g * κ' g) * p'

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
