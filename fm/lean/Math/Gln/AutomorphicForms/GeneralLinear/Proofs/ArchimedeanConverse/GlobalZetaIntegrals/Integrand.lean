import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.UnramifiedFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.ResidueCardinality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalZetaIntegrand
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.ZetaIntegralOneSide (logNormDet_unipotent psi_cancel blockEmbedding_localEmbedding_comm)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem co_facts [AdeleTopologyProperties k] (hb : St_base) (c : k) (v : G k m → ℂ) (hc : Continuous v) (C0 : ℝ) (hC : ∀ g, ‖v g‖ ≤ C0) (hq : IsInvariantRationalUnipotentFromRow m v) :
    Continuous (co c 0 v) ∧ IsUnipotentEquivariant₃ c (co c 0 v) := by
  let φ : AdelicBoundedContinuous k m := BoundedContinuousFunction.ofNormedAddCommGroup v hc C0 hC
  obtain ⟨L, -, hL⟩ := (hb.co1 k m c).clm 0
  have e : co c 0 v = ⇑(L φ) := (hL φ).symm
  exact ⟨e ▸ (L φ).continuous, fun y g hy => (hb.co2 k m c φ hq 0).2.1 y g (((hb.mat _ m).z0 y).2.2.1.1 hy)⟩

theorem continuous_exp_mul_logNormDet (hb : St_base) (s : ℂ) : Continuous fun h : G k m => exp (s * lnd h) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hb.om k m).lnd.1))

theorem H_int [AdeleTopologyProperties k] (hb : St_base) (hw : GammaMultiplicativity.WhittakerProductIntegrable) (c : k) (A v : G k m → ℂ) (s : ℂ) (hA : Continuous A) (hN : IsUnipotentEquivariant₃ c A) (hc : Continuous v) (C0 : ℝ)
    (hC : ∀ g, ‖v g‖ ≤ C0) (hq : IsInvariantRationalUnipotentFromRow m v) (hf : ∫⁻ h, ‖A h‖ₑ * ENNReal.ofReal (GammaMultiplicativity.hN h ^ 0 * Real.exp (s.re * lnd h)) ∂qm k m 0 < ⊤) :
    Integrable (fun h => A h * co (-c) 0 v h * exp (s * lnd h)) (qm k m 0) := by
  have := (hw k m c (fun h => A h * exp (s * lnd h)) v 0 (hA.mul (continuous_exp_mul_logNormDet hb s)).measurable ?_ ⟨hc, C0, fun g => by simpa using hC g⟩ hq ?_).2.1
  · refine this.congr (Filter.Eventually.of_forall fun h => ?_)
    show A h * exp (s * lnd h) * co (-c) 0 v h = _
    ring
  · intro y g hy
    show A (y * g) * exp (s * lnd (y * g)) = _ * (A g * exp (s * lnd g))
    rw [hN y g hy, (hb.om k m).lnd.2.1, logNormDet_unipotent hb.mat hb.ln y hy, zero_add]; ring
  · refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun h => ?_)) hf
    rw [enorm_mul, mul_assoc, mul_comm (GammaMultiplicativity.hN h ^ 0), ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [← ofReal_norm_eq_enorm, Complex.norm_exp]
    congr 2
    simp

theorem H_inv (hb : St_base) (c : k) (A B : G k m → ℂ) (s : ℂ) (hN : IsUnipotentEquivariant₃ c A) (hB : IsUnipotentEquivariant₃ (-c) B) : IsInvariantUnipotentTrivialColumns 0 (fun h => A h * B h * exp (s * lnd h)) := by
  intro y g hy
  have hy' : Uni y := ((hb.mat _ m).z0 y).2.1.2 hy
  show A (y * g) * B (y * g) * exp (s * lnd (y * g)) = A g * B g * exp (s * lnd g)
  rw [hN y g hy', hB y g hy', (hb.om k m).lnd.2.1, logNormDet_unipotent hb.mat hb.ln y hy', zero_add]
  linear_combination (A g * B g * exp (s * lnd g)) * psi_cancel hb.psi c (sup 0 y)

theorem continuous_of_dfin {z : ℂ → ℂ} (h : IsFiniteExponentialSum z) : Continuous z := by
  obtain ⟨N, c, d, h⟩ := h
  rw [funext h]
  fun_prop

theorem tensor_card (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  simp [ten, Multiset.card_bind, Function.comp_def, Multiset.map_const', Multiset.sum_replicate]

theorem norm_le_of_mem_multisetTensor (a b : Multiset ℂ) (Q C : ℝ) (hQ : 0 < Q) (ha : ∀ z ∈ a, ‖z‖ ≤ Q ^ 2) (hb : ∀ z ∈ b, ‖z‖ ≤ Q ^ C) : ∀ z ∈ ten a b, ‖z‖ ≤ Q ^ (2 + C) := by
  intro z hz
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_mul, Real.rpow_add hQ, Real.rpow_two]
  exact mul_le_mul (ha x hx) (hb y hy) (norm_nonneg _) (pow_pos hQ 2).le

theorem rel [IsTotallyReal k] (hb : St_base) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) (S : Finset (Pl k)) (cK : k) (a₁ : G k m → ℂ)
    (ha1 : IsWhittakerTypeWeight S cK a₁) (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (sh : G k (m + 1) → ℂ) (B : G k m → ℂ) (s : ℂ) (u : Pl k) (hu : u ∉ S)
    (x : GL (Fin m) (u.adicCompletion k)) (g : G k m) (c0 : ℂ) (r : sh (up m.le_succ (finitePlaceEmbedding u x * g)) * B (finitePlaceEmbedding u x * g) = c0 * (sh (up m.le_succ g) * B g)) :
    rs (ArchimedeanConverse.WhittakerProduct₂ w sh) a₁ (finitePlaceEmbedding u x * g) * B (finitePlaceEmbedding u x * g) * exp (s * lnd (finitePlaceEmbedding u x * g)) =
      c0 * exp (s * lnd (finitePlaceEmbedding u x : G k m)) * (rs (ArchimedeanConverse.WhittakerProduct₂ w sh) a₁ g * B g * exp (s * lnd g)) := by
  have e1 : ∀ τ, gr τ (up m.le_succ (finitePlaceEmbedding u x * g)) = gr τ (up m.le_succ g) := fun τ => by
    rw [← hA (m + 1) τ]
    show (A.gI τ) (glInfiniteComponent (up m.le_succ (finitePlaceEmbedding u x * g))) = (A.gI τ) (glInfiniteComponent (up m.le_succ g))
    rw [map_mul, map_mul, blockEmbedding_localEmbedding_comm, ((hb.cmp k (m + 1)).jF u _).1, one_mul]
  have e2 : a₁ (finitePlaceEmbedding u x * g) = a₁ g := ha1.dep _ _ fun v hv => by
    rw [map_mul, ((hb.cmp k m).jF u x).2.2 v (fun e => hu (e ▸ hv)), one_mul]
  unfold rs ArchimedeanConverse.WhittakerProduct₂
  simp only [e1]
  rw [e2, (hb.om k m).lnd.2.1, ofReal_add, mul_add, Complex.exp_add]
  linear_combination ((∏ τ, w τ (gr τ (up m.le_succ g))) * a₁ g * exp (s * lnd (finitePlaceEmbedding u x : G k m)) * exp (s * lnd g)) * r

end GeneralLinearForms.Proofs₂.GlobalZetaIntegrand
