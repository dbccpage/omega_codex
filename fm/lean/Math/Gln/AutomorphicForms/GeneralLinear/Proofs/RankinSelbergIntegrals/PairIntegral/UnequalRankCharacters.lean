import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankTower
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.EmbeddingDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem det_jFin (v : Pl k) (κ : GL (Fin n) (v.adicCompletion k)) : GeneralLinearGroup.det (finitePlaceEmbedding v κ : G k n) =
    GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 (GeneralLinearGroup.det κ)) : G k 1) := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply]
  unfold finitePlaceEmbedding
  rw [GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb, GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb, ← GeneralLinearGroup.val_det_apply,
    ← GeneralLinearGroup.val_det_apply, GeneralLinearForms.Proofs₂.TwistCentralCharacter.det_dia_one₃]

theorem valued_det_integralGL (hb : AdeleComponentProperties k) (v : Pl k) (κ : GL (Fin n) (v.adicCompletion k)) (h : κ ∈ KO v n) :
    Valued.v (GeneralLinearGroup.det κ).val = WithZero.exp (-(0 : ℤ)) := by
  obtain ⟨κ₀, rfl⟩ := h
  rw [GeneralLinearGroup.map_det, ((hb.nrm v _).2.1 0)]
  set u := GeneralLinearGroup.det κ₀
  have h1 : ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ ≤ 1 := ((hb.nrm v _).1).2 u.val.2
  have h2 : ‖((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ ≤ 1 := ((hb.nrm v _).1).2 (u⁻¹).val.2
  have h3 : ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ *
      ‖((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv]; simp
  show ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ = _
  simp only [neg_zero, zpow_zero]
  nlinarith [norm_nonneg ((u : v.adicCompletionIntegers k) : v.adicCompletion k)]

theorem chi_unr (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) (S : Set (Pl k)) (e : Pl k → ℂ)
    (he : ∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v)) (y g : G k n) (hy : Near Sᶜ 0 1 y) :
    χ (GeneralLinearGroup.det (g * y)) = χ (GeneralLinearGroup.det g) := by
  refine hc.lev Sᶜ 1 (fun g => χ (GeneralLinearGroup.det g)) (chi_cont h) (fun v hv y g hy => ?_) y g hy
  have e1 : y = finitePlaceEmbedding v (gv v y) := by
    refine hc.ext _ _ ?_ fun w => ?_
    · rw [(hc.jF v _).1]
      apply Units.ext
      have := hy.1
      rwa [norm_le_zero_iff, sub_eq_zero] at this
    · by_cases hw : w = v
      · subst hw; rw [(hc.jF w _).2.1]
      · rw [(hc.jF v _).2.2 w hw]; exact hy.2.1 w hw
  show χ (GeneralLinearGroup.det (g * y)) = χ (GeneralLinearGroup.det g)
  rw [map_mul, map_mul, e1, det_jFin, he v hv _ 0 (valued_det_integralGL hb v _ (hy.2.2 v).1), zpow_zero, mul_one]

theorem dS0 (hb : AdeleComponentProperties k) {D : (Ad k)ˣ} (hD : IsDif D) : ∃ S₀ : Finset (Pl k), ∀ v ∉ S₀, ‖pv v D.val‖ = 1 := by
  have hf : {v : Pl k | ¬ ‖pv v D.val‖ ≤ 1}.Finite := hb.ae D.val
  refine ⟨hf.toFinset, fun v hv => ?_⟩
  have h1 : ‖pv v D.val‖ ≤ 1 := by
    by_contra h; exact hv (hf.mem_toFinset.2 h)
  have h2 : ‖pv v (D⁻¹).val‖ ≤ 1 := hD.2.1 v
  have h3 : ‖pv v D.val‖ * ‖pv v (D⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (pv v D.val), norm_nonneg (pv v (D⁻¹).val)]

theorem norm_localPart_le_of_integral_mul_inv {M M₁ : (Ad k)ˣ} (h : IsIntegralAdele₂ (M * M₁⁻¹).val) (v : Pl k) : ‖pv v M.val‖ ≤ ‖pv v M₁.val‖ := by
  have h1 := h v
  have e : M.val = (M * M₁⁻¹).val * M₁.val := by rw [← Units.val_mul]; simp
  rw [e, map_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

variable [AdeleTopologyProperties k]

theorem prepared_mul_modulus {X : Dat k k} (hι : X.ι = RingHom.id _) {η : (Ad k)ˣ →* ℂ} {S : Finset (Pl k)} {A : Sys k} {M M' : (Ad k)ˣ}
    {φ : AdelicBoundedContinuous k n} (h : IsPreparedCuspForm X η S A M φ) (h' : IsModulus₂ (S : Set (Pl k)) M') : IsPreparedCuspForm X η S A (M * M') φ := by
  refine ⟨h.ch, h.mem, h.sm, mul_modulus h.md h', fun y g hy => h.lev y g (near_univ hy fun v _ => ?_)⟩
  rw [ideleEmbedding_eq_id X.toExt hι]
  simp only [MonoidHom.id_apply, Units.val_mul, map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h'.2.1 v)

theorem co_lev (h1 : St_co1) (c : k) (p : ℕ) {S : Set (Pl k)} {M : (Ad k)ˣ} {φ : G k n → ℂ} (h : Lev S M φ) :
    Lev S M (co c p φ) := by
  intro y g hy
  rw [← (h1 k n c).rt]
  congr 1
  funext x; exact h y x hy

theorem near_inf (hc : AdelicGLComponentProperties k n) {S : Set (Pl k)} {ε : ℝ} {M M' : (Ad k)ˣ} {F : G k n → ℂ} (hF : Lev Set.univ M' F)
    (hM : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) (g σ : G k n) (hσ : Near S ε M σ) : F (g * σ) = F (g * jE (glInfiniteComponent σ)) := by
  have e : g * σ = g * jE (glInfiniteComponent σ) * ((jE (glInfiniteComponent σ))⁻¹ * σ) := by group
  rw [e]
  refine hF _ _ ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
  · rw [map_mul, map_inv, (hc.jE _).1]; simp
  · rw [map_mul, map_inv, (hc.jE _).2 v, inv_one, one_mul]
    exact ⟨(hσ.2.2 v).1, fun a b => ((hσ.2.2 v).2 a b).trans (hM v)⟩

theorem close (hc : AdelicGLComponentProperties k n) {F : G k n → ℂ} (hF : Continuous F) (g : G k n) {β : ℝ} (hβ : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : G k n, ‖(glInfiniteComponent σ).val - 1‖ ≤ ε → ‖F (g * jE (glInfiniteComponent σ)) - F g‖ ≤ β := by
  have hU : {y : G k n | dist (F (g * y)) (F (g * 1)) < β} ∈ 𝓝 (1 : G k n) :=
    (hF.comp (continuous_const.mul continuous_id)).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hβ)
  obtain ⟨ε, M, hε, _, h⟩ := hc.nhd _ hU ∅
  refine ⟨ε, hε, fun σ hσ => ?_⟩
  have : jE (glInfiniteComponent σ) ∈ {y : G k n | dist (F (g * y)) (F (g * 1)) < β} := by
    refine h _ ⟨by rw [(hc.jE _).1]; exact hσ, fun v _ => (hc.jE _).2 v, fun v => ?_⟩
    rw [(hc.jE _).2 v]
    exact ⟨one_mem _, fun a b => by simp⟩
  have h2 : dist (F (g * jE (glInfiniteComponent σ))) (F (g * 1)) < β := this
  rw [mul_one, dist_eq_norm] at h2
  exact h2.le

end GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
