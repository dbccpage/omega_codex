import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.PassageStatement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.HahnBanach
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Filter Topology

namespace ArtinAllFieldsProofs.NullVectorPassage
open ArtinSoluble.L.Op (Witt)

theorem nodePassage : ArtinAllFieldsProofs.WittBasisExpansion.NullVectorPassageStatement := by
  intro p _ Λ A B D D' γ _hγ H t t' ht ht' hrel β
  by_contra hne
  set e : ℂ_[p] := ∑' α, (γ β α : ℂ_[p]) * t α - t' β with he
  have e0 : e ≠ 0 := sub_ne_zero.2 hne
  have epos : 0 < ‖e‖ := norm_pos_iff.2 e0
  obtain ⟨l, lin, -, mem, nmem⟩ := ArtinSoluble.Z.K.PadicKroneckerClass.exists_sep (p := p) e0
  have lin' : ∀ w ∈ Witt p, ∀ v, l (w * v) = w * l v := lin
  have mem' : ∀ v, ‖v‖ < ‖e‖ → l v ∈ Witt p := mem
  have wle : ∀ w ∈ Witt p, ‖w‖ ≤ 1 := fun w hw => ArtinSoluble.Z.K.PadicKroneckerClass.witt_le (p := p) hw
  have pmem : (p : ℂ_[p]) ∈ Witt p := natCast_mem _ p
  have p0 : (p : ℂ_[p]) ≠ 0 := NeZero.ne _
  have plt : ‖(p : ℂ_[p])‖ < 1 := ArtinSoluble.Z.K.PadicKroneckerClass.p_lt
  have ppos : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 p0
  have small : ∀ (k : ℕ) (v : ℂ_[p]), ‖v‖ < ‖(p : ℂ_[p])‖ ^ k * ‖e‖ → ‖l v‖ ≤ ‖(p : ℂ_[p])‖ ^ k := by
    intro k v hv
    have pk0 : (p : ℂ_[p]) ^ k ≠ 0 := pow_ne_zero k p0
    have hv' : ‖((p : ℂ_[p]) ^ k)⁻¹ * v‖ < ‖e‖ := by
      rw [norm_mul, norm_inv, norm_pow, inv_mul_lt_iff₀ (pow_pos ppos k)]; exact hv
    have hl := lin' _ (pow_mem pmem k) (((p : ℂ_[p]) ^ k)⁻¹ * v)
    rw [mul_inv_cancel_left₀ pk0] at hl
    rw [hl, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg ppos.le k) (wle _ (mem' _ hv'))
  have cont : Continuous l := by
    refine continuous_of_continuousAt_zero l ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε plt
    refine ⟨‖(p : ℂ_[p])‖ ^ k * ‖e‖, mul_pos (pow_pos ppos k) epos, fun v hv => ?_⟩
    rw [dist_zero_right] at hv ⊢
    exact (small k v hv).trans_lt hk
  obtain ⟨M, hM⟩ := ht.norm.bddAbove_range_of_cofinite
  obtain ⟨M', hM'⟩ := ht'.norm.bddAbove_range_of_cofinite
  set N : ℝ := max M M' ⊔ 0 + 1 with hN
  have Npos : 0 < N := by positivity
  have tN : ∀ α, ‖t α‖ ≤ N := fun α =>
    (hM ⟨α, rfl⟩).trans ((le_max_left M M').trans ((le_sup_left).trans (le_add_of_nonneg_right zero_le_one)))
  have tN' : ∀ b, ‖t' b‖ ≤ N := fun b =>
    (hM' ⟨b, rfl⟩).trans ((le_max_right M M').trans ((le_sup_left).trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos epos Npos) plt
  set q : ℂ_[p] := (p : ℂ_[p]) ^ n with hq
  have qmem : q ∈ Witt p := pow_mem pmem n
  have q0 : q ≠ 0 := pow_ne_zero n p0
  have qle : ∀ v : ℂ_[p], ‖v‖ ≤ N → ‖q * v‖ < ‖e‖ := fun v hv => by
    rw [norm_mul, hq, norm_pow]
    calc ‖(p : ℂ_[p])‖ ^ n * ‖v‖ ≤ ‖(p : ℂ_[p])‖ ^ n * N := mul_le_mul_of_nonneg_left hv (pow_nonneg ppos.le n)
      _ < ‖e‖ / N * N := mul_lt_mul_of_pos_right hn Npos
      _ = ‖e‖ := div_mul_cancel₀ _ Npos.ne'
  have summ : ∀ {I : Type} (c : I → Witt p) (v : I → ℂ_[p]), Tendsto v cofinite (𝓝 0) →
      Summable fun i => (c i : ℂ_[p]) * v i := fun c v hv =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun i => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (wle _ (c i).2)) (tendsto_zero_iff_norm_tendsto_zero.1 hv))
  have key : ∀ {I : Type} (c : I → Witt p) (v : I → ℂ_[p]), Tendsto v cofinite (𝓝 0) →
      ∑' i, (c i : ℂ_[p]) * l (q * v i) = l (q * ∑' i, (c i : ℂ_[p]) * v i) := by
    intro I c v hv
    rw [← tsum_mul_left, Summable.map_tsum ((summ c v hv).mul_left q) l cont]
    refine tsum_congr fun i => ?_
    rw [mul_left_comm, lin' _ (c i).2]
  have nul : ∀ {I : Type} (v : I → ℂ_[p]), Tendsto v cofinite (𝓝 0) → Tendsto (fun i => l (q * v i)) cofinite (𝓝 0) :=
    fun v hv => by
      have h := (cont.tendsto _).comp (hv.const_mul q)
      rw [mul_zero, map_zero] at h
      exact h
  have rel : ∀ i, ∑' α, (D i α : ℂ_[p]) * l (q * t α) = ∑' b, (D' i b : ℂ_[p]) * l (q * t' b) := fun i => by
    rw [key (D i) t ht, key (D' i) t' ht', hrel i]
  have hH := H (fun α => l (q * t α)) (fun b => l (q * t' b)) (fun α => mem' _ (qle _ (tN α)))
    (fun b => mem' _ (qle _ (tN' b))) (nul t ht) (nul t' ht') rel β
  rw [key (γ β) t ht] at hH
  have hq0 : l (q * e) = 0 := by rw [he, mul_sub, map_sub, hH, sub_self]
  rw [lin' q qmem e] at hq0
  exact nmem ((mul_eq_zero.1 hq0).resolve_left q0 ▸ zero_mem _)

end ArtinAllFieldsProofs.NullVectorPassage
