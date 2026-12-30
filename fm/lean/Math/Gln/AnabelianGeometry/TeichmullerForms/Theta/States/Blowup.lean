import Gln.AnabelianGeometry.TeichmullerForms.Theta.States.Basic

set_option autoImplicit false

open Filter Metric Set Topology
open scoped Pointwise

namespace MainClauses.AnabelianReciprocity.Forms.Theta.States

variable {K E A M : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
  [AddCommGroup A] {μ : Set E → A} {D : M → Set E → A} {m : M} {s : Ultrafilter E}
  {P Q : Submodule K E} {δ : K}

def CarriesOn (μ : Set E → A) (Q : Submodule K E) (s : Ultrafilter E) (X : Set E) : Prop :=
  ∀ B ⊆ X, IsCompactOpen B → IsEventuallyNonzero μ s B → ∃ x ∈ Q, x ∈ B

structure Carries (D : M → Set E → A) (m : M) (P Q : Submodule K E) (s : Ultrafilter E) : Prop where
  stable : Stable D P s
  eventuallyNonzeroClosedBall : IsEventuallyNonzero (D m) s (closedBall 0 1)
  meets : CarriesOn (D m) Q s univ

theorem exists_mem_of_vadd_smul {a : E} {c : K} {B : Set E} (ha : a ∈ Q) (hc : c ≠ 0)
    (h : ∃ x ∈ Q, x ∈ a +ᵥ c • B) : ∃ x ∈ Q, x ∈ B := by
  obtain ⟨_, hx, _, ⟨x, hxB, rfl⟩, rfl⟩ := h
  exact ⟨x, (Q.smul_mem_iff hc).1 ((Q.add_mem_iff_right ha).1 hx), hxB⟩

variable [IsUltrametricDist E] [ProperSpace E]

theorem CarriesOn.exists_chain {X : Set E} (hQ : CarriesOn μ Q s X) (hμ : IsAdditive μ)
    {r : ℕ → ℝ} (hpos : ∀ i, 0 < r i) (hr : Monotone r) (n : ℕ) {y : E}
    (hX : closedBall y (r n) ⊆ X) (hy : IsEventuallyNonzero μ s (closedBall y (r n))) :
    ∃ z ∈ Q, z ∈ closedBall y (r n) ∧ ∀ i ≤ n, IsEventuallyNonzero μ s (closedBall z (r i)) := by
  induction n generalizing y with
  | zero =>
    obtain ⟨z, hzQ, hz⟩ := hQ _ hX (isCompactOpen_closedBall y (hpos 0)) hy
    exact ⟨z, hzQ, hz, fun i hi => by
      rwa [Nat.le_zero.1 hi, ← IsUltrametricDist.closedBall_eq_of_mem hz]⟩
  | succ n ih =>
    have hsub (x) (hx : x ∈ closedBall y (r (n + 1))) := closedBall_subset_of_mem hx (hr n.le_succ)
    obtain ⟨x, hx, hl⟩ := hy.exists_closedBall hμ (isCompact_closedBall _ _) (hpos n) hsub
    obtain ⟨z, hzQ, hz, h⟩ := ih ((hsub x hx).trans hX) hl
    refine ⟨z, hzQ, hsub x hx hz, fun i hi => ?_⟩
    obtain hi | rfl := Nat.of_le_succ hi
    · exact h i hi
    · rwa [← IsUltrametricDist.closedBall_eq_of_mem (hsub x hx hz)]

theorem exists_blowUp (hD : IsAdditive (D m)) (hδ : 1 < ‖δ‖)
    (hsym : IsSymmetry K D fun x => δ • x) (hs : Stable D P s)
    (hl : IsEventuallyNonzero (D m) s (closedBall 0 1)) (hQ : CarriesOn (D m) Q s (closedBall 0 1)) :
    ∃ s', Carries D m P Q s' ∧ ∀ i : ℕ, IsEventuallyNonzero (D m) s' (closedBall 0 (‖δ‖ ^ i)) := by
  have hpos := one_pos.trans hδ
  have h0 (n : ℕ) : δ ^ n ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 hpos)
  have h1 (n : ℕ) : ‖(δ ^ n)⁻¹‖ * ‖δ‖ ^ n = 1 := by simp [hpos.ne']
  choose z hzQ hz hlive using fun n : ℕ => hQ.exists_chain hD
    (r := fun i => ‖(δ ^ n)⁻¹‖ * ‖δ‖ ^ i) (fun i => by rw [norm_inv, norm_pow]; positivity)
    ((pow_right_mono₀ hδ.le).const_mul (norm_nonneg _)) n (y := 0) (by rw [h1]) (by rwa [h1])
  choose t ht e using fun n => hs.exists_zoom ((hsym.pow n).inv (h0 n)) (z n)
  obtain ⟨l, hle⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hball (n i : ℕ) : z n +ᵥ (δ ^ n)⁻¹ • closedBall (0 : E) (‖δ‖ ^ i) =
      closedBall (z n) (‖(δ ^ n)⁻¹‖ * ‖δ‖ ^ i) := by
    rw [vadd_smul_closedBall (inv_ne_zero (h0 n)), smul_zero, add_zero]
  have hall (i : ℕ) : IsEventuallyNonzero (D m) (l.bind t) (closedBall 0 (‖δ‖ ^ i)) := by
    rw [live_bind_iff_eventually]
    filter_upwards [hle (eventually_ge_atTop i)] with n hn
    rw [e n m _ (isCompactOpen_closedBall 0 (pow_pos hpos i)), hball]
    exact hlive n i hn
  refine ⟨l.bind t, ⟨stable_bind l ht, by simpa using hall 0, fun B _ hB h => ?_⟩, hall⟩
  obtain ⟨R, hR⟩ := hB.1.isBounded.subset_closedBall 0
  obtain ⟨n, hn, hnR⟩ := ((live_bind_iff_eventually.1 h).and
    (((tendsto_pow_atTop_atTop_of_one_lt hδ).mono_left hle).eventually_ge_atTop R)).exists
  refine exists_mem_of_vadd_smul (hzQ n) (inv_ne_zero (h0 n))
    (hQ _ ?_ ((hB.smul (inv_ne_zero (h0 n))).vadd _) ((e n m B hB).1 hn))
  refine (vadd_set_mono (smul_set_mono (hR.trans (closedBall_subset_closedBall hnR)))).trans ?_
  rw [hball, ← IsUltrametricDist.closedBall_eq_of_mem (hz n), h1]

variable [ProperSpace K] [FiniteDimensional K E]

theorem exists_scale_of_minimal (hD : IsAdditive (D m)) (hδ : 1 < ‖δ‖)
    (hsym : IsSymmetry K D fun x => δ • x) (hQ : Minimal (fun Q => ∃ s, Carries D m P Q s) Q) :
    ∃ n : ℕ, ∀ s, Carries D m P Q s → ∀ ξ : Q →L[K] K, ξ ≠ 0 → ∃ x : Q, ‖x‖ ≤ 1 ∧
      IsEventuallyNonzero (D m) s (closedBall (x : E) ‖δ ^ (n + 1)‖⁻¹) ∧ ‖ξ‖ * ‖δ ^ (n + 1)‖⁻¹ < ‖ξ x‖ := by
  by_contra! h
  choose t ht ξ hξ h using h
  have hpos := one_pos.trans hδ
  have hr (n : ℕ) : 0 < ‖δ ^ (n + 1)‖⁻¹ := by rw [norm_pow]; positivity
  obtain ⟨l, hle⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hlim : Tendsto (fun n => ‖δ ^ (n + 1)‖⁻¹) l (𝓝 0) :=
    ((tendsto_inv_norm_pow hδ).comp (tendsto_add_atTop_nat 1)).mono_left hle
  choose c _ hlt hge _ using fun n => rescale_to_shell hδ one_pos (hξ n)
  have : ProperSpace (Q →L[K] K) := FiniteDimensional.proper K _
  obtain ⟨η, -, hη : Tendsto (fun n => c n • ξ n) l (𝓝 η)⟩ :=
    (isCompact_closedBall (0 : Q →L[K] K) 1).ultrafilter_le_nhds' (l.map fun n => c n • ξ n)
      (Ultrafilter.mem_map.2 (univ_mem' fun n => mem_closedBall_zero_iff.2 (hlt n).le))
  have hη0 : η ≠ 0 := norm_pos_iff.1 ((one_div_pos.2 hpos).trans_le (ge_of_tendsto' hη.norm hge))
  have hker : CarriesOn (D m) ((LinearMap.ker (η : Q →ₗ[K] K)).map Q.subtype) (l.bind t)
      (closedBall 0 1) := by
    intro B hB1 hB hl
    have : ∀ᶠ n in l, ∃ x : Q, (x : E) ∈ B ∧ ‖(c n • ξ n) x‖ ≤ ‖δ ^ (n + 1)‖⁻¹ := by
      filter_upwards [live_bind_iff_eventually.1 hl, hlim.eventually hB.eventually_closedBall_subset]
        with n hn hsub
      obtain ⟨y, hy, hly⟩ := hn.exists_closedBall hD hB.1 (hr n) hsub
      obtain ⟨x, hxQ, hx⟩ := (ht n).meets _ (subset_univ _) (isCompactOpen_closedBall y (hr n)) hly
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (hB1 (hsub y hy hx))
      have := h n ⟨x, hxQ⟩ hx1 (by rwa [← IsUltrametricDist.closedBall_eq_of_mem hx])
      refine ⟨⟨x, hxQ⟩, hsub y hy hx, ?_⟩
      calc _ = ‖c n‖ * ‖ξ n ⟨x, hxQ⟩‖ := norm_mul _ _
        _ ≤ ‖c n • ξ n‖ * ‖δ ^ (n + 1)‖⁻¹ := by rw [norm_smul, mul_assoc]; gcongr
        _ ≤ _ := mul_le_of_le_one_left (hr n).le (hlt n).le
    obtain ⟨x, hx⟩ := this.choice
    obtain ⟨y, hyB, hy : Tendsto x l (𝓝 y)⟩ :=
      (Q.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        hB.1).ultrafilter_le_nhds' (l.map x) (Ultrafilter.mem_map.2 (hx.mono fun _ h => h.1))
    have h1 := ((isBoundedBilinearMap_apply (𝕜 := K) (E := Q) (F := K)).continuous.tendsto
      (η, y)).comp (hη.prodMk_nhds hy)
    simp only [Function.comp_def] at h1
    have h2 : η y = 0 := tendsto_nhds_unique h1 (squeeze_zero_norm' (hx.mono fun _ h => h.2) hlim)
    exact ⟨y, ⟨y, h2, rfl⟩, hyB⟩
  obtain ⟨s, hs, -⟩ := exists_blowUp hD hδ hsym (stable_bind l fun n => (ht n).stable)
    (live_bind_iff_eventually.2 (.of_forall fun n => (ht n).eventuallyNonzeroClosedBall)) hker
  refine hη0 (ContinuousLinearMap.ext fun x => ?_)
  obtain ⟨y, hy, e⟩ := hQ.2 ⟨s, hs⟩ (Q.map_subtype_le _) x.2
  rwa [← Subtype.ext e]

variable [IsUltrametricDist K]

theorem FixesStateNonzeroOnUnitBall.exists_isDiffuse (hP : FixesStateNonzeroOnUnitBall D m P) (hD : IsAdditive (D m))
    (hδ : 1 < ‖δ‖) (hsym : IsSymmetry K D fun x => δ • x) :
    ∃ Q s, Carries D m P Q s ∧
      ∃ S : Set Q, IsDiffuse K S ∧ ∀ y ∈ S, IsEventuallyNonzero (D m) s (closedBall (y : E) 1) := by
  obtain ⟨s₀, hs₀, hl₀⟩ := hP
  obtain ⟨Q, hQ⟩ := exists_minimal_of_wellFoundedLT (fun Q => ∃ s, Carries D m P Q s)
    ⟨⊤, s₀, hs₀, hl₀, fun B _ _ h => (h.nonempty hD).imp fun x hx => ⟨trivial, hx⟩⟩
  obtain ⟨n, hn⟩ := exists_scale_of_minimal hD hδ hsym hQ
  have hc : 1 < ‖δ ^ (n + 1)‖ := by rw [norm_pow]; exact one_lt_pow₀ hδ n.succ_ne_zero
  replace hsym := hsym.pow (n + 1)
  generalize δ ^ (n + 1) = c at hn hc hsym
  have hpos := one_pos.trans hc
  obtain ⟨s₁, hs₁⟩ := hQ.1
  obtain ⟨s, hs, hall⟩ := exists_blowUp hD hc hsym hs₁.stable hs₁.eventuallyNonzeroClosedBall
    fun B _ => hs₁.meets B (subset_univ _)
  refine ⟨Q, s, hs, {y | ∀ i : ℕ, IsEventuallyNonzero (D m) s (closedBall (y : E) (‖c‖ ^ i))},
    ⟨⟨0, hall⟩, ‖c‖ ^ 2, fun y hy ξ v hv => ?_⟩, fun y hy => by simpa using hy 0⟩
  obtain ⟨ξ, rfl⟩ : ∃ η : Q →L[K] K, (η : Q →ₗ[K] K) = ξ := ⟨ξ.toContinuousLinearMap, rfl⟩
  obtain rfl | hξ := eq_or_ne ξ 0
  · exact ⟨y, hy, by rw [sub_self, norm_zero]; positivity, by simp⟩
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hv hc
  have h0 : c ^ (j + 2) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 hpos)
  have hrad : ‖c ^ (j + 2)‖ * ‖c‖⁻¹ = ‖c‖ ^ (j + 1) := by
    rw [norm_pow, pow_succ, mul_inv_cancel_right₀ hpos.ne']
  obtain ⟨t, ht, e⟩ := hs.stable.exists_zoom (hsym.pow (j + 2)) y
  have htQ : Carries D m P Q t := by
    refine ⟨ht, ?_, fun B _ hB h => exists_mem_of_vadd_smul y.2 h0
      (hs.meets _ (subset_univ _) ((hB.smul h0).vadd _) ((e m B hB).1 h))⟩
    rw [e m _ (isCompactOpen_closedBall 0 one_pos), vadd_smul_closedBall h0]
    simpa using hy (j + 2)
  obtain ⟨x, hx1, hxl, hxξ⟩ := hn t htQ ξ hξ
  rw [e m _ (isCompactOpen_closedBall _ (inv_pos.2 hpos)), vadd_smul_closedBall h0, hrad] at hxl
  obtain ⟨z, hzQ, hz, hzl⟩ := hs.meets.exists_chain hD (pow_pos hpos) (pow_right_mono₀ hc.le)
    (j + 1) (subset_univ _) hxl
  lift z to Q using hzQ
  have hzy : (z : E) ∈ closedBall (y : E) (‖c‖ ^ (j + 2)) := by
    refine closedBall_subset_of_mem ?_ (pow_le_pow_right₀ hc.le (Nat.le_succ _)) hz
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) hx1
  refine ⟨z, fun i => ?_, (mem_closedBall_iff_norm.1 hzy).trans ?_, ?_⟩
  · obtain hi | hi := le_or_gt i (j + 1)
    · exact hzl i hi
    · rw [← IsUltrametricDist.closedBall_eq_of_mem
        (closedBall_subset_closedBall (pow_le_pow_right₀ hc.le hi) hzy)]
      exact hy i
  · rw [pow_add, mul_comm]
    gcongr
  · have h1 : ‖ξ (y + c ^ (j + 2) • x - z)‖ ≤ ‖ξ‖ * ‖c‖ ^ (j + 1) :=
      ξ.le_opNorm_of_le (mem_closedBall_iff_norm'.1 hz)
    have h2 : ‖ξ‖ * ‖c‖ ^ (j + 1) < ‖ξ (z - y) + ξ (y + c ^ (j + 2) • x - z)‖ := by
      rw [← map_add, show z - y + (y + c ^ (j + 2) • x - z) = c ^ (j + 2) • x by abel, map_smul,
        norm_smul, ← hrad, mul_left_comm]
      exact mul_lt_mul_of_pos_left hxξ (norm_pos_iff.2 h0)
    exact (ξ.le_opNorm_of_le hj'.le).trans ((lt_max_iff.1
      (h2.trans_le (IsUltrametricDist.norm_add_le_max _ _))).resolve_right h1.not_gt).le

def ZeroOneLawOn (D : M → Set E → A) (Q : Submodule K E) : Prop :=
  ∃ F : Filter Q, F.NeBot ∧ (∀ a, Tendsto (· + a) F F) ∧ ∀ m s B, IsCompactOpen B →
    (∀ᶠ y : Q in F, IsEventuallyNonzero (D m) s ((y : E) +ᵥ B)) ∨
      (∀ᶠ y : Q in F, ¬ IsEventuallyNonzero (D m) s ((y : E) +ᵥ B)) ∧
        ∀ S : Set Q, IsDiffuse K S → ∃ y ∈ S, ¬ IsEventuallyNonzero (D m) s ((y : E) +ᵥ B)

theorem exists_carries_of_maximal (hD : IsAdditive (D m)) (hδ : 1 < ‖δ‖)
    (hsym : IsSymmetry K D fun x => δ • x) (hZ : ∀ Q : Submodule K E, ZeroOneLawOn D Q)
    (hP : Maximal (FixesStateNonzeroOnUnitBall D m) P) : ∃ s, Carries D m P P s := by
  obtain ⟨Q, s, hs, S, hS, hSl⟩ := hP.1.exists_isDiffuse hD hδ hsym
  obtain ⟨F, _, hF, hZ⟩ := hZ Q
  obtain ⟨l, hle⟩ := Ultrafilter.exists_le F
  choose t ht e using fun y : Q =>
    hs.stable.exists_move (Q := P) isSymmetry_id (fun _ h => h) (y : E)
  simp only [image_id'] at e
  have hQ : Stable D Q (l.bind t) := by
    intro a ha m B hB
    simp only [live_bind_iff_eventually, e _ m B hB, e _ m _ (hB.vadd a), vadd_vadd]
    refine eventually_congr (Eventually.filter_mono hle ?_)
    obtain h | ⟨h, -⟩ := hZ m s B hB
    · filter_upwards [(hF ⟨a, ha⟩).eventually h, h] with y using iff_of_true
    · filter_upwards [(hF ⟨a, ha⟩).eventually h, h] with y using iff_of_false
  have hl : IsEventuallyNonzero (D m) (l.bind t) (closedBall 0 1) := by
    have hB := isCompactOpen_closedBall (0 : E) one_pos
    simp only [live_bind_iff_eventually, e _ m _ hB]
    refine ((hZ m s _ hB).resolve_right fun h => ?_).filter_mono hle
    obtain ⟨y, hy, h⟩ := h.2 S hS
    exact h (by simpa using hSl y hy)
  have hQP : Q ≤ P := le_sup_right.trans (hP.2 ⟨_, (stable_bind l ht).sup hQ, hl⟩ le_sup_left)
  exact ⟨s, hs.stable, hs.eventuallyNonzeroClosedBall, fun B hX hB h =>
    (hs.meets B hX hB h).imp fun x hx => ⟨hQP hx.1, hx.2⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.States
