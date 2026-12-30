import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Moments.CommonField

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem false_of_high_weight_set_count {r m : ℕ} (w : Fin (r + 1) → ℝ) (E N : ℝ) (I : Fin (m + 1) → Fin (r + 1)) (hI : Function.Injective I) (h0 : ∃ b, I b = 0) (w0 : w 0 = 0) (E0 : 0 < E) (N0 : 0 ≤ N) (Hs : Finset (Fin (r + 1)))
    (hH : ∀ i, i ∈ Hs ↔ E ≤ w i) (hc : m + 1 = 2 + Hs.card) (hs : ∑ b, w (I b) = E + ∑ i ∈ Hs, w i + N) : False := by
  obtain rfl : Hs = Finset.univ.filter (E ≤ w ·) := Finset.ext fun i => by simp [hH]
  exact false_of_too_few_high_weights w E N I hI h0 w0 E0 N0 hc hs
theorem false_of_moments_and_exponent_sum {F : Type} [Field F] [CharZero F] (φ : F →+ ℝ) {r m : ℕ} (μ : Fin (r + 1) → F) (ν : Fin (m + 1) → F) (W : Multiset F) (e κ : F) [D : DecidablePred fun z => φ e ≤ φ z] (I : Fin (m + 1) → Fin (r + 1)) (N : ℕ)
    (hI : Function.Injective I) (h0 : ∃ b, I b = 0) (μ0 : μ 0 = 0) (E0 : 0 < φ e) (φκ : φ κ = 1) (mom : ∀ j : ℕ, ∑ i, (-μ i) ^ j + e ^ j = (W.map (· ^ j)).sum)
    (hν : Finset.univ.val.map (-ν ·) = 0 ::ₘ W.filter (φ e ≤ φ ·)) (sm : ∑ b, ν b = ∑ b, μ (I b) + N * κ) : False := by
  have hW : W = e ::ₘ Finset.univ.val.map (-μ ·) := multiset_eq_of_power_sums_eq fun j => by
    rw [← mom, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, add_comm]
    rfl
  rw [hW, Multiset.filter_cons_of_pos (p := fun z => φ e ≤ φ z) _ le_rfl, Multiset.filter_map] at hν
  have hc := congrArg Multiset.card hν
  have hs := congrArg (fun M => (M.map φ).sum) hν
  simp only [Multiset.card_map, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, map_zero, zero_add, ← Finset.filter_val] at hc hs
  have s2 := congrArg (fun z => φ (-z)) sm
  simp only [neg_add, map_add, ← Finset.sum_neg_distrib, map_sum, ← nsmul_eq_mul, map_neg, map_nsmul, φκ] at s2
  have h3 : ∑ b, φ (-ν b) = φ e + ∑ i ∈ Finset.univ.filter ((fun z => φ e ≤ φ z) ∘ fun i => -μ i), φ (-μ i) := hs
  have h4 : ∑ b, φ (-ν b) = ∑ b, φ (-μ (I b)) - N := by simpa [sub_eq_add_neg] using s2
  have h6 : (Finset.univ : Finset (Fin (m + 1))).card = (Finset.univ.filter ((fun z => φ e ≤ φ z) ∘ fun i => -μ i)).card + 1 + 1 := hc
  rw [Finset.card_univ, Fintype.card_fin] at h6
  exact false_of_high_weight_set_count (fun i => φ (-μ i)) (φ e) N I hI h0 (by simp [μ0]) E0 (Nat.cast_nonneg N) (Finset.univ.filter ((fun z => φ e ≤ φ z) ∘ fun i => -μ i))
    (fun i => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩) (by omega) (by linarith)
open scoped Classical in
theorem sumOfExponents_of_hypotheses (fs : StablePieceAtOne) (gd : DoubleWeightGoodPoint) (mg : GaugeMinorsStatement) (hl : ProPGrothendieck.VirtuallySolubleAction.LogarithmsOnPolynomialFunctions) (cg : P.CompactAutomorphismGroups) (ba : P.GradedBasesMoments) (l2 : P.L2) (i : P.InnerMapsOnPlane) : MovingWeightPlaneStatement := by
  have key := powerSeriesEmbedding_key hl ba l2 i
  unfold P.ForallWeightPlanes VirtuallySolubleAction.ForAllGroupRingPairs at key
  intro p _ Y G s q U mo ju hk sm hm nr fl cr φ κ q0 gc ev φκ k t x a k0 he mo1 tq cm
  have κ0 : κ ≠ 0 := fun h => by rw [h, map_zero] at φκ; exact zero_ne_one φκ
  obtain ⟨m, c, ν, B', A, W, ci, c0, tr, mom, hν, hc⟩ := fs p Y G s q U mo ju hk sm hm nr fl cr φ κ q0 gc ev φκ k t x a _ k0 he mo1 tq rfl
  obtain ⟨ψ, hψ, ψ1, xs, r, b, μ, B, sb, b0, tb, mo2⟩ := gd p Y G s q U mo ju hk sm hm nr fl cr t κ x a κ0 tq
  obtain ⟨-, -, c2⟩ := cg p Y
  obtain ⟨Γ, g1, g2, g3, g4, -⟩ := ((c2 G mo.1).2.1 fun k h => Subgroup.subset_closure (hk k h).1).2 s nr sm
  have ag := ((c2 Γ g1).2.1 (g4.trans inf_le_left)).1
  obtain ⟨pn, -, -, τ, -, -, -, -, -, -, τ1, -⟩ := tq
  have su : ∀ k ∈ (Finsupp.single s (1 : ℂ_[p])).support ∪ (Finsupp.single t (1 : ℂ_[p])).support, k ∈ Γ := fun k h => (Finset.mem_union.1 h).elim
    (fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ g3) fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ g2 (τ1 ▸ (τ _).2)
  have lws : ∀ k : MulAut Y.Q, lw (Finsupp.single k (1 : ℂ_[p])) = lg k := fun k => funext fun f => by simp [lw]
  obtain ⟨μ0, Ω, _, _, j, j', u, jX, jj, inj, col, eq⟩ := ag _ key (.single s 1) (.single t 1) U su cr.1 κ (2 * κ) x a κ0 pn g1.1 ψ hψ ψ1 xs r b μ B sb b0 m c ν B' ci c0
    fun i => ⟨(hc i).1, by rw [lws]; exact (hc i).2.1, by rw [lws]; exact (hc i).2.2⟩
  have tr' : (j (C κ * X) • B'.map (mp j.toRingHom)).trace = C (.C ((κ * A) • j' X ^ 2)) := by
    have e1 : (B'.map (mp j.toRingHom)).trace = mp j.toRingHom B'.trace := by simp [Matrix.trace, map_sum]
    rw [Matrix.trace_smul, e1, tr, mp_c, jj, map_mul, map_mul, show j (C κ) = algebraMap _ Ω κ from j.commutes κ, show j (C A) = algebraMap _ Ω A from j.commutes A, Algebra.smul_def (κ * A), map_mul,
      Algebra.smul_def, PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply, ← map_mul, ← map_mul]
    refine congrArg C ?_
    rw [← map_mul]
    refine congrArg Polynomial.C ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul]
    ring
  obtain ⟨I, N, dt, sν⟩ := mg ℂ_[p] κ 0 (r + 1) κ0 Ω j' μ B (m + 1) ν (κ * A) _ u jX tb tr' inj eq
  refine false_of_moments_and_exponent_sum φ μ ν W _ κ I N (fun b b' h => by_contra fun n => dt (Matrix.det_zero_of_row_eq n (funext fun f => by simp [h]))) (by_contra fun n => dt (Matrix.det_eq_zero_of_column_eq_zero 0 fun b => col _ fun h => n ⟨b, h⟩)) μ0 ?_ φκ
    (fun f => by rw [← mo2, cm f ψ hψ]; exact mom f) hν sν
  rw [he, show ((k : ℂ_[p]) + 2) * κ = (k + 2) • κ by rw [nsmul_eq_mul]; push_cast; ring, map_nsmul, φκ]
  simp
  positivity
end ProPGrothendieck.SO.A.U
