import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.ParameterChoice

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Set

variable {I : Index} {X : Primes} {L : MarkedPrimeParameters I X} {T : Theory I X}

namespace Poles
variable (D : Poles L) {ρ : Point D.Res} {t t' u u' ξ v v' θ : I.K}

theorem turn_le (γ t ξ) (lt : v < v') :
    (T.piece ((D.lat one_pos ρ).turn γ) t ξ v).map (.prodMap (.id _) (D.perm γ)) ≤ T.piece (D.lat one_pos ρ) t ξ v' :=
  T.map_piece_le' (D.maps_turn one_pos _ _ one_pos γ (by simp) (by simp)) ξ (by simp +contextual [Noise.map_le_iff, box_eq]) lt

theorem box_le_turn (short : ∀ q, (D.res q ρ).val.size ≤ L.m) (γ t ξ) (lt : 1 + D.step 1 < v) :
    T.gen.box (D.lat one_pos ρ).width t ≤ T.piece ((D.lat one_pos ρ).turn γ) t ξ v := by
  obtain ⟨x, l, l'⟩ := exists_between lt
  refine (T.eq_of_dim_le (T.piece_le ((D.lat one_pos ρ).turn γ) t ξ v) ((T.rk.mono (D.box_le_lat T _ short t ξ l)).trans ?_)).ge
  simpa using T.dim_piece_turn_le (D.lat one_pos ρ) 1 γ t ξ ξ l'

theorem graph_depth (short : ∀ q, (D.res q ρ).val.size ≤ L.m) (card : D.Q.card.val * L.P ≤ L.w) (small : D.step 1 ≤ 1) {p}
    (hp : p ∈ PrimeSet.window L.P) {α : Point (Pairs I X)}
    (vec : T.IsVector (D.lat one_pos ρ) p (some 1) t v (Hom.prodMap (.id _) (.inl _ _) α)) (hv : 0 ≤ v)
    (h₀ : (Pairs.z α).val.size ≤ t) (h₁ : ∀ σ, (Pairs.y σ α).val.size ≤ t) (γ ξ) {τ η δ : I.K} (hτ : 0 ≤ τ) (le : t + τ ≤ t')
    (hη : 0 < η) (lt : v + η / 2 < u' - 100⁻¹) (hδ : δ ≤ ξ + (η ^ 3 * L.P / (L.ℓ ^ 2 * L.w)).log) :
    (T.marking₂ p (some γ) δ).gap ((T.loc.β τ).map (Pairs.line (Pairs.z α).val fun σ => (Pairs.y (σ * γ⁻¹) α).val))
      (T.hat (D.graph T ρ t' ξ u')) ≤ η * τ := by
  have pℓ := L.ℓ_pos; have pw := L.w_pos; have pP := L.P_pos; have pp := p.log_pos
  have pC : (0 : I.K) ≤ T.const := Nat.cast_nonneg _
  have := vec.depth (σ := γ) (ξ := ξ) (δ := δ) (ε := η / (8 * (T.const + 1))) hτ le (half_pos hη) (by positivity)
    (le_trans (Noise.map_le_iff.2 fun x h => by
      simp only [Extension.total_width, box_prod, box_zero, ext_sub, sub_width, box_eq, Noise.mem_prod, Noise.mem_conj,
        mem_pi, Point.app_hom, Point.hom_int]
      exact ⟨smul_mem h (by simp at h₀ ⊢; linarith), fun σ => smul_mem h (by have := h₁ σ; simp at this ⊢; linarith), by simp⟩)
      (D.box_le_turn short γ t' ξ (by field_simp; linarith)))
    (hδ.trans <| by
      grw [D.logConductor_le _ _ _ card (by linarith [PrimeSet.log_le L.large_P hp]), add_sub_assoc,
        ← K.log_div (by positivity) (by positivity), ← PrimeSet.le_log L.large_P hp]
      refine add_le_add_right (K.log_le_log (by positivity) ?_) _
      have := L.large (1024 * (T.const + 1) ^ 2); push_cast at this
      field_simp; linarith)
  rw [Option.map_some, one_mul] at this
  refine le_trans (Rank.gap_mono _ ?_ (T.hat_map ?_)) ((Rank.gap_map_le _ _ _ (D.forget.comp (.prodMap (.id _) (D.perm γ)))).trans
    (this.trans (mul_le_mul_of_nonneg_right (by field_simp; linarith) hτ)))
  · rw [Noise.map_map]; exact (Noise.map_congr (by simp [Conj.ext_iff])).le
  · rw [← Noise.map_map]; exact Noise.map_mono (D.turn_le γ t' ξ lt)

end Poles

set_option maxHeartbeats 800000 in
theorem graphTheorem : GraphTheorem := by
  intro I X T L S ε seesaw E lt most
  obtain ⟨D, ρ, x, sub, h⟩ := Poles.exists_chosen T seesaw E lt most
  have px := h.pos; have pP := L.P_pos; have pℓ := L.ℓ_pos; have pw := L.w_pos; have pn := X.card_pos I
  have large : x.Large := by simpa using h.slight.large_inv
  have x₁ := large.one_le
  have step : 200 * D.step 1 ≤ x⁻¹ := by grw [h.step_le]; field_simp; exact large.ofNat_le 200
  have θ₀ := h.slight.pos; have θ₁ := h.slight.lt_one
  have range {t} (k : t ∈ Ioc 0 (L.P / x⁻¹ ^ 2)) : t ∈ Ioc 0 (L.P * x ^ 2) := by simpa using k
  have cube {t} (k : t ∈ Ioc 0 (L.P / x⁻¹ ^ 2)) : t ∈ Icc 0 (L.P ^ 3) := ⟨k.1.le, (range k).2.trans <| by
    grw [(le_self_pow₀ x₁ (by simp)).trans h.pow_le]; linarith⟩
  refine ⟨{
    θ := x⁻¹, slight := h.slight, V := D.graph T ρ
    le_θ := by rw [inv_pow]; exact inv_anti₀ (by positivity) h.pow_le
    internal t u _ ξ k := Internal.isPlot (by unfold Poles.graph; fun_prop)
    le_prod t ξ u := (Noise.map_mono (T.piece_le ..)).trans (by simp +contextual [Noise.map_le_iff, Poles.box_eq])
    ht t := ⟨_, fun ξ u => (T.ht_piece_bound _ t ξ _).map _⟩
    smul_le ξ le lt := Noise.map_smul.ge.trans (Noise.map_mono (T.smul_piece_le _ ξ le (by linarith)))
    piece_le := D.piece_le_graph T
    vanishes _ a b c d e := D.graph_vanishes T h.short a b c d (by linarith)
    unique := fun {t u u'} ξ σ ht hu le => ?_
    total := fun {t} ht => ?_
    vector := ?_
    pole := fun {t σ} ht ne => ?_ }⟩
  · obtain ⟨split, η, hη, φ, rigid⟩ := h.splits one_pos ⟨le_rfl, x₁⟩ (range ht)
    refine (D.graph_unique T (g := (x ^ 11)⁻¹) split rigid h.bounds ⟨ht.1.le, (cube ht).2.trans (by simpa using L.pow_le_w 1 3)⟩ hu.1
      (by linarith [hu.2, (large.pow (n := 7) (by simp)).ofNat_le 2]) le (by linarith) (by positivity)
      (by field_simp; exact (large.pow (by simp)).ofNat_le 8) ξ σ).trans ?_
    have a := large.pow (n := 2) (by simp) (64 + 17 * Fintype.card X.G)
    push_cast at a
    grw [hη]; field_simp; linarith
  · obtain ⟨Y, hY, k⟩ := D.graph_total T px (h.splits px ⟨x₁, le_rfl⟩ (range ht)).1 ht.1.le
    refine ⟨Y, hY, fun j => ⟨(k j).1.trans ?_, by simpa using (k j).2⟩⟩
    field_simp; linarith [(large.pow (n := 3) (by simp)).ofNat_le 10000]
  · have many := PrimeSet.not_isSparsePrimeSet_window ((div_lt_one pP).1 L.slight_logU_div.lt_one).le
    filter_upwards [Family.ae_mem _, PrimeSet.ae_notMem _ many L.few, PrimeSet.ae_notMem _ many D.few]
      with p hp n₁ n₂ split t u s₀ s₁ Z l₀ l₁ hu box pos level
    rw [PrimeSet.mem_family] at hp
    obtain ⟨α, ne, holds, vec⟩ := T.exists_vector (g := .prodMap (.id _) (.inl _ _)) (t := t) (u := u - 100⁻¹ + x⁻¹ / 4)
      (u' := u - 100⁻¹ + x⁻¹ / 3) (w := (Widths.const _ s₀).prod (Conj.widths X s₁)) (γ := some 1)
      (D.free one_pos ρ.hom 0 (split.mono fun _ => X.good_of_split) n₁ n₂ (fun e => D.p₁_notMem (e ▸ hp)) (.inr split))
      (by linarith) (by simpa using box) 0 (fun ξ hξ σ hσ => Noise.map_le_iff.2 fun y k => by
        obtain rfl : σ = 1 := by simpa using hσ
        obtain ⟨z, y, rfl⟩ := exists_couple y
        obtain ⟨_, k⟩ := (D.mem_graph T).1 (level ξ ⟨hξ.1, by linarith [hξ.2, PrimeSet.log_le L.large_P hp]⟩ k)
        simpa using D.drop_total T _ _ _ (v' := u - 100⁻¹ + x⁻¹ / 4) (by linarith) k) pos
    have nz : (Pairs.z α).val ≠ 0 ∨ (fun σ => (Pairs.y σ α).val) ≠ 0 := by
      contrapose! ne
      exact prod_ext (by simpa using ne.1) (Conj.ext fun σ => by simpa using congrFun ne.2 σ)
    have z₀ (k : (Pairs.z α).val ≠ 0) : (Pairs.z α).val.size ≤ s₀ := holds.fst.size_le (.inl (by simpa using k))
    have z₁ σ (k : (Pairs.y σ α).val ≠ 0) : (Pairs.y σ α).val.size ≤ s₁ := by
      simpa using (Conj.holds_get holds.snd σ).size_le (.inl (by simpa using k))
    have pt : 0 ≤ t := nz.elim (fun k => (Index.Z.size_nonneg _).trans ((z₀ k).trans l₀)) fun k =>
      let ⟨σ, k⟩ := Function.ne_iff.1 k; (Index.Z.size_nonneg _).trans ((z₁ σ k).trans l₁)
    have size {A N : I.Z} {s} (k : A ≠ 0 → A.size ≤ s) (le : s ≤ t) : (N * A).size ≤ t + N.size := by
      have : A.size ≤ t := (eq_or_ne A 0).elim (by rintro rfl; simpa) fun e => (k e).trans le
      linarith [N.size_mul_le A]
    refine ⟨_, _, nz, z₀, z₁, fun γ ξ N τ t' u' η δ hτ le _ hu' hη hδ => le_trans (Rank.gap_mono _ ?_ le_rfl)
      (D.graph_depth (α := N • α) h.short h.card_le (by linarith) hp (Hom.app_smul .. ▸ vec.smul le_rfl) (by linarith)
        (by simpa using size z₀ l₀) (fun σ => by simpa using size (z₁ σ) l₁) γ ξ hτ le hη.1 (by linarith [hη.2]) hδ)⟩
    rw [Noise.smul_def, Noise.map_map]
    exact (Noise.map_congr (by simp [Conj.ext_iff, mul_smul])).le
  · obtain ⟨q, hq, le⟩ := D.graph_pole T h.short (h.splits one_pos ⟨le_rfl, x₁⟩ (range ht)).1 (cube ht) ne
      (Δ := L.P ^ 3 / (L.ℓ * L.w)) (by positivity) (le_trans (by gcongr; nlinarith [L.large_ℓ.one_le]) h.le_step) (by linarith)
      (fun q => ((D.res q ρ).val.gcd (q.ofSize L.m)).size / L.P ^ 3) (by fun_prop)
    replace le := le.trans (c := x⁻¹) <| by
      have a := large.mul_pow_le (200 * (100 + Fintype.card X.G)) (m := 0) (n := 5) (by simp)
      have b := large.mul_pow_le 2 (m := 4) (n := 5) (by simp)
      push_cast at a b
      grw [Family.mean_div _ _, h.gcd, ← mul_div_assoc, ← h.le_card]
      field_simp; linarith
    obtain ⟨a, b, e, -⟩ := Index.Z.bezout (D.res q ρ).val (q.ofSize L.m)
    refine ⟨q, sub q hq, q.ofSize L.m, (D.res q ρ).val, _, L.size_m q, (q.isPow_pow _).dvd_of_size_lt (q.isPow_ofSize _) ?_,
      ne_zero_of_dvd_ne_zero (q.ofSize_ne_zero _) (Index.Z.gcd_dvd_right ..),
      (div_le_iff₀ (by positivity)).1 (le_of_add_le_of_nonneg_right le (Rank.gap_nonneg ..)), Ideal.mem_span_pair.2 ⟨a, b, e⟩,
      le_of_add_le_of_nonneg_left le (div_nonneg (Index.Z.size_nonneg _) (by positivity))⟩
    grw [L.size_m, q.size_pow (by positivity), PrimeSet.log_le L.large_P (D.subset q hq), MarkedPrimeParameters.m]
    nlinarith [L.large_P.one_le, pow_pos pP 2]

end FiniteCoverTheory.DivisibilityMarkings
