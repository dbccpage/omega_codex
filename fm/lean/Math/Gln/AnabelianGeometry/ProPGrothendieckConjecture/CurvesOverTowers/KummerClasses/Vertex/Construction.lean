import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.SecondOrderExpansion

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t b : X.Ω} {J : Subgroup X.Au} {V W : X.ValuationRings} {ρ : Qb p} {A : CurveWithCusps X} {B : Set (Qb p)}
theorem lt_one_of_mul_prime_le_one {a : ℝ} (h : a * p ≤ 1) : a < 1 := by nlinarith [one_lt_prime_real₃ (p := p)]
theorem exists_pow_sub_one_eq_mul (hp : p ≠ 2) {n : ℕ} (n0 : n ≠ 0) {x : Qb p} (h : ‖x - 1‖ * p ≤ 1 ∨ ¬ p ∣ n ∧ ‖x - 1‖ < 1) : ∃ L, ‖L - 1‖ < 1 ∧ x ^ n - 1 = n * (L * (x - 1)) :=
  ⟨_, sl_L hp n0 h, by rw [← mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 n0), geom_sum_mul]⟩
theorem norm_sub_one_sub_mul_lt_of_pow (hp : p ≠ 2) {n : ℕ} (n0 : n ≠ 0) {x κ T : Qb p} (h : ‖x - 1‖ * p ≤ 1) (κ0 : κ ≠ 0) (t : ‖T‖ ≤ 1) (k : ‖x ^ n - 1 - n * κ * T‖ < ‖n * κ‖) : ‖x - 1 - κ * T‖ < ‖κ‖ := by
  obtain ⟨L, l, e⟩ := exists_pow_sub_one_eq_mul hp n0 (.inl h)
  rw [e, mul_assoc, ← mul_sub, norm_mul, norm_mul] at k
  have k := lt_of_mul_lt_mul_left k (norm_nonneg _)
  have a := norm_add_le_of_norm_le_ultrametric₂ k.le (y := T * κ) (norm_mul_le_of_norm_le_one t)
  rw [mul_comm T, sub_add_cancel, norm_mul, norm_eq_one_of_norm_sub_one_lt₂ l, one_mul] at a
  refine (congrArg norm (by ring)).trans_lt (ultrametric_norm_sub_lt₂ k (y := (L - 1) * (x - 1)) ((norm_mul _ _).trans_lt ?_))
  exact (mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 κ0) l)
theorem root_splits_covering_sheet (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ J)) (h : IsSheetOverDisc X t ∅ J V ρ b) {w : X.Ω} {n : ℕ} (n0 : n ≠ 0) (fj : ∀ s ∈ J, s (w ^ n) = w ^ n) (o : X.ev V w = 1)
    (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, w ∈ W ∧ (‖X.ev W w ^ n - 1‖ * p ≤ ‖(n : Qb p)‖ ∨ ¬ p ∣ n ∧ ‖X.ev W w ^ n - 1‖ < 1)) : AutomorphismCondition X (· ∈ J ⊓ X.PointwiseFixingSubgroup {w}) ∧
    ∃ b', IsSheetOverDisc X t ∅ (J ⊓ X.PointwiseFixingSubgroup {w} : Subgroup _) V ρ b' ∧ ∀ W, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ (‖X.ev W w - 1‖ * p ≤ 1 ∨ ¬ p ∣ n ∧ ‖X.ev W w - 1‖ < 1) := by
  have nn : 0 < ‖(n : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 n0)
  obtain ⟨b', s, i⟩ := sl_holds p X hp J ⟨t, b, w ^ n, V, ρ⟩ ht le g h fj w n n0 rfl o fun W k => ⟨pow_mem (m W k).1 n, (place_ev_pow k.1.1 (m W k).1 n).symm ▸ (m W k).2⟩
  obtain ⟨S, fi, hS⟩ := g
  refine ⟨⟨insert w S, fi.insert w, fun s k => ⟨hS s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ (Set.subset_insert _ _)) k), Fx_le_Fx_of_subset (by simp) k⟩⟩, b', ?_, fun W => (i W).trans (and_congr_right fun k => ?_)⟩
  · rwa [show ((J ⊓ X.PointwiseFixingSubgroup {w} : Subgroup _) : Set X.Au) = {s ∈ J | s w = w} from Set.ext fun s => and_congr_right fun _ => mem_Fx_singleton_iff]
  dsimp only
  rw [place_ev_pow k.1.1 (m W k).1]
  refine ⟨fun g => (m W k).2.imp (fun a => le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) nn) fun a => ⟨a.1, by rw [sl_n1 a.1, mul_one] at g; exact g.trans_lt a.2⟩, fun g => ?_⟩
  obtain ⟨L, l, e⟩ := exists_pow_sub_one_eq_mul hp n0 g
  rw [e, norm_mul, norm_mul, norm_eq_one_of_norm_sub_one_lt₂ l, one_mul, mul_comm]
theorem Sh_recenter (h : IsSheetOverDisc X t B J V ρ b) {U : X.ValuationRings} (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) {r : Qb p} (r0 : r ≠ 0) (l : ‖r‖ ≤ ‖ρ‖) : IsSheetOverDisc X t B J U r b ∧ ∀ W, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t U r b ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ ‖(X.ev W t - X.ev U t) / r‖ ≤ 1 := by
  have c : closedBall (X.ev U t) ‖r‖ ⊆ closedBall (X.ev V t) ‖ρ‖ := fun z m => (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le (m.trans l) u.1.2.2)
  have s : PadicSimpsonCocycles.SheetPlacesOverDisc X t U r b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := fun W w => ⟨PP_mono c w.1, w.2⟩
  refine ⟨⟨r0, ⟨⟨u.1.1, u.1.2.1, mem_closedBall_self (norm_nonneg _)⟩, u.2⟩, h.2.2.1, fun z m => ?_, fun g k W w w' => h.2.2.2.2 g k W (s w) (s w')⟩, fun W => ?_⟩
  · obtain ⟨a, ⟨W, w, e⟩, c⟩ := h.2.2.2.1 z (c m)
    exact ⟨a, ⟨W, ⟨⟨w.1.1, w.1.2.1, e ▸ m⟩, w.2⟩, e⟩, c⟩
  · rw [norm_div, div_le_one (norm_pos_iff.2 r0), ← mem_closedBall_iff_norm]
    exact ⟨fun w => ⟨s w, w.1.2.2⟩, fun w => ⟨⟨w.1.1.1, w.1.1.2.1, w.2⟩, w.1.2⟩⟩
theorem ev_smul_place_eq_res {g : X.Au} (gt : g t = t) (v : IsPlaceTrivialOnConstants ℚ_[p] W) (m : t ∈ W) : t ∈ g • W ∧ X.ev (g • W) t = X.res g (X.ev W t) := ⟨gt ▸ apply_mem_smul_valuationSubring_iff.2 m, by rw [← ev_smul_apply_eq_res_ev v g m, gt]⟩
theorem smul_mem_Sp (h : A.IsDiscSheet₂ t V ρ b) {g : X.Au} (gt : g t = t) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : g • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ (g b) := by
  have e := ev_smul_place_eq_res gt w.1.1 w.1.2.1
  refine ⟨⟨Pl_smul_valuationSubring w.1.1 g, e.1, ?_⟩, ?_⟩
  · have := w.1.2.2
    rw [h.2.2.1, mem_closedBall_zero_iff] at this ⊢
    rwa [e.2, norm_padicAbsGaloisGroup_apply]
  · rw [ev_smul_apply_eq_res_ev w.1.1 g (s0_val h.2.2.2.1 W w.1).1, ← map_one (X.res g), ← map_sub, norm_padicAbsGaloisGroup_apply]; exact w.2
theorem mul_smul_mem_Sp_iff (hp : p ≠ 2) (h : A.IsDiscSheet₂ t V ρ b) {s g : X.Au} (j : s ∈ A.J) (gt : g t = t) (gV : g • V = V) (n : ∀ s, g * s * g⁻¹ ∈ A.J ↔ s ∈ A.J) : (s * g) • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := by
  have a {s W} (j : s ∈ A.J) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : s • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := h.2.2.2.1.2.2.1 s j ▸ smul_mem_Sp h (mem_Fx_singleton_iff.1 (h.2.1 j)) w
  have j1 s (k : s ∈ A.J) := (n s).2 k
  have j2 s (k : s ∈ A.J) : g⁻¹ * s * g ∈ A.J := (n _).1 (by simpa [mul_assoc])
  have gt' : g⁻¹ t = t := (congrArg g.symm gt).symm.trans (g.symm_apply_apply t)
  rw [mul_smul]
  refine ⟨fun w => ?_, fun w => a j (s0_sub hp h.1 (sh_map_of_normalises h.2.2.2.1 gt gV j1 j2) h.2.2.2.1 (smul_mem_Sp h gt w))⟩
  simpa using s0_sub hp h.1 (sh_map_of_normalises h.2.2.2.1 gt' (inv_smul_eq_iff.2 gV.symm) j2 j1) h.2.2.2.1 (smul_mem_Sp h gt' (a (inv_mem j) w))
theorem ev_radical_ratio_eq_one {y τ F : X.Ω} {N k : ℕ} (N0 : N ≠ 0) (t0 : t ≠ 0) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (e : y ^ N = t ^ k * F) (e' : τ ^ N = t) (m : F ∈ V) (o : X.ev V F = 1) {g : X.Au} (gτ : g τ = τ) (gV : g • V = V)
    (f : ∀ μ, μ ^ N = 1 → X.res g μ = μ) : X.ev V (g y / y) = 1 ∧ (g y / y) ^ N = g F / F := by
  have τ0 : τ ≠ 0 := fun z => t0 (by rw [← e', z, zero_pow N0])
  have w : (y / τ ^ k) ^ N = F := by rw [div_pow, pow_right_comm, e, e', mul_div_cancel_left₀ _ (pow_ne_zero _ t0)]
  have wm : y / τ ^ k ∈ V := mem_place_of_pow_mem N0 (w ▸ m)
  have u : X.ev V (y / τ ^ k) ^ N = 1 := by rw [← place_ev_pow v wm, w, o]
  have u0 : X.ev V (y / τ ^ k) ≠ 0 := fun z => by simp [z, N0] at u
  have a := ev_smul_apply_eq_res_ev v g wm
  have q : g y / y = g (y / τ ^ k) / (y / τ ^ k) := by rw [map_div₀, map_pow, gτ, div_div_div_cancel_right₀ (pow_ne_zero _ τ0)]
  rw [gV, f _ u] at a
  exact ⟨by rw [q, (div_mem_and_ev_div v (gV ▸ apply_mem_smul_valuationSubring_iff.2 wm) wm u0).2, a, div_self u0], by rw [q, div_pow, ← map_pow, w]⟩
theorem isPrimitiveRoot_zeta_one (X : ClosedCurveField p) : IsPrimitiveRoot (X.ζ 1) p ∧ (X.ζ 1 - 1 + 1) ^ p = 1 ∧ X.ζ 1 - 1 ≠ 0 :=
  have a : IsPrimitiveRoot (X.ζ 1) p := by simpa using (X.ep 1).1
  ⟨a, by rw [sub_add_cancel, a.pow_eq_one], sub_ne_zero.2 (a.ne_one (Fact.out : p.Prime).one_lt)⟩
theorem ev_sub_one_div_const (v : IsPlaceTrivialOnConstants ℚ_[p] W) {x : X.Ω} (m : x ∈ W) {π : Qb p} (n : π ≠ 0) : (x - 1) / X.c π ∈ W ∧ X.ev W ((x - 1) / X.c π) = (X.ev W x - 1) / π := by
  have := div_mem_and_ev_div v (sub_mem m (one_mem _)) (c_mem_valuationSubring v π) (by rwa [placeValue_const v])
  rwa [placeValue_const v, place_ev_sub v m (one_mem _), placeValue_one v] at this
theorem exists_vertex_sheet_norm_bounds (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hJ : A.J ≤ X.PointwiseFixingSubgroup {t}) (h : IsSheetOverDisc X t ∅ A.J V ρ b) {x w : X.Ω} {n n' : ℕ} (n0 : n ≠ 0) (d : p ∣ n) (d' : ¬ p ∣ n') (xo : X.ev V x = 1) (wo : X.ev V w = 1)
    (fj : ∀ s ∈ A.J, s ((x ^ p) ^ n) = (x ^ p) ^ n ∧ s (w ^ n') = w ^ n') (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∉ A.C ∧ x ∈ W ∧ w ∈ W ∧ ‖X.ev W w ^ n' - 1‖ < 1 ∧
      ‖(X.ev W x ^ p) ^ n - 1 - n * (X.ζ 1 - 1) ^ p * ((X.ev W t - X.ev V t) / ρ) ^ 2‖ < ‖n * (X.ζ 1 - 1) ^ p‖) {N : ℕ} {χ : X.Au → ZMod N}
    (c : ∀ s ∈ A.J, (p • χ s = 0 ↔ s w = w ∧ s (x ^ p) = x ^ p) ∧ (p • χ s = 0 → (χ s = 0 ↔ s x = x))) : ∃ b', IsArtinSchreierVertex A ⟨t, b', (x - 1) / X.c (X.ζ 1 - 1), V, ρ⟩ χ ∧
      ∀ W, (W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ ‖X.ev W w - 1‖ < 1 ∧ ‖X.ev W x ^ p - 1‖ * p ≤ 1) ∧ (W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' → ‖(X.ev W x - 1) / (X.ζ 1 - 1)‖ ≤ 1) := by
  obtain ⟨zp, z1, z0⟩ := isPrimitiveRoot_zeta_one X
  obtain ⟨a1, a2, a3, -⟩ := norm_root_of_unity_sub_one_bounds hp z1 z0
  have le := l1_le hJ
  have p0 := one_pos.trans (one_lt_prime_real₃ (p := p))
  have S1 W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : ‖((X.ev W t - X.ev V t) / ρ) ^ 2‖ ≤ 1 := (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (norm_ev_sub_div_le_one h k.1))
  obtain ⟨g1, b1, h1, i1⟩ := root_splits_covering_sheet hp ht le (l1_cs A).2 h (n := n') (fun z => d' (z ▸ dvd_zero p)) (fun s j => (fj s j).2) wo fun W k => ⟨(m W k).2.2.1, .inr ⟨d', (m W k).2.2.2.1⟩⟩
  obtain ⟨g2, b', h2, i2⟩ := root_splits_covering_sheet hp ht (inf_le_left.trans le) g1 h1 n0 (fun s j => (fj s j.1).1) (by rw [place_ev_pow h.2.1.1.1 (m V h.2.1).2.1, xo, one_pow]) fun W k => by
    have k := ((i1 W).1 k).1
    have := norm_add_le_of_norm_le_ultrametric₂ (m W k).2.2.2.2.le ((congrArg norm (mul_comm _ _)).trans_le (norm_mul_le_of_norm_le_one (S1 W k)))
    rw [sub_add_cancel, norm_mul, norm_pow, a3, ← place_ev_pow k.1.1 (m W k).2.1] at this
    refine ⟨pow_mem (m W k).2.1 _, .inl ((le_div_iff₀ p0).1 (this.trans ?_))⟩
    rw [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) a1.le
  have i W : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ ‖X.ev W w - 1‖ < 1 ∧ ‖X.ev W x ^ p - 1‖ * p ≤ 1 := by
    rw [i2, i1, and_assoc]
    refine and_congr_right fun k => and_congr ⟨fun a => a.elim lt_one_of_mul_prime_le_one (·.2), fun a => .inr ⟨d', a⟩⟩ ?_
    rw [place_ev_pow k.1.1 (m W k).2.1]
    exact or_iff_left fun a => a.1 d
  have y W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b') := ev_sub_one_div_const k.1.1 (m W ((i W).1 k).1).2.1 z0
  have as W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b') := have k' := (i W).1 k; artin_schreier_reduction_of_root hp z1 z0 (S1 W k'.1) (norm_pow (X.ζ 1 - 1) p ▸ norm_sub_one_sub_mul_lt_of_pow hp n0 k'.2.2 (pow_ne_zero p z0) (S1 W k'.1) (m W k'.1).2.2.2.2)
  have H s : s ∈ A.J ⊓ X.PointwiseFixingSubgroup {w} ⊓ X.PointwiseFixingSubgroup {x ^ p} ↔ s ∈ A.J ∧ p • χ s = 0 := by
    rw [Subgroup.mem_inf, Subgroup.mem_inf, and_assoc, mem_Fx_singleton_iff, mem_Fx_singleton_iff]
    exact and_congr_right fun j => (c s j).1.symm
  have fy s (j : s ∈ A.J) (e : s x = x) : s ((x - 1) / X.c (X.ζ 1 - 1)) = (x - 1) / X.c (X.ζ 1 - 1) := by rw [map_div₀, map_sub s, e, map_one, (mem_Fx_insert_Cs_iff.1 (le j)).2]
  refine ⟨b', ⟨ht, hJ, Set.ext H ▸ h2, fun W k => ⟨(m W ((i W).1 k).1).1, (y W k).1, (y W k).2 ▸ (as W k).2⟩, by_contra fun ne => ?_, fun s j a => ⟨fun e => fy s j (((c s j).2 a).1 e), fun e => ?_⟩⟩, fun W => ⟨i W, fun k => (as W k).1⟩⟩
  · have fx s (j : s ∈ A.J ⊓ X.PointwiseFixingSubgroup {w} ⊓ X.PointwiseFixingSubgroup {x ^ p}) := fy s j.1.1 (((c s j.1.1).2 ((H s).1 j).2).1 (by_contra fun q => ne ⟨s, j.1.1, ((H s).1 j).2, q⟩))
    have le2 := (inf_le_left (b := X.PointwiseFixingSubgroup {x ^ p})).trans ((inf_le_left (b := X.PointwiseFixingSubgroup {w})).trans le)
    have y0 : X.ev V ((x - 1) / X.c (X.ζ 1 - 1)) = 0 := by rw [(y V h2.2.1).2, xo, sub_self, zero_div]
    have as' W k := (y W k).2 ▸ as W k
    have y' W k := (y W k).1
    generalize (x - 1) / X.c (X.ζ 1 - 1) = Y at fx y0 as' y'
    have sz := norm_ev_le_mul_of_ev_centre_eq_zero hp ht le2 g2 h2 fx (M := 1) (fun W k => ⟨y' W k, (as' W k).1⟩) y0
    have ev W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b') : X.ev W (1 - Y) = 1 - X.ev W Y := by rw [place_ev_sub k.1.1 (one_mem _) (y' W k), placeValue_one k.1.1]
    obtain ⟨δ, δ1, u⟩ := exists_lt_one_norm_ev_sub_one_le_on_sheet hp ht le2 h2 (f := 1 - Y) (fun s j => by rw [map_sub, map_one, fx s j]) (fun W k => (valuation_eq_one_iff_mem_and_ev_ne_zero k.1.1).2 ⟨sub_mem (one_mem _) (y' W k), fun z => by
      have q1 := sz W k
      have q2 := (as' W k).2
      rw [← sub_eq_zero.1 ((ev W k).symm.trans z)] at q1 q2
      rw [one_pow, sub_self, zero_sub, norm_neg, norm_pow] at q2
      rw [norm_one, one_mul] at q1
      exact q2.not_ge (one_le_pow₀ q1)⟩) (by rw [ev V h2.2.1, y0, sub_zero])
    obtain ⟨W, k, e⟩ := exists_mem_sheet_ev_sub_div_eq h2 (z := 1) norm_one.le
    have q1 := (u W k).trans_lt δ1
    have q2 := (as' W k).2
    rw [ev W k, sub_sub_cancel_left, norm_neg] at q1
    rw [e, one_pow] at q2
    exact (norm_eq_one_of_norm_sub_one_lt₂ q2).not_lt (ultrametric_norm_sub_lt₂ ((norm_pow _ _).trans_lt (pow_lt_one₀ (norm_nonneg _) q1 (NeZero.ne p))) q1)
  · obtain ⟨μ, u, r⟩ := sl_mu (NeZero.ne p) (w := x) (fun z => by simp [z, place_ev_zero h.2.1.1.1] at xo) ((c s j).1.1 a).2
    obtain ⟨k, lt, ek⟩ := zp.eq_pow_of_pow_eq_one (ξ := μ⁻¹) (by rw [inv_pow, u, inv_one])
    have μ0 : μ ≠ 0 := fun z => by simp [z, NeZero.ne] at u
    refine ⟨k, fun q => e (((c s j).2 a).2 ?_), fun W w => ?_⟩
    · rw [Nat.eq_zero_of_dvd_of_lt q lt, pow_zero, eq_comm, inv_eq_one] at ek
      rw [r, ek, map_one, one_mul]
    have xm := (m W ((i W).1 w).1).2.1
    have v := Pl_smul_valuationSubring w.1.1 s
    have ex : x = X.c μ⁻¹ * s x := by rw [r, ← mul_assoc, ← map_mul, inv_mul_cancel₀ μ0, map_one, one_mul]
    have q := place_ev_c_mul v μ⁻¹ (apply_mem_smul_valuationSubring_iff.2 xm)
    rw [← ex, ev_smul_apply_of_fixes_c w.1.1 (mem_Fx_insert_Cs_iff.1 (le j)).2 xm, ← ek] at q
    dsimp only
    rw [(ev_sub_one_div_const v (ex ▸ mul_mem (c_mem_valuationSubring v _) (apply_mem_smul_valuationSubring_iff.2 xm)) z0).2, (y W w).2, q]
    have G1 : ‖∑ i ∈ Finset.range k, (X.ζ 1 ^ i - 1)‖ < 1 := (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => norm_pow_sub_one_le_of_lt_one a1 i).trans_lt a1
    have := ultrametric_norm_add_lt₃ G1 ((norm_mul_le_of_norm_le_one (as W w).1).trans_lt ((norm_pow_sub_one_le_of_lt_one a1 k).trans_lt a1))
    refine (congrArg norm ?_).trans_lt this
    rw [Finset.sum_sub_distrib, geom_sum_eq (sub_ne_zero.1 z0)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_one]
    field_simp
    ring
end ProPGrothendieck.CurvesOverTowers
