import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Topology Polynomial IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem tendsto_norm_add_mul_inv {K : Type} [NormedField K] {s t : ℕ → K} {a b : K} (h : Tendsto (fun n => ‖s n - a‖) atTop (𝓝 0)) (g : Tendsto (fun n => ‖t n - b‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖s n + t n - (a + b)‖) atTop (𝓝 0) ∧ Tendsto (fun n => ‖s n * t n - a * b‖) atTop (𝓝 0) ∧
      (a ≠ 0 → Tendsto (fun n => ‖(s n)⁻¹ - a⁻¹‖) atTop (𝓝 0)) ∧ Tendsto (fun n => ‖s n‖) atTop (𝓝 ‖a‖) := by
  simp only [← tendsto_iff_norm_sub_tendsto_zero] at *
  exact ⟨h.add g, h.mul g, h.inv₀, h.norm⟩
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {v v' : AbsoluteValue F ℝ} {D : Derivation k F F} {s t : ℕ → F} {a b X Z β γ : F}
variable (v s a) in
def daT : Prop := Tendsto (fun n => v (s n - a)) atTop (𝓝 0)
theorem abvTendsto_add_mul_inv (h : daT v s a) (g : daT v t b) : daT v (fun n => s n + t n) (a + b) ∧ daT v (fun n => s n * t n) (a * b) ∧
    (a ≠ 0 → daT v (fun n => (s n)⁻¹) a⁻¹) ∧ Tendsto (fun n => v (s n)) atTop (𝓝 (v a)) := @tendsto_norm_add_mul_inv F v.toNormedField s t a b h g
theorem abvTendsto_const : daT v (fun _ => a) a := by simp [daT]
variable (X β γ) in
def quadraticFixedPointIteration : ℕ → F
  | 0 => 0
  | n + 1 => X ^ 2 * (1 + β * quadraticFixedPointIteration n + γ * quadraticFixedPointIteration n ^ 2)
theorem daT_iteration_and_derivation (hv : IsNonarchimedean v) (b0 : D β = 0) (c0 : D γ = 0) (b1 : v β < 1) (c1 : v γ < 1) (x1 : v X ≤ 1) (z1 : v Z ≤ 1)
    (e : Z = X ^ 2 * (1 + β * Z + γ * Z ^ 2)) : daT v (quadraticFixedPointIteration X β γ) Z ∧ daT v (fun n => D (quadraticFixedPointIteration X β γ n)) (D Z) := by
  obtain ⟨r, r1, rb, rc⟩ : ∃ r < 1, v β ≤ r ∧ v γ ≤ r := ⟨_, max_lt b1 c1, le_max_left _ _, le_max_right _ _⟩
  have r0 := (v.nonneg _).trans rb
  have d0 := v.nonneg (D X)
  have ad : ∀ {a b : F} {t}, v a ≤ t → v b ≤ t → v (a + b) ≤ t := fun h g => (hv _ _).trans (max_le h g)
  have mu : ∀ {a b : F} {t u}, v a ≤ t → v b ≤ u → v (a * b) ≤ t * u := fun h g => by
    rw [map_mul]; exact mul_le_mul h g (v.nonneg _) ((v.nonneg _).trans h)
  let B : F → ℝ → Prop := fun a t => v a ≤ t ∧ v (D a) ≤ t * v (D X)
  have Ba : ∀ {a b t}, B a t → B b t → B (a + b) t := fun h g => ⟨ad h.1 g.1, by rw [map_add]; exact ad h.2 g.2⟩
  have Bm : ∀ {a b t u}, B a t → B b u → B (a * b) (t * u) := fun h g => ⟨mu h.1 g.1, by
    rw [D.leibniz]; exact ad ((mu h.1 g.2).trans_eq (by ring)) ((mu g.1 h.2).trans_eq (by ring))⟩
  have BX : B X 1 := ⟨x1, by simp⟩
  have Bb : B β (r * 1) := ⟨by simpa using rb, by simp [b0]; positivity⟩
  have Bc : B γ r := ⟨rc, by simp [c0]; positivity⟩
  have BZ : B Z 1 := ⟨z1, not_lt.1 fun o => by
    have h : D Z = (X + X) * (1 + β * Z + γ * (Z * Z)) * D X + X * X * (β + γ * (Z + Z)) * D Z := by
      conv_lhs => rw [e]
      simp only [D.leibniz, D.leibniz_pow, map_add, b0, c0, D.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
    have h1 := mu (mu (ad x1 x1) (ad (ad v.map_one.le ((mu b1.le z1).trans_eq (mul_one _))) ((mu c1.le (mu z1 z1)).trans_eq (by ring)))) (le_refl (v (D X)))
    have h2 := mu (mu (mu x1 x1) (ad Bb.1 (mu rc (ad z1 z1)))) (le_refl (v (D Z)))
    have h3 := hv ((X + X) * (1 + β * Z + γ * (Z * Z)) * D X) (X * X * (β + γ * (Z + Z)) * D Z)
    rw [← h] at h3
    exact lt_irrefl _ (h3.trans_lt (max_lt (by linarith) (by nlinarith)))⟩
  have H : ∀ n, B (quadraticFixedPointIteration X β γ n - Z) (r ^ n) := fun n => by
    induction n with
    | zero => simpa [quadraticFixedPointIteration, B] using BZ
    | succ n ih =>
      have q : r ^ n ≤ 1 := pow_le_one₀ r0 r1.le
      have := Bm ih (Bm (Bm BX BX) (Ba Bb (Bm Bc (Ba (Ba ⟨ih.1.trans q, ih.2.trans (by gcongr)⟩ BZ) BZ))))
      convert this using 1
      · rw [quadraticFixedPointIteration]; linear_combination (-1 : F) * e
      · ring
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1
  refine ⟨squeeze_zero (fun _ => v.nonneg _) (fun n => (H n).1) l, squeeze_zero (fun _ => v.nonneg _) (fun n => ?_) (by simpa using l.mul_const (v (D X)))⟩
  simpa using (H n).2
theorem exists_approx_seq_in_adjoin {N : Type} [Field N] [Algebra N F] {z : ℕ → F} (m : ∀ n, z n ∈ N⟮X⟯) (h : daT v z Z) (h' : daT v' z Z) (g : daT v (fun n => D (z n)) (D Z))
    (ha : a ∈ N⟮X, Z⟯) : ∃ s : ℕ → F, (∀ n, s n ∈ N⟮X⟯) ∧ daT v s a ∧ daT v' s a ∧ daT v (fun n => D (s n)) (D a) := by
  induction ha using adjoin_induction with
  | mem y o =>
    rcases o with rfl | rfl
    exacts [⟨_, fun _ => mem_adjoin_simple_self _ _, abvTendsto_const, abvTendsto_const, abvTendsto_const⟩, ⟨z, m, h, h', g⟩]
  | algebraMap c => exact ⟨_, fun _ => IntermediateField.algebraMap_mem _ c, abvTendsto_const, abvTendsto_const, abvTendsto_const⟩
  | add _ _ _ _ a b =>
    obtain ⟨s, a0, a1, a2, a3⟩ := a
    obtain ⟨t, b0, b1, b2, b3⟩ := b
    exact ⟨_, fun n => add_mem (a0 n) (b0 n), (abvTendsto_add_mul_inv a1 b1).1, (abvTendsto_add_mul_inv a2 b2).1, by simpa only [map_add] using (abvTendsto_add_mul_inv a3 b3).1⟩
  | inv y _ a =>
    by_cases y0 : y = 0
    · exact ⟨_, fun _ => by simp [y0], abvTendsto_const, abvTendsto_const, abvTendsto_const⟩
    obtain ⟨s, a0, a1, a2, a3⟩ := a
    have i := (abvTendsto_add_mul_inv a1 a1).2.2.1 y0
    refine ⟨_, fun n => inv_mem (a0 n), i, (abvTendsto_add_mul_inv a2 a2).2.2.1 y0, ?_⟩
    simpa only [D.leibniz_inv, smul_eq_mul, sq, neg_one_mul] using (abvTendsto_add_mul_inv (abvTendsto_add_mul_inv (abvTendsto_const (a := -1)) (abvTendsto_add_mul_inv i i).2.1).2.1 a3).2.1
  | mul _ _ _ _ a b =>
    obtain ⟨s, a0, a1, a2, a3⟩ := a
    obtain ⟨t, b0, b1, b2, b3⟩ := b
    exact ⟨_, fun n => mul_mem (a0 n) (b0 n), (abvTendsto_add_mul_inv a1 b1).2.1, (abvTendsto_add_mul_inv a2 b2).2.1, by
      simpa only [D.leibniz, smul_eq_mul] using (abvTendsto_add_mul_inv (abvTendsto_add_mul_inv a1 b3).2.1 (abvTendsto_add_mul_inv b1 a3).2.1).1⟩
theorem adjoin_simple_induction_linear_factors₂ [IsAlgClosed k] (P : F → Prop) (c : ∀ c, P (algebraMap k F c)) (l : ∀ c, P (X - algebraMap k F c)) (m : ∀ a b, P a → P b → P (a * b))
    (i : ∀ a, P a → P a⁻¹) (ha : a ∈ k⟮X⟯) : P a := by
  have H : ∀ g : k[X], P (aeval X g) := fun g => by
    refine Submonoid.closure_induction (motive := fun g _ => P (aeval X g)) ?_ (by simpa using c 1) (fun a b _ _ h g => by simpa using m _ _ h g) (IsAlgClosed.splits g)
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · simpa using c a
    · simpa using l (-a)
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k _).1 ha
  rw [div_eq_mul_inv]; exact m _ _ (H r) (i _ (H s))
theorem cubic_coordinates_derivation_identities [CharZero F] {x y w B C : F} (w1 : D w = 0) (b1 : D B = 0) (c1 : D C = 0) (w0 : w ≠ 0) (x0 : x ≠ 0) (y0 : y ≠ 0) (d0 : D x ≠ 0) (h : w * X = -x / y)
    (e : y ^ 2 = x ^ 3 + B * x ^ 2 + C * x) (z : Z = (w ^ 2 * x)⁻¹) : Z = X ^ 2 * (1 + B * w ^ 2 * Z + C * w ^ 4 * Z ^ 2) ∧ D y = (3 * x ^ 2 + 2 * B * x + C) * D x / (2 * y) ∧
      w * D X * (2 * y) / D x - 1 = -(X * X * (B * w ^ 2 + C * w ^ 4 * (Z + Z))) := by
  have e1 := congrArg D e
  have h1 := congrArg D h
  simp only [D.leibniz, D.leibniz_pow, D.leibniz_div, map_add, map_neg, w1, b1, c1, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero] at e1 h1
  have e2 : D y = (3 * x ^ 2 + 2 * B * x + C) * D x / (2 * y) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero y0)]; push_cast at e1; linear_combination e1
  rw [h1, e2]
  obtain rfl : X = -x / y / w := by rw [← h]; field_simp
  obtain rfl : C = (y ^ 2 - x ^ 3 - B * x ^ 2) / x := by rw [e]; field_simp; ring
  subst z
  refine ⟨?_, rfl, ?_⟩ <;> field_simp <;> ring
theorem quadraticFixedPointIteration_mem {M : IntermediateField k F} (h : X ∈ M) (b : β ∈ M) (c : γ ∈ M) (j : ℕ) : quadraticFixedPointIteration X β γ j ∈ M := by
  induction j with
  | zero => exact zero_mem _
  | succ j ih => exact mul_mem (pow_mem h _) (add_mem (add_mem (one_mem _) (mul_mem b ih)) (mul_mem c (pow_mem ih _)))
theorem algebraMap_pair_mem_intermediateField [DecidableEq k] {N : Subfield k} {b c : k} (h : (({b, c} : Finset k) : Set k) ⊆ N) {M : IntermediateField N F} : algebraMap k F b ∈ M ∧ algebraMap k F c ∈ M :=
  ⟨M.algebraMap_mem ⟨b, h (by simp)⟩, M.algebraMap_mem ⟨c, h (by simp)⟩⟩
theorem mem_adjoin_of_mem_subfield_adjoin {N : Subfield k} (h : a ∈ N⟮X⟯) : a ∈ k⟮X⟯ := by
  have : N⟮X⟯ ≤ k⟮X⟯.restrictScalars N := adjoin_simple_le_iff.2 ((mem_restrictScalars N).2 (mem_adjoin_simple_self k X))
  exact (mem_restrictScalars N).1 (this h)
theorem pair_mem_adjoin_pair (a b : F) : a ∈ k⟮a, b⟯ ∧ b ∈ k⟮a, b⟯ := ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
theorem adjoin_pair_eq_of_change_of_coordinates {x y w : F} {c : k} (hw : w = algebraMap k F c) (w0 : w ≠ 0) (x0 : x ≠ 0) (y0 : y ≠ 0) (h : w * X = -x / y) (z : Z = (w ^ 2 * x)⁻¹) : k⟮x, y⟯ = k⟮X, Z⟯ := by
  have wm : ∀ M : IntermediateField k F, w ∈ M := fun M => hw ▸ M.algebraMap_mem c
  have xm : x ∈ k⟮X, Z⟯ := by
    rw [show x = (w ^ 2 * Z)⁻¹ by rw [z]; field_simp]
    exact inv_mem (mul_mem (pow_mem (wm _) 2) (pair_mem_adjoin_pair X Z).2)
  refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset xm ?_)) (adjoin_le_iff.2 (Set.pair_subset ?_ ?_))
  · rw [show y = -x / (w * X) by rw [h]; field_simp]
    exact div_mem (neg_mem xm) (mul_mem (wm _) (pair_mem_adjoin_pair X Z).1)
  · rw [show X = -x / y / w by rw [← h]; field_simp]
    exact div_mem (div_mem (neg_mem (pair_mem_adjoin_pair x y).1) (pair_mem_adjoin_pair x y).2) (wm _)
  · rw [z]
    exact inv_mem (mul_mem (pow_mem (wm _) 2) (pair_mem_adjoin_pair x y).1)
theorem derivation_mem_adjoin_pair_of_cubic {x y : F} {B C : k} (e : D y = (3 * x ^ 2 + 2 * algebraMap k F B * x + algebraMap k F C) * D x / (2 * y)) (dx : D x ∈ k⟮x, y⟯) (m : a ∈ k⟮x, y⟯) : D a ∈ k⟮x, y⟯ := by
  have dy : D y ∈ k⟮x, y⟯ := by
    have := (pair_mem_adjoin_pair (k := k) x y).1
    rw [e]
    exact div_mem (mul_mem (add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem this _)) (mul_mem (mul_mem (ofNat_mem _ 2) (IntermediateField.algebraMap_mem _ _)) this))
      (IntermediateField.algebraMap_mem _ _)) dx) (mul_mem (ofNat_mem _ 2) (pair_mem_adjoin_pair x y).2)
  induction m using adjoin_induction with
  | mem u o => rcases o with rfl | rfl <;> assumption
  | algebraMap c => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | inv _ c a => rw [D.leibniz_inv]; exact mul_mem (neg_mem (pow_mem (inv_mem c) _)) a
  | mul _ _ c d a b => rw [D.leibniz]; exact add_mem (mul_mem c b) (mul_mem d a)
theorem abv_deriv_le_abv_mul_abv_deriv [IsAlgClosed k] (hv : IsNonarchimedean v) (hG : ∀ c, 1 ≤ v (X - algebraMap k F c)) (m : a ∈ k⟮X⟯) : v (D a) ≤ v a * v (D X) := by
  refine adjoin_simple_induction_linear_factors₂ (fun a => v (D a) ≤ v a * v (D X)) (fun c => by simp; positivity) (fun c => ?_) (fun a b h g => ?_) (fun a h => ?_) m
  · simpa using le_mul_of_one_le_left (v.nonneg _) (hG c)
  · rw [D.leibniz]
    refine (hv _ _).trans (max_le ?_ ?_) <;> simp only [smul_eq_mul, map_mul] <;> nlinarith [v.nonneg a, v.nonneg b]
  · by_cases a0 : a = 0
    · simp [a0]
    have := v.pos a0
    rw [D.leibniz_inv, smul_eq_mul, map_mul, v.map_neg, map_pow, map_inv₀]
    calc _ ≤ (v a)⁻¹ ^ 2 * (v a * v (D X)) := by gcongr
      _ = _ := by field_simp
end
theorem ellipticAuxiliaryLemma_holds : M.EllipticAuxiliaryLemma := by
  intro p _ F _ _ v D L _ hv hc f x y X ϖ ρ on hL _ d0 dp
  classical
  have := charZero_of_injective_algebraMap (algebraMap (Qb p) F).injective
  have dp1 : M.IsCircleAboutOrigin v f x y X ϖ 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := dp
    have : 0 ≤ ρ := le_trans (by positivity) h5.le
    exact ⟨h1, h2, h3, le_rfl, h5.trans_le h4, h6.trans_le (by gcongr), h7⟩
  obtain ⟨h1, hG, h3, -, h5, h6, h7⟩ := id dp1
  rw [Algebra.smul_def] at h1 ⊢
  set w := algebraMap (Qb p) F ϖ with hw
  have x1 : ∀ {v' : AbsoluteValue F ℝ}, M.CircleCoordinateCondition (p := p) v' X → v' X = 1 := fun h => by simpa using h 0
  have w0 : w ≠ 0 := fun o => by rw [← hc, ← hw, o] at h3; simp at h3
  have X0 : X ≠ 0 := fun o => by simpa [o] using x1 hG
  have x0 : x ≠ 0 := fun o => by simp [o] at h3
  have y0 : y ≠ 0 := fun o => by simp [o, w0, X0] at h1
  have e : y ^ 2 = x ^ 3 + algebraMap _ F f.b * x ^ 2 + algebraMap _ F f.c * x := by
    have a : algebraMap _ F f.a = 1 := on.1
    rw [on.2.2]; simp [Cubic.toPoly, Cubic.map, a, h7]
  obtain ⟨Z, z⟩ : ∃ Z, Z = (w ^ 2 * x)⁻¹ := ⟨_, rfl⟩
  obtain ⟨e1, e2, e3⟩ := cubic_coordinates_derivation_identities (D := D) (D.map_algebraMap _) (D.map_algebraMap _) (D.map_algebraMap _) w0 x0 y0 d0 h1 e z
  simp only [← map_pow, ← map_mul] at e1
  have nb : ‖f.b * ϖ ^ 2‖ < 1 := by simpa using h5
  have nc : ‖f.c * ϖ ^ 4‖ < 1 := by simpa using h6
  have z1 : ∀ {v' : AbsoluteValue F ℝ}, (∀ c : Qb p, v' (algebraMap _ F c) = ‖c‖) → v' x * ‖ϖ‖ ^ 2 = 1 → v' Z ≤ 1 := fun hc h => by
    rw [z, map_inv₀, map_mul, map_pow, hc, mul_comm, h, inv_one]
  have c2 : v (w * D X * (2 * y) / D x - 1) < 1 := by
    rw [e3, v.map_neg, map_mul, map_mul, x1 hG, one_mul, one_mul]
    simp only [← map_pow, ← map_mul (algebraMap (Qb p) F)]
    refine (hv _ _).trans_lt (max_lt (by rwa [hc]) ?_)
    rw [v.map_mul, hc]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) nc ((hv _ _).trans (max_le (z1 hc h3) (z1 hc h3)))
  have eL : L = (Qb p)⟮X, Z⟯ := hL ▸ adjoin_pair_eq_of_change_of_coordinates hw w0 x0 y0 h1 z
  have ap : ∀ {v' : AbsoluteValue F ℝ}, IsNonarchimedean v' → (∀ c : Qb p, v' (algebraMap _ F c) = ‖c‖) → M.IsCircleAboutOrigin v' f x y X ϖ 1 → ∀ N : Subfield (Qb p),
      (({f.b * ϖ ^ 2, f.c * ϖ ^ 4} : Finset (Qb p)) : Set (Qb p)) ⊆ N → ∀ a ∈ N⟮X, Z⟯, ∃ s : ℕ → F, (∀ n, s n ∈ N⟮X⟯) ∧ daT v s a ∧ daT v' s a ∧ daT v (fun n => D (s n)) (D a) := by
    intro v' hv' hc' dp' N n a ha
    have i := daT_iteration_and_derivation (D := D) hv (D.map_algebraMap _) (D.map_algebraMap _) (by rwa [hc]) (by rwa [hc]) (x1 hG).le (z1 hc h3) e1
    have i' := daT_iteration_and_derivation (D := D) hv' (D.map_algebraMap _) (D.map_algebraMap _) (by rwa [hc']) (by rwa [hc']) (x1 dp'.2.1).le (z1 hc' dp'.2.2.1) e1
    exact exists_approx_seq_in_adjoin (quadraticFixedPointIteration_mem (mem_adjoin_simple_self _ _) (algebraMap_pair_mem_intermediateField n).1 (algebraMap_pair_mem_intermediateField n).2) i.1 i'.1 i.2 ha
  have ap' : ∀ {v' : AbsoluteValue F ℝ}, IsNonarchimedean v' → (∀ c : Qb p, v' (algebraMap _ F c) = ‖c‖) → M.IsCircleAboutOrigin v' f x y X ϖ 1 → ∀ a ∈ L,
      ∃ s : ℕ → F, (∀ n, s n ∈ (Qb p)⟮X⟯) ∧ daT v s a ∧ daT v' s a ∧ daT v (fun n => D (s n)) (D a) := fun a b c d m => by
    obtain ⟨_, m'⟩ := CurveTowers.M.exists_finset_mem_adjoin_subfield₂ (eL ▸ m)
    exact (ap a b c ⊤ (fun _ _ => Subfield.mem_top _) d (m' ⊤ fun _ _ => Subfield.mem_top _)).imp fun s h => ⟨fun n => mem_adjoin_of_mem_subfield_adjoin (h.1 n), h.2⟩
  refine ⟨fun dx => ?_, c2, fun v' hv' hc' dp' a m => ?_⟩
  · have dr : ∀ a ∈ L, D a ∈ L ∧ v (D a) ≤ v a * v (D X) := fun a m => by
      obtain ⟨s, s0, s1, -, s3⟩ := ap' hv hc dp1 a m
      refine ⟨?_, le_of_tendsto_of_tendsto' (abvTendsto_add_mul_inv s3 s3).2.2.2 ((abvTendsto_add_mul_inv s1 s1).2.2.2.mul_const _) fun n => abv_deriv_le_abv_mul_abv_deriv hv (fun c => by rw [hG]; exact le_max_left _ _) (s0 n)⟩
      rw [← hL] at dx m ⊢
      exact derivation_mem_adjoin_pair_of_cubic e2 dx m
    rw [eL] at dr ⊢
    refine sm_adjoin_of_dense_rational_field hv hc hG (by simp) {f.b * ϖ ^ 2, f.c * ϖ ^ 4} (fun N n a m ε ε0 => ?_) (fun o => by simp [o] at c2) dr
    obtain ⟨s, s0, s1, -⟩ := ap hv hc dp1 N n a m
    obtain ⟨j, hj⟩ := (s1.eventually (gt_mem_nhds ε0)).exists
    exact ⟨s j, s0 j, by rwa [v.map_sub]⟩
  · obtain ⟨s, s0, s1, s2, -⟩ := ap' hv' hc' dp' a m
    refine tendsto_nhds_unique (abvTendsto_add_mul_inv s2 s2).2.2.2 ((abvTendsto_add_mul_inv s1 s1).2.2.2.congr fun n => ?_)
    exact adjoin_simple_induction_linear_factors₂ (fun a => v a = v' a) (fun c => by rw [hc, hc']) (fun c => by rw [hG, dp'.2.1]) (fun a b h g => by simp [h, g]) (fun a h => by simp [h]) (s0 n)
end ProPGrothendieck.CurveTowers.U
