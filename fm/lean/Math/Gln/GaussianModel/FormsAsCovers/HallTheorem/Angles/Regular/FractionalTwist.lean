import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.HalfPlaneCentralCharge
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.HilbertPolynomialJets

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Straightening

structure Setting (r : ℕ) where
  D : Type 1
  [category : Category.{1} D]
  [preadditive : Preadditive D]
  [hasZero : HasZeroObject D]
  [hasShift : HasShift D ℤ]
  [shiftAdditive : ∀ n : ℤ, (shiftFunctor D n).Additive]
  [pretriangulated : Pretriangulated D]
  [triangulated : IsTriangulated D]
  T : ℚ → D ⥤ D
  [commShift : ∀ a, (T a).CommShift ℤ]
  [exact : ∀ a, (T a).IsTriangulated]
  add (a b c : ℚ) : a + b = c → (T a ⋙ T b ≅ T c)
  zero : T 0 ≅ 𝟭 D
  span : ∀ a > 0, ∀ δ > 0, ∃ (k : ℕ) (x : Fin k → (𝟭 D ⟶ T a)), ∀ ⦃X Q⦄ (q : (T a).obj X ⟶ Q), (∀ i, (x i).app X ≫ q = 0) →
    (∀ b ∈ Icc (-δ) a, ∀ j ≥ (1 : ℤ), Perp (((T b).obj X)⟦j⟧) Q) → q = 0
  dies (a) {t : D → ℝ} : TriAdditive t → (fun t X => t ((T a).obj X) - t X)^[r + 1] t = 0
  χ : D → Jet r
  additive : TriAdditive χ
  χ_twist (a X) : χ ((T a).obj X) = move a (χ X)

namespace Setting

attribute [instance] category preadditive hasShift pretriangulated commShift
attribute [instance] hasZero shiftAdditive triangulated exact

variable {r : ℕ} (s : Setting r)

instance (a) : (s.T a).IsEquivalence := .mk' (s.T (-a)) (s.add _ _ 0 (by simp) ≪≫ s.zero).symm (s.add _ _ 0 (by simp) ≪≫ s.zero)

def sum {a b} (c) (X) (e : a + b = c := by ring) : (s.T b).obj ((s.T a).obj X) ≅ (s.T c).obj X := (s.add a b c e).app X

def nil (X) : (s.T 0).obj X ≅ X := s.zero.app X

def cancel {a b} (X) (e : a + b = 0 := by ring) : (s.T b).obj ((s.T a).obj X) ≅ X := s.sum 0 X e ≪≫ s.nil X

end Setting

theorem small_induction {P : ℚ → Prop} {ε : ℝ} (pos : 0 < ε) (small : ∀ a > (0 : ℚ), a ≤ ε → P a) (double : ∀ a > 0, P a → P (2 * a)) : ∀ a > 0, P a := by
  intro a p
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (a / ε) one_lt_two
  induction n generalizing a with
  | zero => exact small a p ((div_le_one pos).1 l.le)
  | succ n ih => simpa [mul_div_cancel₀] using double _ (half_pos p) (ih _ (half_pos p) (by push_cast; rw [div_right_comm]; linarith [pow_succ (2 : ℝ) n]))

variable {r : ℕ} {s : Setting r} {σ : Stability s.D} {z : CentralCharge r} {K S θ β : ℝ} {a b : ℚ} {X : s.D}

def Speed (σ : Stability s.D) (S : ℝ) : Prop := ∀ a : ℚ, σ.Turns σ.toSlicing (s.T a).obj (S * |(a : ℝ)|)

namespace Speed

variable (h : Speed σ S) (nn : 0 ≤ S)

include h nn

theorem perp {θ' : ℝ} {Q} (l : σ.below θ X) (u : σ.above θ' Q) (le : θ + S * a ≤ θ' + π) : ∀ b ∈ Icc (-a) a, ∀ j ≥ (1 : ℤ), Perp (((s.T b).obj X)⟦j⟧) Q :=
  fun b m j p => (((h b).below l).shift (θ := θ') j (by
    have : (1 : ℝ) ≤ j := mod_cast p
    grw [show |(b : ℝ)| ≤ a from mod_cast abs_le.2 m, le, ← this, one_mul])).perp u

theorem up (p : 0 ≤ a) (l : σ.below θ X) : σ.below θ ((s.T a).obj X) := by
  obtain rfl | p := p.eq_or_lt; exact l.of_iso (s.nil X).symm
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pi_pos S
  refine small_induction (P := fun a => ∀ X, σ.below θ X → σ.below θ ((s.T a).obj X)) pos (fun a p le X l => σ.below_iff.2 fun Q u q => ?_)
    (fun a _ k X l => (k _ (k X l)).of_iso (s.sum _ X)) a p X l
  obtain ⟨_, x, k⟩ := s.span a p a p
  exact k q (fun _ => l.perp u le_rfl _) (h.perp nn l u (by grw [le, small]))

theorem below (l : σ.below θ ((s.T a).obj X)) (le : a ≤ b) : σ.below θ ((s.T b).obj X) := (h.up nn (sub_nonneg.2 le) l).of_iso (s.sum _ X)

theorem above (u : σ.above θ ((s.T b).obj X)) (le : a ≤ b) : σ.above θ ((s.T a).obj X) :=
  σ.above_iff.2 fun _ l => (Perp.map_iff (s.T (b - a))).1 ((h.up nn (sub_nonneg.2 le) l).perp (u.of_iso (s.sum _ X).symm))

theorem down (p : a ≤ 0) (u : σ.above θ X) : σ.above θ ((s.T a).obj X) := h.above nn (u.of_iso (s.nil X).symm) p

end Speed

structure Good (σ : Stability s.D) (z : CentralCharge r) (K : ℝ) : Prop where
  Z (X : s.D) : σ.Z X = z (s.χ X)
  complete : σ.Complete σ.mass
  norm : ‖z‖ ≤ K
  bound (X : s.D) : ‖s.χ X‖ ≤ K * σ.mass X
  rough : ∃ β < π, ∃ ε > (0 : ℝ), ∀ a : ℚ, |(a : ℝ)| ≤ ε → σ.Turns σ.toSlicing (s.T a).obj β

def quotBound (r : ℕ) : ℝ := (exists_quot_le r).choose

theorem one_le_quotBound (r) : 1 ≤ quotBound r := (exists_quot_le r).choose_spec.1

def speed (r : ℕ) (K : ℝ) : ℝ := 2 * (quotBound r * K ^ 2 + 1)

theorem two_le_speed (r K) : 2 ≤ speed r K := by have := one_le_quotBound r; unfold speed; nlinarith [sq_nonneg K]

theorem speed_nonneg (r K) : 0 ≤ speed r K := zero_le_two.trans (two_le_speed r K)

namespace Good

variable (h : Good σ z K)

include h

theorem nonneg : 0 ≤ K := (norm_nonneg _).trans h.norm

theorem quot_le {a : ℝ} (l : |a| ≤ 1) (v) : ‖z (quot a v)‖ ≤ K * (quotBound r * ‖der v‖) :=
  z.le_of_opNorm_le_of_le h.norm ((exists_quot_le r).choose_spec.2 a l v)

theorem Z_twist (a X) : σ.Z ((s.T a).obj X) = σ.Z X + (a : ℝ) * z (quot a (s.χ X)) := by
  rw [h.Z, h.Z, s.χ_twist, move, map_add, map_smul, Complex.real_smul]

theorem near (l : |(a : ℝ)| ≤ 1) (X) : ‖σ.Z X - σ.Z ((s.T a).obj X)‖ ≤ Regular.speed r K * |(a : ℝ)| / 2 * σ.mass X := by
  have := h.nonneg; have := one_le_quotBound r
  rw [h.Z_twist, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Regular.speed]
  grw [h.quot_le l, norm_der, h.bound]
  linarith [mul_nonneg (abs_nonneg (a : ℝ)) (σ.mass_nonneg X)]

protected theorem speed : Speed σ (speed r K) := by
  obtain ⟨β, lt, ε, pos, rough⟩ := h.rough
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (Stability.rigidBound_pos (le_max_right β 0) (max_lt lt pi_pos)) (speed r K)
  have nn := speed_nonneg r K
  have key (a : ℚ) (l : |(a : ℝ)| ≤ min ε (min δ 1)) : σ.Turns σ.toSlicing (s.T a).obj (speed r K * |(a : ℝ)|) := by
    simp only [le_min_iff] at l
    have t := (rough a l.1).mono (le_max_left β 0)
    have := (Stability.rigid (σ := σ) (τ := σ.comap (s.T a)) ⟨t.1, t.2⟩ (h.near l.2.2) (max_lt lt pi_pos) (by positivity)
      (lt_of_le_of_lt (by grw [l.2.1]; exact half_le_self (by positivity)) small)).mono (ε' := speed r K * |(a : ℝ)|)
    exact ⟨this.1, this.2⟩
  intro a
  obtain rfl | n := eq_or_ne a 0; exact key 0 (by simp [pos.le, δ0.le])
  refine small_induction (P := fun b => ∀ a : ℚ, |a| = b → σ.Turns σ.toSlicing (s.T a).obj (speed r K * |(a : ℝ)|)) (ε := min ε (min δ 1)) (by positivity)
    (fun b _ l a e => key a (by rwa [← Rat.cast_abs, e])) (fun b _ k a e => ?_) _ (abs_pos.2 n) a rfl
  replace k := k (a / 2) (by simp [abs_div, e])
  exact ((k.comp k).of_iso fun X => s.sum a X).mono (by simp [abs_div]; linarith)

theorem turns (a : ℚ) {ε} (l : speed r K * |(a : ℝ)| ≤ ε) : σ.Turns σ.toSlicing (s.T a).obj ε := (h.speed a).mono l

theorem mass_twist (l : speed r K * |(a : ℝ)| ≤ 1 / 2) (X) : σ.mass ((s.T a).obj X) ≤ 2 * σ.mass X := by
  have := σ.mass_le_of_turns (c := 5 / 4) (fun _ _ _ t => t.map (s.T a)) (h.turns a l) ⟨by simp, by linarith [two_le_pi]⟩ (fun X => by
    have k := h.near (a := a) (by nlinarith [two_le_speed r K, abs_nonneg (a : ℝ)]) X
    rw [norm_sub_rev] at k
    linarith [σ.norm_Z_le X, norm_sub_norm_le (σ.Z ((s.T a).obj X)) (σ.Z X), mul_le_mul_of_nonneg_right l (σ.mass_nonneg X)]) X
  nlinarith [one_sub_sq_div_two_le_cos (x := 1 / 2), σ.mass_nonneg X, σ.mass_nonneg ((s.T a).obj X)]

end Good

def Narrow (r : ℕ) (K : ℝ) (a : ℚ) : Prop := 0 < a ∧ speed r K * a ≤ 1 / 2

theorem Narrow.le (h : Narrow r K a) (l : |b| ≤ a) : speed r K * |(b : ℝ)| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (mod_cast l) (speed_nonneg r K)).trans h.2

theorem Narrow.mem (h : Narrow r K a) (m : b ∈ Icc 0 a) : speed r K * |(b : ℝ)| ≤ 1 / 2 := h.le ((abs_of_nonneg m.1).trans_le m.2)

theorem Narrow.neg (h : Narrow r K a) : speed r K * |((-a : ℚ) : ℝ)| ≤ 1 / 2 := h.le (by simp [abs_of_pos h.1])

theorem exists_narrow (r K) {ε : ℝ} (pos : 0 < ε) : ∃ a, Narrow r K a ∧ a < ε := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt one_half_pos (speed r K)
  obtain ⟨a, a0, k⟩ := exists_pos_rat_lt (lt_min p pos)
  exact ⟨a, ⟨a0, (mul_le_mul_of_nonneg_left (lt_min_iff.1 k).1.le (speed_nonneg r K)).trans l.le⟩, (lt_min_iff.1 k).2⟩

theorem exists_cut_twist (σ : Stability s.D) (a θ X) : ∃ A Q, IsExt A X Q ∧ σ.Cuts θ ((s.T a).obj A) ((s.T a).obj X) ((s.T a).obj Q) :=
  have c := (σ.toSlicing.comap (s.T a)).cuts θ X
  ⟨_, _, c.1, c.1.map _, c.2, c.3⟩

theorem exists_drop (n : Narrow r K a) {δ : ℝ} (pos : 0 < δ) : ∃ β ∈ Ioc (0 : ℝ) (1 / 2), ∀ (s : Setting r) (σ : Stability s.D) z, Good σ z K →
    (∀ v, ∃ b ∈ Icc 0 a, δ * ‖v‖ ≤ |(z (move b v)).re|) → ∀ X, (σ.below (π / 2 + β) X → σ.below (π / 2 - β) ((s.T a).obj X)) ∧
      (σ.above (π / 2 - β) X → σ.above (π / 2 + β) ((s.T (-a)).obj X)) := by
  obtain ⟨β, ⟨β0, β1⟩, small⟩ : ∃ β ∈ Ioc (0 : ℝ) (1 / 2), 4 * |K| * β < δ :=
    let ⟨β, p, l⟩ := exists_pos_mul_lt pos (4 * |K|); ⟨min β (1 / 2), ⟨by positivity, min_le_right ..⟩, by grw [min_le_left]; exact l⟩
  refine ⟨β, ⟨β0, β1⟩, fun s σ z h detect => ?_⟩
  suffices k : ∀ X, σ.below (π / 2 + β) X → σ.below (π / 2 - β) ((s.T a).obj X) from fun X => ⟨k X, fun u =>
    σ.above_iff.2 fun _ l => (Perp.map_iff (s.T a)).1 ((k _ l).perp (u.of_iso (s.cancel X).symm))⟩
  intro X l
  have := two_le_pi
  obtain ⟨A, Q, t, c⟩ := exists_cut_twist σ a (π / 2 - β) X
  have lQ := t.below₃ (((h.turns _ n.neg).below c.2).of_iso (s.cancel A)) l
  have w (b) (m : b ∈ Icc 0 a) : σ.Between (π / 2 - β) (π / 2 + β) ((s.T b).obj Q) :=
    ⟨h.speed.above (speed_nonneg r K) c.3 m.2, h.speed.up (speed_nonneg r K) m.1 lQ⟩
  refine c.1.below₂ c.2 (.zero (Functor.map_isZero _ (σ.isZero_of_mass ?_)))
  obtain ⟨b, m, k⟩ := detect (s.χ Q)
  have h₁ : |(σ.Z ((s.T b).obj Q)).re| ≤ β * σ.mass ((s.T b).obj Q) := by simpa using (Complex.abs_re_le_norm _).trans (σ.norm_Z_sub_le (w b m))
  have h₂ := (σ.mass_mul_cos_le ((w 0 ⟨le_rfl, n.1.le⟩).of_iso (s.nil Q)) (by angles)).trans (σ.proj_le ..)
  rw [← s.χ_twist, ← h.Z] at k; grw [h₁, h.mass_twist (n.mem m)] at k
  rw [h.Z] at h₂; rw [abs_of_nonneg h.nonneg] at small
  have h₃ : 1 / 2 ≤ cos β := by nlinarith [one_sub_sq_div_two_le_cos (x := β)]
  have h₄ := ((mul_le_mul_of_nonneg_left h₃ (σ.mass_nonneg Q)).trans h₂).trans (z.le_of_opNorm_le h.norm _)
  by_contra! p
  linarith [mul_le_mul_of_nonneg_left k h.nonneg, mul_le_mul_of_nonneg_left h₄ pos.le, mul_lt_mul_of_pos_left small p]

theorem exists_turning {Z : Set (CentralCharge r)} (c : IsCompact Z) (adm : ∀ z ∈ Z, Admissible z) (n : Narrow r K a) (K0 : 0 < K) {ζ : ℝ} (pos : 0 < ζ) :
    ∃ C ≥ 0, ∀ (s : Setting r) (σ : Stability s.D), ∀ z ∈ Z, Good σ z K → ∀ θ X, σ.Between (θ - 1 / 2) θ X →
      0 ≤ σ.proj (θ - π / 2) ((s.T a).obj X) ∧ ‖der (s.χ X)‖ ≤ ζ * σ.mass X + C * σ.proj (θ - π / 2) ((s.T a).obj X) := by
  obtain ⟨δ, δ0, strict⟩ := exists_strict c adm n.1 (div_pos pos K0)
  obtain ⟨β, β0, β1, β2⟩ : ∃ β > 0, β ≤ 1 ∧ β ≤ δ * K / 20 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  have := two_le_pi
  have s0 : 0 < sin β := sin_pos_of_pos_of_lt_pi β0 (by angles)
  refine ⟨8 * (1 + β) / sin β / δ, by positivity, fun s σ z mem h θ X w => ?_⟩
  have W (b) (m : b ∈ Icc 0 a) : σ.Between (θ - 1) θ ((s.T b).obj X) := ⟨((h.turns _ (n.mem m)).above w.1).mono, h.speed.up (speed_nonneg r K) m.1 w.2⟩
  have Wa := W a ⟨n.1.le, le_rfl⟩
  rw [← σ.rk_eq_proj Wa.mono]
  have r0 := σ.rk_nonneg (θ - π / 2) ((s.T a).obj X); have m0 := σ.mass_nonneg X
  refine ⟨r0, (le_or_gt ‖der (s.χ X)‖ (ζ * σ.mass X)).elim (le_add_of_le_of_nonneg · (by positivity)) fun big => le_add_of_nonneg_of_le (by positivity) ?_⟩
  obtain ⟨b, m, k⟩ := strict z mem (Complex.exp (-(θ - π / 2 : ℝ) * Complex.I)) (by simp [Complex.norm_exp]) _ _ (h.bound X) (by
    rwa [← mul_assoc, div_mul_cancel₀ _ K0.ne'])
  rw [← s.χ_twist, ← h.Z, ← σ.proj_eq_re, ← σ.rk_eq_proj (W b m).mono, abs_of_nonneg (by simp)] at k
  obtain ⟨A, Q, t, c⟩ := exists_cut_twist σ a (θ - β) X
  grw [σ.rk_le₂ (t.map (s.T b)), rk_le_of_above σ (θ := θ - π / 2) (h.speed.above (speed_nonneg r K) c.3 m.2) β0.le, σ.rk_le_mass, h.mass_twist (n.mem m) A,
    h.mass_twist (n.mem m) Q, σ.isNorm.le₃ t] at k
  have wA : σ.Between (θ - 1) (θ - β) ((s.T a).obj A) := ⟨(c.above_iff.1 Wa.1).1, c.2⟩
  have lA := σ.mass_mul_cos_le (θ := θ - π / 2) (w := π / 2 - β) wA.mono (by angles)
  rw [cos_pi_div_two_sub, ← σ.rk_eq_proj wA.mono] at lA
  have mA := (σ.mass_iso (s.cancel (a := a) (b := -a) A)).symm.trans_le (h.mass_twist n.neg _)
  grw [(le_div_iff₀ s0).2 (lA.trans (show _ ≤ σ.rk (θ - π / 2) ((s.T a).obj X) by simp [σ.rk_cuts c]))] at mA
  grw [mA] at k
  grw [norm_der, h.bound]
  rw [div_mul_eq_mul_div, le_div_iff₀ δ0, div_mul_eq_mul_div, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right β2 m0, mul_nonneg (mul_pos δ0 K0).le m0]

end FormsAsCovers.Hall.Angles.Regular
