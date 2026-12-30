import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.TwistRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.Skoda

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding PartialClassEmbedding.Test Native LatticeTranslates Subquotient₃
open Summit.Model.Over (wideSec_mono)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} (L : A.Limit) {Z : Deg h → A.Sub} {Q : P → ℝ}

theorem spanned_split (h : (convex P).Convex) (cv : IsConvex Q) (k : ℕ) (Γ : L.host.Sub) :
    spanned X.self.wide L.w Γ (Q + k • h.1 + (2 * d) • h.1) ≤ spanned X.self.wide L.w (spanned X.self.wide L.w Γ (k • h.1)) (Q + (2 * d) • h.1) := by
  induction k generalizing Γ with
  | zero => exact spanned_le fun _ m _ j => mem_spanned (by simpa using m) (le_spanned L (zero_smul ..).ge j)
  | succ k ih =>
  refine spanned_le fun s m v j => ?_
  obtain ⟨w, mem, rfl⟩ := Second.skoda_wide (Q := Q + k • h.1) h (Divisors.add_mem cv (nsmul_mem h.2 k)) (Second.wide_congr m)
  rw [map_sum, LinearMap.sum_apply]; refine sum_mem fun i _ => ?_
  have scalar := Second.axis_mem (X := X) h i
  rw [← Subring.mem_center_iff.1 (central_map (termwise X) (Second.scalars_central scalar)), map_mul]
  refine spanned_le (fun _ x _ y => mem_spanned x ?_) (ih (spanned X.self.wide L.w Γ h) (mem_spanned (mem i) (mem_spanned (mem_sections_iff_termwise.1 (Second.scalars_mem h.2 scalar)) j)))
  exact spanned_le (fun _ z => spanned_keeps (Second.wide_congr z)) y

theorem gauge_hull_shift_eq_zero (big : X.IsBig h) (lattice : A.Lattice Z) (cv : IsConvex Q) {k : ℕ} {θ : ℝ} (pos : θ ∈ Set.Ioc 0 (k : ℝ)) (a) :
    𝔤 (L.hull (Z a) (Q + (k - θ) • h.1 + (2 * d : ℝ) • h.1)) (L.hull (Z (a + k • 𝐩 h)) (Q + (2 * d : ℝ) • h.1)) = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x, k * x = θ := ⟨θ / k, mul_div_cancel₀ _ (pos.1.trans_le pos.2).ne'⟩
  have x0 := pos_of_mul_pos_right pos.1 k.cast_nonneg
  have split := spanned_split L (Q := Q + (2 * d * x) • h.1) ⟨(1 - x) • h.1, Divisors.smul_mem (sub_nonneg.2 (le_of_mul_le_mul_left (by simpa using pos.2) (pos.1.trans_le pos.2))) h.2⟩
    (Divisors.add_mem cv (Divisors.smul_mem (by positivity) h.2)) k (L.lim (Z a))
  have inside := L.hull_le big lattice a (k • (1 - x) • 𝐩 h) pos.1
  rw [show k • (1 - x) • 𝐩 h + a + (k * x) • 𝐩 h = a + k • 𝐩 h by module] at inside
  refine (Gauge.le_closure_iff _).1 (((spanned_mono (le_of_eq (by dsimp only; module))).trans split).trans (spanned_le fun s m _ j => ?_))
  exact closure_le_comap (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 fun _ => mem_spanned (Second.wide_congr m (by dsimp only; module)))) (inside j)

abbrev corner (dom : H.1 ∈ Deg h) (k : ℕ) (Z : Deg h → A.Sub) (c D : Deg h) : A.Sub := Z (D - lift dom ((3 * d : ℝ) • 𝐩 H) + c + (3 * d : ℝ) • 𝐩 h + k • 𝐩 h)

omit [NeZero d] in
theorem ahead_add {K K' : ℕ} {a c : Deg h} {x : ℝ} (k : Ahead (X.self.all.rich h) K c) (one : IsConvex a.1) (two : IsConvex (x • h.1 - a.1)) (le : K + x ≤ K') :
    Ahead (X.self.all.rich h) K' (c + a) := ⟨Divisors.add_mem k.1 one, (congrArg IsConvex (show K • h.1 - c.1 + (x • h.1 - a.1) + (K' - (K + x)) • h.1 = K' • h.1 - (c.1 + a.1) by module)).mp
      (Divisors.add_mem (Divisors.add_mem k.2 two) (Divisors.smul_mem (sub_nonneg.2 le) h.2))⟩

set_option maxHeartbeats 1000000 in
variable (d) in
theorem eventually_corner : ∀ᶠ k : ℕ in atTop, ∀ K N : ℕ, ∃ n : ℕ, K ≤ n ∧ ∀ᶠ J in atTop, ∃ C : ℝ≥0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X}
    {T δ m η Z x} (dom : H.1 ∈ Deg h) (L : A.Limit) {c : Deg h} {θ : ℝ}, A.Tame T J δ m η Z x → T.IsPlain → (∀ D, L.Keeps (Z D)) → 0 < δ → 0 < η → IsLarge H.1 → IsConvex (h.1 - H.1) →
      H.1 ≤ h.1 → Ahead (X.self.all.rich h) K c → c.1 ≤ K • h.1 → 0 < θ → 2 * d * θ ≤ 1 → 2 * d * θ * m ≤ η → letI Y (j : ℕ) := L.lim (corner dom k Z c (lift dom ((j + 3 * d : ℝ) • 𝐩 H)))
      IsRegular N θ m (C * η) dom (corner dom k Z c) ∧ 𝔤 (Y 0) (L.hull (Z (d • 𝐩 h + k • 𝐩 h)) (c.1 + (2 * d : ℝ) • h.1)) ≤ ↑(C * η) ∧
        ∀ ⦃W : (P → ℝ) → L.host.Sub⦄, (∀ ⦃D E⦄, ∀ s ∈ X.self.wideSec (E - D), W D ≤ (W E).comap (L.w s)) → ∀ j ≤ N,
          𝔤 (W (c.1 + ((j : ℝ) • H.1 + θ • h.1))) (Y j) ≤ (d + 1) * 𝔤 (W (n • h.1)) (L.lim (Z ((n + 3 * d : ℝ) • 𝐩 h + k • 𝐩 h))) + ↑(C * η) := by
  refine Eventually.filter_mono (map_add_atTop_eq_nat (3 * d + 1)).ge (eventually_map.2 ?_)
  filter_upwards [eventually_regular d, eventually_near d] with o regular near K N
  obtain ⟨C₁, first⟩ := regular (K + (3 * d + 1)) N; obtain ⟨C₂, second⟩ := regular (K + (3 * d + 1)) (N + 3 * d)
  refine ⟨K + N + 2, by omega, ?_⟩
  refine ((first.and second).and (near (K + (3 * d + 1) + (N + 1)))).mono ?_; rintro J ⟨⟨first, second⟩, C₃, near⟩
  refine ⟨C₁ + (C₂ + C₃), fun {P _ X H h A T δ m η Z x} dom L c θ tame plain keeps pδ pη large cv le ahead under pθ small thin => ?_⟩
  have d0 := NeZero.pos d; have up := large.nonneg; have big : X.IsBig h := large.isBig h.2 le
  have one : θ ≤ 1 := (le_mul_of_one_le_left pθ.le (one_le_mul_of_one_le_of_one_le one_le_two (Nat.one_le_cast.2 d0))).trans small
  let a (u v : ℝ) : Deg h := u • (𝐩 h - lift dom (𝐩 H)) + v • lift dom (𝐩 H)
  have val (u v) : (a u v).1 = u • (h.1 - H.1) + v • H.1 := rfl
  have inner {u v : ℝ} {B : ℕ} (x : u ∈ Set.Icc 0 (B : ℝ)) (y : v ∈ Set.Icc 0 (B : ℝ)) : Ahead (X.self.all.rich h) (K + B) (c + a u v) ∧ (c + a u v).1 ≤ (K + B) • h.1 :=
    ⟨ahead_add (x := B) ahead (Divisors.add_mem (Divisors.smul_mem x.1 cv) (Divisors.smul_mem y.1 H.2)) ((congrArg IsConvex (by rw [val]; module)).mp
      (Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 x.2) cv) (Divisors.smul_mem (sub_nonneg.2 y.2) H.2))) (by simp),
      (add_le_add under (add_le_add (smul_le_smul_of_nonneg_right x.2 (sub_nonneg.2 le)) (smul_le_smul_of_nonneg_right y.2 up))).trans_eq (by module)⟩
  have origin {s : ℝ} (u : s ∈ Set.Icc 0 1) := inner (u := 3 * d + s) (v := s) (B := 3 * d + 1) ⟨add_nonneg (by positivity) u.1, by simpa using u.2⟩
    ⟨u.1, u.2.trans (Nat.one_le_cast.2 le_add_self)⟩
  have margin {s} (u : s ∈ Set.Icc 0 1) (j : ℕ) (l : j ≤ N) : 𝔤 (L.lim (Z (o • 𝐩 h + (c + a (3 * d + (s + θ)) (j + 3 * d + (s + θ))) + (3 * d : ℝ) • 𝐩 h)))
      (L.lim (Z (o • 𝐩 h + (c + a (3 * d + s) (j + 3 * d + s)) + (3 * d : ℝ) • 𝐩 h))) ≤ ↑(C₂ * η) := (L.gauge ..).trans <| le_of_eq_of_le
    (congrArg₂ (fun u v => 𝔤 (Z u) (Z v)) (by simp only [a, map_smul]; module) (by simp only [a, map_smul]; module))
      ((second dom tame cv ⟨up, le⟩ (origin u).1 (origin u).2 pθ small thin).margin (j + 3 * d) (Finset.mem_Icc.2 (by omega)))
  have same (j : ℕ) : corner dom (o + (3 * d + 1)) Z c (lift dom ((j + 3 * d : ℝ) • 𝐩 H)) = Z (o • 𝐩 h + (c + a (3 * d + 1) (j + 3 * d + 1)) + (3 * d : ℝ) • 𝐩 h) :=
    congrArg Z (by simp only [a, map_smul]; module)
  have late {s : ℝ} (u : s ∈ Set.Icc 0 2) (j : ℕ) (l : j ≤ N) : Ahead (X.self.all.rich h) (K + (3 * d + 1) + (N + 1)) (c + a (3 * d + s) (j + 3 * d + s)) := by
    rw [add_assoc K]; refine (inner ⟨add_nonneg (by positivity) u.1, ?_⟩ ⟨add_nonneg (by positivity) u.1, ?_⟩).1 <;> push_cast <;>
      linarith only [u.2, (Nat.cast_le (α := ℝ)).2 l, N.cast_nonneg (α := ℝ)]
  have cost : (↑(C₂ * η) + ↑(C₃ * η) : ℝ≥0∞) ≤ ↑((C₁ + (C₂ + C₃)) * η) := by rw [← ENNReal.coe_add, ← add_mul]; exact ENNReal.coe_le_coe.2 (mul_le_mul_left le_add_self η)
  refine ⟨?_, ?_, fun W wide j l => ?_⟩
  · have k := first dom tame cv ⟨up, le⟩ (origin ⟨zero_le_one, le_rfl⟩).1 (origin ⟨zero_le_one, le_rfl⟩).2 pθ small thin
    have more := mul_le_mul_left (le_self_add (a := C₁) (b := C₂ + C₃)) η
    exact (congrArg (IsRegular N θ m _ dom) (funext fun D => congrArg Z (show D + (o • 𝐩 h + (c + a (3 * d + 1) 1)) + (3 * d : ℝ) • 𝐩 h = _ by simp only [a, map_smul]; module))).mp
      ⟨k.toLattice, k.fair.mono le_rfl more, k.later.mono le_rfl more, fun n i => (k.margin n i).trans (ENNReal.coe_le_coe.2 more), k.bounded⟩
  · have u := margin (s := 1 - θ) ⟨sub_nonneg.2 one, sub_le_self _ pθ.le⟩ 0 N.zero_le
    have v := (near (W := ⊥) L tame plain big keeps pδ pη (by simp) (late (s := 1 - θ) ⟨sub_nonneg.2 one, by linarith only [pθ]⟩ 0 N.zero_le)).2
    have w := gauge_hull_shift_eq_zero L (Q := c.1) big tame.toLattice ahead.1 (k := o + (3 * d + 1)) ⟨pθ, one.trans (Nat.one_le_cast.2 (by omega))⟩ (d • 𝐩 h)
    rw [sub_add_cancel] at u; rw [same]
    refine (Gauge.triangle ..).trans ((add_le_add u ((Gauge.triangle ..).trans (add_le_of_le_of_nonpos v (le_trans (Gauge.mono_left _ (spanned_mono ?_)) w.le)))).trans cost)
    exact le_of_eq (by rw [Submodule.coe_add, val]; module)
  have u := (near (W := fun D => W (D - (o + (3 * d + 1)) • h.1)) L tame plain big keeps pδ pη (fun D E s k => wide s (by rwa [sub_sub_sub_cancel_right]))
    (late (s := 1 + θ) ⟨add_nonneg zero_le_one pθ.le, by linarith only [one]⟩ j l)).1
  rw [Submodule.coe_add, val, show o • h.1 + (c.1 + ((3 * d + (1 + θ)) • (h.1 - H.1) + (j + 3 * d + (1 + θ)) • H.1)) - (o + (3 * d + 1)) • h.1 = c.1 + ((j : ℝ) • H.1 + θ • h.1) by module,
    show (o + (K + (3 * d + 1) + (N + 1)) + 1) • h.1 - (o + (3 * d + 1)) • h.1 = (K + N + 2) • h.1 by module,
    show (o + (K + (3 * d + 1) + (N + 1)) + 1) • 𝐩 h + (3 * d : ℝ) • 𝐩 h = ((K + N + 2 : ℕ) + 3 * d : ℝ) • 𝐩 h + (o + (3 * d + 1)) • 𝐩 h by module] at u
  rw [same]; exact (Gauge.triangle ..).trans ((add_le_add u (margin ⟨zero_le_one, le_rfl⟩ j l)).trans ((add_assoc ..).trans_le (add_le_add le_rfl ((add_comm ..).trans_le cost))))

end FormsAsCovers.Summit.Far.Slow
