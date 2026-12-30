import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LayerReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.LayerThickening
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.FibreTransport
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.FasterAtlasBound

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Ladder
open Filter Topology Set Transport
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {δ K : ℝ} (S : Ladder X H δ K) (t : S.I → Test H) (a c : ℝ)

structure Holds (k : ℕ) (e : ℝ) (X' : Summit.Model P d) : Prop where
  fast : Nonempty (X.Hom X' id) ∧ X'.IsBig H.1 ∧ ∃ B > (0 : ℝ), ∀ᶠ i in S.l, ∀ ⦃Y : X'.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → |value (t i) E| ≤ B * size (S.h i) E
  norm : ∃ B > (0 : ℝ), ∀ᶠ i in S.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → |value (t i) E| ≤ B * size (S.h i) E
  edge : ∀ w ∈ [S.G, S.L, S.z], Deep X S.l (H := fun _ => H) t (fun i => {(S.N i • w).1, (S.N i • S.V).1}) S.h a
  blur : ∀ a ≥ 1, IsEventuallyBounded X S.l (fun _ => t) S.D S.h₁ S.v a → IsEventuallyBounded X' S.l (fun _ => t) S.D S.h₁ (fun r i => ((r + 1 : ℕ) : ℝ)⁻¹ • S.h₁ r i) (c * a)
  box : ∃ (P₀ : Type) (_ : Divisors P₀) (d₀ : ℕ) (X₀ : Summit.Model P₀ d₀) (π : _) (f : Layers.Under X₀ X π), ∃ R ≥ (1 : ℝ), ∀ r, ∀ᶠ i in S.l, ∃ A B,
    Layers.Spreads f k A B ∧ π A ≤ (S.v₁ r i).1 ∧ (S.v₂ r i).1 ∈ Icc B (R • B)
  long : IsEventuallyBounded X S.l (fun _ => t) S.D S.h₂ S.v₂ a fun r i _ E m => (r + 1 : ℕ) * along (S.h₂ r i) (((r + 1 : ℕ) : ℝ)⁻¹ • S.N i • S.z) E ≤ e * m

variable (d k) [NeZero d] [NeZero k]

theorem exists_spread : ∃ c ≥ (1 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃H δ K⦄ ⦃S : Ladder X H δ K⦄ ⦃t a' c' e' X' a e⦄, S.Holds t a' c' k e' X' → δ ∈ Icc 0 c⁻¹ → 0 ≤ a → 0 < e →
    IsEventuallyBounded X S.l (fun _ => t) S.D S.h₁ S.v₂ a →
      IsEventuallyBounded X S.l (fun _ => t) S.D S.h₁ S.v₁ (c * (a * c)) fun r i _ E m => (r + 1 : ℕ) * along (S.h₁ r i) (((r + 1 : ℕ) : ℝ)⁻¹ • S.N i • S.L) E ≤ e * m := by
  obtain ⟨c, c1, spread⟩ := Caps.spread d k
  refine ⟨c, c1, fun P _ X H δ K S t _ _ _ _ a e holds ⟨δ0, small⟩ a0 e0 s ω lim => ?_⟩
  obtain ⟨⟨P₀, _, d₀, X₀, π, f, R, R1, box⟩, M, M1, -, below⟩ := And.intro holds.box S.rough
  have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d (d + 1)
  obtain ⟨C, C0, eq⟩ : ∃ C > 0, (1 + cost d 1) * (d + 1) * cost d (d + 1) * e = C := ⟨_, by positivity, rfl⟩
  obtain ⟨ω₁, one, le⟩ := exists_uniform (ϖ := fun r θ => (1 + cost d 2) * coarse d (M * (r + 1)) ω θ / C) fun r => by
    simpa using ((tendsto_coarse lim (by positivity)).const_mul _).div_const C
  obtain ⟨ϖ, lim, spread⟩ := spread (ω := fun θ => max (ω θ) (C * (θ + ω₁ θ))) (by simpa using lim.max (((tendsto_id'.2 nhdsWithin_le_nhds).add one).const_mul C)) R R1
  filter_upwards [s ϖ lim] with r s
  filter_upwards [s, box r] with i caps ⟨A, B, spreads, lo, hi⟩ Y E m fine firm even
  obtain ⟨pos, dom⟩ := dom₁ (w := S.L) r i δ0 (small.trans (inv_le_one_of_one_le₀ c1))
  rw [one_smul] at dom
  refine spread (G := S.N i • S.L) spreads S.big (S.am₁ r i) (areSmall r i δ0 small) (S.under₁ r i) dom (.of_nef (S.under₂ r i).1.nef (S.under₂ r i).2) pos lo hi a0 caps fine
    (firm.mono fun _ _ => le_sup_left) fun θ mem => ?_
  have := firm.pos; have n0 := (S.n_mem r i).1
  obtain ⟨first, second⟩ := firm.along_le (S.am₁ r i) (S.under₁ r i) pos dom (R := M * (r + 1)) (one_le_mul_of_one_le_of_one_le M1 (by simp)) (by
    change S.N i • S.L.1 ≤ _ • (S.U₁.1 + S.n r i • (S.B₁.1 + (S.g r).1))
    have := S.pos i
    grw [below, ← S.nonneg.1, ← S.nonneg.2]; apply le_of_eq; unfold n; match_scalars; field_simp) even mem
  grw [← le_max_right]
  obtain l | l := min_le_iff.1 (le r θ)
  · grw [second, eq, l]
  grw [first, (div_le_iff₀' C0).1 l, ← le_add_of_nonneg_left (a := ω₁ θ) mem.1.le]

set_option maxHeartbeats 800000 in
theorem exists_deep (K1 : 1 ≤ K) : ∃ e ≥ 0, ∃ C ≥ (1 : ℝ), ∀ᶠ δ in 𝓝[>] 0, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃H⦄ ⦃S : Ladder X H δ K⦄ ⦃t a c X'⦄, S.l.IsCountablyGenerated → 1 ≤ a → 1 ≤ c →
    S.Holds t a c k e X' → Deep X' S.l (H := fun _ => H) t (fun i => {(S.N i • S.V).1}) S.h (C * c * a) := by
  obtain ⟨⟨p⟩, ⟨w, w1, widens⟩, s, s1, spread⟩ := And.intro (price_nonempty_reductionData (d := d)) (And.intro (Wider.exists_widens d (zero_le_one.trans K1)) (exists_spread d k))
  have c1 := p.one_le; have k1 := cost_one_le_constant d 1; have δ0 := p.pos
  obtain ⟨Λ, Λ1, x₁, x₂, x₃, x₄⟩ := ((eventually_ge_atTop 1).and <| (eventually_ge_atTop (3 * cost d 1)).and <| (eventually_ge_atTop (2 * p.c * p.w)).and <|
    (eventually_ge_atTop (w ^ 2 + 1)).and (eventually_ge_atTop (s ^ 2))).exists
  refine ⟨p.e, by unfold StabilityConstantsPrice.e; positivity, (w ^ 2 + 1) * (5 * p.c ^ 4 * Λ ^ 6), by grw [← w1.le, ← c1, ← Λ1]; norm_num,
    Eventually.mono (Ioc_mem_nhdsGT (by positivity : 0 < min p.δ (min w⁻¹ s⁻¹))) fun δ ⟨pos, tiny⟩ P _ X H S t a c X' _ a1 one holds => ?_⟩
  obtain ⟨B, B0, norm⟩ := holds.norm
  replace pos := pos.le
  obtain ⟨least, low, lower⟩ : δ ≤ p.δ ∧ δ ≤ w⁻¹ ∧ δ ≤ s⁻¹ := by simpa using tiny
  have small r (i : S.I) := areSmall r i pos least
  have wall r i : IsConvex (S.N i • S.g r).1 := (S.more r).1.const_mul (S.pos i).le
  have up r i : IsConvex (S.h₁ r i - S.h i).1 := by rw [h₁, add_sub_cancel_left]; exact wall r i
  have top r i : IsConvex (S.h₂ r i - S.h₁ r i).1 := by rw [h₂, add_sub_cancel_left]; exact (S.more r).2
  have both {X : Summit.Model P d} (S : Ladder X H δ K) {t} (deep : ∀ w ∈ [S.G, S.L, S.z], Deep X S.l (H := fun _ => H) t (fun i => {(S.N i • w).1, (S.N i • S.V).1}) S.h a)
      {h v : ℕ → S.I → Deg H} {D : ℕ → S.I → Set _} {b} (G) (am : ∀ r i, IsAmple (X.self.all.rich H) (h r i)) (under : ∀ r i, IsUnder X (h r i) (v r i))
      (le : ∀ r i, IsConvex (h r i - S.h i).1 ∧ IsConvex (S.h₂ r i - h r i).1 ∧ IsConvex (v r i - ((r + 1 : ℕ) : ℝ)⁻¹ • S.v₁ r i).1) (m : G ∈ [S.G, S.L, S.z])
      (has : ∀ r i, (S.N i • S.V).1 ∈ D r i) (big : 1 ≤ b) : IsEventuallyBounded X S.l (fun _ => t) (fun r i => insert (S.N i • G).1 (D r i)) h v (b * (Λ * a)) :=
    (sturdy_of_deep am (by positivity) under (S.exists_ratio (le · · |>.2)) fun r => Boundary.deep_more (deep G m) (by positivity)
      (.of_forall fun i => ⟨(S.am i).nef, (le r i).1⟩)).mono (fun r i => insert_subset_insert (singleton_subset_iff.2 (has r i))) (by grw [← big, ← x₁]; linarith)
  have A0 : 0 < Λ * a := by positivity
  have even := IsEventuallyBounded.even (G := fun _ i => S.N i • S.z) p S.big (by positivity) S.am₂ (fun r i => areSmall₂ r i pos least (small r i)) (fun r i => (S.under₂ r i).add (S.more r).2)
    (both S holds.edge S.z S.am₂ (fun r i => (S.under₂ r i).add (S.more r).2) (fun r i => ⟨((top r i).add (up r i)).congr fun _ => sub_add_sub_cancel .., by simpa using! IsConvex.zero, S.rest₂ r i⟩)
      (by simp) (by simp [D]) le_rfl) Nat.add_one_pos (fun r i => (dom₁ r i pos least).imp_right (·.mono ((S.more r).2.const_mul δ0.le |>.congr fun _ => by simp [h₂])))
    (holds.long.mono le_rfl (by grw [← Λ1]; simp))
  have crude r : ∀ᶠ i in S.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → |value (t i) E| ≤ B * cost d 1 * size (S.h₁ r i) E := norm.mono fun i l Y E k => by
    grw [l k, size_le (A := Y.all.rich H) (K := 1) (a := S.h i) (S.am₁ r i).nef (Dom.of_nef (A := Y.all.rich H) (S.am i).nef (up r i)).congr, mul_assoc]
  have unit := (widens.improves (t := fun _ => t) (g := fun r _ => S.u r) S.am₁ w1 (by positivity) A0 S.big (fun r i => ⟨(S.more r).2, by simp [D], areSmall r i pos low⟩) crude S.under₂
    (S.exists_ratio fun r i => ⟨top r i, S.rest₂ r i⟩) fun r η η0 => by
      obtain ⟨U, cU, less, M, M0, near⟩ := S.unit r
      filter_upwards [S.lim.eventually_ge_atTop M, (S.lim.const_mul_atTop η0).eventually_ge_atTop (2 * M)] with i x y
      have rest := ((S.nefParts.1.add S.nefParts.2.2).const_mul (S.pos i).le).add (wall r i)
      refine ⟨U + M • S.L, cU.add (S.nefParts.2.1.const_mul M0),
        ((rest.add (S.nefParts.2.1.const_mul (sub_nonneg.2 x))).add (less.add (((IsConvex.const_mul S.nef (S.pos i).le).add (wall r i)).const_mul (sub_nonneg.2 K1)))).congr fun _ => by simp [h₁, h]; ring,
        sub_le_iff_le_add'.1 ((le_abs_self _).trans near), ((Summit.Model.Pseudo.of_nonneg (sub_nonneg.2 ((neg_le_abs _).trans near))).add (pseudo_of_convex
          (((rest.add S.ample.nef).const_mul η0.le).add (S.nefParts.2.1.const_mul (sub_nonneg.2 y))))).mono fun _ => le_of_eq (by simp [h₁, h]; ring)⟩).sturdy
    (a := Λ * (Λ * a)) (by positivity) (by positivity) (even.mono le_rfl (by grw [x₂, one_mul]))
  have lines := IsEventuallyBounded.even (G := fun _ i => S.N i • S.L) p S.big (by positivity) S.am₁ small S.under₁
    (both S holds.edge S.L S.am₁ S.under₁ (fun r i => ⟨up r i, top r i, S.rest r i⟩) (by simp) (by simp [D]) (one_le_pow₀ (n := 3) Λ1)) Nat.add_one_pos (fun r i => dom₁ r i pos least)
    ((spread (a := Λ ^ 2 * (Λ * a)) (e := p.e) holds ⟨pos, lower⟩ (by positivity) (by unfold StabilityConstantsPrice.e; positivity)
      (unit.mono le_rfl (by linarith [mul_le_mul_of_nonneg_right x₃ (by positivity : 0 ≤ Λ * (Λ * a)), le_mul_of_one_le_left A0.le Λ1]))).mono le_rfl
      (by linarith [mul_le_mul_of_nonneg_right x₄ (by positivity : 0 ≤ Λ ^ 2 * (Λ * a))]))
  have blur := holds.blur (Λ ^ 4 * (Λ * a)) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ Λ1) (one_le_mul_of_one_le_of_one_le Λ1 a1)) fun ω lim =>
    (lines ((1 + cost d 1) * ω ·) (by simpa using lim.const_mul _)).mono fun r k => k.mono fun i k _ _ _ fine firm _ =>
      k.mono (c := Λ ^ 4 * (Λ * a)) le_rfl (by grw [x₂]; linarith) fine (firm.less (S.am₁ r i) (S.under₀ r i) (S.below r i)) trivial
  obtain ⟨⟨f⟩, big, B, B0, norm⟩ := holds.fast
  let T : Ladder X' H δ K := { S with
    big, under := ⟨S.under.1, S.under.2⟩, wall η z := (S.wall η z).mono fun _ ⟨k, a, b, c, near⟩ => ⟨k, a, b, c, near.pull (show X.Hom X' (LinearMap.id (R := ℝ)) from f)⟩ }
  replace small r (i : T.I) := areSmall (S := T) r i pos least
  have edge (w) (m : w ∈ [S.G, S.L, S.z]) := Fibres.Polytope.deep_faster f (holds.edge w m) (.of_forall fun i =>
    ⟨S.am i, forall_mem_insert.2 ⟨(dom i pos low (.tail _ m)).1, forall_mem_singleton.2 (dom (S := S) (w := S.V) i pos low (.head _)).1⟩⟩)
  have thin r i := isUnder_smul (x := ((r + 1 : ℕ) : ℝ)⁻¹) (T.am₁ r i) ⟨by positivity, Nat.cast_inv_le_one _⟩
  have moved := IsEventuallyBounded.union (D := fun r i => {(T.n r i • T.V).1, (T.N i • T.V).1}) (G := fun _ i => T.N i • T.G) (Z := fun r i => T.N i • T.Z r) (V := fun r i => T.n r i • T.V)
    p T.big (by positivity) T.am₁ (fun r i _ m => small r i _ (.inr m)) thin (both T edge (b := c * Λ ^ 4) T.G T.am₁ thin (fun r i => ⟨up r i, top r i,
      ((T.under₁ r i).2.const_mul (by positivity : 0 ≤ ((r + 1 : ℕ) : ℝ)⁻¹)).congr fun _ => mul_sub ..⟩) (by simp) (by simp) (by grw [← one, ← Λ1]; simp))
    (fun r i => ⟨.inl rfl, forall_mem_insert.2 ⟨(dom₁ (S := T) r i pos least).imp_right (⟨_, rfl, ·⟩), forall_mem_singleton.2 (small r i _ (.inl rfl))⟩,
      le_of_eq_of_le (by simp only [n, Submodule.coe_smul]; module) ((smul_le_smul_of_nonneg_left (T.moved r).2.2 (T.pos i).le).trans_eq (smul_add ..))⟩) (blur.mono le_rfl (mul_assoc ..).ge)
  have layers := IsEventuallyBounded.layers (a := c * Λ ^ 6 * a) (D := fun _ i => {(T.N i • T.V).1}) (G := fun r i => T.n r i • T.V) p T.big (by positivity) T.am₁ (fun r i _ m => small r i _ (.inr (.inr m))) Nat.add_one_pos
    (fun r i => congrArg Subtype.val (by unfold n; match_scalars; field_simp)) (moved.mono le_rfl (by grw [x₂]; linarith))
  have final := IsEventuallyBounded.widen (t := fun _ => t) (h := fun _ => T.h) (g := fun r i => T.N i • T.g r) (ε := 5 * p.c ^ 4 * (c * Λ ^ 6 * a)) (fun _ => T.am) widens w1 B0 (by positivity) T.big
    (fun r i => ⟨wall r i, finite_singleton _, forall_mem_singleton.2 ((dom (S := T) (w := T.V) i pos low).imp_right (⟨_, rfl, ·⟩))⟩) (fun _ => norm) (by positivity)
    (fun η η0 => (T.wall η η0).mono fun r ⟨k, ck, dom, le, near⟩ i => have N0 := (T.pos i).le; ⟨T.N i • k, ck.const_mul N0,
      ((dom.const_mul N0).add (IsConvex.const_mul T.ample.nef (zero_le_one.trans K1))).congr fun _ => by simp [h]; ring, smul_le_smul_of_nonneg_left le N0,
      ((near.smul N0).add (pseudo_of_convex (IsConvex.const_mul T.ample.nef η0.le))).mono fun _ => le_of_eq (by simp [h]; ring)⟩) layers
  exact deep_of_caps (T.am · |>.nef) (by positivity) fun ω lim => (final ω lim).exists.elim fun _ k => k.mono fun _ k => k.mono le_rfl (le_of_eq (by ring))

end FormsAsCovers.Summit.Far.Long.Ladder
