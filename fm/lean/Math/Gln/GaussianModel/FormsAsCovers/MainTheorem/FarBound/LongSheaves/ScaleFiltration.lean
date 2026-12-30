import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Induction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.ProductWithLines

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport Layers Layers.Family
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Summit.Boundary (Scale)

variable {P T : Type} [Divisors P] {d k : ℕ} [NeZero d] {X : Summit.Model P d} {L Z u : P → ℝ} {δ K : ℝ} (Λ : Lined X k L) (S : Scale X) (t : S.I → Test S.H)

def Blurred (𝓑 : PointedCone ℝ (P → ℝ)) (W : P → ℝ) (c : ℝ) (X' : Summit.Model P d) : Prop := (Nonempty (X.Hom X' id) ∧ X'.IsBig S.H.1 ∧
    ∃ B > (0 : ℝ), ∀ᶠ i in S.l, ∀ ⦃Y : X'.Over⦄ ⦃E : Y.Cx S.H⦄, IsThick E → |value (t i) E| ≤ B * size (S.fits.family.h i) E) ∧
  ∃ δ > (0 : ℝ), ∀ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∃ ϖ, Tendsto ϖ (𝓝[>] 0) (𝓝 0) ∧
  ∀ ⦃g : Deg S.H⦄, g.1 ∈ 𝓑 → 0 ≤ g.1 → ∀ x ∈ Ioc (0 : ℝ) 1, ∀ D : Set (P → ℝ), D.Finite →
    (∀ u ∈ D, 0 ≤ u ∧ IsConvex (δ • (S.B.1 + g.1) + u) ∧ δ • (S.B.1 + g.1) - u ∈ 𝓑) → (∃ u ∈ D, u ≤ δ • W⁺) → (∀ u ∈ D, u ≤ δ • S.B.1) →
    letI h (x : ℝ) i : Deg S.H := ⟨S.U, S.deg⟩ + (x * S.N i) • (⟨S.B, S.mem⟩ + g); ∀ a ≥ 1,
      (∀ᶠ i in S.l, Caps X (t i) ((S.N i • ·) '' D) (h 1 i) (h x i) ϖ a) → ∀ᶠ i in S.l, Caps X' (t i) ((S.N i • ·) '' D) (h 1 i) (x • h 1 i) ω (c * a)

def OnThin (U B u z : P → ℝ) (q e a : ℝ) : Prop := ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ ⦃h v : ℕ → S.I → Deg S.H⦄ ⦃Z : Deg S.H⦄ ⦃D : ℕ → S.I → _⦄ ⦃R : ℝ⦄, letI n (r : ℕ) i := ((r + 1 : ℕ) : ℝ)⁻¹ * S.N i
  (∀ r i, IsAmple (X.self.all.rich S.H) (h r i) ∧ IsUnder X (h r i) (v r i) ∧ AreSmall X.self (D r i) (slight d • h r i) ∧ (n r i • x • u) ∘ Λ.σ r ∈ D r i ∧
    (h r i).1 = S.U.1 + S.N i • S.B.1 + (U + n r i • B) ∘ Λ.σ r) → Z.1 = e⁻¹ • (z + L) → IsConvex ((2⁻¹ : ℝ) • S.B.1 - e⁻¹ • (z + L)) → 1 ≤ R → (∀ r, ∃ R > (0 : ℝ), ∀ i, IsConvex (R • v r i - h r i).1) →
  (∀ r, ∀ᶠ i in S.l, (U + n r i • B) ∘ Λ.σ r ≤ R • (v r i).1) →
    IsEventuallyBounded X S.l (fun _ => t) D h v a fun r i _ E m => (r + 1 : ℕ) * along (h r i) (((r + 1 : ℕ) : ℝ)⁻¹ • S.N i • Z) E ≤ q * m

theorem eventually_dominates {B : (convex P).Convex} (m : u ∈ Deg B) (δ0 : 0 < δ) : ∀ᶠ x : ℝ in 𝓝[>] 0, (convex P).Dominates (δ • B.1) (x • u) := by
  obtain ⟨c, a, b⟩ := m
  filter_upwards [eventually_mem_nhdsWithin, eventually_mul c δ0] with x (x0 : 0 < x) le
  have rest := IsConvex.const_mul B.2 (sub_nonneg.2 le.le)
  exact ⟨((IsConvex.const_mul a x0.le).add rest).congr fun _ => by dsimp; ring, ((IsConvex.const_mul b x0.le).add rest).congr fun _ => by dsimp; ring⟩

theorem exists_multiple {B : (convex P).Convex} (m : u ∈ Deg B) : ∀ᶠ x : ℝ in 𝓝[>] 0, IsConvex ((2⁻¹ : ℝ) • B.1 - x • u) := (eventually_dominates m (by norm_num)).mono fun _ => And.right

def OnBoth (u v : P → ℝ) (a : ℝ) : Prop := ∀ᶠ x : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, S.fits.family.Deep t (fun i => {S.N i • x.1 • u, S.N i • x.2 • v}) a

structure Suits (𝓑 : PointedCone ℝ (P → ℝ)) (K j : ℝ) (U z W₀ W : P → ℝ) {B} (w : Λ.Walls Z K B) : Prop where
  one : 1 ≤ j
  old : Λ.IsLineInvariant z ∧ Λ.IsLineInvariant W
  le : 0 ≤ z ∧ W₀ ≤ W
  base : ∀ u ∈ [z, L, W₀⁺, w.b], u ∈ Deg S.B
  factors : S.B.1 ∈ 𝓑 ∧ (∃ y ≥ (0 : ℝ), y • S.B.1 - W₀⁺ ∈ 𝓑 ∧ W⁺ ≤ y • S.B.1) ∧ ∀ r, (j • B - (W - j • (z + L))⁺) ∘ Λ.σ r ∈ 𝓑
  ends : IsConvex (K • S.B.1 - L)
  plain (r : ℕ) : ((r + 1 : ℕ) : ℝ)⁻¹ • B ∘ Λ.σ r ∈ 𝓑
  fixed : IsConvex U ∧ 0 ≤ U ∧ IsConvex (K • S.U.1 - U)
  killer : (W - j • (z + L))⁺ ∈ Deg ⟨B, w.low.2.1⟩
  deg (r) : B ∘ Λ.σ r ∈ Deg S.H ∧ U ∘ Λ.σ r ∈ Deg S.H
  first : Λ.X₀.first ∘ Λ.f.fst ∈ Deg S.H

theorem moved_le {r x j z L a b : ℝ} (r1 : 1 ≤ r) (x0 : 0 ≤ x) (j0 : 0 ≤ j) (z0 : 0 ≤ z) (L0 : 0 ≤ L) (l : a ≤ b) :
    r⁻¹ * (x * max a 0) ≤ j * x * (z + L) + r⁻¹ * (x * max (b - j * (z + r * L)) 0) := by
  grw [show max a 0 ≤ j * (r * z + r * L) + max (b - j * (z + r * L)) 0 from max_le (by grw [← le_max_left, ← le_mul_of_one_le_left z0 r1]; simpa) (by positivity)]
  apply le_of_eq; field_simp

theorem box_le {κ x n N L o M₁ M₂ M u b u' b' g : ℝ} (κ0 : 0 < κ) (x0 : 0 < x) (mem : n ∈ Ioc 0 N) (N1 : 1 ≤ N) (L0 : 0 ≤ L) (o0 : 0 ≤ o) (p₁ : 0 ≤ M₁) (p₂ : 0 ≤ M₂) (M0 : 0 ≤ M)
    (u0 : 0 ≤ u') (b0 : 0 ≤ b') (one : |u - u'| ≤ M₁ * L) (two : |b - b'| ≤ M₂ * L) (g0 : 0 ≤ g) (le : g ≤ b + M * L) :
    letI v := κ * (u + o + M₁ * L) + n * (κ * (b + M₂ * L) + g); letI A := κ * (o + (max u' 0 + n * max b' 0))
    A ≤ v ∧ v + N * (x * L) ∈ Icc (A + N * x * L) ((1 + κ⁻¹ + (2 * κ * (M₁ + M₂) + M₂ + M) / x) * (A + N * x * L)) := by
  simp only [abs_sub_le_iff, sub_le_iff_le_add'] at one two
  have n0 := mem.1
  rw [max_eq_left u0, max_eq_left b0]
  have low : κ * (o + (u' + n * b')) ≤ κ * (u + o + M₁ * L) + n * (κ * (b + M₂ * L) + g) := by grw [one.2, two.2, ← g0]; linarith
  refine ⟨low, by linarith, ?_⟩
  calc _ ≤ κ * (o + (u' + n * b')) + n * b' + 1 * (2 * κ * M₁ * L) + n * ((2 * κ * M₂ + M₂ + M) * L) + N * (x * L) := by grw [le, one.1, two.1]; linarith
    _ ≤ κ * (o + (u' + n * b')) + (o + (u' + n * b')) + N * (2 * κ * M₁ * L) + N * ((2 * κ * M₂ + M₂ + M) * L) + N * (x * L) := by gcongr _ + ?_ + ?_ * _ + ?_ * _ + _; exacts [by linarith, mem.2]
    _ ≤ _ := (le_add_of_nonneg_right (b := κ⁻¹ * (N * x * L) + (2 * κ * (M₁ + M₂) + M₂ + M) / x * (κ * (o + (u' + n * b')))) (by positivity)).trans_eq (by field_simp; ring)

set_option maxHeartbeats 3200000 in
theorem exists_on (d k : ℕ) [NeZero d] [NeZero k] (K1 : 1 ≤ K) : ∃ q ≥ 0, ∃ C ≥ (1 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃𝓑 L z W₀ V a c X'⦄ (Λ : Lined X k L) ⦃S : Scale X⦄
    ⦃t : S.I → Test S.H⦄, S.l.IsCountablyGenerated → 1 ≤ a → 1 ≤ c → z + L ∈ Deg S.B →
    (∃ B > (0 : ℝ), ∀ᶠ i in S.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx S.H⦄, IsThick E → |value (t i) E| ≤ B * size (S.fits.family.h i) E) →
    OnBoth S t (z + L) W₀⁺ a → OnBoth S t L W₀⁺ a → Blurred S t 𝓑 V c X' → ∀ᶠ e : ℕ in atTop, ∀ ⦃Z U B W j⦄ ⦃w : Λ.Walls Z K B⦄, Suits Λ S 𝓑 K j U z W₀ W w → W - j • (z + L) ≤ V →
      OnThin Λ S t U B (W - j • (z + L))⁺ z q e a → ∀ᶠ x : ℝ in 𝓝[>] 0, Transport.Deep X' S.l (H := fun _ => S.H) t (fun i => {S.N i • x • W₀⁺}) S.fits.family.h (C * c * a) := by
  obtain ⟨q, q0, C, C1, main⟩ := Ladder.exists_deep d k (le_add_of_nonneg_left (mul_self_nonneg K))
  refine ⟨q, q0, C, C1, fun P _ X 𝓑 L z W₀ V a c X' Λ S t count a1 c1 mG norm both edge ⟨fast, δ', δ0', blur⟩ => ?_⟩
  obtain ⟨δ, main, ⟨δ0, δ1⟩, -, δ2⟩ := (main.and (Eventually.and (Ioc_mem_nhdsGT (lt_min δ0' (inv_pos.2 two_pos))) (Ioc_mem_nhdsGT (slight_pos d)))).exists
  filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually ((Eventually.curry both).and (eventually_dominates mG δ0))]
    with e ⟨ez, dz⟩ Z U B W j w ⟨j1, old, ⟨z0, low⟩, base, ⟨own, ⟨y, y0, outer, beneath⟩, inner⟩, ends, plain, ⟨cU, U0, less⟩, killer, deg, first⟩ inside thin
  simp only [List.forall_mem_cons] at base
  obtain ⟨mz, mL, mW, mb, -⟩ := base
  have K0 := zero_le_one.trans K1; have L0 := Λ.nonneg; have cL := Λ.isConvex; have b0 := w.low.1.2.1
  have up {u} (m : u ∈ Deg S.B) := Fibres.deg_le S.mem m
  have below {H : (convex P).Convex} {u} {x : ℝ} (x0 : 0 ≤ x) (c : IsConvex u) (l : IsConvex (x • H.1 - u)) : u ∈ Deg H := ⟨x, (IsConvex.const_mul H.2 x0).add c, l⟩
  have down : Deg S.H ≤ Deg S.U := S.ample.elim fun x ⟨p, l⟩ =>
    Fibres.deg_le (below (inv_pos.2 p).le S.H.2 ((IsConvex.const_mul l (inv_pos.2 p).le).congr fun _ => by dsimp; field_simp))
  have mU := Fibres.deg_le S.deg (below K0 cU less)
  have lines : IsConvex ((K * K) • S.B.1 - w.l) := ((ends.const_mul K0).add w.convex.2).congr fun _ => by dsimp; ring
  obtain ⟨⟨M₁, p₁, near₁⟩, ⟨M₂, p₂, near₂⟩, M, M0, slope⟩ := And.intro (Λ.exists_near (IsConvex.add S.U.2 cU)) (And.intro (Λ.exists_near (IsConvex.add S.B.2 w.low.1.1)) w.exists_le)
  replace near₂ p := (near₂ p).trans (mul_le_mul_of_nonneg_right (le_max_left M₂ 1) (L0 p))
  have big := le_max_right M₂ 1
  clear p₂; generalize max M₂ 1 = M₂ at near₂ big
  have p₂ := zero_le_one.trans big
  have m₁ : S.U.1 + U + Λ.X₀.first ∘ Λ.f.fst + M₁ • L ∈ Deg S.H := add_mem (add_mem (add_mem S.deg mU) first) (Submodule.smul_mem _ _ (up mL))
  have m₂ : S.B.1 + w.b + M₂ • L ∈ Deg S.B := add_mem (add_mem ((convex P).polar S.B).2 mb) (Submodule.smul_mem _ _ mL)
  obtain ⟨κ, ⟨κ0, κ1⟩, κU, κB⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) ((exists_multiple (down m₁)).and (exists_multiple m₂))).exists
  have G0 := add_nonneg z0 L0
  have tiny {u} (m : u ∈ Deg S.B) := eventually_dominates m δ0
  have more : Tendsto (fun x : ℝ => j * x) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (one_pos.trans_le j1) (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT δ0', thin, (more.prodMk tendsto_id).eventually both, tendsto_diag.eventually edge,
    ez, more.eventually (tiny (add_mem mz mL)), tiny mL, tiny mW, eventually_dominates killer δ0, more.eventually (Ioc_mem_nhdsGT δ0'),
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul y).eventually_le_const (u := δ') (by simpa)] with x ⟨x0, x1⟩ ⟨_, shallow⟩ thin eG eL ez dG dL dV dZ xj xy
  have V0 := smul_nonneg x0.le (posPart_nonneg W₀)
  have inv (r : ℕ) : ((r + 1 : ℕ) : ℝ)⁻¹ ∈ Ioc 0 1 := ⟨by positivity, Nat.cast_inv_le_one _⟩
  have cancel (r : ℕ) (x : ℝ) : ((r + 1 : ℕ) : ℝ)⁻¹ * ((r + 1 : ℕ) * x) = x := inv_mul_cancel_left₀ (by positivity) x
  have pull {u} r (c : IsConvex u) : IsConvex (((r + 1 : ℕ) : ℝ)⁻¹ • u ∘ Λ.σ r) := ((Λ.hom r).isPull.convex c).const_mul (inv r).1.le
  have wall (r p) : ((r + 1 : ℕ) : ℝ)⁻¹ * B (Λ.σ r p) ≤ ((r + 1 : ℕ) : ℝ)⁻¹ * w.b p + w.l p := by grw [w.le _, Pi.add_apply, w.old r p, w.new r p, mul_add, cancel]
  have c₂ : IsConvex (w.b + M₂ • L) := w.low.1.1.add (cL.const_mul p₂)
  let T : Ladder X S.H δ (K * K + 1) :=
  { l := S.l, N := S.N, pos := S.pos, lim := S.lim, big := S.large, U := ⟨S.U, S.deg⟩, B := ⟨S.B, S.mem⟩, U₁ := κ • ⟨_, m₁⟩, B₁ := κ • ⟨_, Fibres.deg_le S.mem m₂⟩
    V := x • ⟨_, up mW⟩, G := (j * x) • ⟨_, up (add_mem mz mL)⟩, L := x • ⟨_, up mL⟩, z := (e : ℝ)⁻¹ • ⟨_, up mG⟩
    g r := ((r + 1 : ℕ) : ℝ)⁻¹ • ⟨_, (deg r).1⟩
    u r := ⟨_, (deg r).2⟩
    Z r := ((r + 1 : ℕ) : ℝ)⁻¹ • x • (Λ.hom r).isPull.deg (H := ⟨B, w.low.2.1⟩) (deg r).1 ⟨_, killer⟩
    under := ⟨IsAmple.smul (by convert isAmple_add (X := X) (h := ⟨S.U, S.deg⟩) (g := ⟨_, m₁⟩ - ⟨S.U, S.deg⟩) S.ample <|
      ((cU.add (Λ.f.hom.isPull.convex Λ.X₀.isConvex_first)).add (cL.const_mul p₁)).congr fun _ => by simp; ring using 1; module) κ0,
      (κU.add (IsConvex.const_mul (c := 2⁻¹) S.U.2 (by norm_num))).congr fun _ => by simp; ring⟩
    nefParts := ⟨((IsConvex.add S.B.2 w.low.1.1).add (cL.const_mul p₂)).const_mul κ0.le, cL.const_mul x0.le, 
      ((κB.add dL.2).add (IsConvex.const_mul S.B.2 (sub_nonneg.2 (δ1.trans inf_le_right)))).congr fun _ => by simp; ring⟩
    more r := ⟨pull r w.low.2.1, (Λ.hom r).isPull.convex cU⟩
    rough := ⟨κ⁻¹, one_le_inv_iff₀.2 ⟨κ0, κ1⟩, c₂.congr fun _ => by simp; field_simp; ring,
      ((smul_le_smul_of_nonneg_right (x1.trans big) L0).trans (le_add_of_nonneg_left (add_nonneg S.nonneg b0))).trans_eq (inv_smul_smul₀ κ0.ne' _).symm⟩
    nonneg := ⟨smul_nonneg κ0.le (add_nonneg (add_nonneg (add_nonneg S.big.2 U0) fun _ => Λ.X₀.first_nonneg _) (smul_nonneg p₁ L0)), fun r _ => mul_nonneg (inv r).1.le (w.low.2.2.1 _)⟩
    small := by
      simp only [List.forall_mem_cons]
      exact ⟨⟨V0, dV⟩, ⟨smul_nonneg (by positivity : 0 ≤ j * x) G0, dG⟩, ⟨smul_nonneg x0.le L0, dL⟩, ⟨smul_nonneg (by positivity : 0 ≤ (e : ℝ)⁻¹) G0, dz⟩, nofun⟩
    moved r := ⟨fun _ => mul_nonneg (inv r).1.le (mul_nonneg x0.le (le_max_right ..)),
      ⟨(pull r dZ.1).congr fun _ => (mul_add ..).trans (congrArg (· + _) (mul_left_comm ..)), (pull r dZ.2).congr fun _ => (mul_sub ..).trans (congrArg (· - _) (mul_left_comm ..))⟩, fun p => by
        change _ * (x * max (W₀ p) 0) ≤ j * x * (z p + L p) + _ * (x * max (W (Λ.σ r p) - j * (z (Λ.σ r p) + L (Λ.σ r p))) 0)
        rw [old.1, old.2, Λ.new]; exact moved_le (by simp) x0.le (by positivity) (z0 p) (L0 p) (low p)⟩
    wall η η0 := by
      filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
        ((eventually_dominates mb one_pos).and (eventually_dominates mb (half_pos η0)))] with r ⟨one, two⟩
      exact ⟨⟨((r + 1 : ℕ) : ℝ)⁻¹ • w.b + w.l, up (add_mem (Submodule.smul_mem _ _ mb) (below (mul_self_nonneg K) w.convex.1 lines))⟩, (w.low.1.1.const_mul (inv r).1.le).add w.convex.1,
        (lines.add one.2).congr fun _ => by simp; ring, wall r, (((w.ge.pull (Λ.hom r)).smul (inv r).1.le).add (pseudo_of_convex (IsConvex.add two.2 two.2))).mono fun p =>
          le_of_eq (by simp [w.old r p, w.new r p]; field_simp; ring)⟩
    unit r := ⟨⟨U, mU⟩, cU, (less.add (IsConvex.const_mul (c := K * K + 1 - K) S.U.2 (by nlinarith only [K1]))).congr fun _ => by simp; ring,
      (Λ.exists_stretch cU r).elim fun M h => ⟨M / x, div_nonneg h.1 x0.le, h.2.trans_eq (show _ = _ • x • L by rw [smul_smul, div_mul_cancel₀ _ x0.ne'])⟩⟩ }
  have eq (r i p) : (T.v₁ r i).1 p = κ * (S.U.1 p + U p + Λ.X₀.first (Λ.f.fst p) + M₁ * L p) + T.n r i * (κ * (S.B.1 p + w.b p + M₂ * L p) + ((r + 1 : ℕ) : ℝ)⁻¹ * B (Λ.σ r p)) := rfl
  refine main (S := T) (t := t) count a1 c1 ⟨fast, norm, by simp only [List.forall_mem_cons]; exact ⟨eG, eL, ez, nofun⟩, fun a a1 s ω lim => ?_, ?_, ?_⟩
  · obtain ⟨ϖ, lim, blur⟩ := blur ω lim
    refine (s ϖ lim).mono fun r s => ?_
    have e (i) : T.U + (1 * S.N i) • (T.B + T.g r) = T.h₁ r i := by unfold Ladder.h₁ Ladder.h; change _ = _ + S.N i • _ + S.N i • _; module
    have f (i) : (S.N i • ·) '' {(T.Z r).1, ((r + 1 : ℕ) : ℝ)⁻¹ • T.V.1, T.V.1} = T.D r i := by rw [image_insert_eq, image_pair, smul_comm _ _ T.V.1, smul_smul _ _ T.V.1]; rfl
    have := blur (g := T.g r) (plain r) (T.nonneg.2 r) _ (inv r) {(T.Z r).1, ((r + 1 : ℕ) : ℝ)⁻¹ • T.V.1, T.V.1} (by simp) (by
      have gap := sub_nonneg.2 (δ1.trans inf_le_left)
      have key {n : ℝ} (m : n ∈ Ioc 0 1) : 0 ≤ n • x • W₀⁺ ∧ IsConvex (δ' • (S.B.1 + ((r + 1 : ℕ) : ℝ)⁻¹ • B ∘ Λ.σ r) + n • x • W₀⁺) ∧
          δ' • (S.B.1 + ((r + 1 : ℕ) : ℝ)⁻¹ • B ∘ Λ.σ r) - n • x • W₀⁺ ∈ 𝓑 :=
        ⟨smul_nonneg m.1.le V0, (((IsConvex.const_mul dV.1 m.1.le).add ((pull r w.low.2.1).const_mul δ0'.le)).add
          (IsConvex.const_mul S.B.2 (add_nonneg gap (mul_nonneg (sub_nonneg.2 m.2) δ0.le)))).congr fun _ => by dsimp; ring,
          mem_of_eq_of_mem (by module) (add_mem (add_mem (𝓑.smul_mem δ0'.le (plain r)) (𝓑.smul_mem (mul_pos m.1 x0).le outer))
            (𝓑.smul_mem (sub_nonneg.2 ((mul_le_of_le_one_left (mul_nonneg y0 x0.le) m.2).trans xy)) own))⟩
      refine forall_mem_insert.2 ⟨?_, forall_mem_insert.2 ⟨key (inv r), forall_mem_singleton.2 (by simpa only [one_smul] using! key ⟨one_pos, le_rfl⟩)⟩⟩
      change 0 ≤ ((r + 1 : ℕ) : ℝ)⁻¹ • (x • (W - j • (z + L))⁺) ∘ Λ.σ r ∧ IsConvex (δ' • (S.B.1 + ((r + 1 : ℕ) : ℝ)⁻¹ • B ∘ Λ.σ r) + ((r + 1 : ℕ) : ℝ)⁻¹ • (x • (W - j • (z + L))⁺) ∘ Λ.σ r) ∧
        δ' • (S.B.1 + ((r + 1 : ℕ) : ℝ)⁻¹ • B ∘ Λ.σ r) - ((r + 1 : ℕ) : ℝ)⁻¹ • (x • (W - j • (z + L))⁺) ∘ Λ.σ r ∈ 𝓑
      exact ⟨fun _ => mul_nonneg (inv r).1.le (mul_nonneg x0.le le_sup_right),
        (((pull r dZ.1).add ((pull r w.low.2.1).const_mul gap)).add (IsConvex.const_mul S.B.2 δ0'.le)).congr fun _ => by dsimp; ring,
        mem_of_eq_of_mem (funext fun _ => by dsimp; ring) (add_mem (add_mem (𝓑.smul_mem δ0'.le own) (𝓑.smul_mem (sub_nonneg.2 xj.2) (plain r)))
          (𝓑.smul_mem (mul_pos (inv r).1 x0).le (inner r)))⟩) ⟨_, .inl rfl, fun p => by
        change _ * (x * max (W (Λ.σ r p) - j * (z (Λ.σ r p) + L (Λ.σ r p))) 0) ≤ δ' * max (V p) 0
        grw [← show W p - j * (z p + L p) ≤ V p from inside p, old.1 r p, old.2 r p, Λ.new r p, (inv r).2, one_mul, shallow, ← le_mul_of_one_le_left (a := ((r + 1 : ℕ) : ℝ)) (L0 p) (by simp)]⟩
    simp only [f, show ∀ i, (⟨S.U, S.deg⟩ : Deg S.H) + (1 * S.N i) • (⟨S.B, S.mem⟩ + T.g r) = _ from e] at this
    have top : x • W⁺ ≤ δ' • S.B.1 := (smul_le_smul_of_nonneg_left beneath x0.le).trans (le_of_eq_of_le (by module) (smul_le_smul_of_nonneg_right (a₁ := y * x) xy S.nonneg))
    have band := (smul_le_smul_of_nonneg_left (posPart_mono low) x0.le).trans top
    refine this (forall_mem_insert.2 ⟨le_trans (fun p => ?_) top, forall_mem_insert.2 ⟨(smul_le_of_le_one_left V0 (inv r).2).trans band, forall_mem_singleton.2 band⟩⟩) a a1 s
    change _ * (x * max (W (Λ.σ r p) - j * (z (Λ.σ r p) + L (Λ.σ r p))) 0) ≤ x * max (W p) 0
    grw [(inv r).2, one_mul, old.2 r p, sub_le_self _ (mul_nonneg (zero_le_one.trans j1) (add_nonneg (z0 _) (L0 _)))]
  · refine ⟨_, _, _, _, _, Λ.under, 1 + κ⁻¹ + (2 * κ * (M₁ + M₂) + M₂ + M) / x, le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity),
      fun r => (S.lim.eventually_ge_atTop 1).mono fun i N1 => ?_⟩
    have n0 := (T.n_mem r i).1
    let A := ((S.U.1 + U) ∘ (Λ.f.pair · 0))⁺ + T.n r i • ((S.B.1 + w.b) ∘ (Λ.f.pair · 0))⁺
    have A0 : 0 ≤ A := add_nonneg (posPart_nonneg _) (smul_nonneg n0.le (posPart_nonneg _))
    have cA : IsConvex (Λ.X₀.first + A) :=
      Λ.X₀.isConvex_first.add (((Λ.f.convex (IsConvex.add S.U.2 cU)).max .zero).add (((Λ.f.convex (IsConvex.add S.B.2 w.low.1.1)).max .zero).const_mul n0.le))
    have each (p) := box_le κ0 x0 (T.n_mem r i) N1 (L0 p) (Λ.X₀.first_nonneg (Λ.f.fst p)) p₁ p₂ M0 (add_nonneg (S.big.2 _) (U0 _)) (add_nonneg (S.nonneg _) (b0 _)) (near₁ p) (near₂ p)
      (T.nonneg.2 r p) ((wall r p).trans (add_le_add (le_add_of_nonneg_of_le (S.nonneg p) (mul_le_of_le_one_left (b0 p) (inv r).2)) (slope p)))
    exact ⟨_, _, Λ.spreads (.smul ⟨cA, add_nonneg Λ.X₀.first_nonneg A0, Λ.X₀.vol_first.trans_le (Summit.Free.vol_mono (X := Λ.X₀) Λ.X₀.isConvex_first cA (le_add_of_nonneg_right A0))⟩ κ0)
      (mul_pos (S.pos i) x0), (each · |>.1), (each · |>.2.1), (each · |>.2.2)⟩
  refine thin (Z := T.z) (R := κ⁻¹ + (1 + M) / x) (fun r i => ⟨T.am₂ r i, (T.under₂ r i).add (T.more r).2, ?_, .inl (funext fun p => ?_), funext fun p => ?_⟩) rfl
    ((IsConvex.add dz.2 (IsConvex.const_mul (c := 2⁻¹ - δ) S.B.2 (by linarith only [δ1.trans inf_le_right]))).congr fun _ => by at_place; ring)
    (le_add_of_le_of_nonneg (one_le_inv_iff₀.2 ⟨κ0, κ1⟩) (by positivity)) (T.exists_ratio fun r i => ⟨by simpa using! IsConvex.zero, T.rest₂ r i⟩) fun r => ?_
  · exact Ladder.areSmall₂ (S := T) r i δ0.le δ2 (Ladder.areSmall (S := T) r i δ0.le δ2)
  · exact (mul_assoc ..).trans (mul_left_comm ..)
  · change S.U.1 p + S.N i * S.B.1 p + S.N i * (_ * B _) + U _ = S.U.1 p + S.N i * S.B.1 p + (U _ + _ * S.N i * B _); ring
  obtain ⟨M', -, near⟩ := Λ.exists_stretch cU r
  refine (S.lim.eventually_ge_atTop M').mono fun i late p => ?_
  obtain ⟨_, _, _, _, _, _, _⟩ : 0 ≤ S.U.1 p ∧ 0 ≤ U p ∧ 0 ≤ Λ.X₀.first (Λ.f.fst p) ∧ 0 ≤ L p ∧ 0 ≤ S.B.1 p ∧ 0 ≤ w.b p ∧ 0 ≤ B (Λ.σ r p) :=
    ⟨S.big.2 p, U0 p, Λ.X₀.first_nonneg _, L0 p, S.nonneg p, b0 p, w.low.2.2.1 _⟩
  have := S.pos i
  calc _ ≤ U p + S.N i * L p + S.N i * (((r + 1 : ℕ) : ℝ)⁻¹ * w.b p + M * L p) := by
        grw [← show w.l p ≤ M * L p from slope p, ← wall]
        exact add_le_add (sub_le_iff_le_add'.1 ((le_of_abs_le (near p)).trans (mul_le_mul_of_nonneg_right late (L0 p)))) ((mul_assoc ..).trans (mul_left_comm ..)).le
    _ ≤ _ := by
      change _ ≤ _ * ((T.v₁ r i).1 p + S.N i * (x * L p))
      rw [eq, show T.n r i = ((r + 1 : ℕ) : ℝ)⁻¹ * S.N i from rfl, ← sub_nonneg]; field_simp; ring_nf; positivity

end FormsAsCovers.Summit.Far.Long
