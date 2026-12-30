import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.AlmostContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.PatchTranslate

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P : Type} [Divisors P] {n m q : ℕ} [Grand.HasField n]

def Class.IsSlow (ζ : Class P) (pr : P → Graph.Pair n) (z b V : P → ℝ) (H Z : P × ℝ → ℝ) (κ : TheoryConstantsCost) : Prop :=
  ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∃ s > 0, ∃ l : ℕ, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ᶠ N in atTop, ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Pulls ρ → Pulls σ →
    (∀ y, Takes pr g (ρ y).1 (σ y).1 ∧ (σ y).2 = (ρ y).2) → ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ N' ≥ N,
      (∀ φ ∈ ({ρ, σ} : Set _), R • T.H - H ∘ φ ∈ T.Nef ∧ T.H - N' • Z ∘ φ ∈ T.Nef) → T.Dom (s / N') (fun y => z (ρ y).1) → ∀ᶠ j in atTop,
        NormOn T (T.LiesOn fun y => V (ρ y).1 - l * (z (ρ y).1 + b (ρ y).1)) (rename (· ∘ ρ) (ζ.line V j) - rename (· ∘ σ) (ζ.line V j)) (ε / N')

variable {pr : P → Graph.Pair n} {κ : TheoryConstantsCost} {z b V W : P → ℝ} {ζ : Class P} {t : ℕ → Term P} {l : ℕ → ℕ}

theorem Class.IsSlow.mono {H H' Z Z'} (x : IsConvex (H' - H)) (y : IsConvex (Z' - Z)) (h : ζ.IsSlow pr z b V H Z κ) : ζ.IsSlow pr z b V H' Z' κ := fun R one ε p =>
  (h R one ε p).imp fun _ => .imp_right <| .imp fun _ h => h.mono fun _ h i => ((h i).and (eventually_ge_atTop 1)).mono fun _ h Y _ ρ σ r s e => by
    filter_upwards [h.1 Y ρ σ r s e, r.above x y, s.above x y] with T k a b fit N big nef
    exact k fit N big (by
      simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at nef ⊢; exact ⟨nef.1.imp a.1 (a.2 (h.2.trans big)), nef.2.imp b.1 (b.2 (h.2.trans big))⟩)

theorem exists_scale {N : ℝ} (big : 1 ≤ N) : ∃ k : ℕ, k + 1 ≤ N ∧ N / 2 ≤ k + 1 := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' ((Nat.one_le_floor_iff N).2 big)
  have lo := Nat.floor_le (zero_le_one.trans big); have hi := Nat.lt_floor_add_one N
  rw [e, Nat.cast_succ] at lo hi
  exact ⟨k, lo, by linarith [k.cast_nonneg (α := ℝ)]⟩

theorem fitted_both {G G' : P → ℝ} {Φ : _ → Prop} (h : ∀ᶠ x in fitted κ G ⊓ fitted κ G', Φ x) :
    ∀ᶠ T in (whole P).rich, Fit κ T → ∀ R one, R • T.H - G ∈ T.Nef → R • T.H - G' ∈ T.Nef → Φ ⟨T, R, one⟩ :=
  let ⟨_, a, _, b, k⟩ := Filter.eventually_inf.1 h; ((fitted_iff.1 a).and (fitted_iff.1 b)).mono fun _ h f R one x y => k _ ⟨h.1 f R one x, h.2 f R one y⟩

theorem back_eq {Y} {T : Sheaves Y} {F : Setup (whole (Inert P))} {θ R} {ρ : Y → P} {p : 0 < R⁻¹} (mem : θ ∈ F.polys) : rename (Push.inert T ρ p).map θ = Steady.back R ρ θ :=
  MvPolynomial.hom_congr_vars (f₁ := (rename _).toRingHom) (f₂ := (rename _).toRingHom) (by ext1; simp) (fun u i _ => by
    simpa using! congrArg (X (R := ℝ) ∘ (Push.inert T ρ p).map) (inert_div (Setup.tame_div (MvPolynomial.mem_supported.1 mem i))).symm) rfl

variable {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)} (h : Stock κ m q z V W ζ t l F Z τ Z' V' π)
include h

theorem Stock.side (i : ℕ) : ∃ b > (0 : ℝ), ∀ (Y : Type) [Divisors Y] {σ : Y → P × ℝ}, Pulls σ → ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ), ∀ n k : ℕ, ∀ᶠ l in atTop, ∀ᶠ δ in 𝓝[>] 0,
    letI S := (x.push σ).sheaves
    ∀ {r G χ M E}, 0 < r → S.Dom r (point (V ∘ down) coord) → S.Dom (1 / (k + 1)) F.z → x.T.IsTest (fun _ => True) 1 χ → x.T.LiesOn G M →
      (∀ y, G y ≤ (h.frames.data h.sound).deep l (.of (σ y))) → (∃ a, ∀ y, 0 < G y → G y ≤ (patch π i).part (W ∘ down) n a (.of (σ y))) → b * (1 / (k + 1)) * x.T.mass M ≤ E →
      b / (n + 1) * (x.T.mass M + Near.slope x.T δ M ((x.push σ).map F.z)) ≤ E → Side G (fun y => W (σ y).1) ((patch π i).pull (Inert.of ∘ σ)) n
        (S.op (π.cycle (point (V ∘ down) coord) i) χ M) (S.op (X (point (V ∘ down) coord) * π.Θ i) χ M) E (r * (fee F * ((i + 2) ^ q * 1)) * x.T.mass M) := by
  have dD := Setup.tame_div h.sound.tame; have dW := h.sound.band.dW; have de : π.e i ∈ _ := (h.good i).valid.3.1
  obtain ⟨⟨a, pa, outer⟩, b, pb, frozen⟩ := And.intro ((h.good i).exists_outer (h.fine i) dD le_sup_right h.frames.half) ((h.good i).exists_frozen (h.fine i) dD le_sup_right h.frames.half)
  refine ⟨max a b, by positivity, fun Y _ σ s => eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun k => ?_⟩
  filter_upwards [h.frames.late h.sound s ((outer (1 / (k + 1)) (by positivity)).and (eventually_all.2 fun a : Finset.Icc (-(n + 1) : ℤ) (n + 1) => frozen n (a.1 / (n + 1)))),
    h.frames.unit s ((price_eventually_theory_constants_eq F).and (Eventually.and (True.Wall.theories_wider (F := F) (h.sound.bounded i).norm) (F.rich (eventually_all.2 fun a => eventually_countable_forall.2 fun l : ℕ =>
      Space.eventually_inf ((h.good i).valid.part_div dW n a) (h.sound.band.deep l)))))] with x late ⟨⟨price, norm, inf⟩, long⟩
  refine (late long).mono fun l ⟨outer, frozen⟩ => (eventually_all.2 frozen).mono fun δ frozen r G χ M E pr dom fibre t on deep cover x₁ x₂ => ?_
  have lies {u} (d : u ∈ (whole (Up P)).Div) (le : ∀ y, 0 < G y → G y ≤ u (.of (σ y))) : (x.push σ).sheaves.LiesOn u M := by rw [← inert_div d, Push.liesOn_comp]; exact on.mono le
  replace t := (Push.isTest (π := x.push σ)).2 t; replace deep := lies (h.sound.band.deep l) fun y _ => deep y
  have := x.T.mass_nonneg M; have := slope_nonneg (T := x.T) (δ := δ) (M := M) (z := (x.push σ).map F.z)
  refine ⟨cover.imp (Option.rec id fun _ => id), fun _ => (h.good i).valid.1 _, fun le => (outer fibre t (lies (u := (7 : ℝ) • W ∘ down - (8 : ℝ) • π.e i) (by divisor) le) deep).trans (x₁.trans' (by grw [← le_max_left])),
    fun c le => (frozen c t (inf (some c) l M (lies ((h.good i).valid.part_div dW n _) le) deep)).trans (x₂.trans' ?_), price.1 ▸ ?_⟩
  · grw [← le_max_right, mul_one]; exact (congrArg (fun u => b / (n + 1) * (x.T.mass M + x.T.mass (x.T.cone u M) / |δ|)) (map_smul (x.push σ).map δ F.z)).le
  rw [op_mul]; exact (isTest_of_dom thick_top (norm thick_top t) pr dom).le trivial

set_option maxHeartbeats 1600000 in
theorem Stock.isSlow (cb : IsConvex b) (pb : 0 ≤ b) (base : ∀ p q, (pr p).det = (pr q).det → b p = b q)
    (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q)
    (drift : ∀ i, ∀ η > 0, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → IsPlaceComparison F.z (b ∘ down) (π.e i) (π.w i) (π.Θ i) (Takes (pr ∘ down) g) η)
    (torsion : ∀ ε > 0, ∃ l : ℕ, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Pulls ρ → Pulls σ → (∀ y, Takes pr g (ρ y).1 (σ y).1 ∧ (σ y).2 = (ρ y).2) →
      ∀ C : Y → ℝ, IsConvex (-C) → (∀ y, 0 < C y → C y ≤ F.z (.of (ρ y)) ∧ l * z (ρ y).1 < V (ρ y).1) → ∀ R > 0, ∀ k : ℕ, ∀ᶠ j in atTop, ∀ᶠ T in (whole Y).rich,
        Fit κ T ∧ T.Dom (1 / (k + 1)) (R⁻¹ • point (V ∘ down) coord ∘ Inert.of ∘ ρ) ∧ (∀ φ ∈ ({ρ, σ} : Set _), R • T.H - ((F.H + (k + 2 : ℝ) • Z.1) ∘ Inert.of) ∘ φ ∈ T.Nef) →
          NormNear T (F.z ∘ Inert.of ∘ ρ) C (Steady.back R ρ ((ζ.pull down).poly (point (V ∘ down) coord) j) - Steady.back R σ ((ζ.pull down).poly (point (V ∘ down) coord) j)) (ε / (k + 1))) :
    ζ.IsSlow pr z b V (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ := fun R one ε pε => by
  obtain ⟨S, pS, total⟩ := h.sound.exists_sum q
  have := κ.one_le; have := local_to_sheaf_const_pos F; have dW := h.sound.band.dW; have two : 1 ≤ R + 2 := by linarith
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε ((R + 2) ^ (m + 1 + 1) * (2 ^ κ.C) ^ 2 * κ.K * 2 * (S * (3 + 2 * fee F) + 2))
  obtain ⟨⟨I, tail⟩, L, torsion⟩ := And.intro (h.tail η pη).exists (torsion η pη)
  choose a pa side using h.side
  obtain ⟨A, pA, top⟩ := ((eventually_gt_atTop 0).and ((range I).eventually_all.2 fun i _ => eventually_ge_atTop (a i))).exists
  refine ⟨η / A / 2, by positivity, L + 8, ?_⟩
  filter_upwards [torsion, (range I).eventually_all.2 fun i _ => drift i η pη] with g torsion drift mem
  choose! C tube using fun i m => (drift i m mem).tube
  choose! B form using fun i m => h.frames.exists_drift (r := fun p q => Takes (pr ∘ down) g p q ∧ 0 < min (π.e i p) (π.e i q)) (h.sound.bounded i).mem fun _ v =>
    ((drift i m mem).form v).imp fun _ => .imp_right fun k => ⟨_, fun p q r => k p q r.1 (lt_min_iff.1 r.2).1 (lt_min_iff.1 r.2).2⟩
  filter_upwards [eventually_forall_ge_atTop.2 ((eventually_ge_atTop 1).and ((eventually_ge_atTop (η / A)).and
    ((range I).eventually_all.2 fun i _ => (tendsto_id.const_div_atTop (B i * fee F)).eventually_le_const pη)))] with N₀ large Y _ ρ σ r s moved
  replace same y := same _ _ (moved y).1.2
  have ez y : F.z (.of (σ y)) = F.z (.of (ρ y)) := by rw [h.frames.fibre]; exact (same y).1
  have u₁ := Pulls.of.comp r; have u₂ := Pulls.of.comp s
  let G y := V (ρ y).1 - (L + 8 : ℕ) * (z (ρ y).1 + b (ρ y).1)
  have concavity : IsConvex (-G) := (Pulls.fst.comp r (h.frames.concave.add (((pulls_origin (u := z ∘ down) (h.frames.fibre ▸ h.sound.band.convex)).add cb).const_mul (L + 8).cast_nonneg))).congr
    fun _ => (neg_add_eq_sub ..).trans (neg_sub ..).symm
  have on y (p : 0 < G y) : G y ≤ W (ρ y).1 ∧ L * z (ρ y).1 < V (ρ y).1 ∧ 16 * b (ρ y).1 ≤ W (ρ y).1 := by
    have := h.frames.le (ρ y).1; have x := h.frames.nonneg (ρ y).1; have y : 0 ≤ b (ρ y).1 := pb _
    dsimp [G] at p ⊢; push_cast at p ⊢; refine ⟨?_, ?_, ?_⟩ <;> linarith [mul_nonneg L.cast_nonneg x, mul_nonneg L.cast_nonneg y]
  obtain ⟨u, up, dn, eu⟩ := F.unit
  let piece (n l : ℕ) (c : range I → _ × _) : Y → ℝ := (univ : Finset (Option (range I))).inf' univ_nonempty fun i => i.elim ((h.frames.data h.sound).deep l ∘ Inert.of ∘ ρ) fun i =>
    (patch π i).part (W ∘ down) n (c i).1 ∘ Inert.of ∘ ρ ⊓ (patch π i).part (W ∘ down) n (c i).2 ∘ Inert.of ∘ σ
  have div n l c : piece n l c ∈ (whole Y).Div := Finset.inf'_induction (p := (· ∈ (whole Y).Div)) _ _ (fun _ a _ b => Space.inf_div a b) <| by
    rintro (_ | i) -
    exacts [u₁.div (h.sound.band.deep l), Space.inf_div (u₁.div ((h.good i).valid.part_div dW n _)) (u₂.div ((h.good i).valid.part_div dW n _))]
  have cut n l := eventually_local (Y := whole Y) concavity (Option.elim · (F.z ∘ Inert.of ∘ ρ) (piece n l)) (Option.rec (u₁.div F.dom.div) (div n l)) (c := l + 1) (by simp) fun y p => by
    have le := (on y p).1
    refine (le_total (W (ρ y).1) ((l + 1) * F.z (.of (ρ y)))).elim (⟨none, le.trans ·⟩) fun _ => ?_
    choose c x using fun i => Term.exists_part (t := patch π i) (W := W ∘ down) (p := .of (ρ y)) n ((h.good i).weight _) (p.trans_le le)
    choose d x' using fun i => Term.exists_part (t := patch π i) (W := W ∘ down) (p := .of (σ y)) n ((h.good i).weight _) (p.trans_le (le.trans (same y).2.2.ge))
    have less := (div_le_self (b := (l + 1 : ℝ)) p.le (by simp)).trans le
    refine ⟨some fun i => (c i, d i), (div_le_iff₀' (by positivity)).1 ?_⟩
    simp only [Option.elim_some, piece, Finset.inf'_apply, le_inf'_iff]
    rintro (_ | i) -
    exacts [(div_le_iff₀' (by positivity)).2 (show _ ≤ _ * (W (ρ y).1 - l * F.z (.of (ρ y))) by nlinarith [l.cast_nonneg (α := ℝ)]), le_min (less.trans (x i)) (less.trans ((same y).2.2.ge.trans (x' i)))]
  have each {σ : Y → _} (s : Pulls σ) := (fitted_iff.1 ((range I).eventually_all.2 fun i _ => side i Y s)).and <| (s.long F h.frames.dim h.frames.div h.frames.dom tail).and <| (h.op_line s).and <|
    (eventually_nef (Y := whole Y) (s (Pulls.of Z.2))).and (eventually_nef (Y := whole Y) (s (Pulls.of (h.frames.dom _ (.inl rfl)).2)))
  filter_upwards [each r, each s, eventually_countable_forall.2 fun n => eventually_countable_forall.2 (cut n), Space.eventually_inf (div_of_concave concavity) (u₁.div (Space.mem_div up)),
    eventually_countable_forall.2 fun k => eventually_rich_atTop_swap (torsion mem Y ρ σ r s moved (G ⊓ u ∘ Inert.of ∘ ρ) (neg_inf G _ ▸ (whole Y).sup_mem concavity (u₁ dn))
      (fun y p => ⟨eu ▸ (min_le_right ..).trans (le_max_left ..), (on y (lt_min_iff.1 p).1).2.1⟩) (R + 2) (by positivity) k),
    fitted_both ((range I).eventually_all.2 fun i m => form i m Y r s (inf_div (u₁.div (h.good i).valid.3.1) (u₂.div (h.good i).valid.3.1)) fun y p => ⟨(moved y).1, p⟩)]
    with T ⟨s₁, l₁, e₁, n₁⟩ ⟨s₂, l₂, e₂, n₂⟩ cut inf torsion form fit N big nef fibre
  obtain ⟨big, long, slow⟩ := large N big
  obtain ⟨k, lo, hi⟩ := exists_scale big
  have above {σ} (n : (Z.1 ∘ Inert.of) ∘ σ ∈ T.Nef ∧ ((Z' - Z.1) ∘ Inert.of) ∘ σ ∈ T.Nef) (x : R • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef ∧ T.H - N • (Z' ∘ Inert.of) ∘ σ ∈ T.Nef) :
      (R + 2) • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef ∧ (R + 2) • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ ∈ T.Nef ∧ (R + 2) • T.H - ((F.H + (k + 2 : ℝ) • Z.1) ∘ Inert.of) ∘ σ ∈ T.Nef :=
    have one {c : ℝ} (le : c ≤ 2 * N) := add_mem (add_mem x.1 (T.Nef.smul_mem zero_le_two x.2)) (T.Nef.smul_mem (sub_nonneg.2 le) (add_mem n.1 n.2))
    ⟨by convert one (c := 0) (by linarith) using 1; ext; dsimp; ring, by convert one (c := 1) (by linarith) using 1; ext; dsimp; ring,
      by convert add_mem (one (c := k + 2) (by linarith)) (T.Nef.smul_mem (r := (k + 2 : ℝ)) (by positivity) n.2) using 1; ext; dsimp; ring⟩
  obtain ⟨⟨a₁, b₁, c₁⟩, a₂, b₂, c₂⟩ := And.intro (above n₁ (nef ρ (.inl rfl))) (above n₂ (nef σ (.inr rfl)))
  obtain ⟨⟨t₁, l₁⟩, t₂, l₂⟩ := And.intro (l₁ fit _ two a₁ N big (nef ρ (.inl rfl)).2) (l₂ fit _ two a₂ N big (nef σ (.inr rfl)).2)
  have pR := inv_pos.2 (one_pos.trans_le two); have pN := inv_pos.2 (one_pos.trans_le big)
  obtain ⟨j, low, high⟩ := exists_scale (N := N / (η / A / 2)) ((one_le_div (by positivity)).2 (by linarith))
  obtain ⟨n, fine⟩ := exists_nat_one_div_lt (show 0 < min (η * N⁻¹ / A) (η / 4) by positivity)
  have mz : (Push.inert T σ pR).map F.z = (Push.inert T ρ pR).map F.z := by rw [h.frames.fibre]; exact funext fun y => congrArg (_ * ·) (same y).1
  replace fibre : T.Dom (1 / (j + 1)) ((Push.inert T ρ pR).map F.z) := h.frames.fibre ▸ (fibre.smul ((abs_of_pos pR).trans_le (inv_le_one_of_one_le₀ two))).mono (by grw [low, one_div_div, one_mul])
  filter_upwards [t₁ _ l₁, t₂ _ l₂, torsion k, (tendsto_atTop_mono h.late tendsto_id).eventually ((range I).eventually_all.2 fun i m =>
    ((s₁ fit _ two b₁ i m n j).and (s₂ fit _ two b₂ i m n j)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 * C i)))] with J t₁ t₂ torsion sides
  refine normOn_of_one fun χ test M lies => ?_
  let Δ θ := (Push.inert T ρ pR).sheaves.op θ χ - (Push.inert T σ pR).sheaves.op θ χ
  have eΔ θ : Δ θ = T.op (rename (Push.inert T ρ pR).map θ - rename (Push.inert T σ pR).map θ) χ := by rw [map_sub, ← Push.op_eq, ← Push.op_eq]; rfl
  have add θ : T.Additive (fun _ => True) (Δ θ) := eΔ θ ▸ thick_top.additive_op test.1 _
  obtain ⟨c, pc, ec⟩ : ∃ c ≥ 0, S * (3 + 2 * fee F) = c := ⟨_, by positivity, rfl⟩
  have vertical M (x : T.LiesOn G M) (y : T.LiesOn (F.z ∘ Inert.of ∘ ρ) M) : |Δ ((ζ.pull down).poly (point (V ∘ down) coord) J) M| ≤ (c + 2) * η * N⁻¹ * T.mass M := by
    have := T.mass_nonneg M
    rw [eΔ, back_eq (h.mem J), back_eq (h.mem J)]
    grw [(torsion ⟨fit, (Push.dom.1 l₁.point).mono (by grw [lo, one_div]), by simpa only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] using And.intro c₁ c₂⟩ test (test.mono (by simp))).le
      (inf M x (by rw [← eu] at y; exact liesOn_sup_zero ▸ y)), ← hi, ← show 0 ≤ c from pc]; apply le_of_eq; field_simp; ring
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, e₁ J two M test, e₂ J two M test, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (cut n (l J) (Δ _) (κ.K * ((c + 2) * η * N⁻¹ + (c + 2) * η * N⁻¹)) (by positivity) (add _) (fun x M firm => ?_) M lies) (by positivity)).trans
    (by have := T.mass_nonneg M; grw [← small, ec, Objects.cost, fit.rules.const]; apply le_of_eq; ring)
  obtain _ | x := x
  · exact (vertical M (firm.mono inf_le_right).liesOn (firm.mono inf_le_left).liesOn).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left (by positivity) κ.one_le)) (T.mass_nonneg M))
  refine fit.rules.abs_le ((Push.inert T ρ pR).nonneg F.nonneg) (Push.dom.1 l₁.fibre) pN (add _) (by positivity) (by positivity)
    (fun K i y => vertical K ((firm.inherits i).mono inf_le_right).liesOn (by rw [h.frames.fibre] at y ⊢; exact y.of_smul)) ?_
  filter_upwards [(range I).eventually_all.2 fun i m => ((sides i m).1.1.and (sides i m).1.2).and (form fit _ two b₁ b₂ i m)] with δ all K inherits
  have lies : T.LiesOn (piece n (l J) x ⊓ G) K := (firm.inherits inherits).liesOn
  have below i y := (min_le_left _ (G y)).trans ((inf'_le _ (mem_univ i) : piece n (l J) x ≤ _) y)
  have := T.mass_nonneg K; have := slope_nonneg (T := T) (δ := δ) (M := K) (z := (Push.inert T ρ pR).map F.z)
  obtain ⟨E, pE, eE⟩ : ∃ E ≥ 0, E = η * (N⁻¹ * T.mass K + Near.slope T δ K ((Push.inert T ρ pR).map F.z)) := ⟨_, by positivity, rfl⟩
  have mass : η * (N⁻¹ * T.mass K) ≤ E := by grw [eE, ← slope_nonneg, add_zero]
  have one i (m : i ∈ range I) : |Δ (π.cycle (point (V ∘ down) coord) i) K| ≤ (i + 2) ^ q * ((3 + 2 * fee F) * E) := by
    have x₁ : a i * (1 / (j + 1)) * T.mass K ≤ E := by grw [top i m, ← high, ← mass]; apply le_of_eq; field_simp
    have x₂ : a i / (n + 1) * (T.mass K + Near.slope T δ K ((Push.inert T ρ pR).map F.z)) ≤ E := by
      grw [top i m, div_eq_mul_one_div, fine.le, min_le_left, mul_div_cancel₀ _ pA.ne', eE, mul_assoc, mul_add, mul_le_of_le_one_left slope_nonneg (inv_le_one_of_one_le₀ big)]
    have v := (all i m).1.1 pN l₁.point (Push.dom.2 fibre) test lies (below none) ⟨_, fun y _ => (below (some ⟨i, m⟩) y).trans (min_le_left ..)⟩ x₁ x₂
    have w := (all i m).1.2 pN l₂.point (Push.dom.2 (mz ▸ fibre)) test lies (fun y => (below none y).trans congr($((same y).2.2) - (l J : ℝ) * $(ez y)).ge)
      ⟨_, fun y _ => (below (some ⟨i, m⟩) y).trans (min_le_right ..)⟩ x₁ (mz ▸ x₂)
    rw [funext (same · |>.2.2)] at w
    by_cases! some : ∃ y, 0 < (piece n (l J) x ⊓ G) y
    swap
    · rw [(add _).zero trivial (lies.mass_eq some), abs_zero]; positivity
    refine (v.compare w pE pη.le some (fun y p => ?_) (fun y => (drift i m mem).weight (moved y).1) fun le => ?_).trans ?_
    · have deep : 0 < W (ρ y).1 - l J * F.z (.of (ρ y)) := p.trans_le (below none y)
      have := mul_le_mul_of_nonneg_right (sides i m).2 (F.nonneg (.of (ρ y))); have := (on y (lt_min_iff.1 p).2).2.2
      exact ⟨fun ne => show 8 * π.e i (.of (ρ y)) ≤ 8 * π.e i (.of (σ y)) + _ by linarith [show _ ≤ _ + b (ρ y).1 from tube i m (.of (ρ y)) (.of (σ y)) (.inl (moved y).1) ne],
        fun ne => show 8 * π.e i (.of (σ y)) ≤ 8 * π.e i (.of (ρ y)) + _ by
          linarith [ez y ▸ base _ _ (moved y).1.2 ▸ show _ ≤ _ + b (σ y).1 from tube i m (.of (σ y)) (.of (ρ y)) (.inr (moved y).1) ne]⟩
    · refine le_of_eq_of_le (congrArg _ ((congrFun (eΔ _) K).trans ?_)) (((all i m).2 (isTest_of_dom thick_top test pN (Push.dom.1 l₁.point)) (lies.of_le 8 le)).trans ?_)
      · rw [map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, show (Push.inert T σ pR).map (point (V ∘ down) coord) = (Push.inert T ρ pR).map (point (V ∘ down) coord) from
          funext fun y => congr((R + 2)⁻¹ * max (min $((moved y).2) $((same y).2.1)) 0), ← mul_sub, mul_comm, map_mul]; rfl
      grw [show T.price 1 = fee F from (Near.exists_bound _).choose_spec.2 T (fit.rules.const.trans h.frames.dim.symm), eE, ← T.mass_nonneg K, mul_zero, zero_add, ← slow i m]
      apply le_of_eq; dsimp; ring
    grw [div_eq_mul_one_div 4, fine.le, min_le_right, add_mul 3, mul_add _ (3 * E)]
    exact add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)]))) (by grw [← mass]; apply le_of_eq; ring)
  have first : |Δ (π.upto (point (V ∘ down) coord) I) K| ≤ c * E := by
    rw [show Δ (π.upto (point (V ∘ down) coord) I) K = ∑ i ∈ range I, π.c i * Δ (π.cycle (point (V ∘ down) coord) i) K by simp [Δ, Patches.upto, mul_sub]]
    grw [abs_sum_le_sum_abs, ← ec, ← total (range I), sum_mul, sum_mul]
    exact sum_le_sum fun i m => by grw [abs_mul, one i m]; apply le_of_eq; ring
  have rest : _ ≤ η * N⁻¹ * 1 * T.mass K + η * N⁻¹ * 1 * T.mass K := norm_sub_le_of_le (E := ℝ)
    (t₁ (Push.isTest.2 test) (M := K) (by rw [Push.liesOn_comp, ← inert_div (h.sound.band.deep _)]; exact lies.mono fun y _ => below none y))
    (t₂ (Push.isTest.2 test) (M := K) (by
      rw [Push.liesOn_comp, ← inert_div (h.sound.band.deep _)]; exact lies.mono fun y _ => (below none y).trans congr($((same y).2.2) - (l J : ℝ) * $(ez y)).ge))
  refine le_of_eq_of_le (congrArg _ (by simp only [Δ, map_sub, LinearMap.sub_apply, Pi.sub_apply]; ring)) ((norm_add_le_of_le (E := ℝ) first rest).trans ?_)
  rw [eE, ← sub_nonneg]; generalize Near.slope T δ K _ = a at this; ring_nf; positivity

end FormsAsCovers.Summit.Exact
