import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.RayCover

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Covers

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite GaussianFoundations.Galois
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open Middle (Legs)
open Diagonal (flatGroundFieldEmbedding)
open Robustness.Inner (Slight)
open Summit.Products.Rough (HasLengths)
open scoped ENNReal Grand.Volume NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε κ δ a x y : ℝ}

namespace RayWindowData
open Setting
variable {A : Setting E H c T k 𝓣 ε} (V : RayWindowData κ A) (j : Bool) {q : E.I × ℕ} {D : Deg H} {v u o Z z α : E.I × ℕ → Deg H}

def Displays {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (ℓ : QuaternionForms.Gauge R) (δ : ℝ) (η : ℝ≥0) (U G K Z : Submodule R V) : Prop :=
  ∀ I, ℓ U I ≤ .ofReal δ ∧ ℓ I U ≤ .ofReal δ → ℓ I G ≤ η ∧ ℓ G (I ⊔ K) ≤ η ∧ ℓ (K ⊓ I) Z ≤ η ∧ ℓ (G ⊓ Z) K ≤ η

theorem lies_shows {F U : Type} [OpField F] [AddCommGroup U] [Module Fᵐᵒᵖ U] {I S G G₀ G₁ G₂ R R₀ R₁ R₂ Z : Submodule Fᵐᵒᵖ U} {δ x y z : ℝ} (δ0 : 0 < δ) (x0 : 0 < x) (y0 : 0 < y)
    (into : Inner.Lies δ S I) (onto : Inner.Lies δ I S) (lo : G₀ ≤ S) (hi : S ≤ G₁) (sub : Z ≤ R₁) (ker : Rk R₂ Z ≤ 2 * .ofReal δ) (nest : Rk G₁ G ≤ .ofReal (y * δ))
    {w : ℝ} (w0 : 0 < w) (later : Rk G₁ G₂ ≤ .ofReal (w * (δ / 3))) (even : Rk (G₂ ⊓ R₀) R₂ ≤ .ofReal (δ / 3))
    (flat : (Rk G (G₀ ⊔ R) ≤ .ofReal (x * δ) ∧ Rk (G ⊓ R₁) R ≤ .ofReal (x * δ)) ∧ Rk (G ⊓ R) R₀ ≤ .ofReal (x * δ)) (le : x + y + w + 4 ≤ z) :
    Inner.Lies (z * δ) I G ∧ Inner.Lies (z * δ) G (I ⊔ G ⊓ R) ∧ Inner.Lies (z * δ) (G ⊓ R ⊓ I) Z ∧ Inner.Lies (z * δ) (G ⊓ Z) (G ⊓ R) := by
  obtain ⟨a, b, -, c⟩ := Covers.lies_shows (z := z) (Z := R₁ ⊓ G ⊔ R ⊓ G) (R₀ := G ⊓ R) δ0 x0 y0 into onto lo hi le_rfl ((Rk.eq_zero (by order)).trans_le bot_le) nest
    ⟨⟨flat.1.1, (Rk.mono_left (show _ ≤ G ⊓ R₁ ⊔ R by order)).trans ((Rk.sup_self ..).trans_le flat.1.2)⟩, by simp⟩ (by linarith)
  refine ⟨a, b, ?_, (Inner.Lies.of_le (by order)).trans c |>.mono (zero_add _).le⟩
  have p := (onto.trans (.of_le hi)).trans ⟨by positivity, later⟩
  exact (((Inner.Lies.mk (add_nonneg (mul_pos x0 δ0).le p.1) ((Rk.inf_inf ..).trans ((add_le_add flat.2 p.2).trans (ENNReal.ofReal_add (mul_pos x0 δ0).le p.1).ge))).trans
    (b := δ / 3) ⟨by positivity, inf_comm G₂ R₀ ▸ even⟩).trans (b := 2 * δ) ⟨by positivity, by simpa using ker⟩).mono (by nlinarith)

theorem displays_site {F V ι : Type} [OpField F] [AddCommGroup V] [Module Fᵐᵒᵖ V] {Γ R : ι → Submodule Fᵐᵒᵖ V} {Γ₁ Γ₂ R₁ : ι → Submodule Fᵐᵒᵖ (Sited freeCoverPerm V)}
    {S T B S' T' B₁ B₂ : ι} {δ η} {x y z : ℝ≥0∞} (key : ∀ ⦃G R U Z G₂ R₂⦄, G = Γ₁ S → R = R₁ T → Γ₁ B ≤ U → U ≤ Γ₁ S' → Z ≤ R₁ T' → Rk R₂ Z ≤ x → Rk (Γ₁ S') G₂ ≤ y →
      Rk (G₂ ⊓ R₁ B₂) R₂ ≤ z → Displays Rk δ η U G (G ⊓ R) Z) (later : Rk (Γ₂ S') (Γ₂ B₁) ≤ y) (a : ∀ D, Γ₁ D = site _ (Γ D)) (b : ∀ D, Γ₂ D = site _ (Γ D))
    (c : ∀ D, R₁ D = site _ (R D)) {G C U Z T₀ B₃} (e : G = Γ₁ S) (f : C = R₁ T) (mem : U ∈ Set.Icc (Γ B) (Γ S')) (sub : Z ≤ R T₀) (le : R₁ T₀ ≤ R₁ T') (ker : Rk (R B₁) Z ≤ x)
    (even : Rk (Γ B₁ ⊓ R B₃) (R B₁) ≤ z) (same : B₂ = B₃) : Displays Rk δ η (site freeCoverPerm U) G (G ⊓ C) (site freeCoverPerm Z) := by
  obtain rfl := funext a; obtain rfl := funext b; obtain rfl := funext c; subst same
  exact key e f ((site _).monotone mem.1) ((site _).monotone mem.2) (((site _).monotone sub).trans le) ((Rk_site freeCoverPerm ..).trans_le ker) later
    ((Rk_site freeCoverPerm (Γ B₁ ⊓ R B₂) (R B₁)).trans_le even)

theorem shows_of {m ϑ j t b} {η : ℝ≥0} {a : ℚ} (D : Middle.Input E T m) (units : E.HasUnits ϑ) (a0 : 0 ≤ a) (pos : 0 < ε) {U G C Z : ∀ q, Submodule (E.R q) (D.V q)}
    (eU : ∀ q, D.turned ϑ a t b q = U q) (eZ : ∀ q, D.Z j (t + a) b q = Z q) (h : ∀ᶠ q in E.T.𝒰, Displays (E.T.ℓ q) ε η (U q) (G q) (C q) (Z q)) : D.Shows j a t b η G C := by
  obtain ⟨θ, good, eq, near⟩ := D.exists_theta units a0 t b pos
  obtain rfl := funext eU
  obtain rfl := funext eZ
  replace h := (h.and near).mono fun _ k => k.1 _ k.2
  refine ⟨⟨θ, good, eq, ?_, ?_, ?_⟩, ?_⟩ <;> refine Robustness.Bridge.ultralimit_le (h.mono fun _ k => ?_)
  exacts [k.1, k.2.1, k.2.2.1, k.2.2.2]

variable (X K) in
theorem exists_displays {w : ℝ} (w0 : 0 < w) : ∃ Λ : ℝ≥0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {δ : ℝ≥0} {a x} {B B' S S' T' : InteriorAlongRays.Degs C}, Inner.IsInner K δ a 𝒰 C →
    (δ : ℝ) ≤ 32⁻¹ → x ∈ Set.Icc 0 (a / 8) → (∀ i, (C i).InNefDegreeRange 32⁻¹ (K - 1) (B' i)) → (∀ᶠ i in 𝒰, Cvx (S i)) → (∀ i, Cvx (B i) ∧ Cvx (S' i) ∧ Cvx (T' i)) →
    Slight 𝒰 C (fun i => |(B' i).1 - (B i).1| - x • (C i).e.1) → Slight 𝒰 C (fun i => |(S i).1 - ((B' i).1 + (a / 8) • (C i).e.1)| - (a / 8 - 2 * x) • (C i).e.1) →
    ∀ y ≤ x, Slight 𝒰 C (fun i => (S' i - (B i + y • (C i).e)).1) → Slight 𝒰 C (fun i => (B i + a • (C i).e - T' i).1) →
    Slight 𝒰 C (fun i => (T' i - (B i + a • (C i).e + y • (C i).e)).1) → ∀ᶠ i in 𝒰, ∀ ⦃G R U Z G₂ R₂⦄, G = (C i).Γ.row (S i) → R = (C i).Rel.row (S i + a • (C i).e) →
    (C i).Γ.row (B i) ≤ U → U ≤ (C i).Γ.row (S' i) → Z ≤ (C i).Rel.row (T' i) → Rk R₂ Z ≤ 2 * .ofReal δ → Rk ((C i).Γ.row (S' i)) G₂ ≤ .ofReal (w * (δ / 3)) →
    Rk (G₂ ⊓ (C i).Rel.row (B i + a • (C i).e)) R₂ ≤ .ofReal (δ / 3) → Displays Rk δ (Λ * δ) U G (G ⊓ R) Z := by
  obtain ⟨⟨Λ, _, level⟩, L, L0, nested⟩ := And.intro (Fine.exists_level K X) (Inner.exists_nested X K)
  obtain ⟨z, le⟩ : ∃ z : ℝ≥0, 2 * (Λ + 1) + L + w + 4 ≤ z := ⟨_, Real.le_coe_toNNReal _⟩
  refine ⟨z, fun {_ 𝒰 C δ a x B B' S S' T'} inner small ⟨x0, _⟩ win cv cvs centre near y less first low high => ?_⟩
  obtain ⟨⟨a0, _⟩, edge⟩ := And.intro (And.intro inner.nonneg inner.le) inner.edge
  have up : Slight 𝒰 C fun i => (B i).1 - (B' i).1 - x • (C i).e.1 := centre.le fun i p =>
    sub_le_sub_right ((le_abs_self _).trans (abs_sub_comm ((B i).1 p) _).le) _
  have down : Slight 𝒰 C fun i => (B' i).1 - (B i).1 - x • (C i).e.1 := centre.le fun _ _ => sub_le_sub_right (le_abs_self _) _
  have self {y u v : ℝ} (z : 0 ≤ y) (lo : u ≤ y - x) (hi : y + x ≤ v) : Inner.Within 𝒰 C B' u v fun i => B i + y • (C i).e :=
    Fine.within_of (a := y) (x := x) edge (.of_forall fun i => (cvs i).1.add (Cvx.smul (C i).e_nef z)) (centre.le fun _ => by simp [abs_sub_comm])
  have source {u} (lo : u ≤ 2 * x) : Inner.Within 𝒰 C B' u (a / 4) S := Fine.within_of edge cv near
  have second : Inner.Within 𝒰 C B' (a - a / 4) (a + a / 4) T' := ⟨.of_forall (cvs · |>.2.2), ((low.add down).add (edge.smul (x := a / 4 - x) (by linarith))).le fun _ _ => by dsimp; linarith only,
    ((high.add up).add (edge.smul (x := a / 4 - x - y) (by linarith))).le fun _ _ => by dsimp; linarith only⟩
  have cell : Fine.IsCell 𝒰 C K 32⁻¹ 0 a (a / 4) B' S fun i => S i + a • (C i).e := ⟨.of_forall win, source (by linarith), cv.mono fun i k => k.add (Cvx.smul (C i).e_nef a0),
    (source (u := -(a / 4)) (by linarith)).2.le fun _ _ => by dsimp; linarith only, (source le_rfl).3.le fun _ _ => by dsimp; linarith only⟩
  have flat {S T S' T'} (c) (c' : Fine.IsCell 𝒰 C K 32⁻¹ 0 a (a / 4) B' S' T') :=
    (level inner small (B := B') (S := S) (T := T) c c' le_rfl (.of_forall fun i => by simpa using Transport.Dom.zero (zero_mem (C i).A.nef))).mono fun _ k => k.2.2 rfl
  filter_upwards [flat cell ⟨cell.1, self le_rfl (by linarith) (by linarith), second⟩, flat ⟨cell.1, cell.2, self a0 (by linarith) (by linarith)⟩ cell,
    nested (w := 32⁻¹) (D := S') (D' := S) (B := fun i => B' i + (2 * x) • (C i).e) inner.toIsCover (by simp) (cv.mono fun i k => ⟨((win i).shift (by positivity)).mono, (cvs i).2.1, k⟩)
      (((first.add up).add (edge.smul (sub_nonneg.2 less))).le fun _ _ => by dsimp; linarith only) (source le_rfl).2]
  rintro i one two three _ _ U Z _ _ rfl rfl lo hi sub ker later even I k
  simp only [mul_zero, zero_add, zero_smul, add_zero] at one two
  have := lies_shows (x := 2 * (Λ + 1)) inner.pos (by positivity) L0 ⟨δ.2, k.1⟩ ⟨δ.2, k.2⟩ lo hi sub ker three.1 w0 later even ⟨one, two.2⟩ le
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ⟨this.1.2, this.2.1.2, this.2.2.1.2, this.2.2.2.2⟩

variable (X K) in
set_option maxHeartbeats 1600000 in
theorem exists_shows : ∃ Λ : ℝ≥0, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {V : RayWindowData κ A} {j ϑ K' w x x' ξ b} {δ : ℝ≥0} {a t : ℚ}
    {α D B' : E.I × ℕ → Deg H}, A.IsClose V.window ϑ K' w x ξ → Inner.IsInner K δ a E.T.𝒰 (V.covers j A.still) → Inner.IsCover E.T.𝒰 (A.covers V.window j A.still) K (δ / 3) →
    V.IsEven j (δ / 3) → K ≤ K' → K + 1 ≤ c.K → (δ : ℝ) ∈ Set.Icc c.η 32⁻¹ → x ≤ x' ∧ x' ≤ a / 8 → A.extra b = 0 →
    (t - A.x ∈ Set.Icc (32⁻¹ : ℝ) (K - 1) ∧ (t : ℝ) ∈ Set.Icc (2 * c.T) (K - 1)) → A.level b - A.y ∈ Set.Ioc (0 : ℝ) (K - 1) → (∀ᶠ q in E.T.𝒰, Cvx (D q + α q)) →
    (∀ q, (V.covers j A.still q).InNefDegreeRange 32⁻¹ (K - 1) (B' q)) → Slight E.T.𝒰 (V.covers j A.still) (fun q => |(B' q).1 - (A.spot V.window ξ 0 t a b q).1| - x' • (V.W q).e.1) →
    Slight E.T.𝒰 (V.covers j A.still) (fun q => |(D q + α q).1 - ((B' q).1 + (a / 8 : ℝ) • (V.W q).e.1)| - (a / 8 - 2 * x') • (V.W q).e.1) →
    (A.input freeCoverPerm).Shows j a t b (Λ * δ) (fun q => (A.top α q).row (D q)) fun q => (A.top α q ⊓ A.bot V.W j a α q).row (D q) := by
  obtain ⟨L, L0, nested⟩ := Inner.exists_nested X K
  obtain ⟨Λ, key⟩ := exists_displays X K L0
  refine ⟨Λ, fun {_ _ _ c _ _ _ H _ E A V j ϑ K' w x x' ξ b δ a t α D B'} h inner cover even long far mδ ⟨less, narrow⟩ extra ⟨mt, mt'⟩ mb cv win centre near => ?_⟩
  obtain ⟨⟨⟨⟨_, small⟩, _, _⟩, ⟨_, _⟩, _, _⟩, ⟨⟨_, _⟩, x0, _⟩, ⟨a0, _⟩, ⟨_, _⟩, _⟩ := And.intro (And.intro (And.intro mδ mt) (And.intro mt' mb))
    (And.intro (And.intro h.offset h.mem) (And.intro (And.intro inner.nonneg inner.le) (And.intro (And.intro h.range ((Nat.cast_le (α := ℝ)).2 long)) c.mem.1)))
  have high : A.y ≤ A.level b := by linarith
  let C := V.covers j A.still
  let W := V.window
  let B := A.spot W ξ 0 t a b
  obtain ⟨w, w0, _, _⟩ : ∃ w > 0, w ≤ 32⁻¹ ∧ w ≤ A.level b - A.y := ⟨_, lt_min (by simp) mb.1, min_le_left .., min_le_right ..⟩
  have wide (q) : (A.covers W j A.still q).InNefDegreeRange w (K - 1) (B q) := ⟨(((A.r q).pos (t - A.x - w) (A.level b - A.y - w) 0 rfl).1.add (h.convex_smul_sub a q)).congr (b := B q - w • (W q).q)
    (by rw [h.sum]; module), ((((A.g q).le.smul (x := K - 1) (by linarith)).add ((A.r q).pos (K - 1 - t + A.x) (K - 1 - A.level b + A.y) (K - 1) rfl).1).add (h.convex_smul_sub (-a) q)).congr
      (b := (K - 1 : ℝ) • (A.g q).p - B q) (by rw [(A.r q).eq]; module)⟩
  have slight {u : E.I × ℕ → Deg H} (t a s : ℝ) (e : ∀ q, u q = t • (A.hodge q - (A.r q).Q) + a • (A.r q).Q - s • (W q).e) (p r l) :
      Slight E.T.𝒰 (A.covers W j A.still) (u · |>.1) ∧ Slight E.T.𝒰 C (u · |>.1) := have k := h.slight_of j t a s (congrArg _ <| e ·) p r l; V.slight_both k
  have above := slight (u := fun q => A.spot W ξ 1 t a b q - (B q + x • (W q).e)) t ξ x (fun _ => by module) x0.le (by nlinarith) le_rfl
  have more {S B : E.I × ℕ → Deg H} (k : Slight E.T.𝒰 C fun q => (S q - (B q + x • (W q).e)).1) : Slight E.T.𝒰 C fun q => (S q - (B q + x • (V.W q).e)).1 :=
    k.le fun q => sub_le_sub_left (add_le_add (le_refl (B q).1) (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right V.rest.2) x0.le)) (S q).1
  have lo : A.x ≤ t := by linarith
  have lo' : A.x ≤ (t + a : ℚ) := by push_cast; linarith
  have first := h.convex_spot high (o := 1) (by simp) lo a
  replace key := key (𝒰 := E.T.𝒰) (C := C) (B := B) (B' := B') (S := fun q => D q + α q) (S' := A.spot W ξ 1 t a b)
    (T' := fun q => A.spot W ξ 1 (t + a) 0 b q + (a : ℝ) • V.R) inner small ⟨x0.le.trans less, narrow⟩ win cv
    (fun q => ⟨(wide q).nef w0.le, first q, (h.convex_spot high (by simp) (by linarith) 0 q).add (V.rest.1.smul a0)⟩) centre near x less (more (S := A.spot W ξ 1 t a b) (B := B) above.2)
    (slight (u := fun q => B q + (a : ℝ) • (V.W q).e - (A.spot W ξ 1 (t + a) 0 b q + (a : ℝ) • V.R)) (-(t + a)) (-ξ) 0 (fun _ => by module) le_rfl (by nlinarith) (by nlinarith)).2
    (more (S := fun q => A.spot W ξ 1 (t + a) 0 b q + (a : ℝ) • V.R) (B := fun q => B q + (a : ℝ) • (V.W q).e)
      (slight (u := fun q => A.spot W ξ 1 (t + a) 0 b q + (a : ℝ) • V.R - (B q + (a : ℝ) • (V.W q).e + x • (W q).e)) (t + a) ξ x (fun _ => by module) x0.le (by nlinarith) le_rfl).2)
  have later := nested (𝒰 := E.T.𝒰) (C := A.covers W j A.still) (B := fun q => B q + x • (W q).e) (D := A.spot W ξ 1 t a b) (D' := fun q => B q + (a : ℝ) • (W q).e) cover w0
    (.of_forall fun q => ⟨((wide q).shift x0.le).mono, first q, ((wide q).shift a0).nef w0.le⟩) above.1
    ((cover.edge.smul (x := a - x) (by linarith)).le fun q => le_of_eq ((by intros; module : ∀ b e : P → ℝ, b + x • e - (b + (a : ℝ) • e) = (a - x) • -e) _ _))
  have good : Level.Good c (t + a : ℚ) (A.level b) := ⟨A.half, A.one, by constructor <;> push_cast <;> linarith, by linarith [(A.mem b).1], (A.mem b).2⟩
  have range (q) {k} (l : c.K - 1 ≤ k) := (((wide q).shift a0).mono (w' := 0) (k' := k)).cvx
  replace even (q) := even.le ⟨a0, by linarith⟩ (range q le_rfl).1 (range q le_rfl).2
  refine shows_of (A.input freeCoverPerm) (ϑ := ϑ) ⟨h.units.1, h.units.2⟩ (Rat.cast_nonneg.1 a0) inner.pos
    (U := fun q => (site freeCoverPerm (A.whole.lat (A.level b) ((a : ℝ) • ϑ (E.clock.term q.1) + ((t : ℝ) • A.hodge q).1) q) :)) (Z := fun q => (site freeCoverPerm (A.sub j (t + a) (A.level b) q) :))
    (fun q => congrArg (fun π : A.Piece => site freeCoverPerm (π.lat (A.level b) _ q)) (A.shifted_eq _ _ extra)) (A.input_sub j extra _)
    ((key.and (A.eventually_isLargeIndexLevel.and (cv.and later))).mono fun q ⟨key, l, cv, later⟩ => ?_)
  have ker := A.ker_near good j l
  rw [show (A.r q).row (t + a : ℚ) (A.level b) = B q + (a : ℝ) • (W q).e - (A.g q).h by rw [A.polarisation_eq_neg_row]; push_cast; module,
    ← (A.S q).lower_eq j ((W q).cvx (range q le_rfl).1) (range q (sub_le_self _ zero_le_one)).2] at ker
  have Γ (D) : (C q).Γ.row D = site _ ((A.S q).upper.row D) := congrArg (site _ <| (A.S q).upper.row ·) (add_zero D)
  have R (D) : (C q).Rel.row D = site _ (((A.S q).lower j).row D) := congrArg (site _ <| ((A.S q).lower j).row ·) (add_zero D)
  have Γ' (D) : (A.covers W j A.still q).Γ.row D = site _ ((A.S q).upper.row D) := congrArg (site _ <| (A.S q).upper.row ·) (add_zero D)
  have sub := h.sub_le_lower j high lo' l
  rw [Rat.cast_add] at sub
  have := displays_site (Γ := (A.S q).upper.row) (R := ((A.S q).lower j).row) (Γ₁ := (C q).Γ.row) (Γ₂ := (A.covers W j A.still q).Γ.row) (R₁ := (C q).Rel.row) key later.1 Γ Γ' R
    (A.top_eq V.W j A.still (add_zero _) cv) (A.bot_eq (a := a) V.W j A.still (add_zero (D q + α q))) (h.lat_mem high lo l a) sub
    (rows_mono (C q) (C q).Rel (le_add_of_nonneg_right (smul_nonneg a0 V.rest.2))) (ker.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal mδ.1) 2)) (even q)
    ((congrArg (B q + ·) (smul_add ..)).trans (add_assoc ..).symm)
  exact this

variable (X K) in
set_option maxHeartbeats 1600000 in
theorem eventually_hasSide : ∀ᶠ Λ : ℝ≥0 in atTop, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {V : RayWindowData κ A} {X₁ o Z j ϑ K' r w x ξ v u z ρ l Good}
    {𝓑 : Set E.β} {level : E.β → ℚ} {f : ℚ → X.self.Fn} {deg : ℚ → E.I × ℕ → Deg H}
    {δ : ℝ≥0} {a y : ℚ} (e : Turning X X₁ H ρ), V.IsReady j K δ a x v u o Z z → A.IsClose V.window ϑ K' w x ξ → V.IsEven j (δ / 3) → (1 : ℝ) ≤ l →
    Slight E.T.𝒰 (V.covers j A.still) (fun q => |(V.p q - ((A.r q).Q + l⁻¹ • (A.r q).Z)).1| - x • (V.W q).e.1) → K ∈ Set.Icc (r + 3) K' → c.η ≤ δ ∧ c.T ≤ 32⁻¹ → 0 ≤ y ∧ y + A.x ≤ δ / 6 →
    (∀ b ∈ 𝓑, A.extra b = 0 ∧ A.level b - A.y = (level b : ℚ) / l) → (∀ t : ℚ, f t ∈ X.self.secs 0 ∧ f t * f (-t) = 1) → (∀ (t : ℚ) q, e.deg (deg t q) = (t : ℝ) • u q) →
    letI α := V.aim o a (y + A.x); Good (fun q => e.side (A.top α q) (A.bot V.W j a α q)) → (A.input freeCoverPerm).HasSide 𝓑 level r j a y (Λ * δ) e.fn f deg Good := by
  obtain ⟨Λ₀, shows⟩ := exists_shows (𝔠 := 𝔠) X K
  refine (eventually_ge_atTop Λ₀).mono fun Λ le _ _ _ c _ _ _ H κ E A V X₁ o Z j ϑ K' r w x ξ v u z ρ l Good 𝓑 level f deg δ a y 
    e h close even one aside long small my rows units eq good => ?_
  refine hasSide_of (A.input freeCoverPerm) e A.acts_eq (fun q => (A.top (V.aim o a (y + A.x)) q :)) (fun q => (A.bot V.W j a (V.aim o a (y + A.x)) q :)) good units fun b m ⟨lo, hi⟩ => ?_
  obtain ⟨⟨far, y0⟩, ⟨x0, _⟩, ⟨_, _⟩, _⟩ := And.intro (And.intro (show (r + 3 : ℝ) ≤ K from mod_cast long.1) (show (0 : ℝ) ≤ y from mod_cast my.1))
    (And.intro (And.intro close.mem.1 close.offset.1) (And.intro (And.intro my.2 small.2) h.small.2))
  have edge := (h.inner A.still).edge
  have near := abs_le.1 (h.le (y := y + A.x) ⟨by linarith, my.2⟩)
  have weak {l : ℝ≥0∞} (k : l ≤ (Λ₀ * δ : ℝ≥0)) : l ≤ (Λ * δ : ℝ≥0) := k.trans (ENNReal.coe_le_coe.2 (mul_le_mul_left le δ))
  obtain ⟨t0, wide⟩ := And.intro (show (0 : ℝ) < level b by linarith) h.narrow
  have low : (level b + 1) * x ≤ K * x := mul_le_mul_of_nonneg_right (by linarith) x0.le
  have pos := mul_pos t0 x0
  have own (q) : Cvx (V.p q - (A.r q).Q) := (((V.edge q).add V.rest.1).add (close.convex_smul_sub (-1) q)).congr
  have k := shows (t := level b - y) (x' := K * x) (α := V.aim o a (y + A.x)) (D := fun q => e.deg (deg (level b) q))
    (B' := fun q => (level b : ℝ) • V.p q - (y + A.x) • (A.r q).Q + (a : ℝ) • ((A.r q).Q - (V.window q).e)) close (h.inner _) h.cover even long.2 h.long ⟨small.1, h.small.2⟩
    (by constructor <;> linarith only [low, pos, wide, x0]) (rows b m).1 (by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith)
    (by rw [(rows b m).2]; exact ⟨by positivity, (div_le_self t0.le one).trans (by linarith)⟩)
    (((h.aimed (y := y + A.x) ⟨by linarith, my.2⟩).nef (t := fun _ => level b) fun _ => ⟨by linarith, le_rfl⟩).mono fun q (k : Cvx ((level b : ℝ) • v q + V.aim o a (y + A.x) q)) =>
      (k.add ((cvx_zero_sub_of_dom (h.flat q)).smul t0.le)).congr (by rw [eq]; module))
    (fun q => ⟨((((V.cp q).smul (x := level b - 32⁻¹ - (y + A.x)) (by linarith)).add ((own q).smul (x := y + A.x) (by linarith))).add (close.convex_smul_sub a q)).nef,
      ((((V.cp q).smul (x := K - 1 - level b) (by linarith)).add ((A.r q).cQ.smul (x := y + A.x) (by linarith))).add (close.convex_smul_sub (-a) q)).nef⟩)
    (((aside.smul t0.le).add (edge.smul (x := K * x - level b * x) (by linarith only [low, x0]))).le fun q p => by
      refine (sub_le_sub_right (le_of_eq (.trans (congrArg abs ?_) (abs_mul (level b : ℝ) ((V.p q - ((A.r q).Q + l⁻¹ • (A.r q).Z)).1 p)))) _).trans_eq ?_
      · dsimp; rw [(rows b m).2]; push_cast; ring
      · rw [abs_of_pos t0]; dsimp; ring)
    ((((h.close.abs₀.smul t0.le).add (h.polytope.smul (abs_nonneg (a / 8 - (y + A.x))))).add (edge.smul (x := a / 8 - 2 * (K * x) - (level b + |a / 8 - (y + A.x)|) * x)
      (by linarith only [low, pos, x0, wide, mul_le_of_le_one_left x0.le ((abs_le.2 near).trans (by linarith))]))).le fun q p => by
      refine (sub_le_sub_right (le_of_eq_of_le (congrArg abs ?_) (abs_add_le (level b * ((u q).1 p - (V.p q).1 p)) ((a / 8 - (y + A.x)) * ((o q).1 p - (A.r q).Q.1 p)))) _).trans_eq ?_
      · simp only [eq]; dsimp; ring
      · rw [abs_mul, abs_mul, abs_of_pos t0]; dsimp; ring)
  exact ⟨k.1.imp fun _ => .imp_right (.imp_right (.imp weak (.imp weak weak))), weak k.2⟩

end RayWindowData

end FormsAsCovers.Summit.Robustness.Covers
