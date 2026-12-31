import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.WallPullback
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.Defs

noncomputable section
namespace FormsAsCovers.Summit.Exact.Steady

section
open Filter Topology Finset FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)

theorem normNear_of_weak {Y : Type} [Divisors Y] {𝓣 : Filter (Sheaves Y)} [CountableInterFilter 𝓣] {κ a θ} {z τ C : Y → ℝ} (rich : 𝓣 ≤ (whole Y).rich) (fit : ∀ᶠ T in 𝓣, Fit κ T) (pa : 0 < a) (dτ : τ ∈ (whole Y).Div)
    (concavity : IsConvex (-C)) (sub : ∀ y, 0 < C y → C y ≤ z y) (h : ∀ (U : Ultrafilter Y) (l : ℕ), (∀ᶠ y in U, 0 < C y ∧ τ y < l * z y) → Weak a 𝓣 U z z θ) :
    ∀ᶠ T in 𝓣, NormNear T z C θ (κ.K * (a + a)) := by
  have pos {y} := sub y
  let ι := {E // E ∈ (whole Y).Div ∧ ∀ᶠ T in 𝓣, ∀ c χ, T.IsTest (T.LiesOn (z)) c χ → T.IsTest (T.LiesOn (z ⊓ E)) ((a + a) * c) (T.op θ χ)}
  have cover (l : ℕ) : ∃ t : Finset ι, ∀ y, 0 < C y ∧ τ y < (l + 1 : ℕ) * z y → ∃ E ∈ t, z y ≤ E.1 y := by
    by_contra! no
    choose y on far using no
    let U := Ultrafilter.of (atTop.map y)
    have all : ∀ᶠ y in U, 0 < C y ∧ τ y < (l + 1 : ℕ) * z y := Ultrafilter.of_le _ (Eventually.of_forall (f := atTop) on)
    obtain ⟨E, d, le, good⟩ := h U _ all a pa
    obtain ⟨_, le, lt⟩ := (Eventually.and le (Ultrafilter.of_le (atTop.map y) (eventually_map (P := fun y => E y < z y).2
      ((eventually_ge_atTop {⟨E, d, good⟩}).mono fun t m => far t _ (singleton_subset_iff.1 m))))).exists
    exact le.not_gt lt
  choose t cover using cover
  have dC := div_of_concave concavity
  have parts (l : ℕ) := exists_parts (Y := whole Y) (D := (C - (l + 1 : ℝ)⁻¹ • (τ ⊔ 0)) ⊔ 0) (F := fun E : t l => E.1.1 ⊔ 0) univ
    (fun E => sup_div E.1.2.1 (zero_mem _)) (fun _ => le_sup_right) (by divisor) le_sup_right fun y => by
      have sum : 0 ≤ ∑ E : t l, max (E.1.1 y) 0 := by positivity
      have p : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ y) 0 := by positivity
      rw [Finset.sum_apply]
      refine max_le ((le_or_gt _ 0).elim (·.trans sum) fun (q : 0 < C y - (l + 1 : ℝ)⁻¹ * max (τ y) 0) => ?_) sum
      have le := pos (y := y) (by linarith)
      obtain ⟨E, m, k⟩ := cover l y ⟨by linarith, (le_max_left _ 0).trans_lt (by rw [Nat.cast_succ, ← inv_mul_lt_iff₀ (by positivity)]; linarith)⟩
      exact (sub_le_self _ p).trans (le.trans ((le_max_of_le_left k).trans (single_le_sum (f := fun E : t l => max (E.1.1 y) 0) (by simp) (mem_univ ⟨E, m⟩))))
  choose B hB sum using parts
  filter_upwards [eventually_countable_forall.2 fun l => eventually_all.2 fun E : t l => E.1.2.2, fit,
    rich (eventually_nef (Y := whole Y) concavity), rich (eventually_nef ((whole Y).sup_mem concavity (zero_mem _))), rich (eventually_eff dτ),
    rich (eventually_countable_forall.2 fun l => eventually_all.2 fun i => eventually_div (hB l i).1)] with T all fit n₁ n₂ eff div c c' χ t near
  have := near.nonneg; have := κ.one_le
  refine ⟨thick_top.additive_op t.1 _ |>.mono (by simp), by positivity, fun {M} lies => ?_⟩
  have shallow := (fit.thick eff).2
  refine (shallow (a := (a + a) * c) n₁ n₂ lies (thick_top.exists_op t _).choose_spec (by positivity) fun l =>
    ⟨_, inferInstance, B l, fun i => ⟨div l i, (hB l i).2.1⟩, ?_, fun y => ?_, fun i L e _ => ?_⟩).trans_eq (by ring)
  · rw [sum]; exact sup_le_sup_right (sub_le_self _ (smul_nonneg (by positivity) le_sup_right)) _
  · have : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ y) 0 := by positivity
    rw [sum]
    calc _ ≤ l * ((l + 1 : ℝ)⁻¹ * max (τ y) 0) := mul_le_mul_of_nonneg_left (by dsimp; generalize _ * max (τ _) 0 = y at this; clear * - this; grind) l.cast_nonneg
      _ ≤ max (τ y) 0 := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by simp) (mul_inv_le_one_of_le₀ (by simp) (by positivity))
  exact (all l i c χ near).le (M := L) <| e.mono fun y q => by
    obtain ⟨u, v⟩ := le_min_iff.1 ((hB l i).2.2 y)
    replace u := ((le_max_iff.1 u).resolve_right q.not_ge).trans (sub_le_self (C y) (by dsimp; positivity))
    exact le_min (u.trans (sub y (q.trans_le u))) ((le_max_iff.1 v).resolve_right q.not_ge)

end

open Finset Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size Jet jet poly poly_mem)
open FormsAsCovers.Infinity.True hiding Fit Pulls HasNormsOnClassAndDivisor
open FormsAsCovers.Infinity.True.Single
open Polar (move)
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X)
open Real (exp exp_pos)
open Grand.Limit (IsConvex)

theorem eventually_value {P ι : Type} [Divisors P] [Fintype ι] {m q : ℕ} {F : Setup (whole P)} {Z τ V W D y₀ η K π ζ} {A : ι → Norm.Atlas (m + 2) F.toFibre} {f : ι → _} {ω : ι → _}
    {Good : Norm.Term F (m + 1) → Prop} (charted : Charted Z τ V W y₀ η A) (shape : ∀ k, ∃ e, IsShape y₀ (A k) (f k) (ω k) e) (sound : Sound q F Z τ V W D π K)
    (built : IsBuilt Good Z W D π ζ) (computes : Computes m A τ V W D ω ζ) (polys : ∀ j, ζ j ∈ F.polys) :
    ∃ B > 0, ∀ N, ∀ ε > 0, ∀ᶠ j in atTop, ∀ {l U}, IsFinite F τ U → Level F W l U → (∀ᶠ p in U, F.z p < V p) →
      ((∀ k, (A k).Escapes F.z U) → ‖(long N F Z).cls (F.near F.z U) (ζ j)‖ ≤ 4 * ε) ∧ ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → ∀ δ > 0,
        ∃ θ ∈ F.polys, Has (m + 1) (A k) θ (ω k · |>.1) δ U ∧ ‖(long N F Z).cls (F.near F.z U) (ζ j - X D * θ)‖ ≤ B * exp (-l / 4) / (N + 1) + 5 * ε := by
  obtain ⟨B, pB, rest⟩ := exists_frozen charted shape q
  have := F.K_pos; have := rate_pos (F := F)
  have pr : 0 < linearApproxConst m F := by unfold linearApproxConst; positivity
  refine ⟨B, pB, fun N ε pε => ?_⟩
  obtain ⟨I, L, tail⟩ := (hasDecayingNorms_tail sound built pε).exists
  let a (l : ℕ) := ε / ((l + 2) ^ q * (B + 2 * linearApproxConst m F))
  have pa l : 0 < a l := by positivity
  filter_upwards [tail.le N ε pε, computes L _ (pa L)] with j deep shallow l U fin level on
  obtain ⟨i, near, value⟩ : ∃ i, ‖(long N F Z).cls (F.near F.z U) (ζ j - ζ i)‖ ≤ 4 * ε ∧ ((∀ k, (A k).Escapes F.z U) → F.cls (F.near F.z U) (ζ i) = 0) ∧
      ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → ∃ (G : List (Norm.Term F (m + 1))) (w : _), (A k).Presents x G w ∧ (A k).JetLE x (m + 1) (ω k x - jet w x) (a l) ∧
        ∀ d : F.coords, F.z * d.1 =ᶠ[F.near F.z U] D → F.cls (F.near F.z U) (ζ i) = F.cls (F.near F.z U) (poly d G) := by
    replace on {L : ℕ} (lt : l < L) : ∀ᶠ p in U, F.z p ≤ V p ∧ W p ≤ L * F.z p :=
      (on.and level).mono fun p h => ⟨h.1.le, h.2.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))⟩
    obtain lt | le := lt_or_ge l L
    · exact ⟨j, Twin.norm_self.trans (by positivity), (shallow U fin (on lt)).imp_right fun h k x i c =>
        (h k x i c).imp fun _ => .imp fun _ => .imp_right (.imp_left (·.congr rfl (by dsimp only [a]; gcongr)))⟩
    obtain ⟨i, far, value⟩ := ((tail.le N ε pε).and (computes (l + 1) _ (pa l))).exists
    have below : ∀ᶠ p in U, L * F.z p < W p := level.mono fun p h => h.1.trans_le' (mul_le_mul_of_nonneg_right (mod_cast le) (F.nonneg p))
    refine ⟨i, ?_, value U fin (on l.lt_succ_self)⟩
    grw [← sub_sub_sub_cancel_right _ _ (π.upto D I), map_sub, norm_sub_le, deep U l fin level below, far U l fin level below, zero_div]; linarith
  refine ⟨fun e => by grw [← sub_add_cancel (ζ j) (ζ i), map_add, norm_add_le, near, norm_long (polys i), value.1 e, norm_zero, add_zero], fun k x mem conv δ pδ => ?_⟩
  have inV := on.mono fun p => (F.nonneg p).trans_lt
  obtain ⟨u, piece, close⟩ := exists_piece (charted.slender k) (charted.fit k) charted.one (shape k).choose_spec (l + 1) (lt_min pδ (pa l))
  replace close {y} := close (x := y) l.lt_succ_self level inV
  obtain ⟨⟨E, -, presents⟩, ⟨y, same, rest⟩, d, ed, base, -⟩ := And.intro piece.exists_green (And.intro (rest conv mem level inV) (sound.cutoff l))
  refine ⟨frozen U E, frozen_mem, fun y i conv => ⟨_, hasForm_frozen conv i fin.1 (presents y), (close i conv).1.of_le (min_le_left ..)⟩, ?_⟩
  replace conv := converges_same conv same; replace mem := mem_same (charted.fit k) mem same; replace close := (close mem conv).congr rfl (min_le_right ..)
  have here : F.z * d.1 =ᶠ[F.near F.z U] D := ed ▸ sound.tidy.trim_eq (level.mono fun _ => And.right)
  obtain ⟨⟨_, v, p, le, e⟩, Λ, norm, -, eq⟩ := And.intro (value.2 k y mem conv) (base.toSized.exists_linear conv mem fin.1 m)
  have middle : ‖F.cls (F.near F.z U) (ζ i - poly d E)‖ ≤ (a l + a l) * ((l + 2) ^ q * linearApproxConst m F) := by
    rw [map_sub, e d here, eq p, eq (presents y), ← Λ.map_sub]; exact norm _ _ ((close.sub le).congr (sub_sub_sub_cancel_left ..).symm le_rfl)
  grw [← sub_add_sub_cancel _ (poly d E), ← sub_add_sub_cancel _ (ζ i), map_add, map_add, norm_add₃_le, near, norm_long (sub_mem (polys i) (poly_mem d E)), middle,
    (rest (g := d) (R := 1) (by rwa [one_mul]) (presents y) close (.inl rfl)).congr (sub_mem (poly_mem d E) (mul_mem (X_mem d.2.one) frozen_mem))
      (sub_mem (poly_mem d E) (mul_mem (X_mem sound.tame) (frozen_mem (U := U) (G := E)))) (by simp only [map_sub, map_mul (F.cls _), Near.Arch.cls_congr here d.2.one sound.tame]) N]
  apply le_of_eq; generalize exp _ = e; dsimp only [a]; field_simp; ring

variable {P : Type} [Divisors P] {n m q N : ℕ} [Grand.HasField n] {pr : P → Graph.Pair n} {κ : TheoryConstantsCost} {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ V' Z' : Up P → ℝ} {z V W : P → ℝ}

set_option maxHeartbeats 800000 in
theorem exists_torsion {π r Det full ζ} {Good : Norm.Term (wider F) (m + 1) → Prop} (h : Frames κ F Z τ z V W Z') (leaf : Leaf (wider F) Z τ V' (W ∘ down) π N m r Det full)
    (steady : (Moves leaf.L N fun x => (pr (down x)).chain) ∧ Rounds leaf.L π F.H ∧ F.z = leaf.L.z) (sound : Sound q (wider F) Z τ V' (W ∘ down) (point (V ∘ down) coord) π κ.K)
    (built : IsBuilt Good Z (W ∘ down) (point (V ∘ down) coord) π ζ) (computes : Computes m leaf.A τ V' (W ∘ down) (point (V ∘ down) coord) leaf.ω ζ) (polys : ∀ j, ζ j ∈ (wider F).polys)
    (wide : (2 : ℝ) • V ∘ down + F.z ≤ V') (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q) {ε} (pε : 0 < ε) :
    ∃ l : ℕ, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Exact.Pulls ρ → Exact.Pulls σ → (∀ y, Takes pr g (ρ y).1 (σ y).1 ∧ (σ y).2 = (ρ y).2) →
      ∀ C : Y → ℝ, IsConvex (-C) → (∀ y, 0 < C y → C y ≤ F.z (.of (ρ y)) ∧ l * z (ρ y).1 < V (ρ y).1) → ∀ R > 0, ∀ k : ℕ, ∀ᶠ j in atTop, ∀ᶠ T in (whole Y).rich,
        Exact.Fit κ T ∧ T.Dom (1 / (k + 1)) (R⁻¹ • point (V ∘ down) coord ∘ Inert.of ∘ ρ) ∧ (∀ φ ∈ ({ρ, σ} : Set _), R • T.H - ((F.H + (k + 2 : ℝ) • Z.1) ∘ Inert.of) ∘ φ ∈ T.Nef) →
          NormNear T (F.z ∘ Inert.of ∘ ρ) C (back R ρ (ζ j) - back R σ (ζ j)) (ε / (k + 1)) := by
  let := leaf.finite; have := κ.one_le; have := local_to_sheaf_const_pos F; have := rate_pos (F := wider F)
  obtain ⟨B, pB, value⟩ := eventually_value leaf.charted leaf.shape sound built computes polys
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, ε = δ * (2 * κ.K * (fee F * (4 * rate (wider F) ^ (m + 1) + 3) + 12)) := ⟨ε / _, by positivity, (div_mul_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨⟨L, deep⟩, _, covers⟩ := And.intro (((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const four_pos)).const_mul B).eventually_le_const
    (u := δ) (by rwa [mul_zero])).exists leaf.tubed.covers
  refine ⟨L, (steady.1 _ (Eventually.and eventually_slight (eventually_all.2 fun k => eventually_bandForm_continuous (H := 0) (leaf.charted.slender k) (leaf.charted.fit k) leaf.charted.one (leaf.shape k).choose_spec
    sound.toRapid (by rintro x _ ⟨γ, i, _, _, -, rfl⟩; exact leaf.fixes k γ i x.1) (covers k) (leaf.atlas k).domain (leaf.uniform k)
    (fun x i => (((leaf.f k).smooth i.2).continuousAt.comp continuousAt_fst).continuousWithinAt) (steady.2.1 (F := big (wider F) Z 0) steady.2.2 (by simp)) pδ))).mono
    fun g near mem Y _ ρ σ r s moved C concavity on R pR k => ?_⟩
  obtain ⟨a, ⟨slight, close⟩, turns⟩ := near mem
  replace turns := turns (ρ := Inert.of ∘ ρ) (σ := Inert.of ∘ σ) (moved · |>.1.1)
  replace same y := same _ _ (moved y).1.2
  have ez y : F.z (.of (σ y)) = F.z (.of (ρ y)) := by rw [h.fibre]; exact (same y).1
  have carries k : Carries (leaf.A k) (Inert.of ∘ ρ) (Inert.of ∘ σ) a ∧ Carries (leaf.A k) (Inert.of ∘ σ) (Inert.of ∘ ρ) a⁻¹ := by
    simp only [Carries, (leaf.atlas k).labels]; exact ⟨(turns.2 _ · · |>.1), (turns.2 _ · · |>.2)⟩
  have pk : 0 < δ / (k + 1) := by positivity
  refine (value k _ pk).mono fun j value => eventually_inf_principal (s := {T : Tests.Sheaves Y | _}).1 ?_
  generalize e : (whole Y).rich ⊓ 𝓟 _ = 𝓣
  have : CountableInterFilter 𝓣 := e ▸ inferInstance
  obtain ⟨rich, above⟩ := (le_inf_iff.1 e.ge).imp_right le_principal_iff.1
  rw [show δ * _ / (k + 1) = letI b := 1 / (k + 1) * fee F * (δ * (4 * rate (wider F) ^ (m + 1) + 3)) + 12 * (δ / (k + 1)); κ.K * (b + b) by ring]
  refine normNear_of_weak rich (Eventually.mono above fun _ => And.left) (by positivity) (Tests.Space.sup_div ((Exact.Pulls.of.comp r).div h.div) ((Exact.Pulls.of.comp s).div h.div)) concavity (on · · |>.1)
    fun U l all => ?_
  have pos := all.mono fun y p => p.1.trans_le (on y p.1).1
  obtain ⟨B₀, e₀⟩ := exists_twin (F := big (wider F) Z 0) (Q := F.z ∘ Inert.of) (U := U) h.dim pR (Exact.Pulls.of.div F.dom.div) (fun _ _ => le_rfl) rich r s ez (funext ez) (by
    filter_upwards [above, rich (Tests.Space.eventually_nef (r (Exact.Pulls.of Z.2))), rich (Tests.Space.eventually_nef (s (Exact.Pulls.of Z.2)))] with T h x y
    have p := (Nat.cast_add_one_pos (α := ℝ) k).le
    exact ⟨h.1, by convert add_mem (h.2.2 ρ (.inl rfl)) (T.Nef.smul_mem p x) using 1; ext; simp; ring, by convert add_mem (h.2.2 σ (.inr rfl)) (T.Nef.smul_mem p y) using 1; ext; simp; ring⟩) pos
  obtain ⟨B₁, e₁⟩ := exists_twin (F := long 0 (long k (wider F) Z) Z) (Q := F.z ∘ Inert.of) (U := U) h.dim pR (Exact.Pulls.of.div F.dom.div) (fun _ _ => le_rfl) rich r s ez (funext ez)
    (Eventually.mono above fun T h => ⟨h.1, by convert h.2.2 ρ (.inl rfl) using 1; ext; simp; ring, by convert h.2.2 σ (.inr rfl) using 1; ext; simp; ring⟩) pos
  refine (congrFun₃ e₁ _ _ _).mp ?_
  obtain ⟨i, Li, -, level⟩ := exists_level (F := wider F) (W := W ∘ down) (U := U.map (Inert.of ∘ ρ)) (l := L) (L := l) (all.mono fun y p => ⟨h.deep (on y p.1).2, (h.top _).trans (max_lt_iff.1 p.2).1.le⟩)
  have level' : Level (wider F) (W ∘ down) i (U.map (Inert.of ∘ σ)) := (eventually_map.1 level).mono fun y p => by
    show _ * F.z (.of (σ y)) < W (σ y).1 ∧ W (σ y).1 ≤ _ * F.z (.of (σ y))
    rw [ez, (same y).2.2]; exact p
  have pV := all.mono fun y p => (mul_nonneg L.cast_nonneg (h.nonneg _)).trans_lt (on y p.1).2
  have below (x : Up P) (p : 0 < V (down x)) := (lt_add_of_pos_left _ (mul_pos two_pos p)).trans_le (wide x)
  have in₁ : ∀ᶠ p in U.map (Inert.of ∘ ρ), F.z p < V' p := pV.mono fun y => below (.of (ρ y))
  have in₂ : ∀ᶠ p in U.map (Inert.of ∘ σ), F.z p < V' p := pV.mono fun y p => below (.of (σ y)) (p.trans_eq (same y).2.1.symm)
  have one := value ⟨level.pos, l, all.mono fun _ h => (max_lt_iff.1 h.2).1⟩ level in₁
  have two := value ⟨level'.pos, l, all.mono fun y h => (max_lt_iff.1 h.2).2.trans_eq (congrArg _ (ez y).symm)⟩ level' in₂
  have mem := polys_long (N := k) (Z := Z) (polys j)
  by_cases! e : ∃ k, ∃ x ∈ (leaf.A k).Ω, (leaf.A k).Converges (U.map (Inert.of ∘ ρ)) x
  swap
  · exact B₁.of_norm (polys_long mem) (polys_long mem) ((add_le_add ((norm_long mem).trans (one.1 (⟨level.pos, e ·⟩))) ((norm_long mem).trans (two.1 fun k => ⟨level'.pos, fun x i conv =>
      e k _ ((leaf.atlas k).domain ▸ move_mem (a.isUnit_nonsing_inv_det slight.unit) ((leaf.atlas k).domain ▸ i)) ((carries k).2.converges conv)⟩))).trans
      (le_add_of_nonneg_of_le (by positivity) (by linarith)))
  obtain ⟨c, x, inΩ, conv⟩ := e
  obtain ⟨⟨θ, m₁, f₁, n₁⟩, ξ, m₂, f₂, n₂⟩ := And.intro (one.2 c x inΩ conv _ (half_pos pδ))
    (two.2 c _ ((leaf.atlas c).domain ▸ move_mem slight.unit ((leaf.atlas c).domain ▸ inΩ)) ((carries c).1.converges conv) _ (half_pos pδ))
  have rest {θ} (a : θ ∈ (wider F).polys) := polys_long (N := k) (Z := Z) (sub_mem (polys j) (mul_mem (X_mem sound.tame) a))
  refine B₁.near (a := 1 / (k + 1) * fee F * (δ * (4 * rate (wider F) ^ (m + 1) + 3))) ((congrFun₃ e₁ _ _ _).mpr ?_) (polys_long (rest m₁)) (polys_long (rest m₂))
    ((norm_long (rest m₁)).trans n₁) ((norm_long (rest m₂)).trans n₂) (by dsimp at deep; grw [show -(i : ℝ) ≤ -L by gcongr, neg_div, deep]; linarith)
  rw [map_mul, map_mul, show back R σ (X (point (V ∘ down) coord)) = back R ρ (X (point (V ∘ down) coord)) by
    simp only [back, MvPolynomial.rename_X]; congr 2; exact funext fun y => congr(max (min $((moved y).2) $((same y).2.1)) 0), ← mul_sub]
  refine Weak.mul ((congrFun₃ e₀ _ _ _).mp (close c B₀ (carries c).1 turns.1 conv inΩ ⟨level, in₁.mono fun p => (F.nonneg p).trans_lt⟩ ⟨level', in₂.mono fun p => (F.nonneg p).trans_lt⟩ f₁ f₂))
    (by positivity) (Eventually.mono above fun T p c χ t => ?_)
  rw [back, MvPolynomial.rename_X, mul_assoc, ← show T.price 1 = fee F from (Near.exists_bound _).choose_spec.2 T (p.1.rules.const.trans h.dim.symm)]
  exact Near.isTest_of_dom (Tests.Sheaves.thick_liesOn _) t (by positivity) p.2.1

end FormsAsCovers.Summit.Exact.Steady
