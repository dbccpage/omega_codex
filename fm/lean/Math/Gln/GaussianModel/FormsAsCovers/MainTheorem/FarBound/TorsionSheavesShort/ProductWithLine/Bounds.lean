import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.NumericallySmallParts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open Products.Rough (HasLengths ex dm)
open Fibres (polars)
open Layers (slight slight_pos)
open Layers.Family (singleCutConstant one_le_singleCutConstant)
open Grand.Limit (majorant)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

variable (X) (τ : ∀ H : (convex P).Convex, ℝ → Test H)

def HasBound (δ : ℝ) (U Z G : P → ℝ) (a : ℝ) : Prop := ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ [l.IsCountablyGenerated] ⦃N : I → ℝ⦄, (∀ i, 0 < N i) →
  Tendsto N l atTop → ∀ ⦃h b : Deg H⦄, IsAmple (X.self.all.rich H) h → 0 ≤ h.1 → 0 ≤ b.1 → IsConvex (δ • h.1 - U) → IsConvex (δ • b.1 - Z) →
    ∀ ⦃W K : P → ℝ⦄ ⦃c : ℝ⦄, 0 ≤ W → (convex P).Dominates (δ • h.1) W → K ∈ Set.Icc 0 (c • G⁺) → (convex P).Dominates (δ • b.1) K →
      Deep X l (H := fun _ => H) (fun i => τ H (N i)) (fun i => {N i • K, W}) (fun i => h + N i • b) a

def IsLight (U Z G : P → ℝ) (a : ℝ) : Prop := ∃ B ∈ X.lows Z, ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ [l.IsCountablyGenerated] ⦃N : I → ℝ⦄, (∀ i, 0 < N i) →
  Tendsto N l atTop → ∀ c > (0 : ℝ), ∀ ν > (0 : ℝ), ∀ ⦃h : I → Deg H⦄, (∀ i, IsConvex ((h i).1 - (U + c • H.1 + N i • (Z + ν • B)))) →
    ∃ x > (0 : ℝ), Deep X l (H := fun _ => H) (fun i => τ H (N i)) (fun i => {N i • x • G⁺, majorant}) h a

structure IsTest (U Z : P → ℝ) (b : ℝ) : Prop where
  convex : IsConvex U ∧ IsConvex Z
  nonneg : 0 ≤ Z
  full : ∀ᶠ H in polars P, X.IsBig H.1 → ∀ N ≥ (1 : ℝ), ∀ ⦃p : Deg H⦄, IsAmple (X.self.all.rich H) p → IsConvex (p.1 - (U + N • Z)) → majorant ≤ p.1 → IsFull X p (τ H N) b
  same : ∀ᶠ L in polars P, X.IsBig L.1 → ∀ ⦃H⦄ (dom : L.1 ∈ Deg H), X.IsBig H.1 → ∀ N > 0, ∀ χ, τ L N (χ ∘ RegularPairs.down dom) = τ H N χ

variable {X τ}

theorem exists_large {U : P → ℝ} (c : IsConvex U) {δ : ℝ} (pos : 0 < δ) : ∃ V, IsConvex V ∧ 0 ≤ V ∧ majorant ≤ V ∧ IsConvex (V - U) ∧ (convex P).Dominates (δ • V) majorant := by
  obtain ⟨y, le⟩ := Divisors.exists_le c
  obtain ⟨x, first, second⟩ := exists_ge_ge (y + 1) δ⁻¹
  have maj : IsConvex (majorant : P → ℝ) := Divisors.majorant_mem
  have x0 := (inv_pos.2 pos).le.trans second
  have large : majorant ≤ U + x • majorant := fun q => by dsimp; nlinarith only [neg_le_of_abs_le (le q), first, Divisors.majorant_pos q]
  exact ⟨_, Divisors.add_mem c (maj.const_mul x0), fun q => (Divisors.majorant_pos q).le.trans (large q), large, (maj.const_mul x0).congr fun _ => by simp,
    ((c.const_mul pos.le).add (maj.const_mul (c := δ * x + 1) (by positivity))).congr fun _ => by dsimp; ring,
    ((c.const_mul pos.le).add (maj.const_mul (sub_nonneg.2 ((inv_le_iff_one_le_mul₀' pos).1 second)))).congr fun _ => by dsimp; ring⟩

theorem small_single {h : Deg H} {W : P → ℝ} (W0 : 0 ≤ W) (dom : (convex P).Dominates h.1 W) : AreSmall X.self {W} h := let ⟨t, _, y⟩ := h.2
  forall_eq.2 ⟨W0, ⟨W, t, dom.mono y⟩, rfl, dom.1, dom.2⟩

variable [NeZero d]

omit [NeZero d] in
theorem deep_smul {I : Type} {l : Filter I} {t : I → Test H} {D} {h : I → Deg H} {a g : ℝ} (k : Deep X l (H := fun _ => H) t D h a) (pos : 0 < g) :
    Deep X l (H := fun _ => H) (g • t ·) D h (g * a) := fun ω lim ε ε0 => by
  obtain ⟨η, η0, x, y⟩ := ((eventually_le_nhds ε0).and (Short.eventually_mul_le g ε0)).exists_gt
  obtain ⟨ι, _, b, θ, w, sum, k⟩ := k lim η η0
  refine ⟨ι, ‹_›, (g * b ·), θ, ⟨(mul_nonneg pos.le <| w.1 ·), w.2, (w.3 · |>.trans x)⟩, by simp only [mul_assoc, ← Finset.mul_sum]; grw [sum, y], k.mono fun i k Y E fine => ?_⟩
  change |g * value (t i) E| ≤ _
  have := size_nonneg (h i) E
  grw [abs_mul, abs_of_pos pos, k fine]
  simp only [gauges, mul_assoc, ← Finset.mul_sum]; grw [← y]; exact le_of_eq (by ring)

omit [NeZero d] in
theorem deep_subset {I : Type} {l : Filter I} {t : I → Test H} {D D' : I → Set (P → ℝ)} {h : I → Deg H} {a : ℝ} (k : Deep X l (H := fun _ => H) t D h a) (sub : ∀ i, D i ⊆ D' i) :
    Deep X l (H := fun _ => H) t D' h a := fun _ lim ε pos => let ⟨ι, _, b, θ, w, sum, k⟩ := k lim ε pos
  ⟨ι, ‹_›, b, θ, w, sum, k.mono fun i k _ _ fine => k (fine.fewer (sub i))⟩

theorem deep_ring {I : Type} {l : Filter I} [l.IsCountablyGenerated] {L : (convex P).Convex} {t : I → Test L} {t' : I → Test H} {D} {p : I → Deg L} {h : I → Deg H} {a : ℝ}
    (k : Deep X l (H := fun _ => L) t D p a) (a0 : 0 ≤ a) (dom : L.1 ∈ Deg H) (am : ∀ i, IsAmple (X.self.all.rich L) (p i)) (same : ∀ i χ, t i (χ ∘ RegularPairs.down dom) = t' i χ)
    (more : ∀ i, IsConvex ((h i).1 - (p i).1)) : Deep X l (H := fun _ => H) t' D h ((d + 1) * cost d d * a) := by
  have := cost_twist_constant_pos d d
  refine Short.deep_of_weight (.of_forall fun i => ((more i).add (am i).nef).congr fun _ => sub_add_cancel ..) (by positivity) fun ω lim ε ε0 => ?_
  filter_upwards [Short.le_of_deep k (Short.tendsto_pushed lim d d) (show 0 < ε / ((d + 1) * cost d d) by positivity)] with i k Y E m _ fine mod
  obtain ⟨F, rows, good, -, tame⟩ := Short.exists_image fine mod lim (.refl X) dom (am i) (more i)
  refine le_of_eq_of_le (congrArg abs ((congrArg _ rows).trans (same i _)).symm) ((k (E := F) (good (g := p i) (D := D i) (more i) fun _ => id) tame).trans ?_)
  grw [tame.size]; exact le_of_eq (by field_simp)

theorem deep_wider {I : Type} {l : Filter I} {t : I → Test H} {D : I → Set (P → ℝ)} {h : I → Deg H} {N : I → ℝ} {K G : P → ℝ} {a c x : ℝ} (big : X.IsBig H) (am : ∀ i, IsAmple (X.self.all.rich H) (h i)) (pos : ∀ i, 0 < N i)
    (small : ∀ i, AreSmall X.self (D i) (slight d • h i)) (a0 : 0 ≤ a) (le : K ∈ Set.Icc 0 (c • G⁺)) (dom : ∀ i, (convex P).Dominates ((slight d / 2) • (h i).1) (N i • K)) (x0 : 0 < x)
    (k : Deep X l (H := fun _ => H) t (fun i => insert (N i • x • G⁺) (D i)) h a) : Deep X l (H := fun _ => H) t (fun i => insert (N i • K) (D i)) h (singleCutConstant d * a) :=
  let F : Layers.Family X :=
    { l, N, pos, H _ := H, h, big _ := big, ample := am, base := ((smulAddHom ℝ (P → ℝ)).flip K).range
      posPart := by rintro _ ⟨c, rfl⟩; exact ⟨max c 0, funext fun q => by simp [posPart, max_mul_of_nonneg _ _ (le.1 q)]⟩
      scaled := by
        rintro _ ⟨c, rfl⟩
        refine ⟨(|c| + 1) * (slight d / 2), by have := slight_pos d; positivity, fun i => ?_⟩
        have := (dom i).smul (show |c| ≤ |c| + 1 by simp)
        rwa [smul_smul, smul_comm c] at this }
  Layers.Family.Small.deep (F := F) small ⟨x, x0, k⟩ a0 ⟨1, one_smul ℝ K⟩ le.1 le.2 dom

theorem HasBound.boundary {δ U Z G a} (bound : HasBound X τ δ U Z G a) (δ0 : 0 < δ) (a0 : 0 ≤ a) : ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ [l.IsCountablyGenerated]
    ⦃N : I → ℝ⦄ ⦃𝒵 : I → Set (P → ℝ)⦄ ⦃h b : Deg H⦄ ⦃K⦄ ⦃c : ℝ⦄, (∀ i, 0 < N i ∧ N i • K ∈ 𝒵 i) → Tendsto N l atTop → IsAmple (X.self.all.rich H) h → 0 ≤ h.1 → 0 ≤ b.1 →
    IsConvex (δ • h.1 - U) → IsConvex (δ • b.1 - Z) → K ∈ Set.Icc 0 (c • G⁺) → (convex P).Dominates (δ • b.1) K → ∀ ⦃W⦄ ⦃u : Deg H⦄, IsConvex W → 0 ≤ W → IsConvex (u.1 - δ⁻¹ • W) →
      Deep X l (H := fun _ => H) (fun i => τ H (N i)) (fun i => insert W (𝒵 i)) (fun i => h + u + N i • b) (cost d 1 * a) := by
  refine Eventually.mono bound fun H bound big I l _ N 𝒵 h b K c each lim am h0 b0 fixed base mK dK W u cW W0 more => ?_
  have cw := cW.const_mul (inv_pos.2 δ0).le
  let w : Deg H := ⟨δ⁻¹ • W, u.2.imp fun _ k => Tests.Space.Dominates.mono (H := u.1) ⟨((more.add cw).add cw).congr fun _ => by dsimp; ring, more⟩ k.2⟩
  have large : IsAmple (X.self.all.rich H) (h + w) := Covers.ample_of am one_pos (Cvx.congr (a := w) cw) _
  have cb : IsConvex b.1 := ((IsConvex.add dK.1 dK.2).const_mul (c := (2 * δ)⁻¹) (by positivity)).congr fun _ => by dsimp; field_simp; ring
  have ch := IsConvex.const_mul (u := h.1) am.nef δ0.le
  refine Boundary.deep_more (H := fun _ => H) (h := fun i => h + w + N i • b) (deep_subset (bound big (each · |>.1) lim large (add_nonneg h0 (smul_nonneg (inv_pos.2 δ0).le W0)) b0
    ((fixed.add cW).congr fun _ => by dsimp [w]; field_simp; ring) base W0 ⟨((ch.add cW).add cW).congr fun _ => by dsimp [w]; field_simp,
      ch.congr fun _ => by dsimp [w]; field_simp; ring⟩ mK dK) fun i => Set.pair_subset (.inr (each i).2) (.inl rfl)) a0
    (.of_forall fun i => ⟨Divisors.add_mem large.nef (cb.const_mul (each i).1.le), more.congr fun _ => by dsimp [w]; ring⟩)

variable (X) in
set_option maxHeartbeats 1600000 in
theorem exists_bound : ∃ δ > 0, ∃ A > 0, ∀ ⦃τ U₀ U₁ Z b⦄, IsTest X τ U₀ Z b → IsConvex U₁ →
    ∃ U, IsConvex U ∧ ∀ ⦃G a⦄ ⦃R : ℝ⦄, 0 ≤ a → 1 ≤ R → IsLight X τ U₁ (R • Z) G a → HasBound X τ δ U (R • Z) G (A * a) := by
  obtain ⟨ε, ε0, J, J1, A, A0, enlarge⟩ := exists_enlarge X
  have s0 := slight_pos d; have := one_le_singleCutConstant (d := d); have J0 := one_pos.trans_le J1
  obtain ⟨δ, δ0, one, first, second⟩ := ((eventually_le_nhds one_pos).and ((eventually_le_nhds ε0).and (eventually_le_nhds (half_pos s0)))).exists_gt
  refine ⟨δ / (2 * J), by positivity, cost d 1 * A * singleCutConstant d * singleCutConstant d, by have := cost_twist_constant_pos d 1; positivity, fun τ U₀ U₁ Z B test c₁ => ?_⟩
  obtain ⟨U, cU, U0, large, above, maj⟩ := exists_large (test.convex.1.add c₁) s0
  refine ⟨U, cU, fun G a R a0 R1 ⟨E, ⟨cE, E0, y, y0, low⟩, light⟩ => ?_⟩
  have R0 := one_pos.trans_le R1
  have cZ : IsConvex (R • Z) := test.convex.2.const_mul R0.le
  have deg {u : P → ℝ} (c : IsConvex u) := Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) c)
  filter_upwards [light, test.full, deg cU, deg cZ, deg cE] with H light full mU mZ mE big I l _ N pos lim h b am h0 b0 fixed base W K c W0 dW mK dK
  have cb : IsConvex b.1 := ((base.add cZ).const_mul (c := 2 * J / δ) (by positivity)).congr fun _ => by dsimp; field_simp; ring
  have ch : IsConvex h.1 := am.nef
  obtain ⟨r, r0, (round : IsConvex (h.1 - r • H.1))⟩ := am
  obtain ⟨p, ep⟩ : ∃ p : I → Deg H, ∀ i q, (p i).1 q = (2 * J)⁻¹ * (h.1 q + N i * b.1 q) + U q + N i * (R * Z q) :=
    ⟨fun i => (2 * J)⁻¹ • (h + N i • b) + ⟨U, mU⟩ + N i • ⟨_, mZ⟩, fun _ _ => rfl⟩
  let e (i) : Deg H := (N i / (y + 1)) • ⟨E, mE⟩
  have i0 : 0 ≤ (2 * J)⁻¹ := by positivity
  have rest (i) : IsConvex ((p i).1 - (U + (r / (2 * J)) • H.1 + N i • R • Z)) := ((round.add (cb.const_mul (pos i).le)).const_mul i0).congr fun _ => by dsimp; rw [ep]; ring
  have ce (i) : Cvx (e i) := cE.const_mul (div_nonneg (pos i).le (by positivity))
  have good (i) {g : Deg H} (k : IsConvex (g.1 - (p i).1)) : IsAmple (X.self.all.rich H) g ∧ IsConvex (g.1 - U) ∧
      ∀ x ≥ δ, (convex P).Dominates (x • g.1) W ∧ (convex P).Dominates (x • g.1) (N i • K) := by
    have N0 := (pos i).le
    have more := k.add (cU.add (cZ.const_mul N0))
    have am : IsAmple (X.self.all.rich H) g := ⟨r / (2 * J), by positivity, show IsConvex (g.1 - _ • H.1) from (more.add (rest i)).congr fun _ => by dsimp; ring⟩
    refine ⟨am, ((k.add (cZ.const_mul N0)).add ((ch.add (cb.const_mul N0)).const_mul i0)).congr fun _ => by dsimp; rw [ep]; ring, fun x le => ?_⟩
    have last := IsConvex.const_mul (u := g.1) am.nef (sub_nonneg.2 le)
    exact ⟨dW.mono ((last.add ((more.add ((cb.const_mul N0).const_mul i0)).const_mul δ0.le)).congr fun _ => by dsimp; rw [ep]; ring),
      (dK.smul (abs_of_nonneg N0).le).mono ((last.add ((more.add (ch.const_mul i0)).const_mul δ0.le)).congr fun _ => by dsimp; rw [ep]; ring)⟩
  simp only [mul_assoc]
  refine Boundary.deep_more (enlarge (H := fun _ => H) (p := p) (e := e) (b := B) ((lim.eventually_ge_atTop 1).mono fun i N1 => ?_) (by positivity)
    (eventually_mem_nhdsWithin.mono fun ν (ν0 : 0 < ν) => ?_)) (by positivity) (.of_forall fun i => ⟨((good i (g := p i) (by simpa using! IsConvex.zero)).1.smul J0).nef, ?_⟩)
  · obtain ⟨am, -, dom⟩ := good i (g := p i) (by simpa using! IsConvex.zero)
    have N0 := pos i
    have le (q) : U q + N i * (R * Z q) ≤ (p i).1 q ∧ 0 ≤ R * Z q := by
      have : 0 ≤ h.1 q := h0 q; have : 0 ≤ b.1 q := b0 q
      exact ⟨by rw [ep, add_assoc]; exact le_add_of_nonneg_left (by positivity), mul_nonneg R0.le (test.nonneg q)⟩
    refine ⟨big, full big _ N1 am (((((rest i).add above).add c₁).add ((IsConvex.const_mul H.2 (c := r / (2 * J)) (by positivity)).add
      (test.convex.2.const_mul (mul_nonneg N0.le (sub_nonneg.2 R1))))).congr fun _ => by dsimp; ring) fun q => by nlinarith only [le q, large q, N0],
      Set.forall_mem_insert.2 ⟨small_single (smul_nonneg N0.le mK.1) (dom _ first).2 _ rfl, small_single W0 (dom _ first).1⟩, ce i, smul_nonneg (by positivity) E0,
      (low.smul (c := N i / (y + 1)) (by positivity)).mono fun q => ?_⟩
    have : N i / (y + 1) * y ≤ N i := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [N0]
    dsimp [e]; linarith only [mul_le_mul_of_nonneg_right this (le q).2, (le q).1, show 0 ≤ U q from U0 q]
  · replace good (i) := good i (g := (p + ν • e) i) (by simpa using! (ce i).smul ν0.le)
    obtain ⟨x, x0, deep⟩ := light big pos lim (r / (2 * J)) (by positivity) (ν / (y + 1)) (by positivity) (h := p + ν • e) fun i =>
      (((rest i).add above).add test.convex.1).congr fun _ => by dsimp [e]; ring
    replace deep := deep_wider big (good · |>.1) pos (fun i => small_single (Divisors.majorant_pos · |>.le) (maj.mono (((good i).2.1.const_mul s0.le).congr fun _ => mul_sub ..))) a0 mK
      (fun i => ((good i).2.2 _ second).2) x0 deep
    obtain ⟨z, le⟩ := Divisors.exists_le dW.1
    simp only [Set.pair_comm (N _ • K)] at deep ⊢
    have eq : (majorant : P → ℝ)⁺ = majorant := posPart_of_nonneg (Divisors.majorant_pos · |>.le)
    simpa only [one_smul] using deep_wider (N := fun _ => 1) (K := W) (G := majorant) (c := z) big (good · |>.1) (fun _ => one_pos)
      (fun i => small_single (smul_nonneg (pos i).le mK.1) ((good i).2.2 _ (by linarith)).2) (by positivity) ⟨W0, eq.symm ▸ fun q =>
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (h0 q))).trans (le_of_abs_le (le q))⟩ (fun i => by simpa only [one_smul] using ((good i).2.2 _ second).1) one_pos
      (by simpa only [one_smul, eq] using deep)
  exact (((fixed.add (base.const_mul (pos i).le)).const_mul J0.le).add ((ch.add (cb.const_mul (pos i).le)).const_mul (c := (1 - δ) / 2) (by linarith only [one]))).congr
    fun _ => by dsimp; rw [ep]; field_simp; ring

end FormsAsCovers.Summit.Far.Spare
