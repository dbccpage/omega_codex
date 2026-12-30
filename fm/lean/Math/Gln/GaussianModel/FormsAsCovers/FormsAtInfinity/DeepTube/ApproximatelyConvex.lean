import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.CoordinatesFlat

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Limit Tests.Flat Set MeasureTheory

variable {P α γ ι κ : Type} [Divisors P] [TopologicalSpace α] [TopologicalSpace γ] {Z Z' : Set P} {θ u v : P → ℝ} {f g : α → P → ℝ}

def ConvexTo (Z : Set P) (θ u : P → ℝ) : Prop := ∃ v, IsConvex v ∧ ∃ C ≥ (0 : ℝ), ∀ p ∈ Z, |v p - u p| ≤ C * |θ p|

def FlatTo (Z : Set P) (θ u : P → ℝ) : Prop := ConvexTo Z θ u ∧ ConvexTo Z θ fun p => -u p

def Between (Z : Set P) (θ u u' : P → ℝ) : Prop := ∃ v, IsConvex v ∧ ∃ C : ℝ, ∀ p ∈ Z, u p ≤ v p + C * |θ p| ∧ v p ≤ u' p + C * |θ p|

namespace ConvexTo

theorem of (h : IsConvex u) : ConvexTo Z θ u := ⟨u, h, 0, le_rfl, by simp⟩

theorem mono (h : ConvexTo Z θ u) (l : Z' ⊆ Z) : ConvexTo Z' θ u := let ⟨v, a, C, b, e⟩ := h; ⟨v, a, C, b, fun p m => e p (l m)⟩

theorem near (h : ConvexTo Z θ u) (K : ℝ) (l : ∀ p ∈ Z, |u p - v p| ≤ K * |θ p|) : ConvexTo Z θ v :=
  let ⟨w, a, C, b, e⟩ := h; ⟨w, a, C + |K|, by positivity, fun p m => by grw [abs_sub_le _ (u p), e p m, l p m, add_mul, ← le_abs_self K]⟩

theorem congr (h : ConvexTo Z θ u) (e : ∀ p ∈ Z, v p = u p) : ConvexTo Z θ v := h.near 0 fun p m => by simp [e p m]

theorem add : ConvexTo Z θ u → ConvexTo Z θ v → ConvexTo Z θ fun p => u p + v p
  | ⟨_, a, C, b, e⟩, ⟨_, a', C', b', e'⟩ => ⟨_, a.add a', C + C', add_nonneg b b', fun p m => by
    grw [add_sub_add_comm, abs_add_le, e p m, e' p m, add_mul]⟩

theorem max : ConvexTo Z θ u → ConvexTo Z θ v → ConvexTo Z θ fun p => max (u p) (v p)
  | ⟨_, a, C, b, e⟩, ⟨_, a', C', b', e'⟩ => ⟨_, a.max a', C + C', add_nonneg b b', fun p m => by
    grw [abs_max_sub_max_le_max, max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _), e p m, e' p m, add_mul]⟩

theorem mul {k : ℝ} (l : 0 ≤ k) : ConvexTo Z θ u → ConvexTo Z θ fun p => k * u p
  | ⟨_, a, C, b, e⟩ => ⟨_, a.const_mul l, k * C, mul_nonneg l b, fun p m => by grw [← mul_sub, abs_mul, e p m, abs_of_nonneg l, mul_assoc]⟩

end ConvexTo

theorem Between.convexTo : Between Z θ u u → ConvexTo Z θ u
  | ⟨_, c, C, l⟩ => (ConvexTo.of c).near C fun p m => abs_le.2 ⟨by linarith [l p m], by linarith [l p m]⟩

namespace FlatTo

theorem zero : FlatTo Z θ fun _ => 0 := ⟨.of .zero, by simpa using ConvexTo.of (Z := Z) (θ := θ) .zero⟩

theorem mono (h : FlatTo Z θ u) (l : Z' ⊆ Z) : FlatTo Z' θ u := ⟨h.1.mono l, h.2.mono l⟩

theorem congr (h : FlatTo Z θ u) (e : ∀ p ∈ Z, v p = u p) : FlatTo Z θ v := ⟨h.1.congr e, h.2.congr fun p m => by rw [e p m]⟩

theorem neg (h : FlatTo Z θ u) : FlatTo Z θ fun p => -u p := ⟨h.2, by simpa using h.1⟩

theorem add (h : FlatTo Z θ u) (k : FlatTo Z θ v) : FlatTo Z θ fun p => u p + v p := ⟨h.1.add k.1, (h.2.add k.2).congr fun _ _ => neg_add ..⟩

theorem sub (h : FlatTo Z θ u) (k : FlatTo Z θ v) : FlatTo Z θ fun p => u p - v p := h.add k.neg

end FlatTo

structure FamTo (Z : Set P) (θ : P → ℝ) (f : α → P → ℝ) : Prop where
  continuous : ∀ p ∈ Z, Continuous (f · p)
  near : ∃ F, Fam Z F ∧ ∃ C ≥ (0 : ℝ), ∀ a, ∀ p ∈ Z, |F a p - f a p| ≤ C * |θ p|

namespace FamTo

theorem of (h : Fam Z f) : FamTo Z θ f := ⟨fun _ => h.continuous, f, h, 0, le_rfl, by simp⟩

theorem const : ConvexTo Z θ u → FamTo Z θ fun _ : α => u
  | ⟨_, a, C, b, e⟩ => ⟨fun _ _ => continuous_const, _, .const (.of a), C, b, fun _ => e⟩

theorem congr (h : FamTo Z θ f) (e : ∀ a p, g a p = f a p) : FamTo Z θ g := funext₂ e ▸ h

theorem comp {k : γ → α} : FamTo Z θ f → Continuous k → FamTo Z θ fun b => f (k b)
  | ⟨c, _, a, C, b, e⟩, hk => ⟨fun p m => (c p m).comp hk, _, a.comp hk, C, b, fun _ => e _⟩

theorem add : FamTo Z θ f → FamTo Z θ g → FamTo Z θ fun a p => f a p + g a p
  | ⟨c, _, a, C, b, e⟩, ⟨c', _, a', C', b', e'⟩ => ⟨fun p m => (c p m).add (c' p m), _, a.add a', C + C', add_nonneg b b', fun x p m => by
    grw [add_sub_add_comm, abs_add_le, e x p m, e' x p m, add_mul]⟩

theorem sum (s : Finset ι) {f : ι → α → P → ℝ} (h : ∀ i ∈ s, FamTo Z θ (f i)) : FamTo Z θ fun a p => ∑ i ∈ s, f i a p := by
  induction s using Finset.cons_induction with
  | empty => exact .const (.of .zero)
  | cons i s m ih => simpa using (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem mul {k : α → ℝ} (h : FamTo Z θ f) (hk : Continuous k) (B : ℝ) (l : ∀ a, k a ∈ Icc 0 B) : FamTo Z θ fun a p => k a * f a p :=
  let ⟨c, _, a, C, b, e⟩ := h; ⟨fun p m => hk.mul (c p m), _, a.mul hk fun x => (l x).1, |B| * C, by positivity, fun x p m => by
    grw [← mul_sub, abs_mul, e x p m, abs_le_abs_of_nonneg (l x).1 (l x).2, mul_assoc]⟩

theorem smul (h : FamTo Z θ f) {k : ℝ} (l : 0 ≤ k) : FamTo Z θ fun a p => k * f a p := h.mul continuous_const k fun _ => ⟨l, le_rfl⟩

theorem integral [FirstCountableTopology α] [LocallyCompactSpace α] [Fintype κ] {f : α → (κ → ℝ) → P → ℝ} (h : FamTo Z θ fun x : α × _ => f x.1 x.2) :
    FamTo Z θ fun a p => ∫ s in cube κ, f a s p := by
  obtain ⟨c, F, a, C, b, e⟩ := h
  refine ⟨fun p m => continuous_parametric_integral_of_continuous (f := fun a s => f a s p) (c p m) isCompact_cube, _,
    Fam.integral isCompact_cube volume_cube (f := fun a s => F (a, s)) a, C, b, fun x p m => ?_⟩
  rw [← integral_sub (integrable_cube (f := fun s => F (x, s) p) ((a.continuous m).comp (.prodMk_right x)))
    (integrable_cube (f := (f x · p)) ((c p m).comp (.prodMk_right x)))]
  simpa [Measure.real] using norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube κ) (by simp) fun s _ => (Real.norm_eq_abs _).trans_le (e (x, s) p m)

theorem between [CompactSpace α] (h : FamTo Z θ f) (K : ℝ) (l : ∀ p ∈ Z, (∀ a, f a p ≤ v p + K * |θ p|) ∧ ∃ a, u p ≤ f a p + K * |θ p|) : Between Z θ u v := by
  obtain rfl | ⟨p, m⟩ := Z.eq_empty_or_nonempty
  · exact ⟨_, .zero, 0, nofun⟩
  obtain ⟨-, F, a, C, b, e⟩ := h
  obtain ⟨w, c, top⟩ := a.exists_sup isCompact_univ ⟨(l p m).2.choose, trivial⟩
  refine ⟨w, c, C + K, fun p m => ?_⟩
  obtain ⟨⟨x, -, hx⟩, up⟩ := top p m
  obtain ⟨le, y, hy⟩ := l p m
  have := up ⟨y, trivial, rfl⟩
  dsimp only at this hx
  exact ⟨by linarith [abs_le.1 (e y p m)], by linarith [abs_le.1 (e x p m), le x]⟩

theorem convexTo [CompactSpace α] (h : FamTo Z θ f) (K : ℝ) (l : ∀ p ∈ Z, (∀ a, f a p ≤ u p + K * |θ p|) ∧ ∃ a, u p ≤ f a p + K * |θ p|) : ConvexTo Z θ u :=
  (h.between K l).convexTo

end FamTo

def FlatsTo (Z : Set P) (θ : P → ℝ) (f : α → P → ℝ) : Prop := FamTo Z θ f ∧ FamTo Z θ fun a p => -f a p

namespace FlatsTo

theorem of (h : FlatFam Z f) : FlatsTo Z θ f := ⟨.of h.1, .of h.2⟩

theorem const (h : FlatTo Z θ u) : FlatsTo Z θ fun _ : α => u := ⟨.const h.1, .const h.2⟩

theorem comp {k : γ → α} (h : FlatsTo Z θ f) (hk : Continuous k) : FlatsTo Z θ fun b => f (k b) := ⟨h.1.comp hk, h.2.comp hk⟩

theorem neg (h : FlatsTo Z θ f) : FlatsTo Z θ fun a p => -f a p := ⟨h.2, by simpa using h.1⟩

theorem add (h : FlatsTo Z θ f) (k : FlatsTo Z θ g) : FlatsTo Z θ fun a p => f a p + g a p := ⟨h.1.add k.1, (h.2.add k.2).congr fun _ _ => neg_add ..⟩

theorem sub (h : FlatsTo Z θ f) (k : FlatsTo Z θ g) : FlatsTo Z θ fun a p => f a p - g a p := h.add k.neg

theorem sum (s : Finset ι) {f : ι → α → P → ℝ} (h : ∀ i ∈ s, FlatsTo Z θ (f i)) : FlatsTo Z θ fun a p => ∑ i ∈ s, f i a p :=
  ⟨.sum s fun i m => (h i m).1, (FamTo.sum s fun i m => (h i m).2).congr fun _ _ => by simp⟩

theorem mul {k : α → ℝ} (h : FlatsTo Z θ f) (hk : Continuous k) (l : ∀ a, |k a| ≤ 1) : FlatsTo Z θ fun a p => k a * f a p := by
  have key {f : α → P → ℝ} (h : FlatsTo Z θ f) : FamTo Z θ fun a p => k a * f a p :=
    ((h.1.mul (k := fun a => k a + 1) (by fun_prop) 2 fun a => by constructor <;> linarith [abs_le.1 (l a)]).add h.2).congr fun _ _ => by ring
  exact ⟨key h, (key h.neg).congr fun _ _ => by ring⟩

theorem integral [FirstCountableTopology α] [LocallyCompactSpace α] [Fintype κ] {f : α → (κ → ℝ) → P → ℝ} (h : FlatsTo Z θ fun x : α × _ => f x.1 x.2) :
    FlatsTo Z θ fun a p => ∫ s in cube κ, f a s p :=
  ⟨h.1.integral, (FamTo.integral (f := fun a s p => -f a s p) h.2).congr fun _ _ => (integral_neg _).symm⟩

end FlatsTo

end FormsAsCovers.Infinity.Deep
