import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit RamanujanBound RamanujanBound.Axes Filter Tests.Filtration
open scoped ENNReal NNReal

variable {G G' A A' R V : Type} [AddCommGroup G] [AddCommGroup G'] [Ring A] [Ring A'] [Ring R] [AddCommGroup V] [Module R V]

structure IsAction {E : Type} [Ring E] (sec : G → AddSubgroup A) (u : A → E) : Prop where
  one : u 1 = 1
  add {a : G} {s t : A} : s ∈ sec a → t ∈ sec a → u (s + t) = u s + u t
  mul {a b : G} {s t : A} : s ∈ sec a → t ∈ sec b → u (s * t) = u s * u t

namespace IsAction

variable {E : Type} [Ring E] {sec : G → AddSubgroup A} {u : A → E}

theorem of (u : A →+* E) : IsAction sec u := ⟨map_one u, by simp, by simp⟩

theorem neg (h : IsAction sec u) {a s} (m : s ∈ sec a) : u (-s) = -u s := map_neg (AddMonoidHom.mk' (fun s : sec a => u s) fun s t => h.add s.2 t.2) ⟨s, m⟩

theorem comp {sec' : G' → AddSubgroup A'} (h : IsAction sec u) (φ : A' →+* A) (m : ∀ a, ∃ b, ∀ s ∈ sec' a, φ s ∈ sec b) : IsAction sec' (u ∘ φ) := by
  choose _ m using m
  exact ⟨by simp [h.one], fun p q => by simp [h.add (m _ _ p) (m _ _ q)], fun p q => by simp [h.mul (m _ _ p) (m _ _ q)]⟩

variable {P : Type} {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} [F.IsWhole] {H : S.Convex} (h : IsAction (fun g : S.under H => F.sec g) u)

def hom : F.Alg H →+* E := (DirectSum.toSemiring (A := (F.deg H ·)) (fun _ => .mk' (fun x => u (F.value x.1)) fun x y => by
  simpa using h.add (value_mem x.2) (value_mem y.2)) (by simpa using h.one) fun x y => by
  simpa using h.mul (value_mem x.2) (value_mem y.2)).comp (DirectSum.decomposeRingEquiv (F.deg H)).toRingHom

theorem hom_eq {g x} (m : x ∈ F.deg H g) : h.hom x = u (F.value x) := by
  simp [hom, DirectSum.decomposeRingEquiv, DirectSum.decompose_of_mem _ m]

theorem hom_of {g : S.under H} {s} (m : s ∈ F.sec g) : h.hom (F.of g s) = u s := by rw [h.hom_eq (of_mem ..), value_of m]

theorem ext {f : F.Alg H →+* E} (e : ∀ g : S.under H, ∀ s ∈ F.sec g, f (F.of g s) = u s) : f = h.hom :=
  RingHom.ext (DirectSum.Decomposition.inductionOn (F.deg H) (by simp) (fun x => let ⟨s, m, k⟩ := exists_of x.2; k ▸ (e _ s m).trans (h.hom_of m).symm) (by simp +contextual))

variable {W : Type} [AddCommGroup W] [Module R W] {u : A → Module.End R V} {v : A → Module.End R W} (h : IsAction (fun g : S.under H => F.sec g) u)

theorem commutes (k : IsAction (fun g : S.under H => F.sec g) v) {φ : V →ₗ[R] W} (e : ∀ g : S.under H, ∀ s ∈ F.sec g, φ ∘ₗ u s = v s ∘ₗ φ) : Commutes h.hom k.hom φ :=
  DirectSum.Decomposition.inductionOn (F.deg H) (by simp) (fun x w => by rw [h.hom_eq x.2, k.hom_eq x.2]; exact congr($(e _ _ (value_mem x.2)) w)) (by simp +contextual)

theorem keeps {N} : Keeps (F.deg H) h.hom N ↔ ∀ ⦃a b : S.under H⦄, ∀ s ∈ F.sec ↑(b - a), ∀ v ∈ N a, u s v ∈ N b :=
  ⟨fun k _ _ _ m => h.hom_of m ▸ k (of_mem ..), fun k _ _ _ m => h.hom_eq m ▸ k _ (value_mem m)⟩

end IsAction

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d) (H : (convex P).Convex)

local notation "𝔽" => X.self.Fn
local notation "𝐡" => Tests.Space.polar H
local notation "𝔤" => ParametrisedFamilies.gauge R

def Twist := {θ : 𝔽 →+* 𝔽 // ∀ ⦃D s⦄, s ∈ X.self.all.sec D → θ (X.self.fn s) ∈ secs X D}

variable {X} in
def Twist.IsUnipotent (θ : Twist X) : Prop := ∃ (n : ℕ) (p : ℕ → 𝔽), p 0 = 0 ∧ p n = 1 ∧ (∀ i j, p i * p j = p (min i j)) ∧ (∀ i, p i ∈ secs X 0) ∧
  (∀ i s, Commute (ev s) (p i)) ∧ ∀ i s, p (i + 1) * (θ.1 s - ev s) * (1 - p i) = 0

instance : One (Twist X) := ⟨.id _, fun _ _ => fn_mem⟩

variable {X} in
theorem IsAction.exact {u : 𝔽 → Module.End R V} (h : IsAction (secs X) u) (θ : Twist X) : IsAction (fun g : Deg H => X.self.all.sec g) (u ∘ θ.1.comp X.self.fn) :=
  h.comp _ fun a => ⟨a.1, fun _ m => θ.2 m⟩

structure Torus (F₀ : Subring X.F) where
  W : Type
  [group : AddCommGroup W]
  [module : Module ℚ W]
  x : AddChar W X.F
  central (w : W) (s : 𝔽) : Commute (X.self.embed (x w)) s
  mem (w : W) : ∃ D, X.self.embed (x w) ∈ secs X D
  const (c : X.k) : emb X.k X.F c ∈ F₀
  even {f : X.F} : f ∈ F₀ → ev f ∈ F₀
  pad (n : ℕ) {ε : ℝ} : 0 < ε → ∀ᶠ i in late, ∃ y : X.F, ‖y‖ ≤ ε ∧ ∀ D, ∀ a ∈ (X.chart n).variety.pad D i, ∃ w, ∃ f ∈ F₀, y ∣ a - x w * f
  unit (w : W) {U : P → ℝ} {ε : ℝ} : X.IsBig U → 0 < ε → ∃ f ∈ F₀, ∃ τ ∈ X.self.secs U, ∃ β ∈ X.self.secs U, 1 - ε ≤ ‖β‖ ∧ ‖X.self.embed f * τ - X.self.embed (x w) * β‖ ≤ ε
  twist {n : ℕ} (κ : Matrix (Fin n) (Fin n) ℚ →+* X.k) (c : AddChar W (Matrix (Fin n) (Fin n) ℚ)) : (∀ w i j, i ≤ j → c w i j = (1 : Matrix (Fin n) (Fin n) ℚ) i j) →
    letI e a := X.self.embed (od (emb X.k X.F (κ a)))
    ∃ θ : Twist X, (∀ s, ‖θ.1 s‖ = ‖s‖) ∧ (∀ s i j, i ≤ j → e (.single i i 1) * (θ.1 s - ev s) * e (.single j j 1) = 0) ∧
      ∀ w, ∀ f ∈ F₀, θ.1 (X.self.embed (x w * f)) = X.self.embed (x w * ev f) * e (c w)

attribute [instance] Torus.group Torus.module

variable {X H}

def IsLattice (u : 𝔽 → Module.End R V) (N : Deg H → Submodule R V) : Prop := ∀ ⦃a b : Deg H⦄, ∀ s ∈ secs X ↑(b - a), ∀ v ∈ N a, u s v ∈ N b

def Test.IsPlain (T : Test (X.self.all.axes H)) : Prop := X.self.all.value T.z.x = 1 ∧ ∀ δ > 0, X.self.all.value (T.ξ δ).x = 1

variable [BigLength R]

theorem Test.IsPlain.acts {T : Test (X.self.all.axes H)} (p : T.IsPlain) {u : _ → Module.End R V} (h : IsAction (fun g : Deg H => X.self.all.sec g) u) : T.Acts h.hom :=
  ⟨by rw [h.hom_eq T.z.mem, p.1, h.one]; exact Function.bijective_id, fun δ z => by simp [h.hom_eq (T.ξ δ).mem, p.2 δ z, h.one, Module.End.one_eq_id]⟩

def missed (u : 𝔽 → Module.End R V) (N : Deg H → Submodule R V) (a : Deg H) : ℝ≥0∞ :=
  𝔤 (N (a + 𝐡)) (⨆ i, (N a).map (u (X.self.fn (X.self.all.value ((X.self.all.axes H).x i)))))

structure Matches (C : ℕ) (δ : ℝ) (η : ℝ≥0) (y : 𝔽 → Module.End R V) (M N : Deg H → Submodule R V) : Prop where
  first : 𝔤 (N 0) (M 0) ≤ η
  size : 𝔤 (M (δ • 𝐡)) ⊥ ≤ η + 𝔤 (N 0) ⊥
  margin : ∀ n ≤ C, 𝔤 (N (n • 𝐡 + δ • 𝐡)) (N (n • 𝐡)) ≤ η
  spans : ∀ n ≤ C, missed y N (n • 𝐡 - d • 𝐡) ≤ η

def joint (x : 𝔽 → Module.End R V) (y : 𝔽 →+* Module.End R V) : Subring (Module.End R V) := .closure (x '' ⋃ D, secs X D) ⊔ y.range

structure ActionPair (m : ℝ≥0) (x : 𝔽 → Module.End R V) (y : 𝔽 →+* Module.End R V) (ω : Submodule R V → ℝ≥0∞) : Prop where
  action : IsAction (secs X) x
  const (c : X.k) : x (X.self.embed (emb X.k X.F c)) = y (X.self.embed (emb X.k X.F c))
  commute {D s} (t : 𝔽) : s ∈ secs X D → s ∈ Subring.center 𝔽 → Commute (x s) (y t)
  mono : Monotone ω
  sup (U U') : ω (U ⊔ U') ≤ ω U + ω U'
  map (U : Submodule R V) : ∀ g ∈ joint x y, ω (U.map g) ≤ ω U
  unit {D s} (U : Submodule R V) : s ∈ secs X D → IsUnit s → ω (U.comap (x s)) ≤ ω U
  share (s : 𝔽) : ω (y s).range ≤ m * ‖s‖ₑ

variable (d) in
def HasAgreeingTests (b C : ℕ) : Prop := ∀ {P : Type} [Divisors P] {X : Model P d} {H : (convex P).Convex} {F₀} {T : Test (X.self.all.axes H)}, Torus X F₀ → X.IsBig H →
  T.IsPlain → ∀ δ > 0, ∀ m : ℝ≥0, ∃ (θ : Twist X) (s : Finset (List (X.F × X.self.Fn))), ∃ ζ > 0, θ.IsUnipotent ∧ (∀ l ∈ s, ∀ p ∈ l, p.1 ∈ F₀ ∧ ∃ D, p.2 ∈ secs X D) ∧
    ∀ {R V : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {x y ω} (h : ActionPair (X := X) (R := R) (V := V) m x y ω) {M N η}, 0 < η →
      IsLattice x M → IsLattice y N → Matches C δ η y M N → ParametrisedFamilies.gauge R (N (C • (convex P).polar H)) ⊥ ≤ m * η →
      (∀ l ∈ s, ω (l.map fun p => y (X.self.embed p.1) * x p.2).sum.range ≤ ζ + m * ‖(l.map fun p => X.self.embed p.1 * p.2).sum‖ₑ) →
      letI e := (convex P).polar H
      (∀ U, ω U ≤ 1 → ParametrisedFamilies.gauge R (N (C • e) ⊓ U) ⊥ ≤ η) → (∀ n ≤ b, ParametrisedFamilies.gauge R (N (n • e)) ⊥ ≤ C * η + ParametrisedFamilies.gauge R (M (n • e + δ • e)) ⊥) ∧
        ∀ a, (∀ n ≤ C, ParametrisedFamilies.gauge R (M (n • e + δ • e)) ⊥ ≤ η + ParametrisedFamilies.gauge R (N (n • e)) ⊥) →
          T.Has ((IsAction.of y).exact H 1).hom C N η a → T.Has (h.action.exact H θ).hom b (fun g => M (g + δ • e)) (C * η) a

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
