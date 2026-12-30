import Gln.GaussianModel.Arakelov.GradedModules.CofreeModules

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r : ℕ} {x : 𝒜.Axes r}

attribute [local instance 10] AddCommGroup.toIntModule

variable (x) in
structure Zone (c : ℕ) (d p h t : ℤ) : Prop where
  le : d ≤ p ∧ p ≤ h ∧ h ≤ t
  out : ∃ n : ℕ, x.IsHereditary c n ∧ h - d + slack r c ≤ n

variable (x) in
structure Sieve (p h : ℤ) (V : 𝒜.Mod Λ) where
  has {P : 𝒜.Mod ℤ} : P.Hom V.forget → Prop
  regular {P} {ψ : Hom P _} : has ψ → P.Regular x (x.above p)
  zero {P} : Regular P x (x.above p) → has (0 : P.Hom _)
  add {P} {φ ψ : Hom P _} : has φ → has ψ → has (φ + ψ)
  smul {P} {φ ψ : Hom P _} (t : Λ) : has φ → (∀ a z, ψ a z = t • show V a from φ a z) → has ψ
  comp {P X} {ψ : Hom P _} (ι : Hom X P) : X.Regular x (x.above p) → has ψ → has (ψ.comp ι)
  quot {P X} {θ : Hom X _} (ι : Hom P X) : X.Regular x (x.above p) → (∀ a ∈ x.above h, Surjective (ι a)) → has (θ.comp ι) → has θ

namespace Sieve
variable {c k m : ℕ} {d p h t : ℤ} {a b : G} {T U V : 𝒜.Mod Λ} {P X : 𝒜.Mod ℤ}

instance : PartialOrder (Sieve x p h V) where
  le C D := ∀ ⦃P⦄ ⦃ψ : Hom P _⦄, C.has ψ → D.has ψ
  le_refl _ _ _ := id
  le_trans _ _ _ a b _ _ m := b (a m)
  le_antisymm := by rintro ⟨⟩ ⟨⟩ a b; congr; exact funext₂ fun _ _ => propext ⟨(a ·), (b ·)⟩

def inter (s : Set (Sieve x p h V)) : Sieve x p h V where
  has {P} ψ := P.Regular x (x.above p) ∧ ∀ C ∈ s, C.has ψ
  regular := And.left
  zero u := ⟨u, fun C _ => C.zero u⟩
  add a b := ⟨a.1, fun C m => C.add (a.2 C m) (b.2 C m)⟩
  smul t a e := ⟨a.1, fun C m => C.smul t (a.2 C m) e⟩
  comp ι u a := ⟨u, fun C m => C.comp ι u (a.2 C m)⟩
  quot ι u o a := ⟨u, fun C m => C.quot ι u o (a.2 C m)⟩

theorem inter_le {s} {C : Sieve x p h V} (m : C ∈ s) : inter s ≤ C := fun _ _ k => k.2 C m

theorem le_inter {s} {C : Sieve x p h V} (m : ∀ D ∈ s, C ≤ D) : C ≤ inter s := fun _ _ k => ⟨C.regular k, (m · · k)⟩

theorem congr (C : Sieve x p h V) {φ ψ : P.Hom _} (m : C.has φ) (e : ∀ a z, φ a z = ψ a z) : C.has ψ := Hom.ext (funext fun a => LinearMap.ext (e a)) ▸ m

def comap (C : Sieve x p h V) (f : U.Hom V) : Sieve x p h U where
  has ψ := C.has (f.forget.comp ψ)
  regular := C.regular
  zero u := C.congr (C.zero u) fun a _ => (f a).map_zero.symm
  add a b := C.congr (C.add a b) fun a _ => ((f a).map_add ..).symm
  smul t a e := C.smul t a fun a z => (congrArg (f a) (e a z)).trans (map_smul ..)
  comp ι u := C.comp ι u
  quot ι u o := C.quot (θ := f.forget.comp _) ι u o

variable (x p h) in
def within (I : V.Sub) : Sieve x p h V where
  has {P} ψ := P.Regular x (x.above p) ∧ ∀ a ∈ x.above h, ∀ z, ψ a z ∈ I a
  regular := And.left
  zero u := ⟨u, fun _ _ _ => zero_mem _⟩
  add a b := ⟨a.1, fun _ i z => add_mem (a.2 _ i z) (b.2 _ i z)⟩
  smul t a e := ⟨a.1, fun _ i z => e _ z ▸ Submodule.smul_mem _ t (a.2 _ i z)⟩
  comp _ u a := ⟨u, fun _ i _ => a.2 _ i _⟩
  quot _ u o a := ⟨u, fun _ i => (o _ i).forall.2 (a.2 _ i)⟩

theorem pair (C : Sieve x p h V) {φ : P.Hom _} {ψ : X.Hom _} (a : C.has φ) (b : C.has ψ) : C.has (φ.comp .fst + ψ.comp .snd) :=
  have u := (C.regular a).prod (C.regular b); C.add (C.comp _ u a) (C.comp _ u b)

theorem nonempty (C : Sieve x p h V) : ∃ P : 𝒜.Mod ℤ, C.has (0 : P.Hom _) :=
  ⟨(⊥ : 𝒜.self.Sub).mod, C.zero (regular_zero fun _ => subsingleton_of_forall_eq 0 fun z => Subtype.ext z.2)⟩

def image (C : Sieve x p h V) : V.Sub where
  obj a :=
    { carrier := {v | ∃ (P : 𝒜.Mod ℤ) (ψ : P.Hom V.forget) (z : P a), C.has ψ ∧ ψ a z = v}
      zero_mem' := have ⟨P, m⟩ := C.nonempty; ⟨P, 0, 0, m, rfl⟩
      add_mem' := fun ⟨_, _, y, a, e⟩ ⟨_, _, z, b, f⟩ => ⟨Mod.prod _ _, _, (y, z), C.pair a b, congrArg₂ (· + ·) e f⟩
      smul_mem' := fun t _ ⟨P, ψ, z, m, e⟩ => ⟨P, Hom.comp (T := V.forget) ⟨fun a => (DistribSMul.toAddMonoidHom (V a) t).toIntLinearMap,
        fun _ _ _ _ => ((V.act ..).map_smul ..).symm⟩ ψ, z, C.smul t m fun _ _ => rfl, e ▸ rfl⟩ }
  mem := fun _ _ _ ⟨P, ψ, _, m, e⟩ => ⟨P, ψ, _, m, e ▸ ψ.comm ..⟩

theorem mem_image (C : Sieve x p h V) {ψ : P.Hom _} (m : C.has ψ) (z) : ψ a z ∈ C.image a := ⟨P, ψ, z, m, rfl⟩

theorem image_mono {C D : Sieve x p h V} (l : C ≤ D) : C.image ≤ D.image := fun _ _ ⟨P, ψ, z, m, e⟩ => ⟨P, ψ, z, l m, e⟩

theorem le_within {C : Sieve x p h V} {I : V.Sub} : C ≤ within x p h I ↔ ∀ a ∈ x.above h, C.image a ≤ I a :=
  ⟨fun l a i _ ⟨_, _, z, m, e⟩ => e ▸ (l m).2 a i z, fun l _ _ m => ⟨C.regular m, fun a i z => l a i (C.mem_image m z)⟩⟩

theorem exists_chain (C : Sieve x p h V) {v : x.chains m V a} (i : ∀ U, v U ∈ C.image _) :
    ∃ (P : 𝒜.Mod ℤ) (ψ : P.Hom V.forget) (z : _), C.has ψ ∧ x.chainMap m ψ a z = v := by
  suffices ∀ s : Finset _, ∃ (P : 𝒜.Mod ℤ) (ψ : P.Hom V.forget), C.has ψ ∧ ∀ U ∈ s, ∃ z, ψ _ z = v U by
    obtain ⟨P, ψ, k, e⟩ := this univ
    choose z e using (e · (mem_univ _))
    exact ⟨P, ψ, z, k, funext e⟩
  refine Finset.induction (have ⟨P, m⟩ := C.nonempty; ⟨P, 0, m, by simp⟩) fun U s _ ⟨P, φ, k, e⟩ => ?_
  obtain ⟨X, ψ, z, l, f⟩ := i U
  exact ⟨_, _, C.pair k l, (forall_mem_insert ..).2 ⟨⟨(0, z), by simpa⟩, fun U j => have ⟨y, e⟩ := e U j; ⟨(y, 0), by simpa⟩⟩⟩

variable (C : Sieve x p h (T.cofree (x.above t))) (Z : Zone x c d p h t)
include Z

section
variable (pos : 0 < m) (i : a ∈ x.window d (h - c - (r + 1) * m))
include pos i

theorem solve {ψ : P.Hom _} (has : C.has ψ) {y} (cy : x.diff m P a y = 0) (ker : x.chainMap m ψ a y = 0) :
    ∃ (X : 𝒜.Mod ℤ) (θ : X.Hom _) (ι : P.Hom X) (w : _), C.has θ ∧ θ.comp ι = ψ ∧ x.chainMap m θ a w = 0 ∧ x.diff m X a w = x.chainMap m ι a y := by
  obtain ⟨l, n, H, k⟩ := Z
  obtain ⟨P₀, X, ι, w, u, v, s, z, e⟩ := H.solve (C.regular has) ψ.ker cy (congrFun ker) pos i ⟨l.1, l.2.1, k⟩
  obtain ⟨θ, f⟩ := exists_extend ι (ψ.comp .fst) (fun _ j => (s _ (climb j 0)).1) fun _ j => (s _ (climb j 0)).2
  exact ⟨X, θ, ι.comp (.prod (.id _) 0), x.chainMap m ι a w, C.quot ι v (s · · |>.1) (f ▸ C.comp _ ((C.regular has).prod u) has),
    congrArg (·.comp (.prod (.id _) 0)) f, funext fun V => (congrArg (·.app _ (w V)) f).trans ((congrArg (ψ _) (z V)).trans (map_zero _)),
    (diff_chainMap ..).trans (funext e)⟩

theorem lift {ψ : P.Hom _} (has : C.has ψ) {y} (cy : x.diff m P a y = 0) {v} (mem : ∀ V, v V ∈ C.image _) (e : x.diff m (T.cofree _) a v = x.chainMap m ψ a y) :
    ∃ (X : 𝒜.Mod ℤ) (θ : X.Hom _) (ι : P.Hom X) (w : _), C.has θ ∧ θ.comp ι = ψ ∧ x.chainMap m θ a w = v ∧ x.diff m X a w = x.chainMap m ι a y := by
  obtain ⟨Q, φ, z, k, rfl⟩ := C.exists_chain mem
  obtain ⟨R, χ, j₁, j₂, k', rfl, rfl⟩ : ∃ (R : 𝒜.Mod ℤ) (χ : R.Hom _) (j₁ j₂ : _), C.has χ ∧ χ.comp j₁ = ψ ∧ χ.comp j₂ = φ :=
    ⟨_, _, .prod (.id _) 0, .prod 0 (.id _), C.pair has k, by ext; simp, by ext; simp⟩
  obtain ⟨X, θ, ι, w, o, rfl, f, g⟩ := C.solve Z pos i k' (y := x.diff m R a (x.chainMap m j₂ a z) - x.chainMap m j₁ a y)
    (by rw [map_sub, diff_diff, diff_chainMap, cy, map_zero, sub_self]) (by rw [map_sub, ← diff_chainMap]; exact sub_eq_zero.2 e)
  exact ⟨X, θ, ι.comp j₁, x.chainMap m ι a (x.chainMap m j₂ a z) - w, o, rfl, by rw [map_sub, f, sub_zero]; rfl,
    by rw [map_sub, g, diff_chainMap, map_sub, sub_sub_cancel]; rfl⟩

theorem lift_cocycle {v} (mem : ∀ V, v V ∈ C.image _) (e : x.diff m (T.cofree _) a v = 0) :
    ∃ (X : 𝒜.Mod ℤ) (θ : X.Hom _) (w : _), C.has θ ∧ x.chainMap m θ a w = v ∧ x.diff m X a w = 0 :=
  have ⟨_, k⟩ := C.nonempty
  have ⟨X, θ, _, w, k, _, e, f⟩ := C.lift Z pos i k (map_zero _) mem e
  ⟨X, θ, w, k, e, f.trans (map_zero _)⟩

omit Z pos i in
def toImage {ψ : P.Hom _} (has : C.has ψ) : P.Hom C.image.mod.forget :=
  ⟨fun a => linear (N := C.image.mod.forget a) (j := C.image.mod.forget.module a) (⟨_, C.mem_image has ·⟩) fun _ _ => Subtype.ext (map_add ..),
    fun _ _ _ _ => Subtype.ext (ψ.comm ..)⟩

theorem lift_cycles {v} (cy : v ∈ x.cycles m C.image.mod k a) :
    ∃ (X : 𝒜.Mod ℤ) (θ : X.Hom _) (has : C.has θ), ∃ w ∈ x.cycles m X k a, x.chainMap m (C.toImage has) a w = v := by
  obtain ⟨X, θ, w, has, e, f⟩ := C.lift_cocycle Z pos i (v · |>.2) (chainMap_cycles C.image.incl cy).2
  refine ⟨X, θ, has, _, keep_cycles f, funext fun V => ?_⟩
  rw [chainMap_apply, keep]
  split
  exacts [Subtype.ext (congrFun e V), (map_zero _).trans (cy.1 V ‹_›).symm]

theorem vanishes (all : ∀ P : 𝒜.Mod ℤ, P.Regular x (x.above p) → x.Vanishes m P k a) : x.Vanishes m C.image.mod k a := fun v cy => by
  obtain ⟨X, θ, has, w, cw, rfl⟩ := C.lift_cycles Z pos i cy
  obtain ⟨y, t, rfl⟩ := all X (C.regular has) w cw
  exact ⟨_, chainMap_mem (C.toImage has) t, diff_chainMap (C.toImage has) _⟩
end

theorem vanishes_two (l : p - d + slack r c ≤ m) (i : a ∈ x.window d (h - c - (r + 1) * m)) (two : 2 ≤ k) : x.Vanishes m C.image.mod k a :=
  have ⟨_, _, H, _⟩ := Z
  C.vanishes Z (by unfold slack at l; omega) i fun _ u => H.two u i.1 two

theorem regular_image : C.image.mod.Regular x (x.window p (h - c - r - 1)) := fun a i => koszulExact_iff.2 fun v cy => by
  obtain ⟨X, θ, w, has, e, f⟩ := C.lift_cocycle Z one_pos (have := Z.le; widen i) (v · |>.2) ((diff_chainMap C.image.incl v).trans (by rw [cy, map_zero]))
  obtain ⟨y, rfl⟩ := koszulExact_iff.1 (C.regular has a i.1) w f
  exact ⟨_, (diff_chainMap (C.toImage has) y).trans (funext fun V => Subtype.ext (congrFun e V))⟩

end Sieve
end Arakelov.Layers.Inner
