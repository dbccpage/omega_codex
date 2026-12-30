import Gln.GaussianModel.Arakelov.GradedModules.Basic

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A}

variable (𝒜 Λ) in
structure Func where
  obj : 𝒜.Mod Λ → Type
  [group (T) : AddCommGroup (obj T)]
  [module (T) : Module Λ (obj T)]
  map {S T} : Hom S T → obj S →ₗ[Λ] obj T
  zero {S T U} {φ : Hom S T} {ψ : Hom T U} : (∀ a z, ψ a (φ a z) = 0) → ∀ z, map ψ (map φ z) = 0

attribute [instance] Func.group Func.module

namespace Func

structure Hom (Φ Ψ : Func Λ 𝒜) where
  app (T) : Φ.obj T →ₗ[Λ] Ψ.obj T
  comm {S T} (φ : Mod.Hom S T) (z) : app T (Φ.map φ z) = Ψ.map φ (app S z)

variable {Φ Ψ Ξ : Func Λ 𝒜} {S T U : 𝒜.Mod Λ} (μ : Gauge Λ)

variable (Φ) in
abbrev sub (I : ∀ T, Submodule Λ (Φ.obj T)) (h : ∀ S T (φ : Mod.Hom S T), ∀ z ∈ I S, Φ.map φ z ∈ I T) : Func Λ 𝒜 :=
  ⟨(I ·), fun φ => (Φ.map φ).restrict (h _ _ φ), fun e _ => Subtype.ext (Φ.zero e _)⟩

abbrev incl {I h} : (Φ.sub I h).Hom Φ := ⟨fun T => (I T).subtype, fun _ _ => rfl⟩

abbrev Hom.ker (α : Φ.Hom Ψ) := Φ.sub (α.app · |>.ker) (by simp +contextual [α.comm])

abbrev Hom.range (α : Φ.Hom Ψ) := Ψ.sub (α.app · |>.range) fun _ _ φ _ ⟨z, e⟩ => ⟨_, e ▸ α.comm φ z⟩

abbrev Hom.onto (α : Φ.Hom Ψ) : Φ.Hom α.range := ⟨(α.app · |>.rangeRestrict), fun _ _ => Subtype.ext (α.comm ..)⟩

abbrev Hom.coker (α : Φ.Hom Ψ) : Func Λ 𝒜 :=
  ⟨fun T => _ ⧸ (α.app T).range, fun φ => Submodule.mapQ _ _ (Ψ.map φ) fun _ ⟨z, e⟩ => ⟨_, e ▸ α.comm φ z⟩,
    fun e => Quot.ind fun z => congrArg Submodule.Quotient.mk (Ψ.zero e z)⟩

def Short (α : Φ.Hom Ψ) (β : Ψ.Hom Ξ) : Prop := ∀ T, Injective (α.app T) ∧ Exact (α.app T) (β.app T) ∧ Surjective (β.app T)

theorem Hom.short (α : Φ.Hom Ψ) : Short (Φ := α.ker) incl α.onto := fun T =>
  ⟨Subtype.val_injective, fun m => Subtype.ext_iff.trans ((α.app T).exact_subtype_ker_map m), (α.app T).surjective_rangeRestrict⟩

section
variable (Φ) (φ : S.Hom T) (ψ : T.Hom U)

variable (T) in
abbrev length := μ (⊤ : Submodule Λ (Φ.obj T)) ⊥

def even := μ (Φ.map φ).ker ⊥ + μ ⊤ (Φ.map ψ).range

def odd := μ (Φ.map ψ).ker (Φ.map φ).range

def diff : Module.End Λ (Φ.obj S × Φ.obj T × Φ.obj U) := .prod 0 ((Φ.map φ).prodMap (Φ.map ψ ∘ₗ .fst ..))

theorem even_eq : Φ.even μ φ ψ = μ.homology (Φ.diff φ ψ) (.prod ⊤ (.prod ⊥ ⊤)) (.prod ⊥ (.prod ⊤ ⊥)) :=
  calc _ = μ ((Φ.map φ).ker.prod ((⊥ : Submodule Λ (Φ.obj T)).prod (⊤ : Submodule Λ (Φ.obj U)))) (.prod ⊥ (.prod ⊥ (Φ.map ψ).range)) := by simp only [μ.prod, μ.self, zero_add, even]
    _ = _ := by unfold Gauge.homology; congr 1 <;> ext ⟨u, v, w⟩ <;> simp [diff] <;> aesop

theorem odd_eq : Φ.odd μ φ ψ = μ.homology (Φ.diff φ ψ) (.prod ⊥ (.prod ⊤ ⊥)) (.prod ⊤ (.prod ⊥ ⊤)) :=
  calc _ = μ (.prod (⊥ : Submodule Λ (Φ.obj S)) ((Φ.map ψ).ker.prod (⊥ : Submodule Λ (Φ.obj U)))) (.prod ⊥ ((Φ.map φ).range.prod ⊥)) := by
        simp only [μ.prod, μ.self, zero_add, add_zero, odd]
    _ = _ := by unfold Gauge.homology; congr 1 <;> ext ⟨u, v, w⟩ <;> simp [diff] <;> aesop
end

variable {α : Φ.Hom Ψ} {β : Ψ.Hom Ξ}

theorem Short.hexagon (h : Short α β) {φ : S.Hom T} {ψ : T.Hom U} (k : ∀ a, Mod.Short φ ψ a) : ∃ a b c a' b' c', Ψ.even μ φ ψ = a + b ∧ Ξ.even μ φ ψ = b + c ∧
    Φ.odd μ φ ψ = c + a' ∧ Ψ.odd μ φ ψ = a' + b' ∧ Ξ.odd μ φ ψ = b' + c' ∧ Φ.even μ φ ψ = c' + a := by
  have H {P Q} := μ.hexagon (P := P) (Q := Q) (d := Ψ.diff φ ψ) (d' := Ξ.diff φ ψ) (f := (β.app S).prodMap ((β.app T).prodMap (β.app U)))
    (by simp [diff, Ψ.zero (k · |>.exact.apply_apply_eq_zero)]) (by simp [diff, β.comm])
  have K {P Q} := μ.homology_map (P := P) (Q := Q) (d := Φ.diff φ ψ) (d' := Ψ.diff φ ψ) (f := (α.app S).prodMap ((α.app T).prodMap (α.app U)))
    (by simp [diff, α.comm]) ((h S).1.prodMap ((h T).1.prodMap (h U).1))
  obtain ⟨_, _, a, b, c⟩ := @H (.prod ⊤ (.prod ⊥ ⊤)) (.prod ⊥ (.prod ⊤ ⊥)) (by simp +contextual [diff]) (by simp +contextual [diff])
  obtain ⟨_, _, a', b', c'⟩ := @H (.prod ⊥ (.prod ⊤ ⊥)) (.prod ⊤ (.prod ⊥ ⊤)) (by simp +contextual [diff]) (by simp +contextual [diff])
  simp only [even_eq, odd_eq, ← K, LinearMap.prodMap_map_prod, LinearMap.ker_prodMap, Submodule.prod_inf_prod, Submodule.map_bot, Submodule.map_top,
    top_inf_eq, bot_inf_eq, (h _).2.1.linearMap_ker_eq, LinearMap.range_eq_top.2 (h _).2.2] at a b c a' b' c' ⊢
  exact ⟨_, _, _, _, _, _, a, b, c, a', b', c'⟩

theorem Short.length (h : Short α β) : Ψ.length T μ = Φ.length T μ + Ξ.length T μ := by
  rw [Func.length, ← μ.add_of_le (Y := (β.app T).ker) le_top bot_le, μ.top_ker (h T).2.2, (h T).2.1.linearMap_ker_eq, μ.range_left,
    Submodule.comap_bot, LinearMap.ker_eq_bot.2 (h T).1, add_comm]

def Has (u v : ℝ≥0∞) (B e : ℝ) : Prop := u ≠ ⊤ ∧ v ≠ ⊤ ∧ u.toReal + v.toReal ≤ B ∧ u.toReal - v.toReal = e

variable (δ : 𝒜.Mod Λ → ℝ≥0∞) (fin : 𝒜.Mod Λ → Prop)

variable (Φ) in
structure Like (ℓ γ : 𝒜.Mod Λ → ℝ) (C : ℕ) : Prop where
  le (T : 𝒜.Mod Λ) : δ T ≠ ⊤ → |γ T| ≤ C * (δ T).toReal
  length (T : 𝒜.Mod Λ) : δ T ≠ ⊤ → fin T → Φ.length T μ ≠ ⊤ ∧ (Φ.length T μ).toReal = ℓ T + γ T
  euler {S T U : 𝒜.Mod Λ} {φ : S.Hom T} {ψ : T.Hom U} : (∀ a, Mod.Short φ ψ a) → δ S ≠ ⊤ ∧ δ T ≠ ⊤ ∧ δ U ≠ ⊤ →
    Has (Φ.even μ φ ψ) (Φ.odd μ φ ψ) (C * ((δ S).toReal + (δ T).toReal + (δ U).toReal)) (γ S - γ T + γ U)

variable (Φ) in
def Models (ℓ : 𝒜.Mod Λ → ℝ) (C : ℕ) : Prop := ∃ γ, Φ.Like μ δ fin ℓ γ C

variable {μ δ fin} {ℓ ℓ' : 𝒜.Mod Λ → ℝ} {C K : ℕ}

local macro "third" h:ident p:ident q:ident : tactic => `(tactic| (
  refine ⟨fun T k => ?_, fun T k f => ?_, fun s k => ?_⟩
  · have := abs_le.1 (($p).le T k); have := abs_le.1 (($q).le T k); push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩
  · have a := ($p).length T k f; have b := ($q).length T k f
    simp only [($h).length, ENNReal.add_ne_top, Pi.add_apply, Pi.sub_apply] at a b ⊢
    grind [ENNReal.toReal_add]
  · obtain ⟨a, b, c, a', b', c', e⟩ := ($h).hexagon ‹Gauge _› s
    have u := ($p).euler s k; have v := ($q).euler s k
    simp only [e, Has, ENNReal.add_ne_top] at u v ⊢
    have n : a ≠ ⊤ ∧ b ≠ ⊤ ∧ c ≠ ⊤ ∧ a' ≠ ⊤ ∧ b' ≠ ⊤ ∧ c' ≠ ⊤ := by simp only [u, v, ne_eq, not_false_eq_true, and_self]
    simp [n, ENNReal.toReal_add] at u v ⊢
    constructor <;> linarith [a.toReal_nonneg, b.toReal_nonneg, c.toReal_nonneg, a'.toReal_nonneg, b'.toReal_nonneg, c'.toReal_nonneg]))

namespace Models

theorem left (h : Short α β) : Ψ.Models μ δ fin ℓ C → Ξ.Models μ δ fin ℓ' K → Φ.Models μ δ fin (ℓ - ℓ') (C + K) :=
  fun ⟨f, p⟩ ⟨g, q⟩ => ⟨fun T => f T - g T, by third h p q⟩

theorem middle (h : Short α β) : Φ.Models μ δ fin ℓ C → Ξ.Models μ δ fin ℓ' K → Ψ.Models μ δ fin (ℓ + ℓ') (C + K) :=
  fun ⟨f, p⟩ ⟨g, q⟩ => ⟨fun T => f T + g T, by third h p q⟩

theorem right (h : Short α β) : Ψ.Models μ δ fin ℓ C → Φ.Models μ δ fin ℓ' K → Ξ.Models μ δ fin (ℓ - ℓ') (C + K) :=
  fun ⟨f, p⟩ ⟨g, q⟩ => ⟨fun T => f T - g T, by third h p q⟩

theorem small (h : ∀ T, Φ.length T μ ≤ C * δ T) : Φ.Models μ δ fin 0 C := by
  have n {T} (k : δ T ≠ ⊤) : Φ.length T μ ≠ ⊤ ∧ (Φ.length T μ).toReal ≤ C * (δ T).toReal :=
    ⟨ne_top_of_le_ne_top (by finiteness) (h T), by simpa using ENNReal.toReal_mono (by finiteness) (h T)⟩
  refine ⟨(Φ.length · μ |>.toReal), fun T k => by simpa using (n k).2, fun T k _ => ⟨(n k).1, by simp⟩, fun {S T U φ ψ} s k => ?_⟩
  have a := n k.1; have b := n k.2.1; have c := n k.2.2
  simp only [Has, even, odd, length, ← μ.range_add_ker (Φ.map φ), ← μ.range_add_ker (Φ.map ψ), ← μ.add_of_le (le_top (a := (Φ.map ψ).range)) bot_le,
    ← μ.add_of_le (show (Φ.map φ).range ≤ (Φ.map ψ).ker from fun _ ⟨z, e⟩ => e ▸ Φ.zero (s · |>.exact.apply_apply_eq_zero) z) bot_le, ENNReal.add_ne_top] at a b c ⊢
  obtain ⟨p, a⟩ := a; obtain ⟨q, b⟩ := b; obtain ⟨t, c⟩ := c
  simp [p, q, t, ENNReal.toReal_add] at a b c ⊢
  constructor <;> linarith [(μ (Φ.map φ).range ⊥).toReal_nonneg, (μ (Φ.map ψ).range ⊥).toReal_nonneg]

theorem near (α : Φ.Hom Ψ) (ker : ∀ T, μ (α.app T).ker ⊥ ≤ K * δ T) (coker : ∀ T, μ ⊤ (α.app T).range ≤ K * δ T) :
    (Φ.Models μ δ fin ℓ C → Ψ.Models μ δ fin ℓ (C + K + K)) ∧ (Ψ.Models μ δ fin ℓ C → Φ.Models μ δ fin ℓ (C + K + K)) := by
  have k : α.ker.Models μ δ fin 0 K := small fun T => (μ.top_bot_subtype _).trans_le (ker T)
  have c : α.coker.Models μ δ fin 0 K := small fun T => (μ.top_bot_quotient _).trans_le (coker T)
  have s : Short (Φ := α.range) (Ξ := α.coker) incl ⟨fun _ => Submodule.mkQ _, fun _ _ => rfl⟩ :=
    fun _ => ⟨Subtype.val_injective, LinearMap.exact_subtype_mkQ _, Submodule.mkQ_surjective _⟩
  exact ⟨fun h => by simpa using middle s (right α.short h k) c, fun h => by simpa [add_comm K] using middle α.short k (left s h c)⟩

end Models

variable (𝒜 Λ) in
abbrev free (ι : Type) (a : G) : Func Λ 𝒜 := ⟨fun T => ι → T a, fun φ => (φ a).compLeft ι, fun e _ => funext fun _ => e ..⟩

theorem Models.free {ι : Type} [Fintype ι] {a : G} (h : ∀ T, fin T → T.length μ a ≠ ⊤) : (free Λ 𝒜 ι a).Models μ δ fin (Fintype.card ι * ·.len μ a) 0 := by
  refine ⟨0, by simp, fun T _ k => ?_, fun {S T U φ ψ} s _ => ?_⟩
  · rw [show length .. = _ from length_pi μ (a := a) fun _ : ι => T]; simp [ENNReal.mul_eq_top, h T k, len]
  · rw [even, odd, LinearMap.ker_eq_bot.2 (s a).injective.comp_left, LinearMap.range_eq_top.2 (s a).surjective.comp_left, μ.eq_zero (X := LinearMap.ker _)]
    · simp [Has]
    intro z k
    choose y e using fun i => ((s a).exact _).1 (congrFun k i)
    exact ⟨y, funext e⟩

end Func
end Arakelov.Layers.Inner
