import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Diagonal Diagonal.Seeds Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (spare)

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d)

local notation "𝚽" => UltraPower X.F tripleUltrafilter
local notation "𝕂" => UltraPower X.k tripleUltrafilter

def wide (E : P → ℝ) : Set 𝚽 := UltraPower.mk tripleUltrafilter '' {p | Tendsto (fun q => ({p q} : Set X.F)) tripleUltrafilter (X.systems E)}

def within (L : Set X.F) (E : P → ℝ) : Set 𝚽 :=
  UltraPower.mk tripleUltrafilter '' {p | Tendsto (fun q => ({p q} : Set X.F)) tripleUltrafilter (X.systems E) ∧ ∀ᶠ q in tripleUltrafilter, p q ∈ L}

variable {X} in
theorem within_subset {L E} : within X L E ⊆ wide X E := image_mono fun _ => And.left

structure Loom where
  (E U : Type)
  [field : OpField E]
  [consts : Consts 𝚽 E]
  [serves : Serves 𝚽 E]
  [group : AddCommGroup U]
  [left : Module E U]
  [right : Module 𝚽ᵐᵒᵖ U]
  [comm : SMulCommClass E 𝚽ᵐᵒᵖ U]
  x : X.self.Fn →ₒ E
  gens : Set U
  base : Subring X.F
  const_mem (c) : emb X.k X.F c ∈ base
  copy_mem (g : 𝔖) {a} : a ∈ base → g • a ∈ base
  on (c : 𝚽) : ∀ v ∈ gens, emb 𝚽 E c • v = op (ev (ev c)) • v
  agree (c) : x (emb X.self.C X.self.Fn c) = emb 𝚽 E (raise (emb X.self.C X.self.Fn c))
  turn (γ : 𝔖) : ∃ τ : U →+ U, (∀ (f : E) u, τ (f • u) = (γ • f) • τ u) ∧ (∀ (φ : 𝚽) u, τ (op φ • u) = op (spare (spare γ) • φ) • τ u) ∧ ∀ v ∈ gens, τ v = v

namespace Loom

attribute [instance] field consts serves group left right comm

variable {X} (S : Loom X) (𝒞 : Set (P → ℝ)) (D : P → ℝ)

abbrev pairing : Pairing X :=
  ⟨S.E, 𝚽, S.U, S.x, (emb 𝚽 S.E).comp raise, raise, (emb 𝕂 𝚽).toRingHom.range, within X S.base, image2 (op · • ·) ((emb 𝕂 𝚽).toRingHom.range : Set 𝚽) S.gens⟩

theorem isPlain : S.pairing.IsPlain 𝕂 S.gens :=
  ⟨rfl, rfl, fun _ => S.on _, S.agree, mk₂_surjective.forall.2 fun c => ⟨.mk tripleUltrafilter (c <| outer ·), by change emb _ _ _ = raise _; rw [emb_mk₂, raise_mk, emb_mk]⟩,
    (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun c _ _ ⟨p, ⟨lim, mem⟩, e⟩ =>
      ⟨(fun q => emb X.k X.F (c q)) * p, ⟨systems_of lim (.of_forall fun q _ k => by simpa using k.const (c q)), mem.mono fun _ => mul_mem (S.const_mem _)⟩,
        by rw [map_mul, e, ← emb_mk]⟩, S.turn⟩

def lat : Set S.U := image2 (S.x · • ·) (X.self.secs D) S.gens

def near : Set S.U := image2 (S.x · • ·) (X.self.secs D ∪ secs X D) S.gens

theorem lat_subset : S.lat D ⊆ S.near D := image2_subset_right subset_union_left

def rank : ENNReal := Rk (.span 𝚽ᵐᵒᵖ (⋃ E : 𝒞, S.lat (D + E))) ⊥

def HasBases (ε : ℝ) (c : P → ℝ) : Prop := ∀ {ι : Type} [Finite ι] {E : ι → 𝒞} {v : ι → S.U}, (∀ i, v i ∈ S.near (D + E i)) →
  ∃ (n : ℕ) (u : Fin n → S.U) (e : Fin n → 𝕂), .ofReal (∑ j, ‖e j‖) ≤ Rk (.span 𝚽ᵐᵒᵖ (range v)) ⊥ + .ofReal ε ∧
    ∀ i, ∃ x : Fin n → 𝚽, (∀ j, x j ∈ within X S.base (c + E i)) ∧ v i = ∑ j, op (emb 𝕂 𝚽 (e j) * x j) • u j

theorem copy (g : 𝔖) {E φ} : φ ∈ within X S.base E → g • φ ∈ within X S.base E
  | ⟨p, ⟨lim, mem⟩, e⟩ => ⟨(g • p ·), ⟨by simpa using systems_copy lim fun _ => g, mem.mono fun _ => S.copy_mem g⟩, by simp [← e, UltraPower.smul_mk]⟩

variable {S 𝒞 D} in
theorem exists_near {v} : v ∈ S.pairing.lat D → ∃ c : 𝕂, ∃ u ∈ S.near D, op (emb 𝕂 𝚽 c) • u = v := by
  rintro ⟨s, m, _, ⟨_, ⟨c, rfl⟩, u, i, rfl⟩, rfl⟩; exact ⟨c, _, ⟨s, .inr m, u, i, rfl⟩, (smul_comm ..).symm⟩

end Loom

end FormsAsCovers.Summit.Far.Halves
