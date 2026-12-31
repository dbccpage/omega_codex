import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RestrictedRelations

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Diagonal Diagonal.Seeds Model
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {P R N A ι J : Type} [Divisors P] {d : ℕ} {X : Model P d} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A] [Fintype ι] [Fintype J]

local notation "𝚽" => UltraPower X.F tripleUltrafilter
local notation "𝕂" => UltraPower X.k tripleUltrafilter

def OtherSitesCopy (N : Type) := N

instance : AddCommGroup (OtherSitesCopy N) := ‹AddCommGroup N›

instance : Module R (OtherSitesCopy N) := ‹Module R N›

variable {K Ψ : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] (G : Gauge R) (ρ : Ψ →+* Module.End R N) (j : UltraPower X.F tripleUltrafilter →ₒ Ψ)

variable (K) in
structure Values (𝒲 : AddSubmonoid Ψ) (δ : ℝ) (ω : ℝ≥0∞) (W Y Y₀ : Submodule R N) : Prop where
  both (a b) : ∀ φ ∈ 𝒲, emb K Ψ a * φ * emb K Ψ b ∈ 𝒲
  full (a) : W ≤ W.comap (ρ (moveHom aside (emb K Ψ a))) ∧ Y₀ ≤ Y₀.comap (ρ (moveHom aside (emb K Ψ a))) ∧ Y ≤ Y.comap (ρ (moveHom aside (emb K Ψ a)))
  le : Y₀ ≤ Y
  finite : G W ⊥ ≠ ∞ ∧ G Y ⊥ ≠ ∞
  into : ∀ ψ ∈ 𝒲, ∀ ξ ∈ W, ρ (moveHom aside ψ) ξ ∈ Y
  pos : 0 < δ
  thick : ∀ ψ ∈ 𝒲, 1 - δ ≤ ‖ψ‖ → ω ≤ G (W.map (ρ (moveHom aside ψ))) Y₀

theorem hom_aside {F : Type} [OpField F] (j : F →ₒ Ψ) (a) : j (moveHom aside a) = moveHom aside (j a) := by
  obtain ⟨T, c, l⟩ := exists_lies a
  obtain ⟨γ, e⟩ := Site.exists_extend c aside.injective.injOn
  exact (congrArg j (move_eq aside l e)).trans ((map_smul ..).trans (move_eq aside (j.lies_iff.2 l) e).symm)

theorem gauge_row [Module 𝚽 N] [SMulCommClass 𝚽 R N] {S : Loom X} {𝒞 D c} (zero : 0 ∈ 𝒞) {B Y : Submodule R N} (near : ∀ φ ∈ wide X c, ∀ ξ ∈ B, φ • ξ ∈ Y) (U) :
    G U (S.row 𝒞 D c Y) ≤ G U ((S.product R N).prod (S.lat D) B) :=
  G.anti_right (by simpa using S.prod_le_row (D := D) (c := c) (W := B) (Y := Y) ⟨0, zero⟩ fun ξ i => mem_core.2 fun φ m => near φ (by simpa using m) ξ i)

variable {G ρ j}

theorem Values.le_gauge {𝒲 δ ω} {W Y Y₀ B : Submodule R N} (h : Values K G ρ 𝒲 δ ω W Y Y₀) (const : ∀ c, j (emb 𝕂 𝚽 c) ∈ range (emb K Ψ)) {S : Loom X} {𝒞 D ε c}
    (bases : S.HasBases 𝒞 D ε c) (zero : 0 ∈ 𝒞) (E : 𝒞) (near : ∀ φ ∈ wide X c, ∀ ξ ∈ B, ρ (j (moveHom aside φ)) ξ ∈ Y₀) {mul : S.U →+ N →ₗ[R] A}
    (exact : ∀ ψ : S.U →ₗ[𝚽ᵐᵒᵖ] 𝚽, ∃ val : A →ₗ[R] N, ∀ u ξ, val (mul u ξ) = ρ (j (ψ u)) ξ) {a : ι → Ψ} (has : ∀ i, ∀ φ ∈ wide X (c + E), j φ * a i ∈ 𝒲)
    {s : ι → J → X.self.Fn} (mem : ∀ i l, s i l ∈ X.self.secs (D + E)) {u : J → S.gens} {r} (spans : S.Spans j (fun i l => S.x (s i l) • (u l).1) a r) :
    r * ω ≤ G (⨆ l, W.map (∑ i, mul (S.x (od (s i l)) • (u l).1) ∘ₗ ρ (moveHom aside (a i)))) (⨆ t ∈ X.self.secs D, ⨆ v ∈ S.gens, B.map (mul (S.x (od t) • v))) +
      .ofReal ε * G Y ⊥ := by
  let σ : Ψ →+* Module.End R (OtherSitesCopy N) := ρ.comp (moveHom aside)
  let _ : Module 𝚽 N := .compHom N (ρ.comp j.toRingHom)
  let _ : Module Ψ (OtherSitesCopy N) := .compHom _ σ
  let _ : Module 𝚽 (OtherSitesCopy N) := .compHom _ (σ.comp j.toRingHom)
  have : SMulCommClass Ψ R (OtherSitesCopy N) := ⟨(σ · |>.map_smul)⟩
  have : SMulCommClass 𝚽 R (OtherSitesCopy N) := ⟨fun φ => (σ (j φ)).map_smul⟩
  have full {Z : Submodule R (OtherSitesCopy N)} (k : IsFull K Ψ Z) : IsFull 𝕂 𝚽 Z := fun c ξ m => let ⟨a, e⟩ := const c; show j _ • ξ ∈ Z from e ▸ k a ξ m
  refine (Loom.HasBases.le_prod (N := OtherSitesCopy N) (K := K) (W := W) (Y := Y) (Y₀ := Y₀) G bases (full (h.full · |>.2.2)) h.finite.2 (g := j) (fun _ _ => rfl) h.both (h.full · |>.1)
    (h.full · |>.2.1) (full (h.full · |>.2.1)) h.le h.finite.1 h.into h.pos h.thick (E := E) has (fun i l => ⟨_, mem i l, _, (u l).2, rfl⟩) spans).trans
    (add_le_add (le_trans (gauge_row (N := OtherSitesCopy N) (B := B) G zero (fun φ m ξ i => ?_) _) (S.gauge_aside (N' := OtherSitesCopy N) G exact (.refl R N) (fun φ ξ => ?_) u (σ <| a ·) W B D)) le_rfl)
  · exact mem_of_eq_of_mem (congrArg (ρ · ξ) (hom_aside j φ).symm) (near φ m ξ i)
  exact congrArg (ρ · ξ) (hom_aside j φ).symm

end FormsAsCovers.Summit.Far.Halves
