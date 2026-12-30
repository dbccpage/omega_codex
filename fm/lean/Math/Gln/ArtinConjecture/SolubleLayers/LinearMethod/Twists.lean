import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc
open Filter Topology
noncomputable section
namespace ArtinSoluble.L

abbrev Chars (G : Type) [CommGroup G] [TopologicalSpace G] (C : Type) [NormedField C] : Type := G →ₜ* Cˣ

variable {G H C V : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] [NormedField C]
  [NormedAddCommGroup V] [NormedSpace C V]

namespace Chars

structure Affinoid (U : Set (Chars G C)) : Prop where
  bdd : ∀ g, ∃ M : ℝ, ∀ χ ∈ U, ‖(χ g : C)‖ ≤ M
  equi : ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 (1 : G), ∀ χ ∈ U, ‖(χ g : C) - 1‖ ≤ ε

variable (C) in
def ball (D : Set G) (r : ℝ) : Set (Chars G C) := {χ | ∀ d ∈ D, ‖(χ d : C) - 1‖ ≤ r}

def poly (a : G →₀ V) (χ : Chars G C) : V := a.sum fun g v => (χ g : C) • v

def Approx (U : Set (Chars G C)) (f : Chars G C → V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : G →₀ V, ∀ χ ∈ U, ‖f χ - poly a χ‖ ≤ ε

def Hol (f : Chars G C → V) : Prop := ∀ U, Affinoid U → Approx U f

def HolOn (X : Set (Chars G C)) (f : Chars G C → V) : Prop :=
  ∀ U, Affinoid U → ∀ χ ∈ X ∩ U, ∃ (g : Chars G C → V) (h : Chars G C → C),
    Approx U g ∧ Approx U h ∧ h χ ≠ 0 ∧ ∀ ψ ∈ X ∩ U, h ψ • f ψ = g ψ

def BddOver (D : Set G) (f : Chars G C → V) : Prop := ∀ r : ℝ, r < 1 → ∃ M : ℝ, ∀ χ ∈ ball C D r, ‖f χ‖ ≤ M

def SeesOnly {α : Type} (D : Set G) (f : Chars G C → α) : Prop :=
  ∀ χ ν : Chars G C, (∀ d ∈ D, ν d = 1) → f (χ * ν) = f χ

structure LocalScalar (D Dp : Set G) (s : Chars G C → C) : Prop where
  ne_zero : ∀ χ, s χ ≠ 0
  pow_eq : ∀ (χ ν : Chars G C) (m : ℕ), (∀ d ∈ D, ν d = 1) → (∀ g ∈ Dp, ν g ^ m = 1) → s (χ * ν) ^ m = s χ ^ m

def logForm (c : G →₀ C) (χ : Chars G C) : C := c.sum fun g a => a * P.padicLogarithm (χ g : C)

end Chars

structure Roots (p : ℕ) [Fact p.Prime] (C : Type) [NormedField C] where
  e : Multiplicative ℚ_[p] →ₜ* Cˣ
  ker : ∀ x : ℚ_[p], e (.ofAdd x) = 1 ↔ ‖x‖ ≤ 1

structure Edge (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [TopologicalSpace G] where
  ℓ : G →ₜ* Multiplicative ℚ_[p]
  D : Subgroup G
  zpFinite : IsFiniteZpModule p D
  γ : G
  γ_mem : γ ∈ D
  ℓ_γ : ℓ γ ≠ 1
  norm_le : ∀ d ∈ D, ‖(ℓ d).toAdd‖ ≤ ‖(ℓ γ).toAdd‖

namespace Edge
variable {p : ℕ} [Fact p.Prime]

theorem exists_γ (ℓ : G →ₜ* Multiplicative ℚ_[p]) (D : Subgroup G) (hD : IsFiniteZpModule p D) (h : ∃ d ∈ D, ℓ d ≠ 1) :
    ∃ γ ∈ D, ℓ γ ≠ 1 ∧ ∀ d ∈ D, ‖(ℓ d).toAdd‖ ≤ ‖(ℓ γ).toAdd‖ := by
  have hc : Continuous fun d : D => ‖(ℓ d).toAdd‖ :=
    (continuous_toAdd.comp (ℓ.continuous.comp continuous_subtype_val)).norm
  obtain ⟨γ, -, hγ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hm : ∀ d ∈ D, ‖(ℓ d).toAdd‖ ≤ ‖(ℓ γ).toAdd‖ := fun d hd => hγ (Set.mem_univ ⟨d, hd⟩)
  refine ⟨γ, γ.2, fun e => ?_, hm⟩
  obtain ⟨d, hd, h⟩ := h
  exact h (by simpa [e] using hm d hd)

def of (ℓ : G →ₜ* Multiplicative ℚ_[p]) (D : Subgroup G) (hD : IsFiniteZpModule p D) (h : ∃ d ∈ D, ℓ d ≠ 1) : Edge p G :=
  ⟨ℓ, D, hD, _, (exists_γ ℓ D hD h).choose_spec.1, (exists_γ ℓ D hD h).choose_spec.2.1,
    (exists_γ ℓ D hD h).choose_spec.2.2⟩

variable (E : Edge p G)

instance : IsFiniteZpModule p E.D := E.zpFinite

def units : Edge p E.D where
  ℓ := E.ℓ.comp ⟨E.D.subtype, continuous_subtype_val⟩
  D := ⊤
  zpFinite := by
    have h := E.zpFinite
    let e : (⊤ : Subgroup E.D) ≃ₜ E.D := Homeomorph.Set.univ E.D
    let f : E.D →* (⊤ : Subgroup E.D) := Subgroup.topEquiv.symm.toMonoidHom
    have hf : Continuous f := e.symm.continuous
    refine ⟨h.prime, inferInstance, e.symm.compactSpace, inferInstance, fun U g => ?_, ?_⟩
    · exact h.pow_mem (U.comap f hf) g.1
    · classical
      obtain ⟨s, hs⟩ := h.fg
      refine ⟨s.image f, ?_⟩
      rw [Finset.coe_image, ← MonoidHom.map_closure]
      exact e.symm.surjective.denseRange.dense_image hf hs
  γ := ⟨E.γ, E.γ_mem⟩
  γ_mem := trivial
  ℓ_γ := E.ℓ_γ
  norm_le d _ := E.norm_le d d.2

def θ (z : Roots p C) (n : ℕ) : Chars G C :=
  z.e.comp
    { toFun g := .ofAdd ((E.ℓ g).toAdd / (p : ℚ_[p]) ^ n)
      map_one' := by simp
      map_mul' a b := by simp [add_div]
      continuous_toFun := continuous_ofAdd.comp ((continuous_toAdd.comp E.ℓ.continuous).div_const _) }

theorem θ_apply (z : Roots p C) (n : ℕ) (g : G) : E.θ z n g = z.e (.ofAdd ((E.ℓ g).toAdd / (p : ℚ_[p]) ^ n)) := rfl

def t (χ : Chars G C) : C := χ E.γ - 1

variable (C) in
def nearSet (c : ℕ) : Set (Chars G C) :=
  {χ | (p : ℝ)⁻¹ ≤ ‖E.t χ‖ ^ c ∧ ∀ d ∈ E.D, E.ℓ d = 1 → ‖(χ d : C) - 1‖ ≤ ‖E.t χ‖ ^ c}

variable (C) in
def near : Filter (Chars G C) := ⨅ c, 𝓟 (E.nearSet C c)

def Far (P : ℕ → Chars G C → Prop) : Prop :=
  ∀ r : ℝ, r < 1 → ∀ᶠ n in atTop, Even n → ∀ δ ∈ Chars.ball C E.D r, P n δ

variable (C) in
def far : Filter (ℕ × Chars G C) where
  sets := {s | E.Far fun n δ => (n, δ) ∈ s}
  univ_sets _ _ := .of_forall fun _ _ _ _ => trivial
  sets_of_superset h k r hr := (h r hr).mono fun _ h e δ hδ => k (h e δ hδ)
  inter_sets h k r hr := ((h r hr).and (k r hr)).mono fun _ h e δ hδ => ⟨h.1 e δ hδ, h.2 e δ hδ⟩

theorem far_iff {P : ℕ → Chars G C → Prop} : E.Far P ↔ ∀ᶠ x in E.far C, P x.1 x.2 := Iff.rfl

variable {E} in
theorem Far.mono {P Q : ℕ → Chars G C → Prop} (h : E.Far P) (k : ∀ n δ, Even n → P n δ → Q n δ) : E.Far Q :=
  fun r hr => (h r hr).mono fun n h e δ hδ => k n δ e (h e δ hδ)

variable {E} in
theorem Far.and {P Q : ℕ → Chars G C → Prop} (h : E.Far P) (k : E.Far Q) : E.Far fun n δ => P n δ ∧ Q n δ :=
  (E.far_iff.1 h).and (E.far_iff.1 k)

def HolAt (c : ℕ) (f : Chars G C → V) : Prop :=
  ∀ U, Chars.Affinoid U → ∀ ε : ℝ, 0 < ε → ∃ (a : G →₀ V) (k : ℕ), ∀ χ ∈ U ∩ E.nearSet C c,
    ‖f χ - (E.t χ ^ k)⁻¹ • Chars.poly a χ‖ ≤ ε

def HolNear (f : Chars G C → V) : Prop := ∃ c, E.HolAt (c + 1) f

structure IsHom (E' : Edge p H) (φ : G →ₜ* H) : Prop where
  mem : ∀ d ∈ E.D, φ d ∈ E'.D
  ker : ∀ d ∈ E.D, E'.ℓ (φ d) = 1 ↔ E.ℓ d = 1

def incl : E.D →ₜ* G := ⟨E.D.subtype, continuous_subtype_val⟩

theorem isHom_incl : E.units.IsHom E E.incl := ⟨fun d _ => d.2, fun _ _ => Iff.rfl⟩

theorem isHom_id : E.IsHom E (.id G) := ⟨fun _ h => h, fun _ _ => Iff.rfl⟩

end Edge
end ArtinSoluble.L
