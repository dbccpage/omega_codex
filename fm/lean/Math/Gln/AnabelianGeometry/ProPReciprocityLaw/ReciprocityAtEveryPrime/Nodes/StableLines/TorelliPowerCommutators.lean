import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Torelli
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedCurvesAndGraphsOfGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology Module
open Density.Torelli (trivialModulo)
open scoped commutatorElement

namespace Lines

theorem mem_fixedSpace {k W ι : Type} [Field k] [AddCommGroup W] [Module k W] {ρ : ι → End k W} {S : Set ι} {v : W} :
    v ∈ fixedSpace (ρ '' S) ↔ ∀ a ∈ S, ρ a v = v := by
  simp [fixedSpace]

variable {G G' : Type} [Group G] [Group G'] {m n : ℕ} {H K : Subgroup G}

def powerCommutators (n : ℕ) (H : Subgroup G) : Subgroup G := .closure {x | ∃ a ∈ H, ∃ b ∈ H, ⁅a ^ n, b ^ n⁆ = x}

theorem mem_powerCommutators {a b : G} (ha : a ∈ H) (hb : b ∈ H) : ⁅a ^ n, b ^ n⁆ ∈ powerCommutators n H :=
  Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩

theorem powerCommutators_le_iff : powerCommutators n H ≤ K ↔ ∀ a ∈ H, ∀ b ∈ H, ⁅a ^ n, b ^ n⁆ ∈ K :=
  ⟨fun h _ ha _ hb => h (mem_powerCommutators ha hb),
    fun h => (Subgroup.closure_le _).2 fun _ ⟨a, ha, b, hb, e⟩ => e ▸ h a ha b hb⟩

theorem powerCommutators_le : powerCommutators n H ≤ H :=
  powerCommutators_le_iff.2 fun a ha b hb => (⁅(⟨a, ha⟩ : H) ^ n, (⟨b, hb⟩ : H) ^ n⁆).2

theorem powerCommutators_le_comap (f : G →* G') {K : Subgroup G'} (h : H ≤ K.comap f) (dvd : m ∣ n) :
    powerCommutators n H ≤ (powerCommutators m K).comap f := powerCommutators_le_iff.2 fun a ha b hb => by
  obtain ⟨c, rfl⟩ := dvd
  rw [Subgroup.mem_comap, map_commutatorElement, map_pow, map_pow, pow_mul', pow_mul']
  exact mem_powerCommutators (K.pow_mem (h ha) c) (K.pow_mem (h hb) c)

instance instNormalPowerCommutators [h : H.Normal] : (powerCommutators n H).Normal :=
  ⟨fun _ hx γ => powerCommutators_le_comap (MulAut.conj γ).toMonoidHom (fun a ha => h.conj_mem a ha γ) dvd_rfl hx⟩

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]

def HasNoInvariants (t : Character p Q) (M : Set (MulAut Q)) : Prop :=
  fixedSpace (memberAction t '' M) = ⊥ ∧ fixedSpace (pullback t t '' M) = ⊥

def IsLargeAt [IsTopologicalGroup Q] (Y : Curve p (PadicAlgCl p) Q) (θ : Character p Q) : Prop :=
  ∀ (Γ : Type) [Group Γ] (ψ : Γ →* MulAut Q), (∀ γ, ψ γ ∈ Density.torelli Y) →
    (∀ᶠ σ in localGalois p, Y.aut σ ∈ Density.torelli Y → Y.aut σ ∈ ψ.range) →
    ∀ n > 0, ∀ i, HasNoInvariants θ (ψ '' ((powerCommutators n)^[i] ⊤ : Subgroup Γ))

end Lines

namespace PuncturedCurve
variable {p : ℕ} [Fact p.Prime] {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {z : J → D}
  (C : PuncturedCurve p z) (U : OpenNormalSubgroup D)

def monodromy : Subgroup (MulAut U.toSubgroup) where
  carrier := {α | ∃ e, ∀ x, (α x).1 = C.act e x}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, fun x => by rw [map_mul C.act, MulAut.mul_apply, MulAut.mul_apply, ha, hb]⟩
  inv_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, fun x => (C.act a).injective (by rw [← ha]; simp)⟩

def torelli : Subgroup (MulAut U.toSubgroup) :=
  C.monodromy U ⊓ trivialModulo (commutator U.toSubgroup).topologicalClosure

variable {C U} in
theorem continuous_of_mem_monodromy {α : MulAut U.toSubgroup} (h : α ∈ C.monodromy U) : Continuous α := by
  obtain ⟨e, he⟩ := h
  have := C.isClosedEmbedding.continuous
  refine continuous_induced_rng.2 (C.isClosedEmbedding.continuous_iff.2 ?_)
  simp only [Function.comp_def, he, C.incl_act]
  fun_prop

end PuncturedCurve
end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
