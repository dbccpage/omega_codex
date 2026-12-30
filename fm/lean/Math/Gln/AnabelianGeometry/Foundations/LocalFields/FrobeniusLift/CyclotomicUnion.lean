import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.CyclotomicLevel
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.FixingFiniteSet
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.CyclotomicUnion
open Polynomial IntermediateField PadicSections.G.SectionDatumSenTheory PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel PadicSections.G.ArtinSchreierPicard.FrobeniusLiftStatement

variable {l : ℕ} [Fact l.Prime]

def ff (n : ℕ) : (E l n).toSubalgebra →ₐ[ℚ_[l]] ℂ_[l] := fE n

theorem ext_gen (S : IntermediateField ℚ_[l] ℂ_[l]) (a : ℂ_[l]) (hS : S = ℚ_[l]⟮a⟯) (ha : a ∈ S)
    (φ ψ : S.toSubalgebra →ₐ[ℚ_[l]] ℂ_[l]) (h : φ ⟨a, ha⟩ = ψ ⟨a, ha⟩) : φ = ψ := by
  subst hS
  have := adjoin_algHom_ext ℚ_[l] (s := {a}) (φ₁ := (φ : ℚ_[l]⟮a⟯ →ₐ[ℚ_[l]] ℂ_[l])) (φ₂ := ψ)
    (fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h)
  exact this

theorem directed_cyclotomic_subalgebra : Directed (· ≤ ·) (fun n => (E l n).toSubalgebra) :=
  Monotone.directed_le (fun a b h => toSubalgebra_le_toSubalgebra.mpr (mono h))

theorem hfE : ∀ (i j : ℕ) (h : (E l i).toSubalgebra ≤ (E l j).toSubalgebra),
    ff i = (ff j).comp (Subalgebra.inclusion h) := by
  intro i j h
  rcases le_total i j with hij | hji
  · apply ext_gen (E l i) (θ l i) rfl (mem_adjoin_simple_self _ _)
    rw [AlgHom.comp_apply]
    exact (fE_eq_pow_of_pow_eq_one i ⟨θ l i, mem_adjoin_simple_self _ _⟩ (hθ i).pow_eq_one).trans
      (fE_eq_pow_of_pow_eq_one j (Subalgebra.inclusion h ⟨θ l i, mem_adjoin_simple_self _ _⟩) (pow_primeToFactorial_eq_one_of_le hij (hθ i).pow_eq_one)).symm
  · have heq : E l i = ℚ_[l]⟮θ l j⟯ := le_antisymm (toSubalgebra_le_toSubalgebra.mp h) (mono hji)
    have hm : θ l j ∈ E l i := by rw [heq]; exact mem_adjoin_simple_self _ _
    apply ext_gen (E l i) (θ l j) heq hm
    rw [AlgHom.comp_apply]
    exact (fE_eq_pow_of_pow_eq_one i ⟨θ l j, hm⟩ (pow_primeToFactorial_eq_one_of_le hji (hθ j).pow_eq_one)).trans
      (fE_eq_pow_of_pow_eq_one j (Subalgebra.inclusion h ⟨θ l j, hm⟩) (hθ j).pow_eq_one).symm

theorem hTE : (⨆ n, E l n).toSubalgebra ≤ ⨆ n, (E l n).toSubalgebra := by
  rw [toSubalgebra_iSup_of_directed (Monotone.directed_le mono)]

def f0 : (⨆ n, E l n : IntermediateField ℚ_[l] ℂ_[l]).toSubalgebra →ₐ[ℚ_[l]] ℂ_[l] :=
  Subalgebra.iSupLift _ directed_cyclotomic_subalgebra ff hfE _ hTE

theorem f0_apply (N : ℕ) (x : ℂ_[l]) (hxE : x ∈ E l N) (hxK : x ∈ (⨆ n, E l n : IntermediateField ℚ_[l] ℂ_[l])) :
    f0 ⟨x, hxK⟩ = fE N ⟨x, hxE⟩ :=
  Subalgebra.iSupLift_mk (fun n => (E l n).toSubalgebra) (⟨x, hxE⟩ : (E l N).toSubalgebra) hxK

end PadicSections.G.ArtinSchreierPicard.CyclotomicUnion
