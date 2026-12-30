import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement

noncomputable section

namespace PadicSections
namespace G
namespace FiniteOrbitIteration

open PadicSections.B PadicSections.O

variable {Y : Type} [Field Y]

def orb (σ : Y ≃+* Y) (x : Y) : Set Y := {y | ∃ n : ℕ, (⇑σ)^[n] x = y}

theorem iter_mul (σ : Y ≃+* Y) (n : ℕ) (a b : Y) :
    (⇑σ)^[n] (a * b) = (⇑σ)^[n] a * (⇑σ)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul]

theorem iter_add (σ : Y ≃+* Y) (n : ℕ) (a b : Y) :
    (⇑σ)^[n] (a + b) = (⇑σ)^[n] a + (⇑σ)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem iter_neg (σ : Y ≃+* Y) (n : ℕ) (a : Y) : (⇑σ)^[n] (-a) = -(⇑σ)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_neg]

theorem iter_inv (σ : Y ≃+* Y) (n : ℕ) (a : Y) : (⇑σ)^[n] a⁻¹ = ((⇑σ)^[n] a)⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_inv₀]

theorem iter_fix (σ : Y ≃+* Y) {a : Y} (h : σ a = a) (n : ℕ) : (⇑σ)^[n] a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h]

theorem bin (σ : Y ≃+* Y) (g : Y → Y → Y)
    (hg : ∀ n a b, (⇑σ)^[n] (g a b) = g ((⇑σ)^[n] a) ((⇑σ)^[n] b)) {a b : Y}
    (ha : (orb σ a).Finite) (hb : (orb σ b).Finite) : (orb σ (g a b)).Finite := by
  refine ((ha.prod hb).image (fun q => g q.1 q.2)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨((⇑σ)^[n] a, (⇑σ)^[n] b), ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩, (hg n a b).symm⟩

theorem un (σ : Y ≃+* Y) (g : Y → Y) (hg : ∀ n a, (⇑σ)^[n] (g a) = g ((⇑σ)^[n] a)) {a : Y}
    (ha : (orb σ a).Finite) : (orb σ (g a)).Finite := by
  refine (ha.image g).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨(⇑σ)^[n] a, ⟨n, rfl⟩, (hg n a).symm⟩

theorem finite_orbit_of_fixed (σ : Y ≃+* Y) {a : Y} (h : σ a = a) : (orb σ a).Finite := by
  refine (Set.finite_singleton a).subset ?_
  rintro _ ⟨n, rfl⟩
  exact iter_fix σ h n

def sub (σ : Y ≃+* Y) : Subfield Y where
  carrier := {x | (orb σ x).Finite}
  zero_mem' := finite_orbit_of_fixed σ (map_zero σ)
  one_mem' := finite_orbit_of_fixed σ (map_one σ)
  add_mem' := fun ha hb => bin σ (· + ·) (iter_add σ) ha hb
  mul_mem' := fun ha hb => bin σ (· * ·) (iter_mul σ) ha hb
  neg_mem' := fun ha => un σ (fun x => -x) (iter_neg σ) ha
  inv_mem' := fun _ ha => un σ (fun x => x⁻¹) (iter_inv σ) ha

theorem stable (σ : Y ≃+* Y) {T : Set Y} (hT : T.Finite) (hσ : ∀ t ∈ T, σ t ∈ T) {x : Y}
    (hx : x ∈ T) : (orb σ x).Finite := by
  refine hT.subset ?_
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hσ _ ih

theorem gen {k : Type} [Field k] [Algebra k Y] (σ : Y ≃+* Y) (S : Set Y)
    (hS : ∀ s ∈ S, (orb σ s).Finite) (hk : ∀ c : k, (orb σ (algebraMap k Y c)).Finite)
    (hgen : ∀ a, a ∈ IntermediateField.adjoin k S) (x : Y) : (orb σ x).Finite := by
  let L : IntermediateField k Y := (sub σ).toIntermediateField hk
  have hle : IntermediateField.adjoin k S ≤ L := IntermediateField.adjoin_le_iff.2 hS
  exact hle (hgen x)

end FiniteOrbitIteration
end G
end PadicSections
