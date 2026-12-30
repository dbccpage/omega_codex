import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem coeff_mul_eq_zero_below_order {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) {β x : K} (hβ : β ∈ C.B) (j : Fin (r + 1)) (o : ℤ) (hx : ∀ i < o, C.co x j i = 0) :
    ∀ i < o, C.co (β * x) j i = 0 := by
  intro n hn
  have hpo : po (C.co β) = 0 := ((C.ft β).2.1).1 hβ
  have hz : (fun i => C.co β j i * C.co x j (n - i)) = fun _ => 0 := by
    funext i
    by_cases hi : i < 0
    · have h1 := congrFun hpo (j, (-i - 1).toNat)
      have h2 : (((-i - 1).toNat : ℕ) : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      simp only [po, Pi.zero_apply, h2] at h1
      have h3 : -(-i - 1 + 1) = i := by ring
      rw [h3] at h1
      rw [h1, zero_mul]
    · rw [hx (n - i) (by omega), mul_zero]
  have hs := C.mu β x j n
  rw [hz] at hs
  exact hs.unique hasSum_zero

theorem SyP_3_holds : SectionSystemTransport := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W d d' t₁ t₂ u₁ u₂ ν hT
  obtain ⟨-, -, γ, β, hγ, hβ, ⟨β', hβ', hββ'⟩, hu, hA, hco⟩ := hT
  refine ⟨γ, hγ, hco, fun q s => ⟨?_, fun j o => ?_⟩⟩
  · have e1 : γ * s * u₁ = β * (s * u₂) := by
      rw [mul_comm γ s, mul_assoc, hu]; ring
    unfold IsTwistedSectionAtLevel
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, ?_⟩
      · have := (hA s).1 h1 i
        rwa [mul_comm s γ] at this
      · rw [e1, mul_assoc]
        exact W.C.B.mul_mem hβ h2
    · rintro ⟨h1, h2⟩
      refine ⟨(hA s).2 (fun i => by rw [mul_comm s γ]; exact h1 i), ?_⟩
      rw [e1] at h2
      have h3 := W.C.B.mul_mem hβ' h2
      have e2 : β' * (β * (s * u₂) * mo W.C (fun _ => (q : ℤ))) = (β * β') * (s * u₂ * mo W.C (fun _ => (q : ℤ))) := by ring
      rw [e2, hββ', one_mul] at h3
      exact h3
  · have e1 : γ * s * u₁ = β * (s * u₂) := by
      rw [mul_comm γ s, mul_assoc, hu]; ring
    rw [e1]
    constructor
    · exact coeff_mul_eq_zero_below_order W.C hβ j o
    · intro h i hi
      have h3 := coeff_mul_eq_zero_below_order W.C hβ' j o h i hi
      have e2 : β' * (β * (s * u₂)) = (β * β') * (s * u₂) := by ring
      rwa [e2, hββ', one_mul] at h3

end PadicSections.G.LocalCurveModels.Q
