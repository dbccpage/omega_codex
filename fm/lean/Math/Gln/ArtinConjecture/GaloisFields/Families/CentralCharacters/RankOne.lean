import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.FrobeniusValues
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EisensteinPolynomial
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.PrimeStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.ConjugateSystems
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterAvatar
open ArtinGalois.Fam
open DworkFamily.St (Fld Rep)

section
variable {K : Fld} [NumberField K] {n : ℕ}

theorem satAt_of {φ : RamanujanSelberg.G K n → ℂ} (hc : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : RamanujanSelberg.Sat w φ a) : SatAt w φ a :=
  ⟨φ, ArtinGaloisProofs.DescendedBaseChange.self_mem_span_of_spherical hc.1 hc.2, hc.1.ne, h⟩

theorem sat_of (hS : StrongMultiplicityOneHypothesis) (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} (hc : IsAlmostSphericalCuspForm φ) :
    ∀ᶠ w in cofinite, ∀ a, SatAt w φ a → RamanujanSelberg.Sat w φ a := by
  obtain ⟨-, -, ψ, -, hψ, hx⟩ := hS K n φ hn hc
  filter_upwards [hc.2] with w ⟨b, hb⟩ a ha
  have h1 := hx w a ha
  have h2 := hx w b (satAt_of hc hb)
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne h1 h2]
  exact hb

theorem sp_eq {φ φ' : RamanujanSelberg.G K n → ℂ} (hc : IsAlmostSphericalCuspForm φ) (hc' : IsAlmostSphericalCuspForm φ')
    (h : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ a ↔ RamanujanSelberg.Sat w φ' a) : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ' := by
  unfold ArtinGalois.Aut.SatakeSpan
  congr 1
  ext ψ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hψ, hu⟩
    exact ⟨hc'.2, hψ, (hu.and h).mono fun u hu a ha => hu.1 a ((hu.2 a).2 ha)⟩
  · rintro ⟨-, hψ, hu⟩
    exact ⟨hc.2, hψ, (hu.and h).mono fun u hu a ha => hu.1 a ((hu.2 a).1 ha)⟩

theorem embeddingParameter_of_space_eq {φ φ' : RamanujanSelberg.G K n → ℂ} (h : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') {e : K →+* ℂ} {P : Multiset (ℤ × ℂ)}
    (hP : HasEmbeddingParameter e φ P) : HasEmbeddingParameter e φ' P := by
  unfold HasEmbeddingParameter ArtinGalois.Aut.HasComplexLocalParameter at *
  rw [← h]
  exact hP

end

theorem pull {A B : Type} (g : A → B) (hg : ∀ b, {a | g a = b}.Finite) {P : B → Prop}
    (h : ∀ᶠ b in cofinite, P b) : ∀ᶠ a in cofinite, P (g a) := by
  rw [Filter.eventually_cofinite] at *
  exact h.preimage' fun b _ => by simpa [Set.preimage] using hg b

end ArtinGaloisProofs.CentralCharacterAvatar
