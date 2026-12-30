import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.Statements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.ExistenceCriterion
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.TwistAtPlace
open ArtinGalois.Fam
open DworkFamily.St (Fld Gal AbsGaloisRat Qb Zb Ine IsFrob)
open LocalCorrespondence (lf)
open ArtinGaloisProofs.F8T_tower (frob_img exists_frob roots_smul)

variable {A : Fld} [NumberField A]

theorem tw_at (hI : AutomorphicInputs) {C : Fld} [NumberField C] {η : Gal A →* ℂˣ} (hη : ∀ g : Gal A, η g = 1 ↔ g.1 ∈ Gal C)
    {n : ℕ} (hn : 0 < n) (ψ : RamanujanSelberg.G A n → ℂ) (hc : IsAlmostSphericalCuspForm ψ) (ht : Tw η ψ ψ) {w : RamanujanSelberg.Pl A} {P : Ideal Zb} (f : Gal A)
    {a : Multiset ℂ} (hP : Lies P w) (hf : IsFrob A P f) (hin : Ine P ≤ Gal C) (ha : SatAt w ψ a) :
    a.map (· * (η f⁻¹ : ℂ)) = a := by
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  have hop : IsOpen (η.ker : Set (Gal A)) := by
    have : (η.ker : Set (Gal A)) = Subtype.val ⁻¹' (Gal C : Set AbsGaloisRat) := Set.ext fun g => hη g
    rw [this]
    exact (IntermediateField.fixingSubgroup_isOpen C).preimage continuous_subtype_val
  obtain ⟨⟨V, hV⟩, -, hsat⟩ := (hI.smo A n ψ hn hc).1 ar ε r hL w
  obtain ⟨V', hV', -, hρ⟩ := ((hI.tw A n ψ hc).2.2.2.1 η ψ hop hc ht).2 ar ε r hL w V hV
  obtain ⟨Φ, hΦ⟩ := exists_frob hL.1 (lf w)
  obtain ⟨i, g, hi, hg, hgf⟩ := frob_img hP hf hΦ
  have h1 := ((hsat V a hV).1 ha).2 Φ hΦ
  have h2 := ((hsat V' a hV').1 ha).2 Φ hΦ
  rw [hρ i Φ g hi hg, roots_smul _ (η g).ne_zero, h1] at h2
  have e : η g = η f⁻¹ := by
    rw [map_inv, eq_inv_iff_mul_eq_one, ← map_mul, hη]
    exact hin hgf
  rwa [e] at h2

end ArtinGaloisProofs.TwistAtPlace

theorem ArtinGalois.Fam.F10_three.pStep_holds : ArtinGalois.Fam.F10_three.PrimeDegreeBaseChangeStep := by
  intro hI K K' _ _ _ l hl hc n hn φ hφ u P f a hP hf hfK hfK' hin ha hsum
  obtain ⟨σ, η, h1, h2, h3⟩ := ArtinGaloisProofs.F8T_tower.step_data hl hc
  refine ((hI.bc K K' hc.1 l σ η hl hc h1 h2 h3 n hn).1 φ hφ).2 fun ht => hfK' ?_
  have he := ArtinGaloisProofs.TwistAtPlace.tw_at hI h3 hn φ hφ ht ⟨f, hfK⟩ hP hf hin ha
  have e : a.sum * (η (⟨f, hfK⟩ : DworkFamily.St.Gal K)⁻¹ : ℂ) = a.sum := by
    have h := congrArg Multiset.sum he
    rwa [Multiset.sum_map_mul_right, Multiset.map_id'] at h
  have h' : (η (⟨f, hfK⟩ : DworkFamily.St.Gal K)⁻¹ : ℂ) = 1 := (mul_eq_left₀ hsum).1 e
  exact inv_mem_iff.1 ((h3 _).1 (Units.ext h'))
