import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.ToralAlongChain
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement
open DworkFamily.St (Fld Qb Zb)
open ArtinGalois.Fam (PlaceLiesAbove LiesOverWithResidueDegree IsCuspidalBaseChange₃ mkF)
variable {A B : Fld} [NumberField A] [NumberField B]

omit [NumberField A] [NumberField B] in
theorem under_comap (h : A ≤ B) (P : Ideal Zb) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (P.under (𝓞 B)).under (𝓞 A) = P.under (𝓞 A) := by
  let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  ext x
  simp only [Ideal.under, Ideal.mem_comap]
  exact Iff.of_eq (congrArg (· ∈ P) (Subtype.ext (by rfl)))

theorem under_of_over₂ (h : A ≤ B) {w : RamanujanSelberg.Pl B} {v : RamanujanSelberg.Pl A} (ho : PlaceLiesAbove w v) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    w.under (𝓞 A) = v := by
  let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨P, -, hw, hv⟩ := ho
  apply HeightOneSpectrum.ext
  show w.asIdeal.under (𝓞 A) = v.asIdeal
  rw [← hw, ← hv]
  exact under_comap h P

theorem baseChange_of_weakBaseChange (h : A ≤ B) {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G B n → ℂ}
    (h1 : RamanujanSelberg.IsCuspForm φ) (h2 : RamanujanSelberg.IsCuspForm φ') (hs : ArtinGalois.Aut.Sph φ') :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ArtinGalois.Aut.WeakBC (mkF hn φ h1) ⟨1, fun _ => mkF hn φ' h2, fun _ => 0⟩ → IsCuspidalBaseChange₃ φ φ' := by
  let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  rintro ⟨hs1, -, -, hae⟩
  refine ⟨h1, h2, hs1, hs, ?_⟩
  filter_upwards [hae] with w hw v f a hvd ha
  have hv : w.under (𝓞 A) = v := under_of_over₂ h hvd.1
  subst hv
  have hf : w.asIdeal.inertiaDeg (𝓞 A) = f := by
    have : w.asIdeal.LiesOver (w.under (𝓞 A)).asIdeal := ⟨rfl⟩
    have e := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 A) (w.under (𝓞 A)).asIdeal w.asIdeal
    exact Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm _) (e.trans hvd.2)
  obtain ⟨b, hb, hab⟩ := hw a ha
  rw [hf] at hab
  have : a.map (· ^ f) = b 0 := by
    rw [hab]; simp
  rw [this]; exact hb 0

theorem sph_of_weak (h : A ≤ B) {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G B n → ℂ}
    (h1 : RamanujanSelberg.IsCuspForm φ) (h2 : RamanujanSelberg.IsCuspForm φ') :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ArtinGalois.Aut.WeakBC (mkF hn φ h1) ⟨1, fun _ => mkF hn φ' h2, fun _ => 0⟩ → ArtinGalois.Aut.Sph φ' := by
  let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  rintro ⟨hs1, -, -, hae⟩
  have hu : Tendsto (fun w : RamanujanSelberg.Pl B => w.under (𝓞 A)) cofinite cofinite :=
    Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v => RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := B) v
  filter_upwards [hae, hu.eventually hs1] with w hw ⟨a, ha⟩
  obtain ⟨b, hb, -⟩ := hw a ha
  exact ⟨b 0, hb 0⟩

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
