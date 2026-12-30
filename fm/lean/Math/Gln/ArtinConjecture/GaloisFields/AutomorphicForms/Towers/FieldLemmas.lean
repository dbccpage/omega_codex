import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.Main
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.LocalGlobalLemma
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.CocycleApproximation.Main
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.Main
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerCharacters.Main
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrinciple.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplitPrimes
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.tower

theorem tower_field_exists (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld) (hT : ∀ l ∈ T, l.Prime) :
    ArtinGalois.Data.LemmaB2_1 p T T' Fs :=
  ArtinGalois.BNodes2.auxiliaryDataOfLocalClasses_holds (ArtinGalois.BNodes7.localGlobalCohomologyOfParts_holds (ArtinGalois.BNodes9.h1SurjectiveOfKummer_holds ArtinGalois.BNodes9.kummerCore_holds)
    (ArtinGalois.BNodes9.hassePrincipleH2OfBrauerTwo_holds ArtinGalois.BNodes9.hasse2_holds)) (WeilDeligneTheory.a21 (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂)) p T T' Fs hT

theorem mem_gal_bot (g : AbsGaloisRat) : g ∈ Gal (⊥ : Fld) := by
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes r

theorem totReal_bot : ArtinGalois.Data.TotReal (⊥ : Fld) := by
  intro c _ x hx
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact c.commutes r

theorem gal_conj {N : Fld} (hn : ∀ g : AbsGaloisRat, ∀ x ∈ N, g x ∈ N) (g h : AbsGaloisRat) (hh : h ∈ Gal N) :
    g * h * g⁻¹ ∈ Gal N := by
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff] at hh ⊢
  intro x hx
  have h1 : g⁻¹ x ∈ N := hn _ x hx
  have h2 := hh _ h1
  show g (h (g⁻¹ x)) = x
  rw [h2]
  exact AlgEquiv.apply_symm_apply g x

theorem under_under (F : Fld) (P : Ideal Zb) : (P.under (𝓞 F)).under ℤ = P.under ℤ := by
  show Ideal.comap (algebraMap ℤ (𝓞 F)) (Ideal.comap (algebraMap (𝓞 F) Zb) P) = Ideal.comap (algebraMap ℤ Zb) P
  rw [Ideal.comap_comap]
  congr 1

theorem exists_over {k : Fld} [NumberField k] (w : HeightOneSpectrum (𝓞 k)) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ P.under ℤ = w.asIdeal.under ℤ := by
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  haveI : (w.asIdeal.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ w.asIdeal
  have hk : RingHom.ker (algebraMap ℤ Zb) ≤ w.asIdeal.under ℤ := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int (algebraMap ℤ Zb))]
    exact bot_le
  obtain ⟨P, hP, hPu⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (w.asIdeal.under ℤ) hk
  exact ⟨P, hP, hPu⟩

section
variable {K K' : Fld} (h : K ≤ K')

theorem isGalois_of_stable (hc : ∀ g ∈ Gal K, ∀ x ∈ K', g x ∈ K') :
    letI := ArtinGalois.alg h
    IsGalois K K' := by
  letI := ArtinGalois.alg h
  let E : IntermediateField K Qb := IntermediateField.extendScalars h
  haveI : IsAlgClosure K Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  haveI : Normal K Qb := IsAlgClosure.normal K Qb
  have hn : Normal K E := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hb : Function.Bijective (σ.restrictScalars ℚ) := Algebra.IsAlgebraic.algHom_bijective σ
    let g : AbsGaloisRat := AlgEquiv.ofBijective (σ.restrictScalars ℚ) hb
    have hg : g ∈ Gal K := by
      rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      exact σ.commutes (⟨z, hz⟩ : K)
    exact hc g hg x hx
  haveI : IsGalois K E := ⟨⟩
  let e : E ≃ₐ[K] K' :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  exact IsGalois.of_algEquiv e

theorem scalarTower :
    letI := ArtinGalois.alg h
    IsScalarTower ℚ K K' := by
  letI := ArtinGalois.alg h
  exact IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

theorem finrank_eq [FiniteDimensional ℚ K] [FiniteDimensional ℚ K'] {l : ℕ}
    (hd : Module.finrank ℚ K' = l * Module.finrank ℚ K) :
    letI := ArtinGalois.alg h
    Module.finrank K K' = l := by
  letI := ArtinGalois.alg h
  haveI := scalarTower h
  have e := Module.finrank_mul_finrank ℚ K K'
  have hp := Nat.pos_of_ne_zero (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [hd] at e
  have : Module.finrank ℚ K * Module.finrank K K' = Module.finrank ℚ K * l := by rw [e, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hp this
end

end ArtinGaloisProofs.tower
