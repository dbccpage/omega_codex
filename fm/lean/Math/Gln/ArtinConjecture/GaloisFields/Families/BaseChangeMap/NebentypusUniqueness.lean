import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.FiniteOrderCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.Neatness
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.SplitDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.CharacterRestrictions
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShiftedDatumTransfer
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)

variable {B : Base} {D : Datum B}

theorem val_unit {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} (x : (v.adicCompletionIntegers F)ˣ) :
    Valued.v ((x : v.adicCompletionIntegers F) : v.adicCompletion F) = 1 := by
  have h1 : Valued.v ((x : v.adicCompletionIntegers F) : v.adicCompletion F) ≤ 1 := x.1.2
  have h2 : Valued.v (((x⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) : v.adicCompletion F) ≤ 1 :=
    (x⁻¹).1.2
  have h3 : ((x : v.adicCompletionIntegers F) : v.adicCompletion F) *
      (((x⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) : v.adicCompletion F) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rfl
  have h4 := congrArg Valued.v h3
  rw [map_mul, map_one] at h4
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := h4.symm
    _ ≤ Valued.v ((x : v.adicCompletionIntegers F) : v.adicCompletion F) * 1 := mul_le_mul' le_rfl h2
    _ = _ := mul_one _

set_option maxHeartbeats 800000 in
theorem chi_eq (hI : AutomorphicInputs) (A : F0 D) {χ₁ χ₂ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hc : RamanujanSelberg.IsCuspForm φ)
    (hs : ArtinGalois.Aut.Sph φ) (o₁ : ∀ (v : D.P) (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w v.1 → Ord (lamOf χ₁) v.1 (χ₁.χ v) w φ)
    (o₂ : ∀ (v : D.P) (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w v.1 → Ord (lamOf χ₂) v.1 (χ₂.χ v) w φ) (v : D.P)
    (x : (v.1.adicCompletionIntegers D.F)ˣ) : χ₁.χ v x = χ₂.χ v x := by
  obtain ⟨v, hv⟩ := v
  have hpv := ArtinGaloisProofs.F8R_S.p_mem D hv
  have hv' := hv
  unfold Datum.P at hv'
  rw [if_pos A.usesPlaceSet] at hv'
  obtain ⟨w₀, ⟨P, hPm, hPw₀, hPv⟩, ⟨e, he, hInd⟩, -⟩ := hv'
  have hp : (B.p : Zb) ∈ P := by
    have : (B.p : 𝓞 D.F) ∈ P.under (𝓞 D.F) := by rw [hPv]; exact hpv
    rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at this
  obtain rfl : v = ⟨P.under (𝓞 D.F), inferInstance, CharactersWithLocalConditions.under_ne_bot D.F P⟩ := HeightOneSpectrum.ext hPv.symm
  set w : RamanujanSelberg.Pl D.K := ⟨P.under (𝓞 D.K), inferInstance, CharactersWithLocalConditions.under_ne_bot D.K P⟩ with hw
  have hwv : PlaceLiesAbove w (⟨P.under (𝓞 D.F), inferInstance, CharactersWithLocalConditions.under_ne_bot D.F P⟩ : RamanujanSelberg.Pl D.F) := ⟨P, hPm, rfl, rfl⟩
  have hww₀ : PlaceLiesAbove w w₀ := ⟨P, hPm, rfl, hPw₀⟩
  have : FiniteDimensional ℚ D.kF := IntermediateField.finiteDimensional_sup _ _
  have : NumberField D.kF := {}
  have hAbP : D.AbP w := ⟨e, ArtinGaloisProofs.CyclicTowerPrimeRefinement.place_over_trans₃ (show B.E ≤ D.kF from le_sup_left) he hww₀, hInd⟩
  have hspl := A.spl P ⟨hPm, hp⟩
  have hKt0 : Gal (D.K ⊔ A.Mt) ≤ Gal D.K := IntermediateField.fixingSubgroup_antitone le_sup_left
  obtain ⟨e0, he0c, he0a, n0, hn0, hv0⟩ : ∃ e : (⟨P.under (𝓞 D.F), inferInstance, CharactersWithLocalConditions.under_ne_bot D.F P⟩ : RamanujanSelberg.Pl D.F).adicCompletion D.F ≃+*
      w.adicCompletion D.K, Continuous e ∧
      (∀ a : D.F, e (algebraMap D.F _ a) = algebraMap D.K _ (IntermediateField.inclusion D.hFK a)) ∧
      ∃ n : ℕ, n ≠ 0 ∧ ∀ b, Valued.v (e b) = Valued.v b ^ n := by
    obtain ⟨e, he⟩ := HilbertGaloisRepresentation.HilbertFormLemmas.iso_dec D.hFK P hPm (hspl.trans hKt0)
    obtain ⟨n, hn, hv⟩ := WeilDeligneTheory.F.Ex.val he (ArtinGaloisProofs.DescentsToralLevelZero.over_place_of_le D.hFK P hPm)
    exact ⟨e, he.1, he.2, n, hn, hv⟩
  have hpw : (B.p : 𝓞 D.K) ∈ w.asIdeal := by
    show (B.p : 𝓞 D.K) ∈ P.under (𝓞 D.K)
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact hp
  obtain ⟨ex, hex⟩ := hI.llc.2.1.2.2 D.F D.K w
  have hsd := ArtinGaloisProofs.InductionAtP.splDeg B D A D.F D.K D.hFK le_rfl (show D.K ≤ D.K ⊔ A.Mt from le_sup_left) w hpw
  have hdeg := (ArtinGaloisProofs.e_deg.deg_eq w ex hex).1
  have hdeg1 : ex.deg = 1 := by rw [hdeg, hsd.1, hsd.2]
  have hu : w.under (𝓞 D.F) = ⟨P.under (𝓞 D.F), inferInstance, CharactersWithLocalConditions.under_ne_bot D.F P⟩ := HeightOneSpectrum.ext rfl
  generalize hg0 : w.under (𝓞 D.F) = v' at ex hex hdeg1
  obtain rfl : v' = _ := hg0.symm.trans hu
  have heq : (ex.f : _ → _) = e0 := ArtinGaloisProofs.e_deg.eq_on ex.cont he0c (fun a => (hex a).trans (he0a a).symm)
  set y : (⟨P.under (𝓞 D.F), inferInstance, CharactersWithLocalConditions.under_ne_bot D.F P⟩ : RamanujanSelberg.Pl D.F).adicCompletion D.F :=
    ((x : (⟨P.under (𝓞 D.F), inferInstance, CharactersWithLocalConditions.under_ne_bot D.F P⟩ : RamanujanSelberg.Pl D.F).adicCompletionIntegers D.F) :
      (⟨P.under (𝓞 D.F), inferInstance, CharactersWithLocalConditions.under_ne_bot D.F P⟩ : RamanujanSelberg.Pl D.F).adicCompletion D.F) with hy
  have hvu : Valued.v (ex.f y) = 1 := by
    rw [show ex.f y = e0 y from congrFun heq y, hv0, hy, val_unit x, one_pow]
  have hnm : ex.nm (ex.f y) = y := by
    unfold LocalCorrespondence.Ext.nm
    letI := ex.f.toAlgebra
    have hf : Module.finrank _ (lf w).K = 1 := hdeg1
    rw [show ex.f y = algebraMap _ (lf w).K y from rfl, Algebra.norm_algebraMap, hf, pow_one]
  have hne : ex.f y ≠ 0 := fun h0 => by rw [h0, map_zero] at hvu; exact zero_ne_one hvu
  have hnorm : ‖ex.f y‖ = 1 := by
    have a1 : ‖ex.f y‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff).2 (le_of_eq hvu)
    have a2 : ‖(ex.f y)⁻¹‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff).2 (by rw [map_inv₀, hvu, inv_one])
    have hm : ‖ex.f y‖ * ‖(ex.f y)⁻¹‖ = 1 := by rw [← norm_mul, mul_inv_cancel₀ hne, norm_one]
    nlinarith [norm_nonneg (ex.f y), norm_nonneg (ex.f y)⁻¹]
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  obtain ⟨g, hg⟩ := (hL.1 (lf w)).1 (Units.mk0 (ex.f y) hne)
  have hdg : LocalCorrespondence.LF.deg g = 0 := by
    have hn := (hL.1 (lf w)).2.1 g
    rw [hg, Units.val_mk0, hnorm] at hn
    have hq : (1 : ℝ) < ((lf w).q : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w
      exact_mod_cast this
    have := (zpow_right_strictMono₀ hq).injective (hn.symm.trans (zpow_zero _).symm)
    exact this
  have hN : 0 < D.N := (Fact.out : B.p.Prime).pos
  obtain ⟨V, hV⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hN φ hc hs r w
  obtain ⟨U₁, hU₁, hu₁, hc₁, -⟩ := o₁ ⟨_, hv⟩ w hwv ar ε r hL V V hV (fun _ => rfl) (fun h => absurd hAbP h)
  obtain ⟨U₂, hU₂, hu₂, hc₂, -⟩ := o₂ ⟨_, hv⟩ w hwv ar ε r hL V V hV (fun _ => rfl) (fun h => absurd hAbP h)
  have e1 := hc₁ ex hex x (Units.mk0 (ex.f y) hne) hnm g hg
  have e2 := hc₂ ex hex x (Units.mk0 (ex.f y) hne) hnm g hg
  have := last_eq hU₁ hU₂ (lastIndex₂ D) hu₁ hu₂ hdg
  rw [e1, e2] at this
  exact Units.ext (B.iC.injective this)

end ArtinGaloisProofs.ShiftedDatumTransfer
