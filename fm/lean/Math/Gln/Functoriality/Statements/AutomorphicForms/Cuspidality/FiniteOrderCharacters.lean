import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.BaseChangeFibres
import Gln.Functoriality.SmallRank.LFunctions.Asai.FieldModels
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.ArchimedeanPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.RamificationResidueDegree
open NumberField Filter IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TransferCuspidality.FiniteOrderHeckeCharacter
section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction CyclicBaseChange CyclicBaseChange.A
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem heckeLocalValue_pow (χ : Hecke k) (n : ℕ) (v : AutomorphicTensorProduct.Pl k) : cx (χ.pow (n : ℤ)) v = cx χ v ^ n := by
  have l := DFunLike.congr_fun (localCharacter_npow χ n v) (SymplecticTransfer.unif v)
  have l2 : (lch χ v ^ n) (SymplecticTransfer.unif v) = lch χ v (SymplecticTransfer.unif v) ^ n := MonoidHom.pow_apply (lch χ v) n (SymplecticTransfer.unif v)
  unfold cx
  rw [l, l2, Units.val_pow_eq_pow_val]
theorem heckeLocalValue_one (v : AutomorphicTensorProduct.Pl k) : cx (Hecke.one k) v = 1 := by
  unfold cx
  rw [localCharacter_apply]
  simp [Hecke.one]
theorem hecke_ext_of_eventually_localValue_eq {χ χ' : Hecke k} (h : ∀ᶠ v in cofinite, cx χ v = cx χ' v) : χ = χ' :=
  LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (by
    filter_upwards [h, LocalCoefficients.BaseChangeRankOne.unr_ae χ, LocalCoefficients.BaseChangeRankOne.unr_ae χ'] with v e a b
    exact a.ext b (Units.ext e))
theorem eventually_cx_norm_eq_pow (h : k ≤ k') (χ : Hecke k) :
    ∀ᶠ w in cofinite, cx (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) w = cx χ (und h w) ^ fd h w := by
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (LocalCoefficients.BaseChangeRankOne.unr_ae χ)] with w hu
  obtain ⟨z, hz⟩ := Ai.unr_nu (v := und h w) (χ := lch χ (und h w)) hu
  have e : lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) w = nu (ptV k' w) z := by
    rw [localCharacter_nmH_eq_characterCompNorm rfl, hz]
    exact characterCompNorm_nu rfl z
  have n1 := BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k' w) z
  have n2 := BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k (und h w)) z
  have q : SymplecticTransfer.qv w = SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl k) ^ fd h w := qv_eq_qv_placeUnder_pow_residueDegree h w
  unfold cx
  rw [e, hz]
  refine n1.trans (Eq.trans ?_ (congrArg (· ^ fd h w) n2.symm))
  show ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-z) = (((SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl k) : ℝ) : ℂ) ^ (-z)) ^ fd h w
  rw [q]
  exact AutomorphicTensorProduct.cpow_pow (SymplecticTransfer.residueCard_pos₃ _) _ _
theorem eta_ne {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' d s σ η) (hd : d.Prime) :
    η ≠ Hecke.one k := fun e => LocalCoefficients.BaseChangeRankOne.not_fix (cycN' C hd) hd (Hecke.one k).cusp (LocalCoefficients.BaseChangeRankOne.unitaryIso_iff_eq_rankOne.2 (by
  rw [Hecke.one_tw, e]))
theorem eventually_spherical_satake_hecke (χ : Hecke k) : ∀ᶠ v in cofinite, (χ.cusp.loc v).Sph ∧ AutomorphicTensorProduct.sat (χ.cusp.loc v) = {cx χ v} := by
  filter_upwards [(Main.glob k 1 χ.cusp (Classical.arbitrary _) one_pos).2.2.2.2.2.2.2.2.2.2.2.2] with v s
  exact ⟨s, UnitaryCuspFormDual.sat_char Main.glob χ v s⟩
theorem core (χ : Hecke k) {n : ℕ} (hn : 0 < n) (h : ∀ᶠ v in cofinite, cx χ v ^ n = 1)
    (nt : ¬ ∀ᶠ v in cofinite, cx χ v = 1) : ∃ (k₁ : Fld) (_ : NumberField k₁) (le : k ≤ k₁) (j : ℕ),
      (letI := (incl le).toAlgebra; IsGalois k k₁ ∧ (Module.finrank k k₁).Prime) ∧
      (¬ ∀ᶠ v in cofinite, cx χ v ^ j = 1) ∧ ∀ᶠ w in cofinite, (cx χ (und le w) ^ j) ^ fd le w = 1 := by
  have fo : IsOfFinOrder χ.χ := by
    have p : χ.pow (n : ℤ) = Hecke.one k := hecke_ext_of_eventually_localValue_eq (h.mono fun v e => by rw [heckeLocalValue_pow, heckeLocalValue_one, e])
    have e : χ.χ ^ (n : ℤ) = χ.χ ^ n := MonoidHom.ext fun g => by simp
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← e]; exact congrArg Hecke.χ p⟩
  obtain ⟨ψ, fl, ar⟩ := (SolubleTowers.art k).2.1 χ fo
  have ne : ∃ g, ψ g ≠ 1 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    have e1 : ψ = 1 := MonoidHom.ext hn
    have χ1 : χ = Hecke.one k := Hecke.ext' fun z => by
      rw [ar z, e1, ClassFieldsTheory.D.hecke_one]
      rfl
    exact nt (.of_forall fun v => by rw [χ1, heckeLocalValue_one])
  obtain ⟨k₁, _, d, s, σ, η, j, hd, C, rfl⟩ := SelfTwistTempered.exStep SolubleTowers.twF fl ar ne
  refine ⟨k₁, inferInstance, C.le, j, ⟨(LocalCoefficients.BaseChangeRankOne.cyc_gal (cycN' C hd)).1, (finrank_cyc C hd).symm ▸ hd⟩, fun H => ?_, ?_⟩
  · exact eta_ne C hd (hecke_ext_of_eventually_localValue_eq (H.mono fun v e => by rw [heckeLocalValue_pow, heckeLocalValue_one, e]))
  · have e := ArchimedeanFunctionalEquation.heckeCharCompNorm_cyclicChar_pow C 1
    rw [TwistActionPoleCount.pow_one'] at e
    filter_upwards [eventually_cx_norm_eq_pow C.le (χ.pow (j : ℤ))] with w hw
    rw [← heckeLocalValue_pow, ← hw, e, heckeLocalValue_one]
theorem chr_iff {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) : ∃ pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k,
    (∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal) ∧
    ∀ c : RamanujanSelberg.Pl F → ℂ, IsUnitaryHeckeCharacter₂ c ↔ ∃ χ : Hecke k, UH χ ∧ ∀ᶠ v in cofinite, c v = cx χ (pl v) := by
  obtain ⟨pl, hi, -, hd, hu⟩ := FieldModels.setup σ
  refine ⟨pl, hi, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨y, hn, hs, -⟩ := RamanujanSelberg.dnF_of RamanujanSelberg.quotientMeasurePeterssonProduct_holds RamanujanSelberg.l2I F f
    obtain ⟨x, r⟩ := hd y
    have f1 : f.n = 1 := by
      haveI : Infinite (RamanujanSelberg.Pl F) := Infinite.of_surjective _ pl.surjective
      obtain ⟨v, hv⟩ := hf.exists
      exact hv.1.symm
    have x1 : x.1.1 = 1 := r.hn.trans (hn.trans f1)
    obtain ⟨⟨n, π⟩, n0, u⟩ := x
    obtain rfl : n = 1 := x1
    obtain ⟨χ, cc⟩ := π.exists_cc
    obtain rfl : π = χ.cusp := Subtype.ext cc.isChar
    refine ⟨χ, χ.unitary_iff.1 u, ?_⟩
    filter_upwards [hf, pl.injective.tendsto_cofinite.eventually (eventually_spherical_satake_hecke χ)] with v a b
    obtain ⟨s1, s2⟩ := hs v _ a
    exact Multiset.singleton_inj.1 ((((r.hsat v s1).trans s2).symm).trans b.2)
  · rintro ⟨χ, u, h⟩
    obtain ⟨y, r⟩ := hu ⟨⟨1, χ.cusp⟩, one_pos, χ.unitary_iff.2 u⟩
    obtain ⟨f, -, hf, -⟩ := RamanujanSelberg.up F y
    refine ⟨f, ?_⟩
    filter_upwards [h, pl.injective.tendsto_cofinite.eventually (eventually_spherical_satake_hecke χ)] with v a b
    have s1 := (r.hsph v).1 b.1
    have e : RamanujanSelberg.satR y.1.2 v = {c v} := (r.hsat v s1).symm.trans (b.2.trans (by rw [a]))
    exact e ▸ hf v s1
end
end TransferCuspidality.FiniteOrderHeckeCharacter
namespace TransferCuspidality
open FiniteOrderHeckeCharacter CyclicBaseChange.A
theorem cf1 : FiniteOrderCharacterField := by
  intro F _ _ c n ⟨hc, nt⟩ hn ho
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s0 : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  obtain ⟨k, _, ⟨s⟩⟩ : ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (k ≃+* F) :=
    ⟨i.fieldRange, NumberField.of_ringEquiv F _ s0, ⟨s0.symm⟩⟩
  obtain ⟨pl, hi, hch⟩ := chr_iff s
  obtain ⟨χ, u, h⟩ := (hch c).1 hc
  have h' : ∀ᶠ v in cofinite, c (pl.symm v) = cx χ v :=
    (pl.symm.injective.tendsto_cofinite.eventually h).mono fun v e => by rw [e, Equiv.apply_symm_apply]
  obtain ⟨K, _, le, j, ⟨gal, pr⟩, nj, hb⟩ := core χ hn (by
    filter_upwards [h', pl.symm.injective.tendsto_cofinite.eventually ho] with v a b
    rw [← a, b]) (fun H => nt (by
    filter_upwards [h, pl.injective.tendsto_cofinite.eventually H] with v a b
    rw [a, b]))
  letI a1 : Algebra k K := (AutomorphicRepresentationsGL.incl le).toAlgebra
  letI a2 : Algebra F K := ((AutomorphicRepresentationsGL.incl le).comp (s.symm : F →+* k)).toAlgebra
  have hcm : ∀ x, RingEquiv.refl K (algebraMap k K x) = algebraMap F K (s x) := fun x => by
    show AutomorphicRepresentationsGL.incl le x = AutomorphicRepresentationsGL.incl le (s.symm (s x))
    rw [RingEquiv.symm_apply_apply]
  have cm : (algebraMap F K).comp (s : k →+* F) = ((RingEquiv.refl K : K ≃+* K) : K →+* K).comp (algebraMap k K) :=
    RingHom.ext fun x => (hcm x).symm
  refine ⟨K, inferInstance, inferInstance, a2, j, ?_, ?_, ⟨?_, fun H => nj ?_⟩, ?_⟩
  · exact IsGalois.of_equiv_equiv (f := s) (g := RingEquiv.refl K) cm
  · rw [← Algebra.finrank_eq_of_equiv_equiv s (RingEquiv.refl K) cm]
    exact pr
  · refine (hch _).2 ⟨χ.pow (j : ℤ), fun a => ?_, h.mono fun v e => ?_⟩
    · show ‖((χ.χ a ^ (j : ℤ) : ℂˣ) : ℂ)‖ = 1
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, u a, one_zpow]
    · rw [heckeLocalValue_pow, Pi.pow_apply, e]
  · filter_upwards [h', pl.symm.injective.tendsto_cofinite.eventually H] with v a b
    rw [← a]
    exact b
  · have hF : ∀ v, (pl v).asIdeal = v.asIdeal.comap (RamanujanSelberg.RamificationInertiaTransport.oi s : 𝓞 k →+* 𝓞 F) := fun v => by
      ext x; exact hi v x
    have hK : ∀ v : RamanujanSelberg.Pl K, (Equiv.refl _ v).asIdeal = v.asIdeal.comap (RamanujanSelberg.RamificationInertiaTransport.oi (RingEquiv.refl K) : 𝓞 K →+* 𝓞 K) :=
      fun v => by ext x; rfl
    filter_upwards [hb, BaseChangeAndInduction.eventually_placeUnder (h := le) h'] with w a b
    have e1 : AutomorphicTensorProduct.und le w = w.under (𝓞 k) := (AutomorphicTensorProduct.placeBelow_eq_iff₃ le w _).2 rfl
    have e2 : w.under (𝓞 k) = pl (w.under (𝓞 F)) := RamanujanSelberg.RamificationInertiaTransport.under_placeTransport s (RingEquiv.refl K) hcm pl (Equiv.refl _) hF hK w
    have e3 : AutomorphicTensorProduct.fd le w = w.asIdeal.inertiaDeg (𝓞 F) := by
      rw [BaseChangeAndInduction.Q.fd_eq le w, ← RamanujanSelberg.RamificationInertiaTransport.f_eq s (RingEquiv.refl K) hcm w, ← hK]
      rfl
    rw [← b, e3, e1, e2, Equiv.symm_apply_apply] at a
    simp only [bc, Multiset.map_singleton, a]
end TransferCuspidality
end
