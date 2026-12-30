import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.FiniteFieldGeneratorConjugates
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TransferCuspidality.ArtinReciprocityCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem off_ae (k : Fld) [NumberField k] (B : Finset ℕ) :
    ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, ∀ P hP, (PolarisedDeformation.pt k P hP).v = u → Off B P := by
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := B) fun P hP o P' hP' e p hp pp m => o p hp pp ?_
  have h1 : P'.under (𝓞 k) = P.under (𝓞 k) :=
    (PolarisedDeformation.pt k P' hP').ov.trans ((congrArg HeightOneSpectrum.asIdeal e).trans (PolarisedDeformation.pt k P hP).ov.symm)
  have h2 : (p : 𝓞 k) ∈ P'.under (𝓞 k) := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact m
  rw [h1, Ideal.under, Ideal.mem_comap, map_natCast] at h2
  exact h2

theorem model (k : Fld) [NumberField k] (χ : Gal k →* ℂˣ) (hχ : SolubleTowers.HasFiniteLevel₅ χ) :
    ∃ π : AutomorphicRepresentationsGL.UC k, ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, RamanujanSelberg.sph π u ∧ ∀ P hP, (PolarisedDeformation.pt k P hP).v = u →
      ∀ g : Gal k, IsFrob k P g.1 → RamanujanSelberg.sat π u = {((χ g⁻¹ : ℂˣ) : ℂ)} := by
  obtain ⟨η, a, -⟩ := (SolubleTowers.art k).1 χ hχ
  obtain ⟨U, B, hB⟩ := SolubleTowers.InductionMatching.matchesAlmostEverywhere_character SolubleTowers.art hχ a
  let π : AutomorphicRepresentationsGL.UC k := ⟨⟨1, η.cusp⟩, one_pos, U _ (Multiset.mem_singleton_self _)⟩
  obtain ⟨-, hc, hs⟩ := (RamanujanSelberg.rkL RamanujanSelberg.up k).1 π
  refine ⟨π, ?_⟩
  filter_upwards [hs, off_ae k B] with u su ou
  refine ⟨su, fun P hP e g hg => ?_⟩
  have hW : (g : G) ∈ WeilDeligneTheory.WW k P := WeilDeligneTheory.mem_weilGroup_of_isFrob hg
  have := hB P hP (ou P hP e) _ (inv_mem hW)
  rw [WeilDeligneTheory.deg_inv hW, WeilDeligneTheory.deg_frob hg, e, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (inv_mem g.2)] at this
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (hc u su)
  have e1 : AutomorphicTensorProduct.satI (CMBaseChange.heckeCharIsobaric η) u = RamanujanSelberg.sat π u := by
    rw [CMBaseChange.heckeCharIsobaric, LocalLanglandsCorrespondence.pg.satake_isobaric_singleton₂]; rfl
  rw [e1, hz] at this
  rw [hz]
  simp only [neg_neg, zpow_one, Multiset.map_singleton, Multiset.sum_singleton] at this
  rw [← this]; rfl

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ex_res [IsGalois F K] (ι : K →ₐ[ℚ] Qb) (k : Fld) (hk : ∀ a : F, ι (algebraMap F K a) ∈ k) :
    ∃ r : Gal k →* Gal(K/F), ∀ (g : Gal k) x, ι (r g x) = g.1 (ι x) := by
  letI : Algebra K Qb := ι.toRingHom.toAlgebra
  letI : Algebra F Qb := (ι.toRingHom.comp (algebraMap F K)).toAlgebra
  haveI : IsScalarTower F K Qb := .of_algebraMap_eq fun _ => rfl
  let Φ : Gal k →* Gal(Qb/F) :=
    { toFun := fun g => { g.1.toRingEquiv with
        commutes' := fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ (hk a) }
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  exact ⟨(AlgEquiv.restrictNormalHom K).comp Φ, fun g x => AlgEquiv.restrictNormal_commutes (Φ g) K x⟩

theorem unr_ae : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
  exact not_dvd_differentIdeal_iff.1 hw

theorem frob_uniq [IsGalois F K] (w : RamanujanSelberg.Pl K) (hu : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) {σ τ : Gal(K/F)}
    (a : IsArithFrobAt (𝓞 F) σ w.asIdeal) (b : IsArithFrobAt (𝓞 F) τ w.asIdeal) : σ = τ := by
  have e := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt a b (Ideal.primeCompl_le_nonZeroDivisors _)
  have hg : IsGaloisGroup Gal(K/F) (𝓞 F) (𝓞 K) := inferInstance
  have := hg.faithful
  exact eq_of_smul_eq_smul (α := 𝓞 K) fun x => DFunLike.congr_fun e x

theorem ex_prime (ι : K →+* Qb) (w : RamanujanSelberg.Pl K) : ∃ Q : Ideal Zb, Q.IsMaximal ∧
    ∀ x, RingOfIntegers.mapRingHom ι x ∈ Q ↔ x ∈ w.asIdeal := by
  letI : Algebra K Qb := ι.toAlgebra
  have := w.isMaximal
  obtain ⟨P, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal
    (by simp)
  exact ⟨P, h1, fun x => by rw [← h2]; rfl⟩

theorem artin [IsGalois F K] (χ : Gal(K/F) →* ℂˣ) : ∃ c : RamanujanSelberg.Pl F → ℂ, IsUnitaryHeckeCharacter₂ c ∧ ∀ᶠ v : RamanujanSelberg.Pl F in cofinite,
    ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → ∀ σ : Gal(K/F), IsArithFrobAt (𝓞 F) σ w.asIdeal → c v = χ σ := by
  let ι : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let j : F →ₐ[ℚ] Qb := ι.comp (IsScalarTower.toAlgHom ℚ F K)
  let k : Fld := j.fieldRange
  let s : F ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField j
  have hs : ∀ a, (s a : Qb) = ι (algebraMap F K a) := fun a => rfl
  haveI : NumberField k := { to_finiteDimensional := Module.Finite.equiv s.toLinearEquiv }
  obtain ⟨r, hr⟩ := ex_res ι k fun a => (s a).2
  have hfl : SolubleTowers.HasFiniteLevel₅ (χ⁻¹.comp r) := by
    refine ⟨ι.fieldRange, Module.Finite.equiv (AlgEquiv.ofInjectiveField ι).toLinearEquiv, fun g hg => ?_⟩
    have : r g = 1 := AlgEquiv.ext fun x => ι.toRingHom.injective
      ((hr g x).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨x, rfl⟩))
    simp [this]
  obtain ⟨π, hπ⟩ := model k _ hfl
  obtain ⟨pl, hpl, htr⟩ := RamanujanSelberg.tr F k s.toRingEquiv
  obtain ⟨π', -, -, hv'⟩ := htr π
  obtain ⟨f, -, hv, -⟩ := RamanujanSelberg.up F π'
  have hπ' := pl.symm.injective.tendsto_cofinite.eventually hπ
  have key : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, RamanujanSelberg.sph π' v ∧ ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v →
      ∃ σ : Gal(K/F), IsArithFrobAt (𝓞 F) σ w.asIdeal ∧ RamanujanSelberg.sat π' v = {((χ σ : ℂˣ) : ℂ)} := by
    filter_upwards [hπ'] with v ⟨h1, h2⟩
    obtain ⟨u, rfl⟩ := pl.surjective v
    rw [pl.symm_apply_apply] at h1 h2
    refine ⟨(hv' u).1.2 h1, fun w hw => ?_⟩
    obtain ⟨Q, hQ, mQ⟩ := ex_prime ι.toRingHom w
    have hQu : Q.under (𝓞 k) = u.asIdeal := by
      ext x
      obtain ⟨y, rfl⟩ := (RingOfIntegers.mapRingEquiv s.toRingEquiv).surjective x
      have e : algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingEquiv s.toRingEquiv y) =
          RingOfIntegers.mapRingHom ι.toRingHom (algebraMap (𝓞 F) (𝓞 K) y) := Subtype.ext (hs y)
      rw [Ideal.under, Ideal.mem_comap, e, mQ]
      refine Iff.trans ?_ (hpl u y)
      rw [← hw]; rfl
    have hcard : Nat.card (𝓞 k ⧸ Q.under (𝓞 k)) = Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) := by
      rw [hQu]
      refine (Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv s.toRingEquiv) ?_).toEquiv).symm
      have : w.asIdeal.under (𝓞 F) = u.asIdeal.comap (RingOfIntegers.mapRingEquiv s.toRingEquiv : 𝓞 F →+* 𝓞 k) :=
        (congrArg HeightOneSpectrum.asIdeal hw).trans (Ideal.ext (hpl u))
      rw [this]
      exact (Ideal.map_comap_of_surjective (RingOfIntegers.mapRingEquiv s.toRingEquiv : 𝓞 F →+* 𝓞 k)
        (RingOfIntegers.mapRingEquiv s.toRingEquiv).surjective _).symm
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k Q
    refine ⟨r ⟨φ, hφ.1⟩, fun x => ?_, ?_⟩
    · have e : RingOfIntegers.mapRingHom ι.toRingHom (r ⟨φ, hφ.1⟩ • x) = φ • RingOfIntegers.mapRingHom ι.toRingHom x :=
        Subtype.ext (hr ⟨φ, hφ.1⟩ x)
      rw [← mQ, map_sub, map_pow, ← hcard]
      exact e ▸ hφ.2 _
    · rw [(hv' u).2.1 h1, h2 Q hQ (HeightOneSpectrum.ext ((PolarisedDeformation.pt k Q hQ).ov.symm.trans hQu)) ⟨φ, hφ.1⟩ hφ]
      simp
  refine ⟨fun v => (RamanujanSelberg.sat π' v).sum, ⟨f, ?_⟩, ?_⟩
  · filter_upwards [key] with v ⟨h1, h2⟩
    obtain ⟨w, hw⟩ := NonSolubleDescent.BaseChangeCharacterTensor.under_surj (L := K) v
    obtain ⟨σ, -, e⟩ := h2 w hw
    have := hv v h1
    change RamanujanSelberg.Sat v f.φ (RamanujanSelberg.sat π' v) at this
    simp only [e, Multiset.sum_singleton] at this ⊢
    exact this
  · filter_upwards [key, NonSolubleDescent.BaseChangeCharacterTensor.ev_over (F := F) (unr_ae (F := F) (K := K))] with v ⟨h1, h2⟩ hu w hw σ hσ
    obtain ⟨τ, hτ, e⟩ := h2 w hw
    rw [e, Multiset.sum_singleton, frob_uniq w (hu w hw) hσ hτ]
end TransferCuspidality.ArtinReciprocityCharacter
