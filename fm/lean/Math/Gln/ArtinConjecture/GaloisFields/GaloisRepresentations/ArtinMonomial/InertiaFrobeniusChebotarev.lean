import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.FiniteLevels
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part02
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ArtinFiniteLevels
set_option linter.unusedSectionVars false
open DworkFamily.St (Qb AbsGaloisRat Fld Gal Zb)
open LocalCorrespondence (lf WD)

variable {F : Fld} [NumberField F]

theorem trans (Q P : Ideal Zb) (hQ : Q.IsPrime) (hP : P.IsPrime) (h : Q.under (𝓞 F) = P.under (𝓞 F)) :
    ∃ h ∈ Gal F, P = h • Q := by
  haveI : IsGalois F Qb := inferInstance
  let G := Gal(Qb/F)
  letI : TopologicalSpace (𝓞 Qb) := ⊥
  haveI : DiscreteTopology (𝓞 Qb) := ⟨rfl⟩
  haveI : SMulCommClass G (𝓞 F) (𝓞 Qb) := ⟨fun g a b => by
    apply RingOfIntegers.ext
    change g ((algebraMap (𝓞 F) (𝓞 Qb) a : Qb) * (b : Qb)) = (algebraMap (𝓞 F) (𝓞 Qb) a : Qb) * g (b : Qb)
    rw [map_mul]
    congr 1
    exact g.commutes (a : F)⟩
  haveI : Algebra.IsInvariant (𝓞 F) (𝓞 Qb) G := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F) (b : Qb)).2
      fun f => congrArg (fun y : 𝓞 Qb => (y : Qb)) (hb f))
    have ai : IsIntegral ℤ a := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F Qb).injective).1 (ha ▸ b.2)
    exact ⟨(⟨a, ai⟩ : integralClosure ℤ F), RingOfIntegers.ext ha⟩⟩
  haveI : ContinuousSMul G (𝓞 Qb) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    have h : (MulAction.stabilizer G x : Set G) = MulAction.stabilizer G (x : Qb) := by
      ext g
      exact ⟨fun h => congrArg (fun y : 𝓞 Qb => (y : Qb)) h, fun h => RingOfIntegers.ext h⟩
    rw [h]
    exact stabilizer_isOpen_of_isIntegral _
  obtain ⟨u, hu⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F) (G := G) Q P h
  exact ⟨(ArtinSatoTate.UnramifiedEulerFactors.dn (k := F)).symm u, SetLike.coe_mem _, hu.trans rfl⟩

theorem nonempty_localFieldModel (x : LocalCorrespondence.LF) : Nonempty (LocalCorrespondence.LocalFieldModel x) := by
  obtain ⟨M, -⟩ := LocalCorrespondence.exAll' x x (LocalCorrespondence.Ext.self x)
  exact ⟨M⟩

theorem point (v : RamanujanSelberg.Pl F) (i : Qb →+* (lf v).Kb) (hi : RegularReciprocity.St.Over v i) : ∃ P : Ideal Zb, P.IsPrime ∧
    P.under (𝓞 F) = v.asIdeal ∧
    (∀ (w : (lf v).W) g, RegularReciprocity.St.IsWeilGroupImage i w g → LocalCorrespondence.LF.deg w = 0 → ∀ z : Zb, g • z - z ∈ P) ∧
    ∃ (w : (lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w g ∧ g ∈ Gal F ∧ LocalCorrespondence.LF.deg w = 1 ∧
      ∀ z : Zb, g • z - z ^ Ideal.absNorm v.asIdeal ∈ P := by
  obtain ⟨M⟩ := nonempty_localFieldModel (lf v)
  haveI : CharZero (lf v).Kb := (RingHom.charZero_iff i.injective).1 inferInstance
  obtain ⟨s, hs⟩ : ∃ s : AbsGaloisRat, ∀ z, M.ι (s z) = i z := by
    let a : Qb →ₐ[ℚ] (lf v).Kb := M.ι.toRatAlgHom
    letI : Algebra Qb (lf v).Kb := M.ι.toAlgebra
    haveI : IsScalarTower ℚ Qb (lf v).Kb := IsScalarTower.of_algebraMap_eq fun q => (a.commutes q).symm
    refine ⟨AlgEquiv.ofBijective (AlgHom.restrictNormal' i.toRatAlgHom Qb).toAlgHom (AlgEquiv.bijective _), fun z => ?_⟩
    exact AlgHom.restrictNormal_commutes i.toRatAlgHom Qb z
  have hind : ∀ z : Zb, z ∈ s⁻¹ • M.pt.P ↔ spectralNorm (lf v).K (lf v).Kb (i z) < 1 := fun z => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, M.ind]
    exact Iff.of_eq (congrArg (fun y => spectralNorm (lf v).K (lf v).Kb y < 1) (hs (z : Qb)))
  haveI := M.pt.max.isPrime
  have hP : (s⁻¹ • M.pt.P).IsPrime := inferInstance
  have tr : ∀ (w : (lf v).W) g, RegularReciprocity.St.IsWeilGroupImage i w g → g = s⁻¹ * (M.θ w : AbsGaloisRat) * s := fun w g hg => by
    refine ArtinGaloisProofs.e_loc3.img_uniq hg fun z => ?_
    rw [← hs, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hs z]
    show M.ι (s (s.symm _)) = _
    rw [AlgEquiv.apply_symm_apply]
    exact M.eq w (s z)
  have cg : ∀ (h : AbsGaloisRat) (m : ℕ), (∀ z : Zb, h • z - z ^ m ∈ M.pt.P) →
      ∀ z : Zb, (s⁻¹ * h * s) • z - z ^ m ∈ s⁻¹ • M.pt.P := fun h m hh z => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, smul_pow', ← mul_smul, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel, one_mul, mul_smul]
    exact hh (s • z)
  refine ⟨_, hP, ?_, fun w g hg hw z => ?_, ?_⟩
  · ext a
    show algebraMap (𝓞 F) Zb a ∈ s⁻¹ • M.pt.P ↔ a ∈ v.asIdeal
    rw [hind]
    show spectralNorm (lf v).K (lf v).Kb (i ((a : F) : Qb)) < 1 ↔ _
    rw [hi, spectralNorm_extends]
    exact NumberField.FinitePlace.norm_lt_one_iff_mem (R := 𝓞 F) (K := F) v a
  · rw [tr w g hg]
    have h0 : WeilDeligneTheory.deg M.pt.k M.pt.P (M.θ w) = 0 := (M.deg w).trans hw
    have h1 := ((WeilDeligneTheory.weil.ker M.pt _ (M.θ w).2).1).1 h0
    simpa using cg (M.θ w) 1 (fun y => by simpa using h1.1 y) z
  · haveI := M.pt.max
    obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob M.pt.k M.pt.P
    have hφW : φ ∈ M.pt.W := WeilDeligneTheory.mem_weilGroup_of_isFrob hφ
    obtain ⟨g, hg, hgF⟩ := ArtinGaloisProofs.e_loc3.img_ex hi (M.θ.symm ⟨φ, hφW⟩)
    refine ⟨_, g, hg, hgF, ?_, fun z => ?_⟩
    · rw [← M.deg, MulEquiv.apply_symm_apply]
      exact ((WeilDeligneTheory.weil.ker M.pt _ hφW).2).2 hφ
    · rw [tr _ g hg, MulEquiv.apply_symm_apply]
      refine cg φ _ (fun y => ?_) z
      have e : Nat.card (𝓞 M.pt.k ⧸ M.pt.P.under (𝓞 M.pt.k)) = Ideal.absNorm v.asIdeal := by
        refine Eq.trans ?_ M.q
        exact ArtinSatoTate.UnramifiedEulerFactors.card_eq M.pt.P
      rw [← e]
      exact hφ.2 y

theorem inert (L : Fld) [FiniteDimensional ℚ L] : ∀ᶠ v : RamanujanSelberg.Pl F in Filter.cofinite,
    ∀ i, RegularReciprocity.St.Over v i → ∀ (w : (lf v).W) g, RegularReciprocity.St.IsWeilGroupImage i w g → LocalCorrespondence.LF.deg w = 0 → g ∈ Gal L := by
  obtain ⟨N, hN, hbad⟩ := bad_nat L
  filter_upwards [fin_dvd N hN] with v hv i hi w g hg hw
  obtain ⟨P, hP, hu, hin, -⟩ := point v i hi
  refine hbad P hP (fun h => hv ?_) g (hin w g hg hw)
  rw [← hu]
  show algebraMap (𝓞 F) Zb (N : 𝓞 F) ∈ P
  rwa [map_natCast]

set_option maxHeartbeats 800000 in
theorem dense (L : Fld) (hf : FiniteDimensional ℚ L) (hG : CharactersWithLocalConditions.GalOver F L) (p : RamanujanSelberg.Pl F → Prop)
    (hp : ∀ᶠ v in Filter.cofinite, p v) (γ : AbsGaloisRat) (hγ : γ ∈ Gal F) :
    ∃ v, p v ∧ ∀ i, RegularReciprocity.St.Over v i → ∃ (w : (lf v).W) (g h : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w g ∧ g ∈ Gal F ∧ h ∈ Gal F ∧
      LocalCorrespondence.LF.deg w = 1 ∧ (h * γ * h⁻¹)⁻¹ * g ∈ Gal L := by
  rw [Filter.eventually_cofinite] at hp
  have hbad : ∀ v : RamanujanSelberg.Pl F, ∃ l : ℕ, l.Prime ∧ (l : 𝓞 F) ∈ v.asIdeal := fun v => by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have hm : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem _
    rw [← Nat.prod_primeFactorsList h0, Nat.cast_list_prod] at hm
    rw [← Multiset.prod_coe] at hm
    obtain ⟨_, hl, hm⟩ := (v.isPrime.multiset_prod_mem_iff_exists_mem _).1 hm
    obtain ⟨l, hl', rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hl)
    exact ⟨l, Nat.prime_of_mem_primeFactorsList hl', hm⟩
  choose l hl hlv using hbad
  obtain ⟨Q, hQ, hB, hin, φ, hφ, hd⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F L hf hG γ hγ (hp.toFinset.image l)
    (fun q hq => by obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hq; exact hl u)
  haveI := hQ
  let v : RamanujanSelberg.Pl F := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F Q
  refine ⟨v, ?_, fun i hi => ?_⟩
  · by_contra hv
    refine hB (l v) (Finset.mem_image.2 ⟨v, hp.mem_toFinset.2 hv, rfl⟩) ?_
    have h1 : ((l v : ℕ) : 𝓞 F) ∈ Q.under (𝓞 F) := hlv v
    rw [Ideal.mem_comap, map_natCast] at h1
    exact h1
  obtain ⟨P, hP, hu, -, w, g, hg, hgF, hw, hfr⟩ := point v i hi
  haveI := hP
  have hQu : Q.under (𝓞 F) = v.asIdeal := rfl
  obtain ⟨h, hh, hQP⟩ := trans (F := F) Q P hQ.isPrime hP (hQu.trans hu.symm)
  refine ⟨w, g, h, hg, hgF, hh, hw, ?_⟩
  have hcard : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = Ideal.absNorm v.asIdeal := ArtinSatoTate.UnramifiedEulerFactors.card_eq Q
  have hk : h⁻¹ * g * h ∈ Gal F := mul_mem (mul_mem (inv_mem hh) hgF) hh
  have hfr2 : ∀ z : Zb, (h⁻¹ * g * h) • z - z ^ Ideal.absNorm v.asIdeal ∈ Q := fun z => by
    have := hfr (h • z)
    rw [hQP, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', inv_smul_smul, ← mul_smul,
      ← mul_smul] at this
    rwa [mul_assoc] 
  have hI : φ⁻¹ * (h⁻¹ * g * h) ∈ Gal L := by
    refine hin ⟨fun z => ?_, Subgroup.mul_mem _ (Subgroup.inv_mem _ hφ.1) hk⟩
    have hφQ : φ • Q = Q := ArtinSatoTate.UnramifiedEulerFactors.stab_of hQ.isPrime (q := Nat.card (𝓞 F ⧸ Q.under (𝓞 F))) (by
      rw [hcard]
      have := ArtinSatoTate.UnramifiedEulerFactors.two_le v
      omega) hφ.2
    show (φ⁻¹ * (h⁻¹ * g * h)) • z - z ∈ Q
    have h1 := hfr2 z
    have h2 := hφ.2 z
    rw [hcard] at h2
    have h3 : (h⁻¹ * g * h) • z - φ • z ∈ Q := by simpa using sub_mem h1 h2
    have h4 := Ideal.smul_mem_pointwise_smul φ⁻¹ _ Q h3
    rw [show φ⁻¹ • Q = Q from by conv_lhs => rw [← hφQ, inv_smul_smul], smul_sub, inv_smul_smul, ← mul_smul] at h4
    exact h4
  have e1 : γ⁻¹ * φ ∈ Gal L := by
    have := inv_mem hd
    rwa [mul_inv_rev, inv_inv] at this
  have e2 := conj_mem hG hh (mul_mem e1 hI)
  convert e2 using 1
  group

end ArtinGaloisProofs.ArtinFiniteLevels
end
