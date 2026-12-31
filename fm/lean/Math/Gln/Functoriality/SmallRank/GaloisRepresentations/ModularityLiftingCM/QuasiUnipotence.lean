import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusOverSubfield
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FieldChoice
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Transport
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.PotentialModularityDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BigImageIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.GenericPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.TransportStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.FormOverModel
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.WeightZero
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.SphericalCriterion
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LocalParameter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.UnramifiedField
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace ModularityOverCMFields.QuasiUnipotenceSquareZero
variable {l : ℕ} [Fact l.Prime]

theorem sq_of_nil {M : Matrix (Fin 2) (Fin 2) (Ql l)} (h : IsNilpotent M) : M ^ 2 = 0 := by
  have e : M.charpoly = X ^ 2 := by
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
    simpa [sub_eq_zero] using this
  have := Matrix.aeval_self_charpoly M
  rwa [e, map_pow, aeval_X] at this

theorem sq_of_gen {R : Rep 2 (Ol l)} {g : G} (h : IsNilpotent ((gen R g).val - 1)) :
    ((R g).val - 1) ^ 2 = 0 := by
  have e : (gen R g).val - 1 = ((algebraMap (Ol l) (Ql l)).mapMatrix ((R g).val - 1)) := by
    simp [gen, map_sub, map_one]
  rw [e] at h
  have h2 := sq_of_nil h
  rw [← map_pow] at h2
  have inj : Function.Injective ((algebraMap (Ol l) (Ql l)).mapMatrix : Matrix (Fin 2) (Fin 2) (Ol l) →+* _) :=
    Matrix.map_injective (FaithfulSMul.algebraMap_injective (Ol l) (Ql l))
  exact inj (by rw [h2, map_zero])

end ModularityOverCMFields.QuasiUnipotenceSquareZero
namespace ModularityOverCMFields.L

theorem quasiUnipotentInertia_holds : QuasiUnipotentInertia := by
  intro l _ k R S fk hR _
  obtain ⟨N, fN, gN, hN⟩ := DworkFamily.ClearedFamilyPolarisation.exists_field_inertia_unipotent_uniform DworkFamily.T.grothendieckQuasiUnipotence_holds (PolarisedDeformation.K.fl AutomorphicTensorProduct.quad') fk hR
    (Z := {P | P.IsMaximal ∧ ¬ Off S P ∧ (l : Zb) ∉ P}) (B := S) fun P h => h
  exact ⟨N, fN, gN, fun P hP hS hl g hg => ModularityOverCMFields.QuasiUnipotenceSquareZero.sq_of_gen (hN P ⟨hP, hS, hl⟩ g hg)⟩

end ModularityOverCMFields.L
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open PolarisedDeformation (kp Spl)
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields.AuxiliaryFieldExistence
open EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces ModularityOverCMFields.FrobeniusOverSubfield

theorem core (hS : T.SplitPrimesBoundedPPart) (hR : ModularityOverCMFields.M.FrobeniusRootsAndCMFields) (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) (ch : TotallyRealModularity.ChebotarevDegreeOne₂) : ModularityOverCMFields.L.SplitCMExtensionExists := by
  intro C l _ K _ _ S Z X N Y q n fX gX fN gN fY gY Cl slK qp sqK np n50 nl lS nS qS hZ
  have lp : l.Prime := Fact.out
  have cK : IsCMNumberField₃ K := ⟨inferInstance, inferInstance⟩
  have fK : FiniteDimensional ℚ K := inferInstance
  obtain ⟨Zc, hZc, cov⟩ := cover ch fK fY (insert l S)
  set ZZ : Finset (Ideal Zb) := Z ∪ Zc with hZZdef
  have hZZ : ∀ P ∈ ZZ, P.IsMaximal ∧ Off S P ∧ (l : Zb) ∉ P := by
    intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · exact hZ P h
    · obtain ⟨m, o⟩ := hZc P h
      exact ⟨m, fun p hp => o p (Finset.mem_insert_of_mem hp), fun z => o l (Finset.mem_insert_self _ _) lp z⟩
  have ex : ∀ P ∈ ZZ, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := fun P h => by
    have hP := (hZZ P h).1
    have q2 : 2 ≤ GaloisComparison.qq K P := GaloisComparison.two_le_residueCard₄ inferInstance hP
    exact TotallyRealModularity.FrobeniusRootsBaseChange.exists_char hP (by omega) (TotallyRealModularity.FrobeniusRootsBaseChange.residueCard_mem (K := K) hP)
  choose! pr hpr using ex
  set B₀ : Finset ℕ := S ∪ {l, q, n} ∪ ZZ.image pr with hB₀
  have prB : ∀ P ∈ ZZ, pr P ∈ B₀ := fun P h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have lB : l ∈ B₀ := by simp [hB₀]
  have qB : q ∈ B₀ := by simp [hB₀]
  have nB : n ∈ B₀ := by simp [hB₀]
  obtain ⟨K₀, D, E₀, M₀, d, r, δ', fl⟩ := ModularityOverCMFields.AuxiliaryPrimeChoices.fields hS hR cK fK B₀ 0
  obtain ⟨δ, hδ, hE⟩ := fl.im
  have := fl.fK
  have : NumberField K₀ := { to_finiteDimensional := fl.fK }
  have hk := hR.2.2.1 K₀ fl.cm
  set k := kp K₀ with hkdef
  have tk : TR k := hk.1
  have := tk.1
  have : NumberField k := { to_finiteDimensional := tk.1 }
  have kK₀ : k ≤ K₀ := inf_le_left
  have KK₀ : K ≤ K₀ := fl.eK ▸ le_sup_left
  have eK₀ : k ⊔ E₀ = K₀ := (hk.2.2.2.2.1 E₀ fl.imaginaryQuadratic₂).2 (fl.le.trans (fl.eK ▸ le_sup_right))
  have K₀E : Gal K₀ ≤ Gal E₀ := Gal_anti (fl.le.trans (fl.eK ▸ le_sup_right))
  have d0 : 0 < d := by have := fl.d7; omega
  have locK : ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ B₀, p.Prime → (p : Zb) ∈ P → loc K P ≤ Gal K₀ :=
    fun P hP p hp pp h x hx => fl.eK ▸ mem_Gal_sup.2 ⟨hx.2, fl.spD p hp pp P hP h hx.1⟩
  have decK₀ : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ (q : Zb) ∈ P) → Dec P ≤ Gal K₀ := by
    intro P hP h x hx
    rcases h with h | h
    · exact fl.eK ▸ mem_Gal_sup.2 ⟨slK P hP h hx, fl.spD l lB lp P hP h hx⟩
    · exact fl.eK ▸ mem_Gal_sup.2 ⟨sqK P hP h hx, fl.spD q qB qp P hP h hx⟩
  set S' : Finset ℕ := S ∪ (4 * d).primeFactors.filter (· ∉ insert 2 B₀) with hS'
  have nS' : ∀ p ∈ B₀, p ∉ S → p ∉ S' := fun p hp h h' => by
    rcases Finset.mem_union.1 h' with a | a
    · exact h a
    · exact (Finset.mem_filter.1 a).2 (Finset.mem_insert_of_mem hp)
  set U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off S' P} with hU
  set V : Set (Ideal Zb) := {P | ∃ P₀ ∈ ZZ, ∃ g ∈ Gal (kp K), P = g • P₀} with hV
  have Vp : ∀ P ∈ V, P.IsMaximal ∧ Off S' P ∧ ∃ p ∈ B₀, p.Prime ∧ (p : Zb) ∈ P := by
    rintro P ⟨P₀, h, g, -, rfl⟩
    obtain ⟨m, o, -⟩ := hZZ P₀ h
    obtain ⟨pp, hp⟩ := hpr P₀ h
    have hp' := nat_smul_mem g pp hp
    have m' := max_smul m g
    exact ⟨m', off_new m' (ModularityOverCMFields.LastExtensionPlaces.off_smul o) pp (prB P₀ h) hp', pr P₀, prB P₀ h, pp, hp'⟩
  have VU : ∀ P ∈ V, P ∉ U := fun P h h' => h'.2 (Vp P h).2.1
  have m0 : 0 < l ^ 2 * n := Nat.mul_pos (pow_pos lp.pos 2) np.pos
  let X₀ : Fld := X ⊔ N ⊔ cyc (l ^ 2 * n) ⊔ K₀
  have fX₀ : FiniteDimensional ℚ X₀ := fd_sup (fd_sup (fd_sup fX fN) (fd_cyc m0)) fl.fK
  obtain ⟨X', X₀X', fX', gX'⟩ := hR.2.2.2.2 k X₀ fX₀ (kK₀.trans le_sup_right)
  have gK₀ : GalOver k K₀ := ⟨kK₀, hk.2.2.2.1⟩
  have kpK : Gal k ≤ Gal (kp K) := Gal_anti (inf_le_inf_right _ KK₀)
  let B₁ : Finset ℕ := (S' ∪ B₀).filter Nat.Prime
  obtain ⟨k₂, sK, tK, hK⟩ := exists_soluble_three_local_conditions h21 tk fX' gX' fl.fK gK₀ U V B₁ (fun p hp => (Finset.mem_filter.1 hp).2)
    (fun P h g _ => inv_U h g) (by
      rintro P ⟨P₀, h, g', hg', rfl⟩ g hg
      exact ⟨P₀, h, g * g', mul_mem (kpK hg) hg', smul_smul _ _ _⟩)
  have nOff : ∀ P : Ideal Zb, ∀ p ∈ S' ∪ B₀, p.Prime → (p : Zb) ∈ P → ¬ Off B₁ P :=
    fun P p hp pp h o => o p (Finset.mem_filter.2 ⟨hp, pp⟩) pp h
  have onU : ∀ P ∈ U, ¬ Off B₁ P := fun P h o =>
    h.2 fun p hp pp hP => nOff P p (Finset.mem_union_left _ hp) pp hP o
  have onV : ∀ P ∈ V, ¬ Off B₁ P := fun P h => by
    obtain ⟨-, -, p, hp, pp, hP⟩ := Vp P h
    exact nOff P p (Finset.mem_union_right _ hp) pp hP
  have locU : ∀ P ∈ U, loc k₂ P = loc X' P := fun P h => (hK P h.1 (onU P h)).1 h
  have locV : ∀ P ∈ V, loc k₂ P = loc K₀ P := fun P h => (hK P (Vp P h).1 (onV P h)).2.1 (VU P h) h
  have kk₂ : k ≤ k₂ := sK.1
  have fk₂ : FiniteDimensional ℚ k₂ := sK.2.1
  have : NumberField k₂ := { to_finiteDimensional := fk₂ }
  have X'K : Gal X' ≤ Gal K₀ := Gal_anti (le_sup_right.trans X₀X')
  have decl : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ (q : Zb) ∈ P) → Dec P ≤ Gal k₂ := by
    intro P hP h x hx
    have hx₀ := decK₀ P hP h hx
    have nU : P ∉ U := fun u => by
      rcases h with h | h
      · exact off_U lp (nS' l lB lS) hP u.2 h
      · exact off_U qp (nS' q qB qS) hP u.2 h
    have nB : ¬ Off B₁ P := by
      rcases h with h | h
      · exact nOff P l (Finset.mem_union_right _ lB) lp h
      · exact nOff P q (Finset.mem_union_right _ qB) qp h
    by_cases c : P ∈ V
    · have e := (hK P hP nB).2.1 nU c
      have h2 : x ∈ loc K₀ P := ⟨hx, hx₀⟩
      rw [← e] at h2
      exact h2.2
    · have e := (hK P hP nB).2.2 nU c
      have h2 : x ∈ loc k P := ⟨hx, Gal_anti kK₀ hx₀⟩
      rw [← e] at h2
      exact h2.2
  have unrE : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal k₂ ≤ Gal E₀ := fun P hP x hx => by
    by_cases u : P ∈ U
    · have h2 : x ∈ loc k₂ P := ⟨Ine_le_Dec P hx.1, hx.2⟩
      rw [locU P u] at h2
      exact K₀E (X'K h2.2)
    · have o : Off S' P := by by_contra c; exact u ⟨hP, c⟩
      exact unr_off d0 hδ hE fl.s2 (fun p hp pp P' hP' h => (fl.spD p hp pp P' hP' h).trans (Gal_anti fl.le))
        hP o hx.1
  have cmK := ModularityOverCMFields.LastExtensionPlaces.cm_of tK d0 hδ hE unrE
  obtain ⟨cF, ek⟩ := hR.2.2.2.1 k₂ E₀ tK fl.imaginaryQuadratic₂
  have K₀F : K₀ ≤ k₂ ⊔ E₀ := eK₀ ▸ sup_le_sup_right kk₂ _
  have KF : K ≤ k₂ ⊔ E₀ := KK₀.trans K₀F
  have GF : Gal (k₂ ⊔ E₀) ≤ Gal k₂ := Gal_anti le_sup_left
  have bsF : IsAdmissibleCMField (k₂ ⊔ E₀) := by
    obtain ⟨m', x, a, b, c⟩ := fl.real
    exact ModularityOverCMFields.LastExtensionPlaces.baseField_sup_of_split tK cmK ek a (K₀F b) c fl.imaginaryQuadratic₂ fl.d7 hδ hE ⟨fl.s2, fl.s3⟩ fl.deg kk₂
  have splF : ∀ p, (p = l ∨ p = q) → SplC p (k₂ ⊔ E₀) := by
    rintro p hp P hP h x hx
    have h' : (l : Zb) ∈ P ∨ (q : Zb) ∈ P := by rcases hp with rfl | rfl; exacts [.inl h, .inr h]
    exact mem_Gal_sup.2 ⟨decl P hP h' hx, K₀E (decK₀ P hP h' hx)⟩
  have lU : ∀ P ∈ U, (l : Zb) ∉ P := fun P h => off_U lp (nS' l lB lS) h.1 h.2
  have nU : ∀ P ∈ U, (n : Zb) ∉ P := fun P h => off_U np (nS' n nB nS) h.1 h.2
  have locF : ∀ P ∈ U, loc (k₂ ⊔ E₀) P ≤ Gal X' := fun P h x hx => by
    have h2 : x ∈ loc k₂ P := ⟨hx.1, GF hx.2⟩
    rw [locU P h] at h2
    exact h2.2
  have Xc : Gal X' ≤ Gal (cyc (l ^ 2 * n)) := Gal_anti ((le_sup_right.trans le_sup_left).trans X₀X')
  have spU : ∀ P ∈ U, Spl (k₂ ⊔ E₀) P := fun P h x hx => by
    have h1 : x ∈ loc k₂ P := ek ▸ hx
    have h2 := h1
    rw [locU P h] at h2
    exact mem_Gal_sup.2 ⟨h1.2, K₀E (X'K h2.2)⟩
  have lv : IsAuxiliaryLevelPlaceSet l (k₂ ⊔ E₀) U := ⟨fun P h => h.1, lU, ⟨S', fun P h => h.2⟩, fun P h g _ => inv_U h g, spU,
    fun P h => (locF P h).trans (Xc.trans (gal_cyc_dvd (Dvd.intro _ rfl))),
    n, np, n50, nl, fun P h => ⟨nU P h, (locF P h).trans (Xc.trans (gal_cyc_dvd (Dvd.intro_left _ rfl)))⟩⟩
  have zc : ∀ P ∈ V, loc K P ≤ Gal (k₂ ⊔ E₀) ∧ Spl (k₂ ⊔ E₀) P := fun P h => by
    have e := locV P h
    obtain ⟨m, -, p, hp, pp, hpP⟩ := Vp P h
    have a : loc K P ≤ Gal K₀ := locK P m p hp pp hpP
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h2 : x ∈ loc K₀ P := ⟨hx.1, a hx⟩
      rw [← e] at h2
      exact mem_Gal_sup.2 ⟨h2.2, K₀E (a hx)⟩
    · have h1 : x ∈ loc k₂ P := ek ▸ hx
      have h2 := h1
      rw [e] at h2
      exact mem_Gal_sup.2 ⟨h1.2, K₀E h2.2⟩
  have XX' : X ≤ X' := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans X₀X'))
  have NX' : N ≤ X' := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans X₀X'
  refine ⟨k₂ ⊔ E₀, S', KF, cF, bsF, ⟨Cl, splF l (.inl rfl)⟩, splF q (.inr rfl), Finset.subset_union_left,
    nS' l lB lS, nS' q qB qS, lv, fun P hP h => ⟨(locF P ⟨hP, h⟩).trans (Gal_anti XX'),
      fun x hx => Gal_anti NX' (locF P ⟨hP, h⟩ ⟨Ine_le_Dec P hx.1, hx.2⟩)⟩, fun g hg => ?_, fun P hP => ?_⟩
  · obtain ⟨P, hP, φ, hφ, e⟩ := cov g hg
    exact ⟨φ, (zc P ⟨P, Finset.mem_union_right _ hP, 1, one_mem _, (one_smul _ _).symm⟩).1 hφ, e⟩
  · exact ⟨(Vp P ⟨P, Finset.mem_union_left _ hP, 1, one_mem _, (one_smul _ _).symm⟩).2.1,
      fun g hg => zc (g • P) ⟨P, Finset.mem_union_left _ hP, g, hg, rfl⟩⟩
end ModularityOverCMFields.AuxiliaryFieldExistence
end
end
section
noncomputable section
namespace ModularityOverCMFields.L

theorem fldL : SplitCMExtensionExists := ModularityOverCMFields.AuxiliaryFieldExistence.core EllipticTateModule.L.sel ModularityOverCMFields.M.frobenius_eigenvalue_roots (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) TotallyRealModularity.chebotarevDegreeOne_holds

end ModularityOverCMFields.L
end
end
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.DecomposedGenericPrimeChebotarev

theorem core_field (A : Subgroup G) {M : Fld} (fM : FiniteDimensional ℚ M) (nM : IsGaloisOverRat₂ M) (h : Gal M ≤ A) :
    ∃ L : Fld, FiniteDimensional ℚ L ∧ IsGaloisOverRat₂ L ∧ Gal L = A.normalCore := by
  have : (Gal M).Normal := ⟨fun x hx g => nM g x hx⟩
  have hc : Gal M ≤ A.normalCore := Subgroup.normal_le_normalCore.2 h
  have ho : IsOpen (A.normalCore : Set G) := Subgroup.isOpen_mono hc (isOpen_Gal M)
  have hcl : IsClosed (A.normalCore : Set G) := Subgroup.isClosed_of_isOpen _ ho
  have e : Gal (IntermediateField.fixedField A.normalCore) = A.normalCore :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨A.normalCore, hcl⟩
  have hLM : IntermediateField.fixedField A.normalCore ≤ M := fun x hx =>
    mem_of_fixed fun g hg => (IntermediateField.mem_fixedField_iff _ _).1 hx g (hc hg)
  refine ⟨_, Module.Finite.of_injective (IntermediateField.inclusion hLM).toLinearMap
    (IntermediateField.inclusion hLM).injective, ?_, e⟩
  intro g x hx
  rw [e] at hx ⊢
  exact A.normalCore_normal.conj_mem x hx g

theorem hom_one {k : Fld} {M : Type} [Group M] {r : G → M} (hr : IsHom (Gal k) r) : r 1 = 1 := by
  have := hr 1 (one_mem _) 1 (one_mem _)
  simpa using this

def kerS (k : Fld) {M : Type} [Group M] (r : G → M) (hr : IsHom (Gal k) r) : Subgroup G where
  carrier := {g | g ∈ Gal k ∧ r g = 1}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hr a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨one_mem _, hom_one hr⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    have := hr a ha.1 a⁻¹ (inv_mem ha.1)
    rw [mul_inv_cancel, ha.2, one_mul, hom_one hr] at this
    exact this.symm⟩

theorem inv_mul_mem_inertia_of_isFrob₂ {P : Ideal Zb} (hP : P.IsMaximal) {a b : G} (ha : IsFrob ⊥ P a) (hb : IsFrob ⊥ P b) :
    a⁻¹ * b ∈ Ine P := by
  have := nf ⊥
  have hd : a⁻¹ ∈ Dec P := inv_mem (frob_Dec ha)
  refine mem_Ine.2 fun x => ?_
  have h := Ideal.sub_mem _ (hb.2 x) (ha.2 x)
  rw [sub_sub_sub_cancel_right] at h
  have h2 := (smul_mem_iff_of_Dec hd _).2 h
  rwa [smul_sub, inv_smul_smul, ← mul_smul] at h2

theorem mem_smul {P : Ideal Zb} {p : ℕ} (h : (p : Zb) ∈ P) (g : G) : (p : Zb) ∈ g • P := by
  have e : g • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g) p
  rw [← e]
  exact Ideal.smul_mem_pointwise_smul g _ P h

theorem cast_eq {l : ℕ} [Fact l.Prime] {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal) {r q : ℕ}
    (rp : r.Prime) (qp : q.Prime) (rP : (r : Zb) ∈ P) (qQ : (q : Zb) ∈ Q) {φ σ : G} (f : IsFrob ⊥ P φ)
    (f' : IsFrob ⊥ Q σ) (h : φ⁻¹ * σ ∈ Gal (cyc l)) (rl : r ≠ l) (ql : q ≠ l) :
    ((r : ℕ) : kl l) = ((q : ℕ) : kl l) := by
  have lp : l.Prime := Fact.out
  have : NeZero l := ⟨lp.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have hz1 : z ^ l = 1 := hz.pow_eq_one
  have e1 := EllipticTateModule.Se.frob_root hP rp rP f (m := l)
    (fun d => rl ((Nat.prime_dvd_prime_iff_eq rp lp).1 d)) hz1 1
  have e2 := EllipticTateModule.Se.frob_root hQ qp qQ f' (m := l)
    (fun d => ql ((Nat.prime_dvd_prime_iff_eq qp lp).1 d)) hz1 1
  have e3 : (φ⁻¹ * σ) z = z := mem_Gal_cyc.1 h z hz1
  have e5 : σ z = φ z := by
    have := congrArg φ e3
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
  simp only [pow_one] at e1 e2
  have e6 : z ^ r = z ^ q := by rw [← e1, ← e2, e5]
  have hm : ∀ n : ℕ, z ^ (n % l) = z ^ n := fun n => by
    have := pow_mod_orderOf z n
    rwa [← hz.eq_orderOf] at this
  have e7 : r ≡ q [MOD l] := hz.pow_inj (Nat.mod_lt _ lp.pos) (Nat.mod_lt _ lp.pos) (by rw [hm, hm, e6])
  exact (CharP.natCast_eq_natCast (kl l) l).2 e7

theorem decomposedGenericPrime_of_chebotarev (hCh : Chebotarev) : ModularityOverCMFields.L.DecomposedGenericPrimeAvoidsFinite := by
  intro l _ k ρb q B fk hρ ⟨N, fN, hN⟩ hq
  obtain ⟨qp, ql, qs, q12, qg⟩ := hq
  have lp : l.Prime := Fact.out
  have fc : FiniteDimensional ℚ (cyc l) := fd_cyc lp.pos
  have : FiniteDimensional ℚ ((k ⊔ N) ⊔ cyc l : Fld) := inferInstance
  obtain ⟨M, fM, hM, nM⟩ := CharactersWithLocalConditions.exists_normal ((k ⊔ N) ⊔ cyc l)
  have hMk : Gal M ≤ Gal k := Gal_anti (le_sup_left.trans (le_sup_left.trans hM))
  have hMN : Gal M ≤ Gal N := Gal_anti (le_sup_right.trans (le_sup_left.trans hM))
  have hMc : Gal M ≤ Gal (cyc l) := Gal_anti (le_sup_right.trans hM)
  have hA : Gal M ≤ kerS k ρb hρ ⊓ Gal (cyc l) := fun g hg => ⟨⟨hMk hg, hN g ⟨hMk hg, hMN hg⟩⟩, hMc hg⟩
  obtain ⟨L, fL, nL, eL⟩ := core_field _ fM nM hA
  obtain ⟨L₁, fL₁, nL₁, eL₁⟩ := core_field (Gal k) fM nM hMk
  have hLA : Gal L ≤ kerS k ρb hρ ⊓ Gal (cyc l) := eL ▸ Subgroup.normalCore_le _
  have hLL : Gal L ≤ Gal L₁ := by
    rw [eL, eL₁]
    exact Subgroup.normalCore_mono fun g hg => hg.1.1
  have hL1k : Gal L₁ ≤ Gal k := eL₁ ▸ Subgroup.normalCore_le _
  have hb := nf ⊥
  obtain ⟨Q₀, hQ₀, qQ₀⟩ := AutomorphyLiftingStatement.exists_over qp
  have := hQ₀
  obtain ⟨σ, fσ⟩ := exists_frob ⊥ Q₀
  obtain ⟨P, hP, o, ine, φ, f1, f2⟩ := hCh ⊥ L fL (nL.over bot_le) σ (Gal_bot _)
    ((insert l B).filter Nat.Prime) fun p hp => (Finset.mem_filter.1 hp).2
  have := hP
  obtain ⟨r, rp, rP⟩ := exists_prime_under P
  have rl : r ≠ l := fun e => o r (Finset.mem_filter.2 ⟨Finset.mem_insert.2 (Or.inl e), rp⟩) rP
  have rB : r ∉ B := fun h => o r (Finset.mem_filter.2 ⟨Finset.mem_insert.2 (Or.inr h), rp⟩) rP
  have hσ : σ ∈ Gal L₁ := by
    rw [eL₁]
    show ∀ b : G, b * σ * b⁻¹ ∈ Gal k
    intro b
    exact qs _ (WeilDeligneTheory.smul_max hQ₀ b) (mem_smul qQ₀ b)
      (mem_Dec_smul.2 (by simpa [mul_assoc] using frob_Dec fσ))
  have iL : ∀ Q : Ideal Zb, Q.IsMaximal → (r : Zb) ∈ Q → Ine Q ≤ Gal L := fun Q hQ h x hx => by
    obtain ⟨g, rfl⟩ := same_bot rp hP hQ rP h
    have := nL g _ (ine ⟨mem_Ine_smul.1 hx, Gal_bot _⟩)
    simpa [mul_assoc] using this
  have hφ : φ ∈ Gal L₁ := by simpa [mul_assoc] using mul_mem hσ (inv_mem (hLL f2))
  have hs : EllipticTateModule.SplC r k := fun P' hP' h' =>
    (dec_all nL₁ rp hP rP (dec_le fL₁ hP ((iL P hP rP).trans hLL) f1 hφ) P' hP' h').trans hL1k
  have ce : ((r : ℕ) : kl l) = ((q : ℕ) : kl l) :=
    cast_eq hP hQ₀ rp qp rP qQ₀ f1 fσ (hLA f2).2 rl ql
  have key : ∀ (Q : Ideal Zb) (a : G), Q.IsMaximal → (r : Zb) ∈ Q → IsFrob ⊥ Q a →
      ∃ (Q₁ : Ideal Zb) (ψ : G), Q₁.IsMaximal ∧ (q : Zb) ∈ Q₁ ∧ IsFrob ⊥ Q₁ ψ ∧ ρb ψ = ρb a := by
    intro Q a hQ rQ fa
    have := hQ
    have aK : a ∈ Gal k := hs _ hQ rQ (frob_Dec fa)
    obtain ⟨g, rfl⟩ := same_bot rp hP hQ rP rQ
    have fb : IsFrob ⊥ P (g⁻¹ * a * g) := by
      have := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj (Gal_bot g⁻¹) fa
      simpa using this
    have m1 := iL P hP rP (inv_mul_mem_inertia_of_isFrob₂ hP fb f1)
    have m2 : (g⁻¹ * a * g)⁻¹ * σ ∈ Gal L := by
      have := mul_mem m1 f2
      rwa [mul_assoc, mul_inv_cancel_left] at this
    have m3 := nL g _ m2
    have e3 : g * ((g⁻¹ * a * g)⁻¹ * σ) * g⁻¹ = a⁻¹ * (g * σ * g⁻¹) := by group
    rw [e3] at m3
    refine ⟨g • Q₀, g * σ * g⁻¹, WeilDeligneTheory.smul_max hQ₀ g, mem_smul qQ₀ g, EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj (Gal_bot g) fσ, ?_⟩
    have e4 := hρ a aK _ (hLA m3).1.1
    rwa [mul_inv_cancel_left, (hLA m3).1.2, mul_one] at e4
  refine ⟨r, rB, rp, rl, hs, ce ▸ q12, fun Q Q' a a' hQ hQ' rQ rQ' fa fa' =>
    ⟨fun g hg => (hLA (iL Q hQ rQ hg.1)).1.2, fun α β α' β' h1 h2 => ?_⟩⟩
  obtain ⟨Q₁, ψ, m1, q1, g1, e1⟩ := key Q a hQ rQ fa
  obtain ⟨Q₂, ψ', m2, q2, g2, e2⟩ := key Q' a' hQ' rQ' fa'
  have := (qg Q₁ Q₂ ψ ψ' m1 m2 q1 q2 g1 g2).2 α β α' β' (by rw [e1]; exact h1) (by rw [e2]; exact h2)
  rwa [ce]

end ModularityOverCMFields.DecomposedGenericPrimeChebotarev

namespace ModularityOverCMFields.L
theorem decomposedGenericPrimeAvoidsFinite_holds : DecomposedGenericPrimeAvoidsFinite := ModularityOverCMFields.DecomposedGenericPrimeChebotarev.decomposedGenericPrime_of_chebotarev EllipticTateModule.L.cheb
end ModularityOverCMFields.L
end
end
section
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
theorem sphericalBaseChangeExactCM_holds : SphericalBaseChangeExactCM := exC op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds op.op4.op3.recT op.op4.op3.X2'
theorem modLiftOf (hL : ModularityLiftingOnePlaceBound) : ModLift :=
  L.trOf TotallyRealModularity.FontaineLaffaille.ordBox TotallyRealModularity.mdlEx TotallyRealModularity.lat RamanujanSelberg.tr RamanujanSelberg.up ModelFieldAutomorphy.genericPrimeOverModel_holds ModelFieldAutomorphy.formOverModelExists_holds
    (L.modularityLiftingCMFieldImplication_holds (L.potentialModularityOfLiftImplication_holds hL (weightZeroTempered_of_supercuspidalCorrespondence op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC) L.quasiUnipotentInertia_holds L.fldL (L.liftingTargetOfGeneric_holds L.genOf)
      (L.bcL op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC op.bcW op.op4.op3.X2' TotallyRealModularity.baseChangeInductionTraces_holds ModularityAssembly.w0 ModularityAssembly.wt sphericalBaseChangeExactCM_holds)
      (Z.localParameterDetOne_of op.op4.op3.supercuspidalCorrespondenceExists_holds)) L.decomposedGenericPrimeAvoidsFinite_holds (ModularityAssembly.potentialModularityGaloisCMField_of_baseChange sphericalBaseChangeExactCM_holds) (ModularityAssembly.cmFieldConclusion_of_sphericalBaseChange sphericalBaseChangeExactCM_holds) imIrr TotallyRealModularity.cc)
end ModularityOverCMFields
end
