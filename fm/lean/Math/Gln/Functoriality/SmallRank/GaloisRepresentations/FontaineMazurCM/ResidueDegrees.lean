import Gln.Functoriality.SmallRank.NumberFields.SolubleExtensions.TotallyRealLocalConditions
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.QuadraticFields
import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.CurveExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FieldChoice
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open PolarisedDeformation (kp Spl)
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields.GaloisClosureCompletion
open EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces ModularityOverCMFields.FrobeniusOverSubfield ModularityOverCMFields.AuxiliaryFieldExistence ModularityOverCMFields.QuadraticCMExtensionChoice

theorem core (hS : T.SplitPrimesBoundedPPart) (hR : ModularityOverCMFields.M.FrobeniusRootsAndCMFields) (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) (ch : TotallyRealModularity.ChebotarevDegreeOne₂) : ModularityOverCMFields.U.EqualResidueDegreeFieldExists := by
  intro C l _ K _ _ S Z X N Y q n fX gX fN gN fY gY Cl uK qp sqK np n50 nl lS nS qS ql hZ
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
  obtain ⟨A, x, g₀, fA, cmA, xA, xc, gx, spA⟩ := quad hS hR B₀
  obtain ⟨K₀, D, E₀, M₀, d, r, δ', fl⟩ := ModularityOverCMFields.AuxiliaryPrimeChoices.fields hS hR (cmA K cK) (fd_sup fK fA) B₀ 0
  obtain ⟨δ, hδ, hE⟩ := fl.im
  have := fl.fK
  have : NumberField K₀ := { to_finiteDimensional := fl.fK }
  have hk := hR.2.2.1 K₀ fl.cm
  set k := kp K₀ with hkdef
  have tk : TR k := hk.1
  have := tk.1
  have : NumberField k := { to_finiteDimensional := tk.1 }
  have kK₀ : k ≤ K₀ := inf_le_left
  have KK₀ : K ≤ K₀ := by rw [fl.eK]; exact le_sup_left.trans le_sup_left
  have AK₀ : A ≤ K₀ := by rw [fl.eK]; exact le_sup_right.trans le_sup_left
  have eK₀ : k ⊔ E₀ = K₀ := (hk.2.2.2.2.1 E₀ fl.imaginaryQuadratic₂).2 (fl.le.trans (fl.eK ▸ le_sup_right))
  have K₀E : Gal K₀ ≤ Gal E₀ := Gal_anti (fl.le.trans (fl.eK ▸ le_sup_right))
  have d0 : 0 < d := by have := fl.d7; omega
  have locK : ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ B₀, p.Prime → (p : Zb) ∈ P → loc K P ≤ Gal K₀ :=
    fun P hP p hp pp h x hx => fl.eK ▸ mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨hx.2, spA p hp pp P hP h hx.1⟩,
      fl.spD p hp pp P hP h hx.1⟩
  have decq : ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Dec P ≤ Gal K₀ :=
    fun P hP h x hx => locK P hP q qB qp h ⟨hx, sqK P hP h hx⟩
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
  obtain ⟨L, K₀L, fL, gL, uL⟩ := ModularityOverCMFields.ConjugateLocalCurves.ex_cl fl.fK (l := l) fun P hP h x hx =>
    locK P hP l lB lp h ⟨Ine_le_Dec P hx, uK P hP h hx⟩
  have gLk : GalOver k L := ⟨kK₀.trans K₀L, fun g _ x hx => gL.2 g (ModularityOverCMFields.ConjugateLocalCurves.tg g) x hx⟩
  let B₁ : Finset ℕ := (S' ∪ B₀).filter Nat.Prime
  obtain ⟨k₂, sK, tK, hK⟩ := exists_soluble_four_local_conditions h21 tk fX' gX' fl.fK gK₀ fL gLk U V {P | (l : Zb) ∈ P} B₁
    (fun p hp => (Finset.mem_filter.1 hp).2) (fun P h g _ => inv_U h g) (by
      rintro P ⟨P₀, h, g', hg', rfl⟩ g hg
      exact ⟨P₀, h, g * g', mul_mem (kpK hg) hg', smul_smul _ _ _⟩)
    (fun P h g _ => nat_smul_mem g lp h)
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
  have locW : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc k₂ P = loc L P := by
    intro P hP h
    have nU : P ∉ U := fun u => off_U lp (nS' l lB lS) hP u.2 h
    have nV : P ∉ V := by
      rintro ⟨P₀, h₀, g, -, rfl⟩
      have := nat_smul_mem g⁻¹ lp h
      rw [inv_smul_smul] at this
      exact (hZZ P₀ h₀).2.2 this
    exact (hK P hP (nOff P l (Finset.mem_union_right _ lB) lp h)).2.2.1 nU nV h
  have decl : ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → loc K₀ P ≤ Gal k₂ := by
    intro P hP h x hx
    have nU : P ∉ U := fun u => off_U qp (nS' q qB qS) hP u.2 h
    have nBo : ¬ Off B₁ P := nOff P q (Finset.mem_union_right _ qB) qp h
    by_cases c : P ∈ V
    · have e := (hK P hP nBo).2.1 nU c
      have h2 : x ∈ loc K₀ P := hx
      rw [← e] at h2
      exact h2.2
    · have e := (hK P hP nBo).2.2.2 nU c fun w => two_primes qp lp ql hP h w
      have h2 : x ∈ loc k P := ⟨hx.1, Gal_anti kK₀ hx.2⟩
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
  have fF : FiniteDimensional ℚ (k₂ ⊔ E₀ : Fld) := fd_sup fk₂ fl.fE
  have bsF : IsAdmissibleCMField (k₂ ⊔ E₀) := by
    obtain ⟨m', x, a, b, c⟩ := fl.real
    exact ModularityOverCMFields.LastExtensionPlaces.baseField_sup_of_split tK cmK ek a (K₀F b) c fl.imaginaryQuadratic₂ fl.d7 hδ hE ⟨fl.s2, fl.s3⟩ fl.deg kk₂
  have splitStrongMultiplicityOne₄ : SplC q (k₂ ⊔ E₀) := fun P hP h x hx =>
    mem_Gal_sup.2 ⟨decl P hP h ⟨hx, decq P hP h hx⟩, K₀E (decq P hP h hx)⟩
  have spE : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal E₀ := fun P hP h =>
    (fl.spD l lB lp P hP h).trans (Gal_anti fl.le)
  have locL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (k₂ ⊔ E₀) P = Dec P ⊓ Gal L := fun P hP h => by
    have e := locW P hP h
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · have h2 : x ∈ loc k₂ P := ⟨hx.1, GF hx.2⟩
      rw [e] at h2
      exact h2
    · have h2 : x ∈ loc L P := hx
      rw [← e] at h2
      exact ⟨hx.1, mem_Gal_sup.2 ⟨h2.2, spE P hP h hx.1⟩⟩
  have iF : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal (k₂ ⊔ E₀) := fun P hP h x hx => by
    have h2 : x ∈ Dec P ⊓ Gal L := ⟨Ine_le_Dec P hx, uL P hP h hx⟩
    rw [← locL P hP h] at h2
    exact h2.2
  have lrg : ModularityOverCMFields.LargeUnramifiedSplitPrime C l (k₂ ⊔ E₀) := by
    refine ⟨Cl, iF, fun P hP h x hx => ?_, fun P P' hP hP' h h' => ModularityOverCMFields.ConjugateLocalCurves.qq_eq_of_loc_eq_inf fF gL lp hP hP' h h'
      (iF P hP h) (iF P' hP' h') (locL P hP h) (locL P' hP' h'), ?_⟩
    · have h1 : x ∈ loc k₂ P := ek ▸ hx
      exact mem_Gal_sup.2 ⟨h1.2, spE P hP h h1.1⟩
    · obtain ⟨P, hP, h⟩ := CMCurveGaloisSide.ex_P lp
      exact ⟨P, g₀ • P, hP, max_smul hP g₀, h, nat_smul_mem g₀ lp h,
        not_same (PolarisedDeformation.hf.mem_maximalRealSubfield_iff₂.2 ⟨K₀F (AK₀ xA), xc⟩) xA gx (spA l lB lp P hP h)⟩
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
  refine ⟨k₂ ⊔ E₀, S', KF, cF, bsF, lrg, splitStrongMultiplicityOne₄, Finset.subset_union_left,
    nS' l lB lS, nS' q qB qS, lv, fun P hP h => ⟨(locF P ⟨hP, h⟩).trans (Gal_anti XX'),
      fun x hx => Gal_anti NX' (locF P ⟨hP, h⟩ ⟨Ine_le_Dec P hx.1, hx.2⟩)⟩, fun g hg => ?_, fun P hP => ?_⟩
  · obtain ⟨P, hP, φ, hφ, e⟩ := cov g hg
    exact ⟨φ, (zc P ⟨P, Finset.mem_union_right _ hP, 1, one_mem _, (one_smul _ _).symm⟩).1 hφ, e⟩
  · exact ⟨(Vp P ⟨P, Finset.mem_union_left _ hP, 1, one_mem _, (one_smul _ _).symm⟩).2.1,
      fun g hg => zc (g • P) ⟨P, Finset.mem_union_left _ hP, g, hg, rfl⟩⟩
end ModularityOverCMFields.GaloisClosureCompletion
end
end
section
noncomputable section
namespace ModularityOverCMFields.U

theorem equalResidueDegreeFieldExists_holds : EqualResidueDegreeFieldExists := ModularityOverCMFields.GaloisClosureCompletion.core EllipticTateModule.L.sel ModularityOverCMFields.M.frobenius_eigenvalue_roots (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) TotallyRealModularity.chebotarevDegreeOne_holds

end ModularityOverCMFields.U
end
end
