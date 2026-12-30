import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
import Gln.ArtinConjecture.GaloisFields.Families.Coefficients.CoefficientField
import Gln.ArtinConjecture.GaloisFields.Families.Coefficients.UnitRoots
import Gln.ArtinConjecture.GaloisFields.Families.Coefficients.SymmetricFunctions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.FixedTraces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.FrobeniusTraces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.LocalStatement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.DescendedFormCoefficients
variable {B : Base} {D : Datum B} (A : F0 D)

theorem sat_O (hdesc : DescentsExistUnique) (hrat : DescentRationality) (h0 : AxisWeightMapUnique) (hOK : D.SatisfiesStandingConditions) (hS : D.S0p) (c : Coef B)
    (hv : A.ValIn c) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hD : A.IsDescE 1 D.K φ) {w : RamanujanSelberg.Pl D.K}
    (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) {a : Multiset ℂ} (ha : SatAt w φ a) :
    (∀ i, B.iC.symm (a.esymm i) ∈ Oof B c.Ep) ∧ ∀ z ∈ a, ‖B.iC.symm z‖ = 1 := by
  have hAri := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 (η := 1) IsOfFinOrder.one
  have hψ : ∀ g ∈ Gal (D.kF ⊔ A.M), ‖(A.ψ g).val 0 0‖ = 1 := fun g hg => norm_psi A hg
  have hV : A.ContainsFrobeniusValues 1 c.Ep.toSubfield := fun P f hP hp hf => by
    rw [ArtinGaloisProofs.DescentRationality.psiEta_val, MonoidHom.one_apply, Units.val_one, mul_one]
    exact (mem_Oof.1 (hv f⁻¹ (inv_mem hf.1))).1
  obtain ⟨Q, hQ, hQw⟩ : ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 D.K) = w.asIdeal := by
    have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
    obtain ⟨Q, hQ, hQw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.asIdeal
    exact ⟨Q, hQ, hQw.over.symm⟩
  obtain ⟨f, hf⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := D.K) Q hQ
  obtain ⟨e1, e2⟩ := (hdesc B D A 1 hAri D.K (ArtinGaloisProofs.DescentMatchAlmostAll.mid A)).2.2.2 φ w Q f a hD hw ⟨hQ, hQw⟩ hf ha
  set e := if A.ω f = 1 then 1 else 2 with he
  have he0 : e ≠ 0 := by rw [he]; split <;> omega
  have hne : a.prod ≠ 0 := fun h => by
    rw [h, map_zero] at e1
    exact (Matrix.isUnits_det_units _).ne_zero e1.symm
  have hroot : ∀ z ∈ a, ‖B.iC.symm z‖ = 1 := fun z hz =>
    roots_unit A hψ (inv_mem hf.1) e he0 e2 z hz fun h => hne (Multiset.prod_eq_zero (h ▸ hz))
  refine ⟨fun i => mem_Oof.2 ⟨?_, ?_⟩, hroot⟩
  · have h1 := hrat B D A 1 φ c.Ep.toSubfield hOK hS hAri hD hV w a i hw ha
    have h2 : hp B a = ((a.map B.iC.symm).map fun z => 1 - Polynomial.C z * Polynomial.X).prod := by
      rw [hp, Multiset.map_map]; rfl
    have e3 : (a.map B.iC.symm).esymm i = B.iC.symm (a.esymm i) := esymm_hom B.iC.symm.toRingHom a i
    rw [h2, coeff_prod, e3] at h1
    have h3 := mul_mem (pow_mem (neg_mem (one_mem c.Ep.toSubfield)) i) h1
    rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h3
  · have h4 := esymm_norm (a.map B.iC.symm) (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      exact (hroot z hz).le) i
    exact (congrArg norm (esymm_hom B.iC.symm.toRingHom a i).symm).trans_le h4

theorem sqrt_pow (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : (Real.sqrt x : ℂ) ^ (m + m) = (x : ℂ) ^ m := by
  rw [← two_mul, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hx]

theorem coefficients_contain_values_of_descended_form (hdesc : DescentsExistUnique) (hrat : DescentRationality) (h0 : AxisWeightMapUnique) (hOK : D.SatisfiesStandingConditions) (hS : D.S0p) (c : Coef B)
    (hv : A.ValIn c) {h : D.kF ≤ D.K} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hD : A.IsDescE 1 D.K φ)
    (hu : ∀ w : RamanujanSelberg.Pl D.K, UnrAt w φ)
    (χ : Arith (D.noR D.K h)) (hχ : χ.IsOrigin) : ContainsEigenvalues c χ φ := by
  refine ⟨fun n f hf t => ?_, fun g => by rw [hχ.1]; exact one_mem _⟩
  obtain ⟨P, rfl⟩ : ∃ P, AbstractLevelHeckeAlgebra.mk (D.noR D.K h) c P = t := Ideal.Quotient.mk_surjective t
  have hoff : ∀ w : PlaceOutsideLevel (D.noR D.K h) n, (B.p : 𝓞 D.K) ∉ w.1.asIdeal := fun w hp => by
    refine w.2 ?_
    obtain ⟨Q, hQ, hQw⟩ : ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 D.K) = w.1.asIdeal := by
      have : w.1.asIdeal.IsMaximal := w.1.isPrime.isMaximal w.1.ne_bot
      obtain ⟨Q, hQ, hQw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.1.asIdeal
      exact ⟨Q, hQ, hQw.over.symm⟩
    have hpQ : (B.p : Zb) ∈ Q := by
      rw [← hQw, Ideal.under_def, Ideal.mem_comap, map_natCast] at hp; exact hp
    have hpF : (B.p : 𝓞 D.F) ∈ Q.under (𝓞 D.F) := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hpQ
    have hne : Q.under (𝓞 D.F) ≠ ⊥ := fun h0 => by
      rw [h0, Ideal.mem_bot] at hpF; exact Nat.cast_ne_zero.2 B.fp.out.ne_zero hpF
    have : Q.IsPrime := hQ.isPrime
    let v : RamanujanSelberg.Pl D.F := ⟨Q.under (𝓞 D.F), inferInstance, hne⟩
    exact ⟨v, Or.inl ((hS v).2 hpF), Q, hQ, hQw, rfl⟩
  have hq : ∀ (m : ℕ), (m : Ql B.p) ∈ Oof B c.Ep := fun m => natCast_mem _ m
  have hT : ∀ (w : PlaceOutsideLevel (D.noR D.K h) n) (i : ℕ), 0 < i → i ≤ D.N → f (T (D.noR D.K h) c n w i) ∈ Oof B c.Ep ∧
      (i = D.N → ‖f (T (D.noR D.K h) c n w i)‖ = 1) := by
    intro w i hi0 hiN
    obtain ⟨a, ha⟩ := hu w.1
    obtain ⟨hes, hroot⟩ := sat_O A hdesc hrat h0 hOK hS c hv hD (hoff w) ha
    rw [hf.2 w i a hi0 hiN ha]
    refine ⟨?_, fun hN => ?_⟩
    · rw [map_mul]
      refine mul_mem ?_ (hes i)
      obtain ⟨m, hm⟩ : Even (i * (D.N - i)) := by
        have : D.N = 2 * B.b + 1 := B.hp
        rcases Nat.even_or_odd i with he | ho
        · exact he.mul_right _
        · refine Even.mul_left ?_ _
          obtain ⟨k, hk⟩ := ho
          exact ⟨B.b - k, by omega⟩
      rw [show (D.noR D.K h).N = D.N from rfl, hm, sqrt_pow _ (by unfold RamanujanSelberg.q; positivity)]
      unfold RamanujanSelberg.q
      rw [map_pow, Complex.ofReal_natCast, map_natCast]
      exact pow_mem (hq _) _
    · subst hN
      have hcard : a.card = D.N := by
        obtain ⟨ψ, -, -, hs⟩ := ha
        exact ArtinGaloisProofs.DescentRationality.sat_card hs
      rw [show (D.noR D.K h).N = D.N from rfl, Nat.sub_self, mul_zero, pow_zero, one_mul, ← hcard, esymm_top,
        map_multiset_prod]
      exact prod_norm _ fun x hx => by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
        exact hroot z hz
  induction P using MvPolynomial.induction_on with
  | C x =>
    exact scalar_value_mem_integers χ hχ.1 hχ.2 hf.1 x
  | add p q hp hq =>
    show f (AbstractLevelHeckeAlgebra.mk _ c p + AbstractLevelHeckeAlgebra.mk _ c q) ∈ _
    rw [map_add]; exact add_mem hp hq
  | mul_X p g hp =>
    show f (AbstractLevelHeckeAlgebra.mk _ c p * AbstractLevelHeckeAlgebra.mk _ c (MvPolynomial.X g)) ∈ _
    rw [map_mul]
    refine mul_mem hp ?_
    rcases g with ⟨w, i⟩ | w
    · have hk := (hT w (i.val + 1) (Nat.succ_pos _) i.2).1
      simp only [T, dif_pos (show 0 < i.val + 1 ∧ i.val + 1 ≤ (D.noR D.K h).N from ⟨Nat.succ_pos _, i.2⟩)] at hk
      exact hk
    · have hN0 : 0 < D.N := by show 0 < B.p; have := B.h7; omega
      obtain ⟨hk, hk1⟩ := hT w D.N hN0 le_rfl
      have e : f (T (D.noR D.K h) c n w D.N) * f (AbstractLevelHeckeAlgebra.mk _ c (MvPolynomial.X (Sum.inr w))) = 1 := by
        rw [← map_mul, ← map_one f]
        congr 1
        rw [T, dif_pos ⟨hN0, le_rfl⟩]
        exact (Ideal.Quotient.eq.2 (Ideal.subset_span ⟨w, rfl⟩) :
          Ideal.Quotient.mk (heckeRelationIdeal (D.noR D.K h) c n) _ = Ideal.Quotient.mk _ 1)
      rw [eq_inv_of_mul_eq_one_right e]
      exact mem_Oof.2 ⟨inv_mem (mem_Oof.1 hk).1, by rw [norm_inv, hk1 rfl, inv_one]⟩

theorem ico (hI : AutomorphicInputs) {D' : Datum B} (c : Coef B) {φ : RamanujanSelberg.G D'.K D'.N → ℂ} (hCu : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl D'.K}
    (hu : UnrAt w φ) : IcO c w φ := by
  intro ar ε r hL V hV U hU i x z hx hz
  have hN : 0 < D'.N := by show 0 < B.p; have := B.h7; omega
  obtain ⟨a, ha⟩ := hu
  have hVu : V.Unr := (((hI.smo D'.K D'.N φ hN hCu).1 ar ε r hL w).2.2 V a hV |>.1 ha).1
  obtain ⟨g, hg⟩ := (hL.1 (LocalCorrespondence.lf w)).1 x
  have hd : LocalCorrespondence.LF.deg g = 0 := ArtinGaloisProofs.f42.deg_zero_v hL.1 (by rw [hg]; exact hx)
  have : z = 1 := by
    rw [← hz g hg, ArtinGaloisProofs.F13_zero.rho_one (ArtinGaloisProofs.F13_zero.sum_unr hVu hU i) hd, Matrix.one_apply_eq]
  rw [this, map_one]
  exact one_mem _

end ArtinGaloisProofs.DescendedFormCoefficients

theorem ArtinGalois.Fam.HeckePolysInterpolate.coefficientRingExistsReduction_holds : ArtinGalois.Fam.HeckePolysInterpolate.CoefficientRingExistsReduction := by
  unfold ArtinGalois.Fam.HeckePolysInterpolate.CoefficientRingExistsReduction
  intro _ hI _ _ h0 hdesc hform hrat B D A hOK hS
  obtain ⟨c, hv, hc⟩ := ArtinGaloisProofs.DescendedFormCoefficients.exists_coef A
  refine ⟨c, hv, hc, fun φ hD χ hχ => ?_⟩
  have hu : ∀ w : RamanujanSelberg.Pl D.K, UnrAt w φ :=
    (hform B D A 1 (ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 IsOfFinOrder.one) hOK hS D.K (ArtinGaloisProofs.DescentMatchAlmostAll.mid A) φ hD).2.2.2.1 rfl
  refine ⟨ArtinGaloisProofs.DescendedFormCoefficients.coefficients_contain_values_of_descended_form A hdesc hrat h0 hOK hS c hv hD hu χ hχ, fun w _ => ?_⟩
  exact ArtinGaloisProofs.DescendedFormCoefficients.ico hI c ⟨hD.1, ArtinGaloisProofs.DescentLocalParameters.sph_of_unr (B := B) hD.2.1⟩ (hu w)
