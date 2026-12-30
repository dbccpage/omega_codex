import Gln.ArtinConjecture.GaloisFields.Families.PatchedEigenspace.ChainMap
import Gln.ArtinConjecture.GaloisFields.Families.Polarization.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Polarised
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z ArtinGalois.ZZ
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PatchedPointEigenvalue

theorem not_mem_placesUnder_of_not_mem {K : IntermediateField ℚ Qb} [NumberField K] {S : Set QPlace}
    (hS : ∀ g ∈ K.fixingSubgroup, ∀ v ∈ S, g • v ∈ S) {v : QPlace} (hv : v ∉ S)
    {w : RamanujanSelberg.Pl K} (h : Under K v w) : w ∉ auxiliaryObject₂ K S := fun ⟨v', hv', h'⟩ => by
  obtain ⟨g, hg, e⟩ := (ArtinSoluble.Main.LayerFamilies.Pol.place_eq_iff_exists_smul₂ (k := K) (v := v) (v' := v')).1
    (IsDedekindDomain.HeightOneSpectrum.ext (h.symm.trans h'))
  exact hv (e ▸ hS g hg v' hv')

theorem ofRoots_coeff_eq_esymm {R : Type} [CommRing R] (s : Multiset R) (i : ℕ) :
    (ofRoots s).coeff i = (-1) ^ i * s.esymm i := by
  unfold ofRoots
  induction s using Multiset.induction_on generalizing i with
  | empty => cases i <;> simp [Multiset.esymm, Polynomial.coeff_one, Multiset.powersetCard_zero_right]
  | cons t s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
    cases i with
    | zero => simp [ih, Multiset.esymm]
    | succ i =>
      rw [Polynomial.coeff_X_mul, ih, ih]
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
        Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
      ring

theorem euler_satAt {k : DworkFamily.St.Fld} [NumberField k] {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {π : Form} (h : IsOf π φ)
    (v : QPlace) (a : Multiset ℂ) (ha : ArtinGalois.Fam.SatAt (ArtinSoluble.Main.LayerFamilies.pl k v) φ a) :
    π.euler (π.pl v) = ofRoots a ∧ π.Unr v := by
  have ev := @ArtinSoluble.Z.Form.IsPar.eval_euler π
  have ex := π.exists_isPar
  obtain ⟨pos, cu, odd, sp, wt, inf, rfl⟩ := h
  obtain ⟨V, hV⟩ := ex (ArtinSoluble.Main.LayerFamilies.pl k v)
  have hV' := hV
  obtain ⟨ar, ε, r, σ, L, loc, iso⟩ := hV
  obtain ⟨u, e⟩ := ((ArtinGalois.Fam.localParametersOfSameSpace_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds).2 k n φ pos ⟨cu, sp⟩ ar ε r L _ V a
    ⟨σ, ⟨sp, loc⟩, iso⟩).1 ha
  refine ⟨Polynomial.funext fun t => ?_, ⟨V, hV', u⟩⟩
  obtain ⟨Φ, hΦ⟩ := ArtinSoluble.Z.Form.FC.exists_frob (LocalCorrespondence.lf (ArtinSoluble.Main.LayerFamilies.pl k v))
  refine (ev hV' hΦ t).trans ?_
  have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ =>
    ArtinSoluble.Z.Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨ArtinSoluble.Z.Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
  have k : (V.ρ Φ ^ 1).charpolyRev = ArtinSoluble.Z.ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) :=
    Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
  simp only [pow_one, Multiset.map_id', e Φ hΦ] at k
  simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one]
  have d : (V.ρ Φ).charpolyRev.eval t = (1 - t • V.ρ Φ).det :=
    (RingHom.map_det (Polynomial.evalRingHom t) _).trans (congrArg _ (by
      ext i j; by_cases h : i = j <;> simp [h, mul_comm t]))
  rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop _ top), map_sub, map_smul, Matrix.toLin'_one]
  rfl

theorem beta_eq {J : ArtinGalois.Fam.Base} (D : Datum J) : D.β = deg D.K D.N := by
  have : IsTotallyComplex D.K := by
    let _ : Algebra J.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra J.E D.K
  have h1 := IsTotallyComplex.finrank (K := D.K)
  have h2 : Fintype.card (InfinitePlace D.K) = InfinitePlace.nrComplexPlaces D.K := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  unfold ArtinGalois.Fam.Datum.β deg
  rw [h1, h2]
  obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self D.N).two_dvd
  rw [ht, show 2 * t * (2 * InfinitePlace.nrComplexPlaces D.K) = 4 * (InfinitePlace.nrComplexPlaces D.K * t) by ring,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 4), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

theorem mk_XT_eq_T_of_not_in {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {n : ℕ} (w : RamanujanSelberg.Pl D.K)
    (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (j : ℕ) :
    ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j) = ArtinGalois.Fam.T D c n ⟨w, h⟩ j := by
  unfold ArtinGalois.Fam.HeckeGenerator ArtinGalois.Fam.T
  rw [dif_pos h]
  split_ifs <;> rfl

theorem eig_val {J : ArtinGalois.Fam.Base} {B : Base J.p} (hB : FitsZ B) {D : Datum J} {c : Coef J} {n : ℕ} {χ : Arith D}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* PadicAlgCl J.p} (hf : ArtinGalois.Fam.EvF n χ φ f) {π : Form}
    (hπ : IsOf π φ) (v : QPlace) (w : RamanujanSelberg.Pl D.K) (hvw : Under D.K v w) (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
    (a : Multiset ℂ) (ha : ArtinGalois.Fam.SatAt w φ a) (j : ℕ) (hj : j ≤ π.N) :
    algebraMap (PadicAlgCl J.p) ℂ_[J.p] (f (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j))) =
      (-1) ^ j * (Ideal.absNorm w.asIdeal : ℂ_[J.p]) ^ (j * (π.N - j) / 2) * (π.H B.ι v).coeff j := by
  have hN : π.N = D.N := by obtain ⟨_, _, _, _, _, _, rfl⟩ := hπ; rfl
  have hw : w = ArtinSoluble.Main.LayerFamilies.pl D.K v := IsDedekindDomain.HeightOneSpectrum.ext hvw
  subst hw
  obtain ⟨he, -⟩ := euler_satAt hπ v a ha
  have hι : ∀ z : ℂ, B.ι z = algebraMap (PadicAlgCl J.p) ℂ_[J.p] (J.iC.symm z) := fun z => by
    conv_lhs => rw [← J.iC.apply_symm_apply z]
    exact hB.ι _
  have hH : (π.H B.ι v).coeff j = B.ι ((-1) ^ j * a.esymm j) := by
    rw [Form.H, Polynomial.coeff_map, he, ofRoots_coeff_eq_esymm]
  rw [hH, hN, mk_XT_eq_T_of_not_in _ h j]
  rw [hN] at hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp [ArtinGalois.Fam.T, Multiset.esymm]
  · rw [hf.2 ⟨_, h⟩ j a hpos hj ha, ← hι]
    have hev : Even (j * (D.N - j)) := by
      rcases Nat.even_or_odd j with h' | h'
      · exact h'.mul_right _
      · exact (Nat.Odd.sub_odd ⟨J.b, J.hp⟩ h').mul_left _
    obtain ⟨mm, hm⟩ := hev
    have hq : (Real.sqrt (RamanujanSelberg.q (ArtinSoluble.Main.LayerFamilies.pl D.K v)) : ℂ) ^ 2 =
        ((Ideal.absNorm (ArtinSoluble.Main.LayerFamilies.pl D.K v).asIdeal : ℕ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by unfold RamanujanSelberg.q; positivity)]
      simp [RamanujanSelberg.q]
    rw [hm, show (mm + mm) / 2 = mm by omega, ← two_mul, pow_mul, hq, map_mul, map_pow, map_natCast, map_mul,
      map_pow, map_neg, map_one]
    have h1 : ((-1 : ℂ_[J.p]) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination -(((Ideal.absNorm (ArtinSoluble.Main.LayerFamilies.pl D.K v).asIdeal : ℂ_[J.p]) ^ mm) * B.ι (a.esymm j)) * h1

end ArtinGaloisProofs.PatchedPointEigenvalue
