import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.ArtinSchreierForm
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.FrobeniusInvariantPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
noncomputable section
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg.BlochKato
variable {p : ℕ} [hp : Fact p.Prime] {g : Γ p}

theorem surj_of_mod (p : ℕ) {S : Type} [CommRing S] [c : IsAdicComplete (.span {(p : S)}) S] (f : S →+ S)
    (h : ∀ y, ∃ x, (p : S) ∣ f x - y) : Function.Surjective f := by
  have : IsAdicComplete (.span {(p : ℤ)}) S := (IsAdicComplete.map_algebraMap_iff (S := S) _ _).1 (by simpa [Ideal.map_span] using c)
  refine surjective_of_mkQ_comp_surjective (I := .span {(p : ℤ)}) (f := f.toIntLinearMap) ?_
  rintro ⟨y⟩
  obtain ⟨x, z, e⟩ := h y
  exact ⟨x, (Submodule.Quotient.eq _).2 (by
    simpa [e] using Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (p : ℤ)) (Submodule.mem_top (x := z)))⟩

open Polynomial in
theorem solve (a y : Ainf p) : ∃ V, φA V - a * V = y :=
  surj_of_mod p (φA.toRingHom.toAddMonoidHom - .mulLeft a) (fun y => by
    have d : (Polynomial.C (a.coeff 0) * X + Polynomial.C (y.coeff 0)).natDegree < (X ^ p : (Fl p)[X]).natDegree :=
      natDegree_linear_le.trans_lt (by simpa using hp.out.one_lt)
    obtain ⟨v, hv⟩ := fl1.root _ ((monic_X_pow p).sub_of_left (degree_lt_degree d))
      (by rw [natDegree_sub_eq_left_of_natDegree_lt d]; omega)
    refine ⟨tm v, Ideal.mem_span_singleton.1 ((WittVector.mem_span_p_iff_coeff_zero_eq_zero _).2 ?_)⟩
    change WittVector.constantCoeff (φA (tm v) - a * tm v - y) = 0
    rw [map_sub, map_sub, map_mul, sub_sub]
    change v ^ p - (a.coeff 0 * v + y.coeff 0) = 0
    simpa using hv) y

theorem mu_eq : PadicHodge.mu p = mu1 p * xi0 p := by rw [mu1, xi0, mul_geom_sum, ← map_pow]; rfl
theorem frobenius_mu1 : φA (mu1 p) = PadicHodge.mu p := by
  rw [mu1, map_sub, map_one]; exact congrArg (· - 1) (WittVector.map_teichmuller p _ _)
theorem commutator_fix_teichmuller_ep (h : g ∈ commutator (Γ p)) : σA g (tm (ep p)) = tm (ep p) :=
  (WittVector.map_teichmuller p _ _).trans (congrArg tm (commutator_fix_ep h))
theorem commutator_fix_mu1 (h : g ∈ commutator (Γ p)) : σA g (mu1 p) = mu1 p := by rw [mu1, map_sub, map_one, commutator_fix_teichmuller_ep h]
theorem commutator_fix_xi0 (h : g ∈ commutator (Γ p)) : σA g (xi0 p) = xi0 p := by simp only [xi0, map_sum, map_pow, commutator_fix_teichmuller_ep h]

variable {n : ℕ} {V Y : Ainf p}

theorem exists_w {R : Type} [CommRing R] (a : Ainf p →+* R) (φ : R →+* R) (c : ∀ x, φ (a x) = a (φA x)) (u : IsUnit (a (mu1 p)))
    (e : φA V - xi0 p ^ n * V = mu1 p ^ n * Y) : ∃ w, a V = a (mu1 p) ^ n * w ∧ a (xi0 p) ^ n * (φ w - w) = a Y := by
  obtain ⟨w, h⟩ := (u.pow n).dvd (a := a V)
  refine ⟨w, h, (u.pow n).mul_left_cancel ?_⟩
  have k := congrArg φ h
  have e := congrArg a e
  simp only [map_mul, map_pow, map_sub, c, frobenius_mu1, mu_eq] at k e
  linear_combination e - k + a (xi0 p) ^ n * h

theorem exists_const (e : φA V - xi0 p ^ n * V = mu1 p ^ n * Y) (hg : g ∈ commutator (Γ p)) (f : σA g Y = Y) :
    ∃ c : ℤ_[p], σA g V = V + mu1 p ^ n * algebraMap _ _ c ∧ kap g (xi0 p ^ n) (ofA Y) = c • 1 := by
  have un : ∀ x : Ainf p, x.coeff 0 ≠ 0 → IsUnit (ainfToWittTilt x) := fun x h =>
    WittVector.isUnit_of_coeff_zero_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective (Fl p) (Cfl p))).2 h)
  have s : ∀ x, σW g (ainfToWittTilt x) = ainfToWittTilt (σA g x) := fun x => WittVector.ext fun i => by
    simp [σW, ainfToWittTilt, σA, IsFractionRing.map]
  obtain ⟨w, (a : ainfToWittTilt V = ainfToWittTilt (mu1 p) ^ n * w), (b : ainfToWittTilt (xi0 p) ^ n * (φW w - w) = ainfToWittTilt Y)⟩ := exists_w ainfToWittTilt.toRingHom φW.toRingHom
    (fun x => WittVector.ext fun i => (map_pow (algebraMap (Fl p) (Cfl p)) _ _).symm)
    (un _ (left_ne_zero_of_mul (b := c0 (xi0 p)) (by have := mu_c0 (p := p); rwa [mu_eq, map_mul] at this))) e
  have u := (un _ xi0_coeff_zero_ne_zero).pow n
  have a' := congrArg (σW g) a
  have b' := congrArg (σW g) b
  simp only [map_mul, map_pow, map_sub, s, f, commutator_fix_mu1 hg, commutator_fix_xi0 hg,
    show σW g (φW w) = φW (σW g w) from WittVector.ext fun i => by simp [σW, φW, frobenius_def]] at a' b'
  obtain ⟨c, (h : _ = algebraMap ℤ_[p] (WittVectorsOfTilt p) c)⟩ := fix_W (σW g w - w)
    (show φW _ = _ from u.mul_left_cancel (by rw [map_sub]; linear_combination b' - b))
  refine ⟨c, WittVector.map_injective _ (IsFractionRing.injective (Fl p) (Cfl p)) (show ainfToWittTilt _ = ainfToWittTilt _ from ?_), ?_⟩
  · rw [map_add, map_mul, map_pow, AlgHom.commutes, ← h]; linear_combination a' - a
  · change (1 : Qp p) • algebraMap ℤ_[p] (Qp p) (kappa g (Ring.inverse (ainfToWittTilt (xi0 p ^ n)) * ainfToWittTilt Y)) = _
    rw [← b, map_pow, Ring.inverse_mul_cancel_left _ _ u, kappa_spec h, one_smul, Algebra.algebraMap_eq_smul_one]

theorem mor_B_iB (m : Mor p ℤ_[p] ℤ_[p]) (x) : m.B (iB ℤ_[p] x) = iB ℤ_[p] (m.f x) := by
  simp only [RingHom.comp_apply, rB, Mor.B_alg, Mor.M_alg, Mor.morphism_map_ainf]
theorem frobenius_iB (x : Ainf p) : (mφ p ℤ_[p]).B (iB ℤ_[p] x) = iB ℤ_[p] (φA x) := mor_B_iB _ x
theorem galois_iB (x : Ainf p) : (mσ ℤ_[p] g).B (iB ℤ_[p] x) = iB ℤ_[p] (σA g x) := mor_B_iB _ x

theorem solve_max (x : Z.B0 p) : ∃! X, X - p * (mφ p ℤ_[p]).B X = x := by
  have φm : ∀ z, (mφ p ℤ_[p]).B (mB p _ z) = mB p _ ((mφ p ℤ_[p]).M z) := φB_m 1
  refine existsUnique_of_exists_of_unique ?_ fun X X' a b => ?_
  · have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
    obtain ⟨k, z, h⟩ := exists_p_pow_mul_eq_mB x
    obtain ⟨v, (e : v - p * (mφ p ℤ_[p]).M v = z)⟩ := surj_of_mod p
      (.id _ - (AddMonoidHom.mulLeft (p : AmaxWithCoefficients p ℤ_[p])).comp (mφ p ℤ_[p]).M.toAddMonoidHom) (fun y => ⟨y, by simp⟩) z
    obtain ⟨X, hX⟩ := (isUnit_p_bmaxPlusWithCoefficients.pow k).dvd (a := mB p _ v)
    refine ⟨X, (isUnit_p_bmaxPlusWithCoefficients.pow k).mul_left_cancel ?_⟩
    simp only [h, ← e, map_sub, map_mul, map_natCast, map_pow, ← φm, hX]; ring
  · obtain ⟨k, z, h⟩ := exists_p_pow_mul_eq_mB (X - X')
    have e : z = p * (mφ p ℤ_[p]).M z := amax_to_bmaxPlus_injective (by
      simp only [map_sub, map_mul, map_natCast, map_pow, ← φm, ← h]; linear_combination p ^ k * (a - b))
    rwa [M_haus (z := z) fun j => ?_, map_zero, (isUnit_p_bmaxPlusWithCoefficients.pow k).mul_right_eq_zero, sub_eq_zero] at h
    induction j with
    | zero => simp
    | succ j ih => rw [e, pow_succ']; exact mul_dvd_mul_left _ (by simpa using map_dvd (mφ p ℤ_[p]).M ih)

theorem exists_sum (n : ℕ) (d : mu1 p ∣ Y) : ∃ S : Z.B0 p, iB _ (φA (xi0 p)) ^ n * (S - (mφ p ℤ_[p]).B S) = iB _ (φA Y) ∧
    ∀ g ∈ commutator (Γ p), σA g Y = Y → (mσ ℤ_[p] g).B S = S := by
  have t : Associated (tB p ℤ_[p]) (iB ℤ_[p] (PadicHodge.mu p)) := t_mu
  have u : IsUnit (iB ℤ_[p] (φA (xi0 p))) := by
    have a := t.map (mφ p ℤ_[p]).B
    rw [t_phi, frobenius_iB, mu_eq, map_mul, map_mul, frobenius_mu1] at a
    obtain ⟨c, e⟩ := ((t.mul_right _).trans a.symm).dvd
    exact isUnit_of_dvd_unit ⟨c, sub_eq_zero.1 (eq_zero_of_t_mul_eq_zero₂ coef_padicInt₂ _ (by linear_combination e))⟩ (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p]))
  obtain ⟨x, e⟩ := (u.pow n).mul_left_dvd.2 (t.dvd.trans (map_dvd (iB ℤ_[p]) (frobenius_mu1 (p := p) ▸ map_dvd φA d)))
  obtain ⟨X, rfl, un⟩ := solve_max x
  refine ⟨tB p _ * X, by rw [e, map_mul, t_phi]; ring, fun g hg f => ?_⟩
  have ft : (mσ ℤ_[p] g).B (tB p _) = tB p _ := by
    rw [tB, Mor.B_alg, Mor.M_cM _ (good_σ g), tC]
    exact congrArg _ (congrArg _ ((galois_logTeichmuller g untilt_epsilonRoot_pow_eq_one_and_ne_one.1).trans (by rw [map_pow, commutator_fix_ep hg])))
  have e' := congrArg (mσ ℤ_[p] g).B e
  simp only [map_mul, map_pow, map_sub, map_natCast, galois_iB, σA_φA, f, commutator_fix_xi0 hg, ft, σB_φB] at e'
  rw [map_mul, ft, un ((mσ ℤ_[p] g).B X) (sub_eq_zero.1 (eq_zero_of_t_mul_eq_zero₂ coef_padicInt₂ _ ((u.pow n).mul_left_cancel (by linear_combination e - e'))))]

theorem exists_num {b : BmaxInvertT p ℤ_[p]} (h : Z.φT b = b) :
    ∃ (j : ℕ) (X : Z.B0 p), bT p _ X = b * bT p _ (tB p _) ^ j ∧ (mφ p ℤ_[p]).B X = p ^ j * X := by
  obtain ⟨j, X, (e : b * bT p _ (tB p _) ^ j = bT p _ X)⟩ := IsLocalization.Away.surj (tB p ℤ_[p]) b
  refine ⟨j, X, e.symm, bT_injective coef_padicInt₂ ?_⟩
  rw [← Z.φT_b, map_mul, ← e]
  simp only [map_mul, map_pow, h, Z.φT_b, t_phi]; ring

theorem exists_max : ∃ κ : BmaxInvertT p ℤ_[p] →ₐ[ℤ_[p]] BdR p, (∀ g x, κ (σT _ g x) = σD g (κ x)) ∧ (∀ y, κ (bT p _ y) = dD p (Z.ιp y)) ∧
    ∀ x, x ∈ P.BcrisFrobeniusInvariants p ↔ ∃ b, Z.φT b = b ∧ κ b = x := by
  refine ⟨_, PeriodModulesAndTowers.PeriodRingRegularity.ex_κM.choose_spec.2.1, PeriodModulesAndTowers.PeriodRingRegularity.ex_κM.choose_spec.2.2, fun x => P.Cris.mem_bcrisFrobeniusInvariants_iff.trans
    ⟨fun ⟨b, f, e⟩ => ⟨βT _ b, by rw [← Z.βT_φ, f], e⟩, fun ⟨b, f, e⟩ => ?_⟩⟩
  suffices ∃ c, βT ℤ_[p] c = b by
    obtain ⟨c, rfl⟩ := this; exact ⟨c, PeriodModulesAndTowers.PeriodRingRegularity.βT_inj (by rw [Z.βT_φ, f]), e⟩
  obtain ⟨j, X, x1, x2⟩ := exists_num f
  obtain ⟨v, (hv : iB ℤ_[p] (PadicHodge.mu p) = _)⟩ := (t_mu (p := p) (A := ℤ_[p])).dvd
  obtain ⟨k, z, h⟩ := exists_p_pow_mul_eq_mB (X * v ^ j)
  have m : IsUnit (cB (aC (PadicHodge.mu p))) := IsLocalization.map_units (M := muMon p) (Bcris p)
    ⟨_, _, Submonoid.subset_closure (s := muSet p) ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩, rfl⟩
  have u := ((PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris.pow k).mul (m.pow j)).map φB
  obtain ⟨c, hc⟩ := u.dvd (a := cB (EichlerShimuraIwahori.FrobeniusBmaxToBcris.psM z))
  refine ⟨c, (u.map (βT ℤ_[p])).mul_left_cancel ?_⟩
  rw [← map_mul, ← hc, βT_c, EichlerShimuraIwahori.FrobeniusBmaxToBcris.cM_ps, ← Mor.B_alg, ← Z.φT_b, Z.βT_φ, ← f, ← map_mul]
  congr 1
  refine (congrArg _ h.symm).trans ?_
  simp only [map_mul, map_pow, map_natCast, PeriodModulesAndTowers.PeriodRingRegularity.βT_a, hv, x1]; ring

theorem const_of_plus {x} (h : x ∈ P.BcrisFrobeniusInvariants p) (k : x ∈ P.Bplus p) : ∃ (c : ℕ) (a : ℤ_[p]), (p : ℤ_[p]) ^ c • x = a • 1 := by
  obtain ⟨κ, -, k2, k3⟩ := exists_max (p := p)
  obtain ⟨b, f, rfl⟩ := (k3 x).1 h
  obtain ⟨u, (hu : dD p u = _)⟩ := k
  obtain ⟨j, X, x1, x2⟩ := exists_num f
  have e : Z.ιp X = u * Z.ιp (tB p _) ^ j := dD_injective (by simp only [map_mul, map_pow, ← k2, x1, hu])
  obtain ⟨a, c, e⟩ := fs2 coef_padicInt₂ j X x2 (by
    rw [← Z.jD_iota_eq_io, e, map_mul, map_pow, Z.jD_iota_eq_io]; exact (pow_dvd_pow_of_dvd (associated_io_tB_xiD coef_padicInt₂).symm.dvd j).mul_left _)
  refine ⟨c, a, ?_⟩
  rw [← map_one κ, ← map_smul, ← map_smul]
  refine congrArg κ ((tT_unit.pow j).mul_left_cancel ?_)
  have z : bT p _ (rB p _ (aR p ℤ_[p] a)) = algebraMap _ _ a :=
    congrArg (fun x : ℤ_[p] ⊗[ℤ_[p]] Ainf p => bT p _ (rB p _ (algebraMap _ (AinfWithCoefficients p ℤ_[p]) x))) (Algebra.TensorProduct.algebraMap_apply' a)
  have e := congrArg (bT p _) e
  simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, z, x1] at e ⊢
  linear_combination e

theorem exists_of_dvd (n : ℕ) (d : mu1 p ∣ Y) : ∃ b ∈ P.BcrisFrobeniusInvariants p, ∃ u, dD p (aD p (xi0 p)) ^ n * (b - dD p u) = dD p (aD p Y) ∧
    ∀ g ∈ commutator (Γ p), σA g Y = Y → ∃ c : ℤ_[p], σD g b = b + c • 1 ∧ kap g (xi0 p ^ n) (ofA Y) = c • 1 := by
  obtain ⟨κ, k1, k2, k3⟩ := exists_max (p := p)
  obtain ⟨V, e⟩ := solve (xi0 p ^ n) (mu1 p ^ n * Y)
  obtain ⟨S, s1, s2⟩ := exists_sum n d
  obtain ⟨a, ha⟩ : ∃ a : Ainf p →+* BmaxInvertT p ℤ_[p], ∀ x, bT p _ (iB _ x) = a x := ⟨(bT p _).comp (iB _), fun _ => rfl⟩
  have aφ : ∀ x, Z.φT (a x) = a (φA x) := fun x => by rw [← ha, Z.φT_b, frobenius_iB, ha]
  have aκ : ∀ x, κ (a x) = dD p (aD p x) := fun x => by rw [← ha, k2, RingHom.comp_apply, Z.ιp_i]
  have u : IsUnit (a (PadicHodge.mu p)) := ha _ ▸ (t_mu.map (bT p ℤ_[p])).isUnit tT_unit
  rw [mu_eq, map_mul, IsUnit.mul_iff] at u
  obtain ⟨w, w1, (w2 : _ * (Z.φT w - w) = _)⟩ := exists_w a Z.φT.toRingHom aφ u.1 e
  obtain ⟨v, hv⟩ := ((show IsUnit (aD p (mu1 p)) from (G.D_unit _).2 (by
    simpa [thetaBdR_ainfToBdRPlus, mu1, sub_eq_zero, PadicHodge.θ] using (untilt_epsilonRoot_pow_eq_one_and_ne_one (p := p)).2)).pow n).dvd (a := aD p V)
  have u1 := (u.1.map κ).pow n
  have u2 := (u.2.map κ).pow n
  have x1 := congrArg κ w1
  have x2 := congrArg κ w2
  simp only [map_mul, map_pow, map_sub, aκ] at x1 x2 u1 u2
  refine ⟨κ (Z.φT w + bT p _ S), (k3 _).2 ⟨_, ((u.2.map Z.φT).pow n).mul_left_cancel ?_, rfl⟩, v + Z.ιp S, ?_, fun g hg f => ?_⟩
  · have y1 := congrArg Z.φT w2
    have y2 := congrArg (bT p _) s1
    simp only [map_mul, map_pow, map_sub, map_add, aφ, ha, Z.φT_b] at y1 y2 ⊢
    linear_combination y1 - y2
  · rw [hv, map_mul, map_pow] at x1
    rw [map_add, map_add, k2, u1.mul_left_cancel x1, ← x2]; ring
  · obtain ⟨c, c1, c2⟩ := exists_const e hg f
    have y1 := congrArg (σD g) x1
    have y2 := congrArg (σD g) x2
    refine ⟨c, (u1.mul u2).mul_left_cancel ?_, c2⟩
    rw [show c • (1 : BdR p) = dD p (aD p (algebraMap _ _ c)) from (Algebra.algebraMap_eq_smul_one c).symm]
    simp only [map_mul, map_pow, map_sub, map_add, k2, sD_d, galois_ainfToBdRPlus, c1, f, commutator_fix_mu1 hg, commutator_fix_xi0 hg, ← Z.ιp_σ, s2 g hg f] at y1 y2 ⊢
    linear_combination dD p (aD p (mu1 p)) ^ n * (y2 - x2) - dD p (aD p (xi0 p)) ^ n * (y1 - x1)

theorem exists_artinSchreier_blochKato_element (n : ℕ) (y : Ainf p) : ∃ b ∈ P.BcrisFrobeniusInvariants p, ∃ u, dD p (aD p (xi0 p ^ n)) * (b - dD p u) = dD p (aD p (p ^ n • y)) ∧
    ∀ g ∈ commutator (Γ p), σA g y = y → ∃ c : ℤ_[p], σD g b = b + c • 1 ∧ kap g (xi0 p ^ n) (ofA (p ^ n • y)) = c • 1 := by
  have d : mu1 p ∣ xi0 p - p := by
    simpa [xi0, mu1] using Finset.dvd_sum (s := .range p) fun i _ => sub_one_dvd_pow_sub_one (tm (ep p)) i
  obtain ⟨b, m, u, e, h⟩ := exists_of_dvd (Y := p ^ n • y - xi0 p ^ n * y) n (by
    simpa [sub_mul] using ((dvd_sub_comm.1 d).trans (sub_dvd_pow_sub_pow _ _ n)).mul_right y)
  refine ⟨b, m, u - aD p y, ?_, fun g hg f => ?_⟩
  · simp only [map_mul, map_pow, map_sub] at e ⊢; linear_combination e
  · have k := kap_cancel (g := g) (d := xi0 p ^ n) (d' := 1) (y := ofA y)
      ((map_pow WittVector.constantCoeff (xi0 p) n).trans_ne (pow_ne_zero _ xi0_coeff_zero_ne_zero))
    rw [mul_one, kap_one (y := ofA y) hg (congrArg ofA f)] at k
    have := h g hg (by rw [map_sub, map_nsmul, map_mul, map_pow, f, commutator_fix_xi0 hg])
    rwa [map_sub, map_sub, map_mul, k, sub_zero] at this

end ArtinSoluble.C.Rec.Leg.BlochKato
