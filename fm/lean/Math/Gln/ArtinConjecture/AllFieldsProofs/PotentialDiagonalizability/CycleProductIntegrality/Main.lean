import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.ValueAtZeroDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinAllFieldsProofs.CycleProductIntegrality
open PadicHodge PadicHodge.O LocalCoefficients.Gal ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem res_fix (B : Base p) (i : ℕ)
    (H : ∀ b : Qp p, b ∈ B.𝒦 → ‖b‖ ≤ 1 → ‖b ^ p ^ i - b‖ < 1)
    (z : Fl p) (hz : IsFrobeniusPeriodic z) (hg : ∀ g ∈ B.𝒦.fixingSubgroup, σF g z = z) : z ^ p ^ i = z := by
  obtain ⟨m, m0, hm⟩ := hz
  have hq : 1 < p ^ m := Nat.one_lt_pow m0.ne' (Fact.out : p.Prime).one_lt
  have hc : ((z.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) ^ p ^ m = z.untilt := by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hm]
  obtain ⟨b, hb⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (z.untilt : ℂ_[p])) ⟨Polynomial.X ^ (p ^ m) - Polynomial.X,
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hq), by simp [hc]⟩
  have hK : b ∈ B.𝒦 := by
    have : IsGalois ℚ_[p] (Qp p) := IsAlgClosure.isGalois _ _
    rw [← InfiniteGalois.fixedField_fixingSubgroup B.𝒦]
    intro g
    refine coe_inj ?_
    show ((g.1 b : Qp p) : ℂ_[p]) = b
    rw [← σC_coe, hb]
    have := congrArg (fun x : Fl p => (x.untilt : ℂ_[p])) (hg g.1 g.2)
    simp only [untilt_σF] at this
    exact this
  have hn : ‖b‖ ≤ 1 := by
    rw [← PadicComplex.norm_extends, hb]
    exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 z.untilt.2
  have h := H b hK hn
  refine IsFrobeniusPeriodic.eq ⟨m, m0, by rw [← pow_mul, mul_comm, pow_mul, hm]⟩ ⟨m, m0, hm⟩ ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_)
  rw [map_pow, SubmonoidClass.coe_pow, ← hb, PadicComplex.coe_eq, ← map_pow, ← map_sub,
    ← PadicComplex.coe_eq, PadicComplex.norm_extends]
  exact h

theorem tensorAinfValueAtZero_eq {E : PadicCoeffField p} (r : IntegersTensorAinf E) : ThetaMeasures.Left.tensorAinfValueAtZero E r = coeffTensorMap (OE E) (piA p) r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => rfl

theorem tensorAinfFrobenius_eq {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (r : IntegersTensorAinf E) : ThetaMeasures.Left.tensorAinfFrobenius E r = Fr 1 r := by
  rw [Fr_one]
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => rfl

theorem fr_val (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (i : ℕ)
    (H : ∀ b : Qp p, b ∈ B.𝒦 → ‖b‖ ≤ 1 → ‖b ^ p ^ i - b‖ < 1) {u : Fl p} (hu : nF u < 1)
    {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule B.𝒦 E u) :
    Fr i (ThetaMeasures.Left.tensorAinfValueAtZero E r) = ThetaMeasures.Left.tensorAinfValueAtZero E r := by
  rw [tensorAinfValueAtZero_eq]
  induction hr using Submodule.span_induction with
  | zero => simp
  | add x y _ _ a b => simp only [map_add, a, b]
  | smul a x _ h =>
    rw [Algebra.smul_def, map_mul, map_mul, h, AlgHom.commutes]
    exact congrArg (· * _) (coefficientFrobeniusPow_al i a)
  | mem y hy =>
    obtain ⟨x, ⟨a, ha, hN⟩, rfl⟩ := hy
    obtain ⟨c, hc⟩ := hN 1
    rw [Finset.sum_range_one, pow_zero, mul_one, pow_one] at hc
    have e0 : piA p x = piA p (a 0) := by
      rw [← sub_eq_zero, ← map_sub, hc, map_mul, O.ainfProj_teichmuller, pi0_small.2 hu, tm, WittVector.teichmuller_zero, zero_mul]
    have e1 : piA p (a 0) = a 0 := WittVector.ext fun k => by
      obtain ⟨⟨m, m0, hm⟩, -⟩ := ha 0 k
      exact residueProj_eq_self ⟨m, m0, hm⟩
    have e2 : (φA ^ i) (a 0) = a 0 := WittVector.ext fun k => by
      obtain ⟨⟨m, m0, hm⟩, hg⟩ := ha 0 k
      rw [frobenius_pow_coeff]
      exact res_fix B i H _ ⟨m, m0, hm⟩ hg
    show Fr i (coeffTensorMap (OE E) (piA p) ((1 : OE E) ⊗ₜ x)) = coeffTensorMap (OE E) (piA p) ((1 : OE E) ⊗ₜ x)
    rw [coeffTensorMap_tmul, e0, e1, Fr_tmul, e2]

theorem root_range {k F : Type} [Field k] [Finite k] [CommRing F] [IsDomain F] {q : ℕ} (q1 : 1 < q)
    (hc : Nat.card k = q) (b : k →+* F) {z : F} (hz : z ^ q = z) : ∃ x, b x = z := by
  have := Fintype.ofFinite k
  have nd : (Polynomial.X ^ q - Polynomial.X : Polynomial F).natDegree = q := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using q1)]; simp
  have ne : (Polynomial.X ^ q - Polynomial.X : Polynomial F) ≠ 0 := fun e => by
    rw [e, Polynomial.natDegree_zero] at nd; omega
  by_contra hne
  have sub : insert z (Finset.univ.image b) ⊆
      (Polynomial.X ^ q - Polynomial.X : Polynomial F).roots.toFinset := fun w hw => by
    have : w ^ q = w := by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hz
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
        rw [← hc, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ne]
    simp [this]
  have h2 := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [Finset.card_insert_of_notMem (fun h => hne (by simpa using h)),
    Finset.card_image_of_injective _ b.injective, Finset.card_univ, ← Nat.card_eq_fintype_card, hc,
    nd] at h2
  omega

section comp
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ϖ : OE E} {f : ℕ}
  (hϖ : IsUnif E ϖ) (hc : Nat.card (OE E ⧸ Ideal.span {ϖ}) = p ^ f)
include hϖ hc

theorem pos_f : 0 < f := by
  have := u_max hϖ
  have := k_fin hϖ
  let _ : Field (OE E ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  by_contra h
  rw [Nat.eq_zero_of_not_pos h, pow_zero] at hc
  exact (Finite.one_lt_card (α := OE E ⧸ Ideal.span {ϖ})).ne' hc

theorem Fr_eps (ψ : SpecialFibreComponents E) : Fr f (eps ψ) = eps ψ :=
  idem_eq ((eps_idem ψ).map _) (eps_idem ψ) fun ψ' => by
    rw [red_Fr (J_q hϖ hc ψ'), red_eps]
    split_ifs
    · exact one_pow _
    · exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem psi_surj (ψ : SpecialFibreComponents E) {z : Fl p} (hz : z ^ p ^ f = z) : ∃ a, ψ a = z := by
  have := u_max hϖ
  have := k_fin hϖ
  let _ : Field (OE E ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  obtain ⟨x, hx⟩ := root_range (Nat.one_lt_pow (pos_f hϖ hc).ne' (Fact.out : p.Prime).one_lt) hc
    (Ideal.Quotient.lift _ ψ.toRingHom fun a ha => J_small ψ ((u_dvd hϖ a).1 (Ideal.mem_span_singleton.1 ha))) hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨a, hx⟩

theorem descend (ψ : SpecialFibreComponents E) {y : IntegersTensorAinf E} (hy : Fr f y = y) : ∃ a, eps ψ * y = eps ψ * al a := by
  have : IsAdicComplete (Ideal.span {al ϖ}) (IntegersTensorAinf E) := isAdicComplete_span_al hϖ
  have cA : IsAdicComplete (Ideal.span {ϖ}) (OE E) :=
    have := (integers_isCoefficientRing (E := E)).2
    z_complete (u_dvd_p hϖ) (p_dvd_pow hϖ.2.2.1).choose_spec
  have ee := (eps_idem ψ).eq
  refine z_surj ϖ (al ϖ) ((AddMonoidHom.mulLeft (eps ψ)).comp al.toAddMonoidHom)
    (fun x => (congrArg _ (map_mul al ϖ x)).trans (mul_left_comm _ _ _))
    (fun r => eps ψ * r = r ∧ Fr f r = r) ?_ (eps ψ * y)
    ⟨by rw [← mul_assoc, ee], by rw [map_mul, Fr_eps hϖ hc, hy]⟩
  rintro s ⟨h1, h2⟩
  have hz : red ψ s ^ p ^ f = red ψ s := by rw [← red_Fr (J_q hϖ hc ψ), h2]
  obtain ⟨a, ha⟩ := psi_surj hϖ hc ψ hz
  obtain ⟨s0, hs0⟩ := (red_ker' hϖ (s - eps ψ * al a)).1 fun ψ' => by
    rw [← h1, map_sub, map_mul, map_mul, red_eps]
    split_ifs with e
    · subst e
      rw [one_mul, one_mul, show red ψ' (al a) = ψ' a from red_aT _ _, ha, sub_self]
    · simp
  rw [algebraMap_eq_al] at hs0
  have e1 : s - eps ψ * al a = al ϖ * (eps ψ * s0) := by
    rw [mul_left_comm, ← hs0, mul_sub, h1, ← mul_assoc, ee]
  refine ⟨a, eps ψ * s0, ⟨by rw [← mul_assoc, ee], ?_⟩, sub_eq_iff_eq_add'.1 e1⟩
  refine sub_eq_zero.1 (eq_zero_of_al_mul_eq_zero hϖ _ ?_)
  have := congrArg (Fr f) e1
  rw [map_sub, map_mul, map_mul (Fr f) (al ϖ), h2, Fr_eps hϖ hc, coefficientFrobeniusPow_al, coefficientFrobeniusPow_al, e1] at this
  rw [mul_sub, sub_eq_zero, this]

theorem glob (ψ : SpecialFibreComponents E) {d : IntegersTensorAinf E} (h1 : Fr 1 d = d) (h2 : eps ψ * d = 0) : d = 0 := by
  have := Fintype.ofFinite (SpecialFibreComponents E)
  have it : ∀ i, Fr i d = d := fun i => by
    induction i with
    | zero => exact Fr_zero d
    | succ i ih => rw [Fr_add, h1, ih]
  have z : ∀ ψ', eps ψ' * d = 0 := fun ψ' => by
    obtain ⟨i, hi, -⟩ := orbit hϖ hc ψ ψ'
    have e : Fr i.1 (eps ψ) = eps ψ' := idem_eq ((eps_idem ψ).map _) (eps_idem ψ') fun w => by
      rw [red_Fr_e, red_eps]
      have : (∀ a, w a = ψ a ^ p ^ i.1) ↔ w = ψ' :=
        ⟨fun h => AlgHom.ext fun a => (h a).trans (hi a).symm, fun h => h ▸ hi⟩
      simp only [this]
    have := congrArg (Fr i.1) h2
    rwa [map_mul, map_zero, e, it] at this
  refine (unit_of_red (∑ w, eps w) fun w => ?_).mul_right_eq_zero.1 (by rw [Finset.sum_mul, Finset.sum_eq_zero fun w _ => z w])
  simp [red_eps]

end comp

section cyc
variable {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (φ : R →+* R)

theorem cyc_succ' (k : ℕ) : ThetaMeasures.Left.cyc M φ (k + 1) = ThetaMeasures.Left.cyc M φ k * M.map (φ ^ k : R →+* R) := by
  induction k with
  | zero => simp [ThetaMeasures.Left.cyc]
  | succ k ih =>
    rw [ThetaMeasures.Left.cyc, ih, Matrix.map_mul, ← mul_assoc, ← ih, Matrix.map_map, ← RingHom.coe_comp, pow_succ', ThetaMeasures.Left.cyc]
    rfl

theorem charpoly_fix {m : ℕ} (h : M.map (φ ^ (m + 1) : R →+* R) = M) :
    (ThetaMeasures.Left.cyc M φ (m + 1)).charpoly.map φ = (ThetaMeasures.Left.cyc M φ (m + 1)).charpoly := by
  rw [← Matrix.charpoly_map]
  conv_lhs => rw [cyc_succ', Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp,
    show φ.comp (φ ^ m) = φ ^ (m + 1) from (pow_succ' φ m).symm, h, Matrix.charpoly_mul_comm]
  rfl

theorem cyc_fix (g : R →+* R) (hg : ∀ x, g (φ x) = φ (g x)) (h : M.map g = M) (k : ℕ) :
    (ThetaMeasures.Left.cyc M φ k).map g = ThetaMeasures.Left.cyc M φ k := by
  induction k with
  | zero => simp [ThetaMeasures.Left.cyc]
  | succ k ih =>
    rw [ThetaMeasures.Left.cyc, Matrix.map_mul, h, Matrix.map_map, show (g ∘ φ) = (φ ∘ g) from funext hg, ← Matrix.map_map, ih]
end cyc

theorem tensorAinfFrobenius_pow {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (i : ℕ) (r : IntegersTensorAinf E) :
    (ThetaMeasures.Left.tensorAinfFrobenius E ^ i : IntegersTensorAinf E →+* IntegersTensorAinf E) r = Fr i r := by
  induction i with
  | zero => rw [pow_zero, Fr_zero]; rfl
  | succ i ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, tensorAinfFrobenius_eq, ← Fr_add, add_comm]

theorem mat_fix (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData B.𝒦 E) {n N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hm : ∀ j a b, (h j).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) (i : ℕ)
    (H : ∀ b : Qp p, b ∈ B.𝒦 → ‖b‖ ≤ 1 → ‖b ^ p ^ i - b‖ < 1) :
    ((X.mat st h).map (ThetaMeasures.Left.tensorAinfValueAtZero E)).map (Fr i) = (X.mat st h).map (ThetaMeasures.Left.tensorAinfValueAtZero E) := by
  let g : IntegersTensorAinf E →+* IntegersTensorAinf E := (Fr i).comp (ThetaMeasures.Left.tensorAinfValueAtZero E).toRingHom
  let v : IntegersTensorAinf E →+* IntegersTensorAinf E := (ThetaMeasures.Left.tensorAinfValueAtZero E).toRingHom
  have e : ∀ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u, g r = v r := fun r hr => fr_val B i H X.u1 hr
  have e1 : ∀ j, g.mapMatrix (h j).val = v.mapMatrix (h j).val := fun j =>
    Matrix.ext fun a b => e _ (hm j a b)
  have e2 : ∀ j, g.mapMatrix (Dm n (X.ξ (st j).1) (st j).2) = v.mapMatrix (Dm n (X.ξ (st j).1) (st j).2) :=
    fun j => Matrix.ext fun a b => by
      show g (Dm n (X.ξ (st j).1) (st j).2 a b) = v (Dm n (X.ξ (st j).1) (st j).2 a b)
      rw [Dm, Matrix.diagonal_apply]
      split_ifs
      · exact e _ (X.ξS _)
      · rw [map_one, map_one]
      · rw [map_zero, map_zero]
  show ((X.mat st h).map v).map (Fr i) = (X.mat st h).map v
  rw [Matrix.map_map]
  show g.mapMatrix (X.mat st h) = v.mapMatrix (X.mat st h)
  simp only [DistinguishedElementData.mat, tup, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, e1, e2]

theorem comp_main (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E)
    (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) {n N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hm : ∀ j a b, (h j).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u)
    (f : ℕ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (ψ : SpecialFibreComponents E) (e : IntegersTensorAinf E) (he : IsIdempotentElem e)
    (he1 : PadicHodge.red ψ e = 1) (he0 : ∀ ψ', ψ' ≠ ψ → PadicHodge.red ψ' e = 0) :
    ∃ At : Matrix (Fin n) (Fin n) (OE E),
      e • ThetaMeasures.Left.cyc ((X.mat st h).map (ThetaMeasures.Left.tensorAinfValueAtZero E)) (ThetaMeasures.Left.tensorAinfFrobenius E) f = e • At.map (algebraMap (OE E) (IntegersTensorAinf E)) ∧
      (ThetaMeasures.Left.cyc ((X.mat st h).map (ThetaMeasures.Left.tensorAinfValueAtZero E)) (ThetaMeasures.Left.tensorAinfFrobenius E) f).charpoly =
        (At.map (algebraMap (OE E) (IntegersTensorAinf E))).charpoly := by
  obtain rfl : e = eps ψ := idem_eq he (eps_idem ψ) fun ψ' => by
    rw [red_eps]
    split_ifs with h'
    · rw [h', he1]
    · exact he0 ψ' h'
  have hϖ := hE.unif
  have := u_max hϖ
  have := k_fin hϖ
  let _ : Field (OE E ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  have := Fintype.ofFinite (OE E ⧸ Ideal.span {ϖ})
  have : CharP (OE E ⧸ Ideal.span {ϖ}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {ϖ})), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact u_dvd_p hϖ)
  obtain ⟨f0, -, hf0⟩ := FiniteField.card (OE E ⧸ Ideal.span {ϖ}) p
  have hc : Nat.card (OE E ⧸ Ideal.span {ϖ}) = p ^ (f0 : ℕ) := Nat.card_eq_fintype_card.trans hf0
  have H0 : ∀ b : Qp p, b ∈ B.𝒦 → ‖b‖ ≤ 1 → ‖b ^ p ^ (f0 : ℕ) - b‖ < 1 := fun b hb hn => by
    have hbE : b ∈ E := hE.split B.𝒦.val ⟨b, hb⟩
    have := FiniteField.pow_card (Ideal.Quotient.mk (Ideal.span {ϖ}) ⟨b, hbE, hn⟩)
    rw [hf0, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton, u_dvd hϖ] at this
    simpa using this
  have H1 : ∀ b : Qp p, b ∈ B.𝒦 → ‖b‖ ≤ 1 → ‖b ^ p ^ f - b‖ < 1 := fun b hb hn =>
    hf.2 b (fun g hg => hg ⟨b, hb⟩) hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.1.ne'
  set M := (X.mat st h).map (ThetaMeasures.Left.tensorAinfValueAtZero E)
  set P := ThetaMeasures.Left.cyc M (ThetaMeasures.Left.tensorAinfFrobenius E) (m + 1) with hP
  have hP0 : P.map (Fr f0) = P := cyc_fix M _ _ (fun x => by
    rw [tensorAinfFrobenius_eq, tensorAinfFrobenius_eq, ← Fr_add, ← Fr_add, add_comm]) (mat_fix B X st h hm _ H0) _
  choose a ha using fun i j => descend hϖ hc ψ (congrFun (congrFun hP0 i) j)
  refine ⟨Matrix.of a, Matrix.ext fun i j => ha i j, ?_⟩
  let A : Matrix (Fin n) (Fin n) (IntegersTensorAinf E) := (Matrix.of a).map (algebraMap (OE E) (IntegersTensorAinf E))
  show P.charpoly = A.charpoly
  have hfix : P.charpoly.map (ThetaMeasures.Left.tensorAinfFrobenius E) = P.charpoly := charpoly_fix M _ (by
    conv_rhs => rw [show M = M.map (Fr (m + 1)) from (mat_fix B X st h hm _ H1).symm]
    exact Matrix.ext fun i j => tensorAinfFrobenius_pow (m + 1) (M i j))
  let q := Ideal.Quotient.mk (Ideal.span {1 - eps ψ} : Ideal (IntegersTensorAinf E))
  have qe : q (eps ψ) = 1 := by
    rw [← map_one q]; exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (by
      simpa using Ideal.mem_span_singleton_self (1 - eps ψ))).symm
  have qA : P.map q = A.map q := Matrix.ext fun i j => by
    have := congrArg q (ha i j)
    rwa [map_mul, map_mul, qe, one_mul, one_mul] at this
  ext k
  refine sub_eq_zero.1 (glob hϖ hc ψ ?_ ?_)
  · rw [map_sub, ← tensorAinfFrobenius_eq, ← tensorAinfFrobenius_eq, ← Polynomial.coeff_map, hfix,
      show A.charpoly = (Matrix.of a).charpoly.map (algebraMap (OE E) (IntegersTensorAinf E)) from Matrix.charpoly_map _ _,
      Polynomial.coeff_map, tensorAinfFrobenius_eq]
    exact congrArg _ (coefficientFrobeniusPow_al 1 _)
  · have : q (P.charpoly.coeff k) = q (A.charpoly.coeff k) := by
      rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map]
      exact congrArg (fun Q : Matrix _ _ _ => Q.charpoly.coeff k) qA
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 this)
    rw [hc', ← mul_assoc, mul_sub, mul_one, (eps_idem ψ).eq, sub_self, zero_mul]

end ArtinAllFieldsProofs.CycleProductIntegrality
