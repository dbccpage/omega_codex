import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.FrobeniusOccurrence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Matrix Polynomial
open Polynomial PadicHodge
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineTwistRestriction
open ThetaMeasures.CrystallinePath ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

theorem q_fac : ∃ q : ℕ, p ^ 2 = q + 1 ∧ 0 < q ∧ p ^ 2 - 1 = q ∧ ¬ p ∣ q ∧ p - 1 < q := by
  have hp := (Fact.out : p.Prime)
  have h2 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.one_lt
  refine ⟨p ^ 2 - 1, by omega, by omega, rfl, fun h => ?_, ?_⟩
  · have h3 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
    have h4 : p ∣ 1 := by
      have := Nat.dvd_sub h3 h
      rwa [show p ^ 2 - (p ^ 2 - 1) = 1 by omega] at this
    exact hp.not_dvd_one h4
  · have : p < p ^ 2 := lt_self_pow₀ hp.one_lt (by norm_num)
    have := hp.one_lt
    omega

theorem tilt_eq_of_pow_sq_eq_of_untilt_eq {x y : Fl p} (hx : x ^ p ^ 2 = x) (hy : y ^ p ^ 2 = y) (h : x.untilt = y.untilt) : x = y := by
  by_contra hne
  have hu : IsUnit (x - y) :=
    PeriodModule.TeichmullerIterateVanishing.isUnit_of_residueClosure_ne_zero ⟨2, by norm_num, by rw [sub_pow_char_pow, hx, hy]⟩ (sub_ne_zero.2 hne)
  have h0 : PreTilt.coeff 0 (x - y) = 0 := by
    rw [map_sub, ← PreTilt.mk_untilt_eq_coeff_zero, ← PreTilt.mk_untilt_eq_coeff_zero, h, sub_self]
  exact not_isUnit_zero (h0 ▸ hu.map (PreTilt.coeff 0))

theorem ex_zeta : ∃ (z : PadicAlgCl p) (ζ : Fl p), IsPrimitiveRoot z (p ^ 2 - 1) ∧ IsPrimitiveRoot ζ (p ^ 2 - 1) ∧
    ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = (z : ℂ_[p]) ∧ z ∈ K0 p ∧ ‖z‖ = 1 := by
  obtain ⟨q, hq, q0, eq, -, -⟩ := q_fac (p := p)
  obtain ⟨N, ζ₀, hN, N0, hζ₀, -⟩ := TotallyRealModularity.FontaineLaffaille.e.ex_root (p := p) (n := 2) (by norm_num)
  have e : N = q := by omega
  subst e
  rw [eq]
  have : NeZero N := ⟨N0.ne'⟩
  have : NeZero (N : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 N0.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic N (PadicAlgCl p))
    (degree_cyclotomic_pos N _ N0).ne'
  rw [isRoot_cyclotomic_iff] at hz
  have hc : IsPrimitiveRoot ((ζ₀.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) N := by
    refine ⟨by rw [← SubmonoidClass.coe_pow, ← map_pow, hζ₀.pow_eq_one, map_one]; rfl, fun l hl => ?_⟩
    apply hζ₀.dvd_of_pow_eq_one
    have h1 : ζ₀ ^ p ^ 2 = ζ₀ := by rw [hq, pow_succ, hζ₀.pow_eq_one, one_mul]
    refine tilt_eq_of_pow_sq_eq_of_untilt_eq (by rw [← pow_mul, mul_comm, pow_mul, h1]) (one_pow _) ?_
    rw [map_pow, map_one]
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow, hl]; rfl)
  obtain ⟨j, -, hj⟩ := hc.eq_pow_of_pow_eq_one (ξ := ((z : PadicAlgCl p) : ℂ_[p]))
    (by show (algebraMap (PadicAlgCl p) ℂ_[p] z) ^ N = 1; rw [← map_pow, hz.pow_eq_one, map_one])
  refine ⟨z, ζ₀ ^ j, hz, ?_, ?_, IntermediateField.subset_adjoin _ _ ?_, ?_⟩
  · refine ⟨by rw [← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one, one_pow], fun l hl => hz.dvd_of_pow_eq_one l ?_⟩
    have := congrArg (fun x : Fl p => ((x.untilt : PadicComplexIntegers₃ p) : ℂ_[p])) hl
    simp only [map_pow, map_one, SubmonoidClass.coe_pow, hj] at this
    exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective (by rw [map_pow, map_one]; exact this)
  · rw [map_pow, SubmonoidClass.coe_pow, hj]
  · show z ^ (p ^ 2 - 1) = 1
    rw [eq]; exact hz.pow_eq_one
  · exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) N0.ne').1 (by rw [← norm_pow, hz.pow_eq_one, norm_one])

theorem σA_tm' (g : Γ p) (x : Fl p) : σA g (tm x) = tm (σF g x) := WittVector.map_teichmuller _ _ _

variable {E : PField p} {e₀ e₁ : AinfWithCoefficients p (OE E)} {g : Γ p}

theorem sigma_e (hE : IsTotallyRamifiedCoefficientField₂ E) (he : IsEmbeddingIdempotentPair E e₀ e₁) (hg : ∀ x ∈ K0 p, g x = x) :
    (mσ (OE E) g).R e₀ = e₀ ∧ (mσ (OE E) g).R e₁ = e₁ := by
  obtain ⟨z, ζ, hz, hζ, hu, hzK, hz1⟩ := ex_zeta (p := p)
  obtain ⟨q, hq, q0, eq, -, hlt⟩ := q_fac (p := p)
  rw [eq] at hz hζ
  let zO : OE E := ⟨z, hE.2.1 hzK, hz1.le⟩
  set σ := (mσ (OE E) g).R with hσ
  have s : aR p _ zO * e₀ = iR p _ (tm ζ) * e₀ :=
    he.s0 zO ζ (by rw [eq]; exact hz.pow_eq_one) (by rw [eq]; exact hζ.pow_eq_one) hu
  have hfix : σF g ζ = ζ := by
    have h1 : ζ ^ p ^ 2 = ζ := by rw [hq, pow_succ, hζ.pow_eq_one, one_mul]
    refine tilt_eq_of_pow_sq_eq_of_untilt_eq (by rw [← map_pow, h1]) h1 (Subtype.ext ?_)
    rw [untilt_σF]
    show σC g ((ζ.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = ((ζ.untilt : PadicComplexIntegers₃ p) : ℂ_[p])
    rw [hu, σC_coe, hg z hzK]
  have sσ : aR p _ zO * σ e₀ = iR p _ (tm ζ) * σ e₀ := by
    have := congrArg σ s
    rwa [map_mul, map_mul, Mor.morphism_map_coeff, Mor.morphism_map_ainf, show (mσ (OE E) g).f (tm ζ) = σA g (tm ζ) from rfl, σA_tm', hfix] at this
  have s1 : aR p _ zO * e₁ = iR p _ (tm (ζ ^ p)) * e₁ := by
    have := congrArg (mφ p (OE E)).R s
    rwa [map_mul, map_mul, Mor.morphism_map_coeff, Mor.morphism_map_ainf, he.phi, show (mφ p (OE E)).f (tm ζ) = φA (tm ζ) from rfl, frobenius_teichmuller_ainf₂] at this
  have hu : IsUnit (iR p (OE E) (tm ζ - tm (ζ ^ p))) := by
    have h1 : ζ ^ p ^ 2 = ζ := by rw [hq, pow_succ, hζ.pow_eq_one, one_mul]
    refine (PeriodModule.TeichmullerIterateVanishing.unit_diff ⟨2, by norm_num, h1⟩
      ⟨2, by norm_num, by rw [← pow_mul, mul_comm, pow_mul, h1]⟩ fun e => ?_).map _
    have h2 : ζ * ζ ^ (p - 1) = ζ * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, mul_one, ← e]
    exact hζ.pow_ne_one_of_pos_of_lt (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne' hlt
      (mul_left_cancel₀ (hζ.ne_zero q0.ne') h2)
  have z0 : ∀ f, aR p _ zO * f = iR p _ (tm ζ) * f → f * e₁ = 0 := fun f hf => by
    refine hu.mul_right_eq_zero.1 ?_
    rw [map_sub]
    linear_combination e₁ * (-hf) + f * s1
  have f1 : σ e₀ * e₁ = 0 := z0 _ sσ
  have hφ : (mφ p (OE E)).R (σ e₀) = σ e₁ := by rw [hσ, ← σR_φR, he.phi]
  have hsum : σ e₀ + σ e₁ = 1 := by rw [← map_add, he.sum, map_one]
  have f2 : e₀ * σ e₁ = 0 := by
    have t : aR p _ zO * σ e₁ = iR p _ (tm (ζ ^ p)) * σ e₁ := by
      have := congrArg (mφ p (OE E)).R sσ
      rwa [map_mul, map_mul, Mor.morphism_map_coeff, Mor.morphism_map_ainf, hφ, show (mφ p (OE E)).f (tm ζ) = φA (tm ζ) from rfl, frobenius_teichmuller_ainf₂] at this
    refine hu.mul_right_eq_zero.1 ?_
    rw [map_sub]
    linear_combination σ e₁ * (-s) + e₀ * t
  have e0 : σ e₀ = e₀ := by linear_combination f1 - f2 + e₀ * hsum - σ e₀ * he.sum
  exact ⟨e0, by linear_combination hsum - he.sum - e0⟩

theorem map_inv_fix {T : Type} [CommRing T] {N : ℕ} (s : T →+* T) (M : Matrix (Fin N) (Fin N) T)
    (h : M.map s = M) : M⁻¹.map s = M⁻¹ := by
  by_cases hu : IsUnit M.det
  · have h1 : M⁻¹.map s * M = 1 := by
      conv_lhs => arg 2; rw [← h]
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M hu, Matrix.map_one s s.map_zero s.map_one]
    exact (Matrix.inv_eq_left_inv h1).symm
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu]; simp

theorem map_prod_fix {T : Type} [CommRing T] {N : ℕ} (s : T →+* T) (L : List (Matrix (Fin N) (Fin N) T))
    (h : ∀ M ∈ L, M.map s = M) : L.prod.map s = L.prod := by
  have e := map_list_prod (RingHom.mapMatrix (m := Fin N) s) L
  simp only [RingHom.mapMatrix_apply] at e
  rw [e]
  conv_rhs => rw [← List.map_id L]
  exact congrArg List.prod (List.map_congr_left fun M hM => h M hM)

theorem idempotentPowerMatrix_map {T : Type} [CommRing T] {N : ℕ} (s : T →+* T) (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) :
    (DiagonalPowerCombination x₀ x₁ y l₀ l₁).map s = DiagonalPowerCombination (s x₀) (s x₁) (s y) l₀ l₁ := by
  ext i j
  by_cases e : i = j <;> simp [DiagonalPowerCombination, e]

theorem mixedCompanionMatrix_map {T : Type} [CommRing T] {N : ℕ} (s : T →+* T) (x₀ x₁ y : T) (a : Fin N → T) (l₀ l₁ : Fin N → ℕ) :
    (MixedCompanionMatrix x₀ x₁ y a l₀ l₁).map s = MixedCompanionMatrix (s x₀) (s x₁) (s y) (fun i => s (a i)) l₀ l₁ := by
  rw [MixedCompanionMatrix, MixedCompanionMatrix, Matrix.map_mul, idempotentPowerMatrix_map]
  congr 1
  ext i j
  by_cases e : i = j <;> simp [CompanionMatrixFirstRow, e, apply_ite s]

theorem phi_pow_comm (g : Γ p) (j : ℕ) (x : BmaxPlusWithCoefficients p (OE E)) :
    (mσ (OE E) g).B (((mφ p (OE E)).B ^ j : BmaxPlusWithCoefficients p (OE E) →+* BmaxPlusWithCoefficients p (OE E)) x) =
      ((mφ p (OE E)).B ^ j : BmaxPlusWithCoefficients p (OE E) →+* BmaxPlusWithCoefficients p (OE E)) ((mσ (OE E) g).B x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, RingHom.comp_apply, σB_φB, ih]

variable {n : ℕ}

theorem frobeniusProductMatrix_map_galois_fixed (h0 : (mσ (OE E) g).R e₀ = e₀) (h1 : (mσ (OE E) g).R e₁ = e₁) (h : Fin (n + 1) → ℤ) (w : ℕ)
    (a : Fin (n + 1) → OE E) (k : ℕ) :
    (XnT E e₀ e₁ h w a k).map (Polynomial.map (mσ (OE E) g).B) = XnT E e₀ e₁ h w a k := by
  set s := (mσ (OE E) g).B with hs
  have b0 : s (rB p _ e₀) = rB p _ e₀ := by rw [hs, Mor.morphism_map_toBmax, h0]
  have b1 : s (rB p _ e₁) = rB p _ e₁ := by rw [hs, Mor.morphism_map_toBmax, h1]
  have ba : ∀ x, s (rB p _ (aR p _ x)) = rB p _ (aR p _ x) := fun x => by rw [hs, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
  have hA : (IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a).map s = IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a := by
    rw [IdempotentGluedFrobeniusMatrix, mixedCompanionMatrix_map]; simp [b0, b1, ba]
  set S : (BmaxPlusWithCoefficients p (OE E))[X] →+* (BmaxPlusWithCoefficients p (OE E))[X] := Polynomial.mapRingHom s with hS
  show (XnT E e₀ e₁ h w a k).map S = _
  rw [XnT, Matrix.map_mul]
  congr 1
  · refine map_prod_fix S _ fun M hM => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    set A₀ := MixedCompanionMatrix (C (rB p _ e₀)) (C (rB p _ e₁)) (C (p : BmaxPlusWithCoefficients p (OE E)) - X)
      (fun i => C (rB p _ (aR p _ (a i)))) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)
    have hA₀ : A₀.map S = A₀ := by
      rw [mixedCompanionMatrix_map]; simp [hS, b0, b1, ba, A₀]
    refine Matrix.ext fun i l => ?_
    have e := congrFun (congrFun hA₀ i) l
    simp only [Matrix.map_apply, hS, coe_mapRingHom] at e ⊢
    conv_rhs => rw [← e]
    simp only [frobeniusPowPolynomial, map_expand, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun x => phi_pow_comm g (j + 1) x
  · refine Matrix.ext fun i l => ?_
    have e := map_inv_fix s _ (map_prod_fix s ((List.range k).map fun j => (IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a).map
      (⇑((mφ p (OE E)).B ^ j : BmaxPlusWithCoefficients p (OE E) →+* BmaxPlusWithCoefficients p (OE E)))) fun M hM => ?_)
    · simp only [Matrix.map_apply, hS, coe_mapRingHom, Polynomial.map_C]
      exact congrArg C (congrFun (congrFun e i) l)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      conv_rhs => rw [← hA]
      exact Matrix.ext fun i l => phi_pow_comm g j _

theorem X'_fix (hA : Coef p (OE E)) (h0 : (mσ (OE E) g).R e₀ = e₀) (h1 : (mσ (OE E) g).R e₁ = e₁)
    (h : Fin (n + 1) → ℤ) (w : ℕ) (a : Fin (n + 1) → OE E) (k : ℕ) (u : PadicAlgCl p) (hu : g u = u)
    (ι : BmaxPlusWithCoefficients p (OE E) →+* BdRPlusWithCoefficients p (OE E)) (hι : ⇑ι = iota p _) :
    ((XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (jD p _ (G.fD p u)))).map (gD (OE E) g) =
      (XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (jD p _ (G.fD p u))) := by
  have hx : gD (OE E) g (jD p _ (G.fD p u)) = jD p _ (G.fD p u) := by
    rw [G.jσ, G.galois_algClosureToBdRPlus, hu]
  have hc : (gD (OE E) g).comp ι = ι.comp (mσ (OE E) g).B := RingHom.ext fun y => by
    rw [RingHom.comp_apply, RingHom.comp_apply, hι, (drs _ hA).iota_σ]
  refine Matrix.ext fun i l => ?_
  simp only [Matrix.map_apply]
  rw [Polynomial.hom_eval₂, hx, hc, ← Polynomial.eval₂_map]
  exact congrArg _ (congrFun (congrFun (frobeniusProductMatrix_map_galois_fixed h0 h1 h w a k) i) l)

theorem even_of_residueDegreeDvd_of_le {𝒦 : PField p} (hK : K0 p ≤ 𝒦) {f : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup f) : Even f := by
  by_contra ho
  obtain ⟨z, -, hz, -, -, hzK, hz1⟩ := ex_zeta (p := p)
  obtain ⟨q, hq, q0, eq, hpq, hlt⟩ := q_fac (p := p)
  rw [eq] at hz
  have h1 : z ^ p ^ 2 = z := by rw [hq, pow_succ, hz.pow_eq_one, one_mul]
  have h2 : ∀ e, z ^ p ^ (2 * e + 1) = z ^ p := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [show 2 * (e + 1) + 1 = 2 + (2 * e + 1) by ring, pow_add, pow_mul, h1, ih]
  obtain ⟨e, rfl⟩ := Nat.not_even_iff_odd.1 ho
  have h3 := hf.2 z (fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg z (hK hzK)) hz1.le
  rw [h2] at h3
  set v := z ^ (p - 1) with hv
  have hzp : z ^ p - z = z * (v - 1) := by
    rw [hv, mul_sub, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, mul_one]
  rw [hzp, norm_mul, hz1, one_mul] at h3
  have v1 : v ≠ 1 := hz.pow_ne_one_of_pos_of_lt (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne' hlt
  have vq : v ^ q = 1 := by rw [hv, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hs : ∑ i ∈ Finset.range q, v ^ i = 0 := by
    have := geom_sum_mul v q
    rw [vq, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 v1)
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_pow, hz1, one_pow]
  have hb : ‖(q : PadicAlgCl p)‖ < 1 := by
    have e : (q : PadicAlgCl p) = -∑ i ∈ Finset.range q, (v ^ i - 1) := by
      rw [Finset.sum_sub_distrib, hs]; simp
    rw [e, norm_neg]
    refine (IsUltrametricDist.exists_norm_finsetSum_le (Finset.range q) fun i => v ^ i - 1).elim fun i hi => ?_
    refine hi.2.trans_lt ?_
    rw [← geom_sum_mul, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) h3
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_pow, hv1, one_pow]
  have : ‖(q : PadicAlgCl p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) q, norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpq
  linarith

end ArtinAllFieldsProofs.CrystallineTwistRestriction
