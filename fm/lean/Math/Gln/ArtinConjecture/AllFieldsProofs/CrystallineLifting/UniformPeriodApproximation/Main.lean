import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniformPeriodApproximation.Spans

open scoped TensorProduct Matrix

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
namespace ArtinAllFieldsProofs.BoundedSuccessiveApproximation
open PadicHodge PadicHodge.Z PadicHodge.G
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB bdRPlusPadicIntAlgebra

abbrev tau (E : ArtinSoluble.L.PField p) (n : ℤ) : E ⊗[ℤ_[p]] BdR p := (1 : E) ⊗ₜ ArtinSoluble.P.DeRhamPeriods₂.tt p n

theorem tau_mul (E : ArtinSoluble.L.PField p) (a c : ℤ) : tau E a * tau E c = tau E (a + c) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← ArtinSoluble.P.DeRhamPeriods₂.tt_add]

theorem tau_zero (E : ArtinSoluble.L.PField p) : tau E 0 = 1 := by
  rw [tau, ArtinSoluble.P.DeRhamPeriods₂.tt_zero]; rfl

theorem tau_cancel (E : ArtinSoluble.L.PField p) (a : ℤ) : tau E (-a) * tau E a = 1 := by
  rw [tau_mul, neg_add_cancel, tau_zero]

theorem map_smul_mat {A A' F : Type} [CommRing A] [CommRing A'] [FunLike F A A'] [RingHomClass F A A'] {n : Type}
    (f : F) (r : A) (M : Matrix n n A) : (r • M).map f = f r • M.map f := by
  ext i l; simp

section Coord
variable (E : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] E] {κ : Type} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℤ_[p] (UnitBallSubalgebra E))

theorem ext_π_pow (k : ℕ) :
    ((lin (p := p)).ext b).π ^ k = algebraMap (B0 p) (B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E) ((p : B0 p) ^ k) :=
  (map_pow _ _ _).symm

theorem coord_φ {x : B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E} {k : ℕ}
    (h : baseChangeAlgHom₂ (lin (p := p)).φA x = algebraMap (B0 p) _ ((p : B0 p) ^ k) * x) (i : κ) :
    (mφ p ℤ_[p]).B (tensorBasisCoord b (B0 p) x i) = (p : B0 p) ^ k * tensorBasisCoord b (B0 p) x i :=
  (tensorCoord_baseChangeAlgHom b _ x i).symm.trans ((congrArg (fun z => tensorBasisCoord b (B0 p) z i) h).trans (coord_algebraMap_mul b _ _ i))

theorem coord_ι {x : B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E} {y : BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E} {k : ℕ}
    (h : baseChangeAlgHom₂ (iA p) x = algebraMap (BdRPlus p) _ (tD p ^ k) * y) (i : κ) :
    PadicHodge.Z.ιp (tensorBasisCoord b (B0 p) x i) = tD p ^ k * tensorBasisCoord b (BdRPlus p) y i :=
  (tensorCoord_baseChangeAlgHom b _ x i).symm.trans ((congrArg (fun z => tensorBasisCoord b (BdRPlus p) z i) h).trans (coord_algebraMap_mul b _ _ i))

include b in
theorem scalar_of {x : B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E} {y : BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E} {k : ℕ}
    (hx : baseChangeAlgHom₂ (lin (p := p)).φA x = algebraMap (B0 p) _ ((p : B0 p) ^ k) * x)
    (hy : baseChangeAlgHom₂ (iA p) x = algebraMap (BdRPlus p) _ (tD p ^ k) * y) :
    ∃ e : E, toE E (dA p) y = e ⊗ₜ (1 : BdR p) := by
  have hq : ∀ i, ∃ q : ℚ_[p], ArtinSoluble.P.DeRhamPeriods₂.qq q = PadicHodge.W.dD p (tensorBasisCoord b (BdRPlus p) y i) := fun i => by
    refine ArtinSoluble.P.DeRhamPeriods₂.exists_qq_eq_of_mem_Be_inter_Fil_zero ?_ (dD_apply_mem_Fil_zero _)
    have h3 := ArtinSoluble.P.DeRhamPeriods₂.mem_Be_of_frobenius_eq_pow_mul (coord_φ E b hx i)
    rwa [coord_ι E b hy i, map_mul, dD_tD_pow_eq_tt, ← mul_assoc, ← ArtinSoluble.P.DeRhamPeriods₂.tt_add, neg_add_cancel,
      ArtinSoluble.P.DeRhamPeriods₂.tt_zero, one_mul] at h3
  choose q hq using hq
  refine ⟨∑ i, (b i : E) * algebraMap ℚ_[p] E (q i), ?_⟩
  rw [latticeEmbedding_eq_sum_basis E (dA p) b y, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show dA p (tensorBasisCoord b (BdRPlus p) y i) = ArtinSoluble.P.DeRhamPeriods₂.qq (q i) from (hq i).symm,
    show (b i : E) ⊗ₜ[ℤ_[p]] ArtinSoluble.P.DeRhamPeriods₂.qq (q i) = ((b i : E) ⊗ₜ (1 : BdR p)) * ((1 : E) ⊗ₜ ArtinSoluble.P.DeRhamPeriods₂.qq (q i)) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
    ← q_move, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

end Coord

theorem adj_inv {A A' : Type} [CommRing A] [CommRing A'] {n : Type} [Fintype n] [DecidableEq n]
    (f : A →+* A') (M : Matrix n n A) (a : A) (h : f a * f M.det = 1) :
    M.map f * (a • M.adjugate).map f = 1 := by
  rw [← Matrix.map_mul, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, map_smul_mat,
    Matrix.map_one _ (map_zero f) (map_one f), map_mul, h, one_smul]

theorem det_aux {A : Type} [CommRing A] {dP de dQ dZ dV t r : A} {N : ℕ}
    (h1 : dP * de * dQ * dZ = (t * t) ^ N * dV) (h2 : dP * dQ = t ^ N) (hr : r * de = 1) :
    t ^ N * dZ = t ^ N * (t ^ N * (r * dV)) := by
  linear_combination r * h1 - t ^ N * dZ * hr - r * de * dZ * h2

theorem main (N m β : ℕ) (hm : 1 ≤ m) : ∃ c : ℕ, ∀ (E : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] E]
    (P P' η : Matrix (Fin N) (Fin N) (E ⊗[ℤ_[p]] BdR p)) (j : ℕ),
    (∀ i l, P i l ∈ FiltrationTensorSpan E 0 ∧ P' i l ∈ FiltrationTensorSpan E 0 ∧ η i l ∈ FiltrationTensorSpan E 0) →
    P' * P = tau E m • (1 : Matrix _ _ _) →
    (∀ i l, (p : _) ^ β * P i l ∈ IntegralAinfTensorSpan E (3 * m) ∧ (p : _) ^ β * P' i l ∈ IntegralAinfTensorSpan E (3 * m)) →
    c < j → (∀ i l, ∃ y ∈ IntegralAinfTensorSpan E (3 * m), η i l = (p : _) ^ j * y) →
    ∃ X, (∀ i l, ∃ y ∈ IntegralAmaxTensorSpan E, X i l = (p : _) ^ (j - c) * y) ∧
      (∀ i l, (1 + tau E (-(m : ℤ)) • X) i l ∈ BeS E) ∧
      (∃ A', (∀ i l, A' i l ∈ BeS E) ∧ (1 + tau E (-(m : ℤ)) • X) * A' = 1) ∧
      (∀ i l, (tau E (-(m : ℤ)) • (P * (1 + η) * P' * (1 + tau E (-(m : ℤ)) • X))) i l ∈ FiltrationTensorSpan E 0) ∧
      ∃ Q', (∀ i l, Q' i l ∈ FiltrationTensorSpan E 0) ∧
        tau E (-(m : ℤ)) • (P * (1 + η) * P' * (1 + tau E (-(m : ℤ)) • X)) * Q' = 1 := by
  obtain ⟨c0, hc0⟩ := (S0 p).fs1 m
  obtain ⟨u, hu⟩ := associated_tBdRPlus_xi (p := p)
  obtain ⟨wa, hwa⟩ := (S0 p).bdd (3 * m) ((u : BdRPlus p) ^ m)
  set dw := (-wa).toNat with hdw
  obtain ⟨k0, hk0⟩ : ∃ k : ℕ, tB p ℤ_[p] ^ (m * N) ∉ (S0 p).F (0 + k) := by
    by_contra h
    push Not at h
    exact pow_ne_zero _ tBmax_ne_zero ((S0 p).sepB 0 _ h)
  refine ⟨c0 + 2 * m + 2 * β + dw + k0, fun E _ P P' η j hFil hPP hBall hj hη => ?_⟩
  obtain ⟨d, ⟨b⟩⟩ := exists_basis_integers E
  let S := (lin (p := p)).ext b
  let K := toE E (dA p)
  let ι' := baseChangeAlgHom₂ (O := UnitBallSubalgebra E) (iA p)
  let φ' := baseChangeAlgHom₂ (O := UnitBallSubalgebra E) (lin (p := p)).φA
  let J := toE E ((dA p).comp (iA p))
  let T : BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E := algebraMap (BdRPlus p) _ (tD p ^ m)
  let TB : B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E := algebraMap (B0 p) _ (tB p ℤ_[p] ^ m)
  let W : BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E := algebraMap (BdRPlus p) _ ((u : BdRPlus p) ^ m)
  have hKT : K T = tau E m := by
    rw [latticeEmbedding_algebraMap]; exact congrArg (fun z => (1 : E) ⊗ₜ z) (dD_tD_pow_eq_tt m)
  have hK : Function.Injective K := latticeEmbedding_injective E
  have hTu : IsUnit (K T) :=
    isUnit_iff_exists_inv'.2 ⟨tau E (-(m : ℤ)), by rw [hKT, tau_cancel]⟩
  have hιT : ι' TB = T := by
    show iA p (tB p ℤ_[p] ^ m) ⊗ₜ[ℤ_[p]] (1 : UnitBallSubalgebra E) = (tD p ^ m) ⊗ₜ 1
    rw [map_pow]; rfl
  have hWT : W * T = S.ξ ^ m := by
    show W * T = algebraMap (BdRPlus p) _ (xiBdRPlus p) ^ m
    rw [← map_pow, ← map_mul, ← mul_pow, mul_comm (u : BdRPlus p), hu]
  have hWu : IsUnit W := (u.isUnit.pow m).map _
  have h3 : ((3 * m : ℕ) : ℤ) = 3 * (m : ℤ) := by push_cast; ring
  choose Pl hPl using fun i l => exists_latticeEmbedding_eq_of_mem_filtrationTensorSpan E (hFil i l).1
  choose Q hQ using fun i l => exists_latticeEmbedding_eq_of_mem_filtrationTensorSpan E (hFil i l).2.1
  choose ye hye hη' using hη
  choose yl hyl hyK using fun i l => exists_lift_of_mem_integralAinfTensorSpan E b (k := 3 * m) (h3.symm ▸ hye i l)
  have hβ : ∀ (z : BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E), (p : E ⊗[ℤ_[p]] BdR p) ^ β * K z ∈ IntegralAinfTensorSpan E (3 * m) →
      z ∈ coordSubgroup b ((S0 p).G (3 * m) (-β)) := fun z hz => by
    obtain ⟨z', hz', e⟩ := exists_lift_of_mem_integralAinfTensorSpan E b (k := 3 * m) (h3.symm ▸ hz)
    have e' : z' = algebraMap (BdRPlus p) _ ((p : BdRPlus p) ^ β) * z := hK (by
      rw [map_pow, map_natCast, map_mul, map_pow, map_natCast]; exact e)
    intro i
    have h1 := hz' i
    rw [e', coord_algebraMap_mul] at h1
    exact (G_shift _ _ β _).1 (by rwa [add_neg_cancel])
  let η0 : Matrix (Fin N) (Fin N) (BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E) :=
    Matrix.of fun i l => algebraMap (BdRPlus p) _ ((p : BdRPlus p) ^ j) * yl i l
  have mPl : (Matrix.of Pl).map K = P := Matrix.ext fun i l => hPl i l
  have mQ : (Matrix.of Q).map K = P' := Matrix.ext fun i l => hQ i l
  have mη : η0.map K = η := Matrix.ext fun i l => by
    show K (algebraMap (BdRPlus p) _ ((p : BdRPlus p) ^ j) * yl i l) = _
    rw [map_pow, map_natCast, map_mul, map_pow, map_natCast, hη' i l, hyK]
  have bPl : S.HasEntriesInLattice (3 * m) (-β) (Matrix.of Pl) := fun i l => hβ _ (by
    show _ * K (Pl i l) ∈ _
    rw [hPl]; exact (hBall i l).1)
  have bQl : S.HasEntriesInLattice (3 * m) (-β) (Matrix.of Q) := fun i l => hβ _ (by
    show _ * K (Q i l) ∈ _
    rw [hQ]; exact (hBall i l).2)
  have bη : S.HasEntriesInLattice (3 * m) j η0 := fun i l q => by
    show tensorBasisCoord b (BdRPlus p) (algebraMap (BdRPlus p) _ ((p : BdRPlus p) ^ j) * yl i l) q ∈ _
    rw [coord_algebraMap_mul]
    simpa using (G_shift _ 0 j _).2 (hyl i l q)
  have bW : S.HasEntriesInLattice (3 * m) (-(β : ℤ) - dw) (W • Matrix.of Q) := fun i l => by
    show W * Q i l ∈ _
    exact S.Gmono le_rfl (by omega) (S.Filtration_mul_mem (alg_coordSubgroup E b hwa) (bQl i l))
  have hQP : Matrix.of Q * Matrix.of Pl = T • 1 := Matrix.map_injective hK (by
    show (Matrix.of Q * Matrix.of Pl).map K = (T • (1 : Matrix (Fin N) (Fin N) _)).map K
    rw [Matrix.map_mul, mPl, mQ, hPP, map_smul_mat, Matrix.map_one _ (map_zero K) (map_one K), hKT])
  have hPQ : Matrix.of Pl * Matrix.of Q = T • 1 := Matrix.map_injective hK (by
    show (Matrix.of Pl * Matrix.of Q).map K = (T • (1 : Matrix (Fin N) (Fin N) _)).map K
    rw [Matrix.map_mul, mPl, mQ, map_smul_mat, Matrix.map_one _ (map_zero K) (map_one K), hKT]
    have h1 : (tau E (-(m : ℤ)) • P') * P = 1 := by
      rw [Matrix.smul_mul, hPP, smul_smul, tau_cancel, one_smul]
    have h2 := mul_eq_one_comm.1 h1
    rw [Matrix.mul_smul] at h2
    have h4 := congrArg (fun M => tau E (m : ℤ) • M) h2
    rwa [smul_smul, mul_comm (tau E (m : ℤ)), tau_cancel, one_smul] at h4)
  obtain ⟨Nm, z, v, hN, hNφ, hz, hv⟩ := exists_bound (S := S) (h := m) (c := c0)
    (Lin.ext_fs1 b (lin (p := p)) hc0) (Matrix.of Pl) (W • Matrix.of Q) (Matrix.of Q)
    (by rw [Matrix.smul_mul, hQP, smul_smul, hWT])
    (bP := -(β : ℤ)) (bQ := -(β : ℤ) - dw) (b0 := -(β : ℤ)) (m := (j : ℤ))
    (s := (j : ℤ) - (c0 + 2 * m + 2 * β + dw : ℕ))
    (bPl.mono (by omega) le_rfl) (bW.mono (by omega) le_rfl) (bQl.mono (by omega) le_rfl)
    (by omega) (by omega) (bη.mono (by omega) le_rfl)
  set s : ℤ := (j : ℤ) - (c0 + 2 * m + 2 * β + dw : ℕ) with hs
  have hιN : Nm.map S.ι = Nm.map ι' := rfl
  rw [hιN] at hz hv
  rw [← hWT] at hz hv
  have hz2 : Matrix.of Q * Nm.map ι' = T • z := by
    rw [Matrix.smul_mul, mul_smul] at hz
    exact (IsUnit.smul_left_cancel hWu).1 hz
  rw [mul_comm W T, mul_smul] at hv
  let V : Matrix (Fin N) (Fin N) (BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E) := 1 + W • v
  let Z : Matrix (Fin N) (Fin N) (B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E) := TB • 1 + Nm
  have hZι : Z.map ι' = T • 1 + Nm.map ι' := by
    rw [Matrix.map_add _ (map_add _), map_smul_mat, Matrix.map_one _ (map_zero ι') (map_one ι'), hιT]
  have hprod : Matrix.of Pl * (1 + η0) * Matrix.of Q * Z.map ι' = (T * T) • V := by
    have e1 : Matrix.of Pl * (1 + η0) * Matrix.of Q = T • 1 + Matrix.of Pl * η0 * Matrix.of Q := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hPQ]
    have e2 : Matrix.of Pl * η0 * Matrix.of Q * Nm.map ι' = T • (Matrix.of Pl * η0 * z) := by
      rw [Matrix.mul_assoc _ (Matrix.of Q), hz2, Matrix.mul_smul]
    have e3 : T • (W • v) = Nm.map ι' + (Matrix.of Pl * η0 * Matrix.of Q + Matrix.of Pl * η0 * z) := by
      rw [← hv, Matrix.mul_add]
    rw [e1, hZι, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, V, mul_smul, smul_add, e3]
    abel
  have hZφ : Z.map φ' = (S.π ^ m) • Z := by
    have e : φ' TB = S.π ^ m * TB := by
      show (S0 p).φ (tB p ℤ_[p] ^ m) ⊗ₜ[ℤ_[p]] (1 : UnitBallSubalgebra E) =
        algebraMap (B0 p) _ ((p : B0 p)) ^ m * algebraMap (B0 p) _ (tB p ℤ_[p] ^ m)
      rw [map_pow, frobenius_t_eq_prime_mul, mul_pow, ← map_pow, ← map_mul]; rfl
    rw [Matrix.map_add _ (map_add _), map_smul_mat, Matrix.map_one _ (map_zero φ') (map_one φ'), smul_add,
      smul_smul, e]
    exact congrArg _ hNφ
  have hdφ : φ' Z.det = S.π ^ (m * N) * Z.det := by
    have := φ'.toRingHom.map_det Z
    refine this.trans ?_
    show (Z.map φ').det = _
    rw [hZφ, Matrix.det_smul, Fintype.card_fin, ← pow_mul]
  have hdι : ι' Z.det = (Z.map ι').det := ι'.toRingHom.map_det Z
  have hdη : IsUnit (1 + η0).det := by
    refine isUnit_near b ((S0 p).G 1) (one_G 1) (fun hx hy => (S0 p).Filtration_mul_mem hx hy)
      ((S0 p).Gmono le_rfl zero_le_one) (lin.Gsmul 1) (fun x => unit_near) ?_
    have h1 := det_near (fun a => coordSubgroup b ((S0 p).G 1 a)) (one_coordSubgroup b (one_G 1) (lin.Gsmul 1 0))
      (fun hx hy => coord_mul_mem b (fun _ ha _ hc => (S0 p).Filtration_mul_mem ha hc) (lin.Gsmul 1 _) hx hy)
      (X := (1 : Matrix (Fin N) (Fin N) _)) (W := η0) (b := 1)
      (fun i l => by rw [Matrix.one_apply]; split_ifs; exacts [one_coordSubgroup b (one_G 1) (lin.Gsmul 1 0), zero_mem _])
      (fun x hx q => (S0 p).Gmono le_rfl zero_le_one (hx q))
      (fun i l q => (S0 p).Gmono (by omega) (by omega) (bη i l q))
    rwa [Matrix.det_one] at h1
  obtain ⟨r, hr⟩ := hdη.exists_left_inv
  let u0 : BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E := r * V.det
  have hV : V.det = (1 + η0).det * u0 := by
    show _ = _ * (r * V.det)
    rw [← mul_assoc, mul_comm _ r, hr, one_mul]
  have hdet : ι' Z.det = T ^ N * u0 := by
    refine hK ((hTu.pow N).mul_left_cancel ?_)
    have h1 := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, ← hdι] at h1
    have h2 : (Matrix.of Pl).det * (Matrix.of Q).det = T ^ N := by
      rw [← Matrix.det_mul, hPQ, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    rw [← map_pow, ← map_mul, ← map_mul]
    refine congrArg K ?_
    show _ = T ^ N * (T ^ N * (r * V.det))
    exact det_aux h1 h2 hr
  have hdι' : baseChangeAlgHom₂ (iA p) Z.det = algebraMap (BdRPlus p) _ (tD p ^ (m * N)) * u0 := by
    rw [pow_mul, map_pow]
    exact hdet
  obtain ⟨e, hKu⟩ := scalar_of E b (x := Z.det) (y := u0) (k := m * N)
    (hdφ.trans (congrArg (fun a => a * Z.det) (ext_π_pow E b (m * N)))) hdι'
  have he : e ≠ 0 := fun h0 => by
    have h1 : u0 = 0 := hK (by rw [hKu, h0, TensorProduct.zero_tmul, map_zero])
    have h2 : Z.det = 0 := ext_of_coord_eq b fun i => by
      have := coord_ι E b hdι' i
      rw [h1, tensorCoord_zero, mul_zero] at this
      rw [tensorCoord_zero]
      exact ιp_inj (this.trans (map_zero _).symm)
    have one' : (1 : B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E) ∈ coordSubgroup b ((S0 p).F 0) := one_coordSubgroup b F_one (lin.Fsmul 0)
    have h3 := det_near (fun a => coordSubgroup b ((S0 p).F a)) one'
      (fun hx hy => coord_mul_mem b (fun _ ha _ hc => F_mul ha hc) (lin.Fsmul _) hx hy)
      (X := TB • (1 : Matrix (Fin N) (Fin N) _)) (W := Nm) (b := s)
      (fun i l q => by
        show tensorBasisCoord b (B0 p) (algebraMap (B0 p) _ (tB p ℤ_[p] ^ m) * (1 : Matrix (Fin N) (Fin N) _) i l) q ∈ _
        rw [coord_algebraMap_mul]
        simpa using F_mul (t_pow_mem_maxLattice_zero m) ((show (1 : Matrix (Fin N) (Fin N) (B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E)) i l ∈
          coordSubgroup b ((S0 p).F 0) by rw [Matrix.one_apply]; split_ifs; exacts [one', zero_mem _]) q))
      (fun x hx q => (S0 p).Fmono (by omega) (hx q)) hN
    obtain ⟨i, hi⟩ := exists_unit_coord E b
    have h4 := h3 i
    rw [show TB • (1 : Matrix (Fin N) (Fin N) _) + Nm = Z from rfl, h2, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, zero_sub, tensorCoord_neg, neg_mem_iff, ← map_pow, ← pow_mul,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, tensorCoord_tmul] at h4
    have h5 := lin.Fsmul _ (hi.unit⁻¹ : ℤ_[p]ˣ).val _ h4
    rw [smul_smul, IsUnit.val_inv_mul, one_smul] at h5
    exact hk0 ((S0 p).Fmono (by omega) h5)
  let X : Matrix (Fin N) (Fin N) (E ⊗[ℤ_[p]] BdR p) := Nm.map J
  have hAE : 1 + tau E (-(m : ℤ)) • X = tau E (-(m : ℤ)) • (Z.map ι').map K := by
    rw [hZι, Matrix.map_add _ (map_add _), map_smul_mat, Matrix.map_one _ (map_zero K) (map_one K), smul_add,
      smul_smul, hKT, tau_cancel, one_smul]
    exact congrArg _ (congrArg _ (Matrix.ext fun i l => (latticeEmbedding_baseChangeAlgHom E (Nm i l)).symm))
  have hAe : ∀ i l, (1 + tau E (-(m : ℤ)) • X) i l ∈ BeS E := fun i l => by
    rw [hAE]
    show tau E (-(m : ℤ)) * K (ι' (Z i l)) ∈ _
    rw [show K (ι' (Z i l)) = _ from latticeEmbedding_baseChangeAlgHom E (Z i l), latticeEmbedding_eq_sum_basis E _ b, Finset.mul_sum]
    refine sum_mem fun t _ => Submodule.subset_span ⟨(b t : E), _,
      ArtinSoluble.P.DeRhamPeriods₂.mem_Be_of_frobenius_eq_pow_mul (coord_φ E b (x := Z i l) (k := m) ((congrFun (congrFun hZφ i) l).trans
        (congrArg (fun a => a * Z i l) (ext_π_pow E b m))) t), ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
  have hdAE : (1 + tau E (-(m : ℤ)) • X).det = e ⊗ₜ (1 : BdR p) := by
    rw [hAE, Matrix.det_smul, Fintype.card_fin]
    refine (congrArg _ (K.toRingHom.map_det (Z.map ι')).symm).trans ?_
    show _ * K (Z.map ι').det = _
    rw [← hdι, hdet, map_mul, map_pow, hKT, hKu, ← mul_assoc, ← mul_pow, tau_cancel, one_pow, one_mul]
  have hee : ((e⁻¹ : E) ⊗ₜ (1 : BdR p)) * (e ⊗ₜ (1 : BdR p)) = (1 : E ⊗[ℤ_[p]] BdR p) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ he, mul_one]; rfl
  refine ⟨X, fun i l => exists_mem_integralAmaxTensorSpan_eq_prime_pow_mul E b (by omega) (hN i l), hAe, ?_, ?_⟩
  · choose A0 hA0 using fun i l => exists_beTensorMap_eq_of_mem_beSpan E (hAe i l)
    let f : E ⊗[ℤ_[p]] ArtinSoluble.P.DeRhamPeriods₂.be p := (e⁻¹ : E) ⊗ₜ 1
    have mA : (Matrix.of A0).map (beA E) = 1 + tau E (-(m : ℤ)) • X := Matrix.ext fun i l => hA0 i l
    refine ⟨_, ?_, (congrArg (· * _) mA.symm).trans (adj_inv (beA E).toRingHom (Matrix.of A0) f ?_)⟩
    · exact fun i l => beTensorMap_mem_beSpan E _
    have : beA E (Matrix.of A0).det = e ⊗ₜ (1 : BdR p) := by
      rw [← hdAE, ← mA]; exact (beA E).toRingHom.map_det _
    show beA E f * beA E (Matrix.of A0).det = 1
    rw [this, show beA E f = (e⁻¹ : E) ⊗ₜ (1 : BdR p) from rfl, hee]
  have hfin : tau E (-(m : ℤ)) • (P * (1 + η) * P' * (1 + tau E (-(m : ℤ)) • X)) = V.map K := by
    rw [hAE, Matrix.mul_smul, smul_smul, ← mPl, ← mQ, ← mη,
      ← Matrix.map_one K (map_zero K) (map_one K), ← Matrix.map_add _ (map_add _), ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, hprod, map_smul_mat, smul_smul, map_mul, hKT, mul_mul_mul_comm,
      tau_cancel, one_mul, one_smul]
  refine ⟨fun i l => hfin ▸ latticeEmbedding_mem_filtrationTensorSpan E (V i l), ?_⟩
  obtain ⟨ei, hei⟩ := tmul_range E (e⁻¹ : E) 1
  refine ⟨((r * ei) • V.adjugate).map K, fun i l => latticeEmbedding_mem_filtrationTensorSpan E _, ?_⟩
  rw [hfin, ← Matrix.map_mul, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, map_smul_mat,
    Matrix.map_one _ (map_zero K) (map_one K)]
  have : K (r * ei * V.det) = 1 := by
    rw [mul_right_comm, map_mul, show r * V.det = u0 from rfl, hKu, hei, map_one, mul_comm, hee]
  rw [this, one_smul]

end ArtinAllFieldsProofs.BoundedSuccessiveApproximation
