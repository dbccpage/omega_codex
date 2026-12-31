import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FrobeniusPolynomial.Coefficients
set_option autoImplicit false
open scoped TensorProduct Matrix
open PadicHodge BreuilKisin EichlerShimuraIwahori.CrystallineFrobeniusSpan EichlerShimuraIwahori.FrobeniusBmaxToBcris BreuilKisin.LimitsOfData PeriodModulesAndTowers.PeriodRingRegularity
namespace ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev BmaxToBcrisHom : BmaxPlusWithCoefficients p ℤ_[p] →+* EichlerShimuraIwahori.BQ p := (bcrisIncludeRight (p := p)).comp psB

theorem JJ_aB_eq_algebraMap₂ (z : ℤ_[p]) : BmaxToBcrisHom (aB ℤ_[p] z) = algebraMap ℤ_[p] (EichlerShimuraIwahori.BQ p) z := by
  rw [RingHom.comp_apply, frobeniusBmaxToBcris_padicInt]
  exact (Algebra.TensorProduct.includeRight : Bcris p →ₐ[ℤ_[p]] EichlerShimuraIwahori.BQ p).commutes z

theorem bmaxToBcris_frobenius_iterate (f : ℕ) (x : BmaxPlusWithCoefficients p ℤ_[p]) : psB ((fB ℤ_[p])^[f] x) = (φB (p := p))^[f] (psB x) :=
  Function.Semiconj.iterate_right (f := psB) (ga := fB ℤ_[p]) (gb := φB (p := p)) frobeniusBmaxToBcris_frobenius f x

theorem exists_fB_iterate_mB_eq (f : ℕ) (z : AmaxWithCoefficients p ℤ_[p]) : ∃ z', (fB ℤ_[p])^[f] (mB p ℤ_[p] z) = mB p ℤ_[p] z' := by
  induction f with
  | zero => exact ⟨z, rfl⟩
  | succ f ih =>
    obtain ⟨z', h⟩ := ih
    exact ⟨(mφ p ℤ_[p]).M z', by rw [Function.iterate_succ_apply', h]; exact Mor.B_alg _ _⟩

theorem t_iter (f : ℕ) : (fB ℤ_[p])^[f] (tB p ℤ_[p]) = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ f * tB p ℤ_[p] := by
  induction f with
  | zero => simp
  | succ f ih => rw [Function.iterate_succ_apply', ih, map_mul, BreuilKisin.fB, t_phi, map_pow, map_natCast, pow_succ]; ring

theorem charpoly_smul {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) {s : R} (hs : IsUnit s)
    {k : ℕ} (hk : k ≤ n) : (s • A).charpoly.coeff k = s ^ (n - k) * A.charpoly.coeff k := by
  have e : (s • A).charpoly.comp (Polynomial.C s * Polynomial.X) = Polynomial.C s ^ n * A.charpoly := by
    have h : (s • A).charmatrix.map (Polynomial.compRingHom (Polynomial.C s * Polynomial.X)) =
        Polynomial.C s • A.charmatrix := by
      ext i j : 1
      by_cases h : i = j
      · subst h; simp [Matrix.charmatrix_apply_eq, mul_sub]
      · simp [Matrix.charmatrix_apply_ne _ _ _ h]
    change Polynomial.compRingHom (Polynomial.C s * Polynomial.X) (s • A).charmatrix.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h, Matrix.det_smul, Fintype.card_fin]
    rfl
  have := congrArg (fun P => Polynomial.coeff P k) e
  simp only [Polynomial.comp_C_mul_X_coeff, ← Polynomial.C_pow, Polynomial.coeff_C_mul] at this
  refine (hs.pow k).mul_right_cancel ?_
  rw [this, mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]

theorem matrix_map_smul_of_map_mul {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] {a b : Type} (g : F) (r : R)
    (M : Matrix a b R) (hg : ∀ y, g (r * y) = g r * g y) : (r • M).map g = g r • M.map g :=
  Matrix.ext fun i j => hg (M i j)

variable {n : ℕ} {C : Type} [CommRing C] [Algebra ℤ_[p] C] {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] C)
  {ι : Type} (x : ι → C →ₐ[ℤ_[p]] Qp p)

def PointEvaluationMatrix (i : ι) : Matrix (Fin n) (Fin (n * d)) (EichlerShimuraIwahori.BQ p) :=
  Matrix.of fun r J => algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (x i (bb n e J r))

theorem pointEvaluationMatrix_coeffMatrix (a : Matrix (Fin n) (Fin n) C) (i : ι) :
    (PointEvaluationMatrix (n := n) e x i) * (rM e a).map (algebraMap ℤ_[p] (EichlerShimuraIwahori.BQ p)) =
      (a.map (x i)).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * (PointEvaluationMatrix (n := n) e x i) := by
  have h : ∀ I r, ∑ J, rM e a J I • bb n e J r = ∑ l, a r l * bb n e I l := fun I r => by
    have := congrFun ((bb n e).sum_repr (a *ᵥ bb n e I)) r
    simp only [Finset.sum_apply, Pi.smul_apply] at this
    simp only [rM, LinearMap.toMatrix_apply, LinearMap.restrictScalars_apply, Matrix.toLin'_apply]
    exact this.trans rfl
  ext r I
  have := congrArg (fun c => algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (x i c)) (h I r)
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] at this
  simp only [Matrix.mul_apply, PointEvaluationMatrix, Matrix.of_apply, Matrix.map_apply, ← this]
  exact Finset.sum_congr rfl fun J _ => mul_comm _ _

def um : Matrix (Fin (n * d)) (Fin n) ℤ_[p] := Matrix.of fun J j => (bb n e).repr (Pi.single j 1) J

theorem pointEvaluationMatrix_auxMatrix (i : ι) : (PointEvaluationMatrix (n := n) e x i) * (um (n := n) e).map (algebraMap ℤ_[p] (EichlerShimuraIwahori.BQ p)) = 1 := by
  ext r j
  have := congrArg (fun c => algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (x i c))
    (congrFun ((bb n e).sum_repr (Pi.single j 1)) r)
  simp only [Finset.sum_apply, Pi.smul_apply] at this
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply] at this
  simp only [Matrix.mul_apply, PointEvaluationMatrix, um, Matrix.of_apply, Matrix.map_apply]
  refine Eq.trans ?_ (this.trans ?_)
  · exact Finset.sum_congr rfl fun J _ => mul_comm _ _
  rcases eq_or_ne r j with rfl | h
  · simp [Algebra.TensorProduct.one_def]
  · simp [h]

def ee (m : Fin d → AmaxWithCoefficients p ℤ_[p]) (i : ι) : EichlerShimuraIwahori.BQ p := ∑ k, x i (e k) ⊗ₜ[ℤ_[p]] psB (mB p ℤ_[p] (m k))

def PeriodFamilySubring : Subring (ι → EichlerShimuraIwahori.BQ p) := Subring.closure {y | ∃ c m, y = fun i => x i c ⊗ₜ[ℤ_[p]] psB (mB p ℤ_[p] m)}

theorem exists_eq_of_mem_periodFamilySubring {y : ι → EichlerShimuraIwahori.BQ p} (hy : y ∈ PeriodFamilySubring x) : ∃ m, y = ee e x m := by
  have hb : ∀ c m, ∃ m', (fun i => x i c ⊗ₜ[ℤ_[p]] psB (mB p ℤ_[p] m)) = ee e x m' := fun c m => by
    refine ⟨fun k => (aM p ℤ_[p]).comp (aR p ℤ_[p]) (e.repr c k) * m, funext fun i => ?_⟩
    conv_lhs => rw [← e.sum_repr c, map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, TensorProduct.smul_tmul, map_mul, map_mul,
      show mB p ℤ_[p] ((aM p ℤ_[p]).comp (aR p ℤ_[p]) (e.repr c k)) = aB ℤ_[p] (e.repr c k) from rfl, frobeniusBmaxToBcris_padicInt,
      Algebra.smul_def]
  have hadd : ∀ m m', ee e x m + ee e x m' = ee e x (m + m') := fun m m' => funext fun i => by
    simp [ee, TensorProduct.tmul_add, Finset.sum_add_distrib]
  have h0 : ee e x 0 = 0 := funext fun i => by simp [ee]
  let G : AddSubgroup (ι → EichlerShimuraIwahori.BQ p) :=
    { carrier := {y | ∃ m, y = ee e x m}
      add_mem' := by rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨_, hadd m m'⟩
      zero_mem' := ⟨0, h0.symm⟩
      neg_mem' := by rintro _ ⟨m, rfl⟩; exact ⟨-m, funext fun i => by simp [ee, TensorProduct.tmul_neg]⟩ }
  change y ∈ G
  refine AddSubgroup.closure_le G |>.2 ?_ (Subring.mem_closure_iff.1 hy)
  intro z hz
  suffices h : ∃ c m, z = fun i => x i c ⊗ₜ[ℤ_[p]] psB (mB p ℤ_[p] m) by
    obtain ⟨c, m, rfl⟩ := h; exact hb c m
  induction hz using Submonoid.closure_induction with
  | mem z h => exact h
  | one => exact ⟨1, 1, funext fun i => by simp [Algebra.TensorProduct.one_def]⟩
  | mul z w _ _ hz hw =>
    obtain ⟨c, m, rfl⟩ := hz
    obtain ⟨c', m', rfl⟩ := hw
    exact ⟨c * c', m * m', funext fun i => by simp [Algebra.TensorProduct.tmul_mul_tmul]⟩

theorem key {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {f : ℕ} (hr : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) {h c a : ℕ}
    {ρ : Γ p → GL (Fin n) C} {ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]} (h0 : ∀ g, (ρ₀ g).val = rM e (ρ g).val)
    {P Q : Matrix (Fin (n * d)) (Fin (n * d)) (BmaxPlusWithCoefficients p ℤ_[p])} (hP : Inv H ρ₀ P)
    (hPQ : P * Q = ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ c * tB p ℤ_[p] ^ h) • (1 : Matrix _ _ (BmaxPlusWithCoefficients p ℤ_[p]))) (i : ι) {ρx : LRep p n}
    (hρ : ∀ g ∈ H, (ρ g).val.map (x i) = ((epsL g ^ (-(a : ℤ)) : (Qp p)ˣ) : Qp p) • (ρx g).val)
    {A : Matrix (Fin n) (Fin n) (Qp p)} {W : GL (Fin n) (EichlerShimuraIwahori.BQ p)} (hW : ∀ g ∈ H, act σB ρx g W.val = W.val)
    (hA : W.val.map (coeffTensorMap (Qp p) (φB (p := p)))^[f] = W.val * A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))) :
    (PointEvaluationMatrix (n := n) e x i) * (P.map (fB ℤ_[p])^[f] * Q).map BmaxToBcrisHom * (um (n := n) e).map (algebraMap ℤ_[p] (EichlerShimuraIwahori.BQ p)) =
      BmaxToBcrisHom ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ (a * f + c) * tB p ℤ_[p] ^ h) •
        (W.val * A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * (W⁻¹).val) := by
  set Φ := W.val * A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * (W⁻¹).val with hΦ
  set Y : Matrix (Fin n) (Fin (n * d)) (EichlerShimuraIwahori.BQ p) := (PointEvaluationMatrix (n := n) e x i) * P.map BmaxToBcrisHom with hY
  have tu : IsUnit (BmaxToBcrisHom (tB p ℤ_[p] ^ a)) := by
    rw [map_pow]; exact ((isUnit_frobeniusBmaxToBcris_period (p := p)).map bcrisIncludeRight).pow a
  obtain ⟨v, hv⟩ := tu.exists_left_inv
  have dataPairing_shift_configurationSum : ∀ y, pr f (BmaxToBcrisHom y) = BmaxToBcrisHom ((fB ℤ_[p])^[f] y) := fun y => by
    rw [RingHom.comp_apply, RingHom.comp_apply, frobeniusIterate_bcrisInclusion, bmaxToBcris_frobenius_iterate]
  have σ_J : ∀ g y, coeffTensorMap (Qp p) (σB g) (BmaxToBcrisHom y) = BmaxToBcrisHom (gB ℤ_[p] g y) := fun g y => by
    rw [RingHom.comp_apply, RingHom.comp_apply, cm_j, ← frobeniusBmaxToBcris_galois]
  have cm_U : ∀ F : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p, (PointEvaluationMatrix (n := n) e x i).map F = PointEvaluationMatrix (n := n) e x i := fun F => by
    ext r J; exact F.commutes _
  have σY : ∀ g ∈ H, (ρx g).val.map (algebraMap _ (EichlerShimuraIwahori.BQ p)) * Y.map (coeffTensorMap (Qp p) (σB g)) =
      algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((epsL g ^ a : (Qp p)ˣ) : Qp p) • Y := fun g hg => by
    have h1 : (rM e (ρ g).val).map (algebraMap ℤ_[p] (EichlerShimuraIwahori.BQ p)) * (P.map (gB ℤ_[p] g)).map BmaxToBcrisHom = P.map BmaxToBcrisHom := by
      conv_rhs => rw [← hP g hg, Matrix.map_mul]
      rw [h0]
      congr 1
      ext r s; simp only [Matrix.map_apply, JJ_aB_eq_algebraMap₂]
    have h2 : Y.map (coeffTensorMap (Qp p) (σB g)) = (PointEvaluationMatrix (n := n) e x i) * (P.map (gB ℤ_[p] g)).map BmaxToBcrisHom := by
      rw [hY, Matrix.map_mul, cm_U]
      congr 1
      ext r s; simp only [Matrix.map_apply, σ_J]
    have h3 : (ρx g).val = ((epsL g ^ a : (Qp p)ˣ) : Qp p) • (ρ g).val.map (x i) := by
      rw [hρ g hg, smul_smul, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_smul]
    conv_rhs => rw [hY, ← h1, ← Matrix.mul_assoc, pointEvaluationMatrix_coeffMatrix]
    rw [h2, h3, matrix_map_smul_of_map_mul (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) _ _ (map_mul _ _), Matrix.smul_mul, Matrix.mul_assoc]
  have σv : ∀ g : Γ p, coeffTensorMap (Qp p) (σB g) v * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((epsL g ^ a : (Qp p)ˣ) : Qp p) = v := by
    intro g
    have h1 : coeffTensorMap (Qp p) (σB g) (BmaxToBcrisHom (tB p ℤ_[p] ^ a)) =
        algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((epsL g ^ a : (Qp p)ˣ) : Qp p) * BmaxToBcrisHom (tB p ℤ_[p] ^ a) := by
      rw [σ_J, map_pow (gB ℤ_[p] g), BreuilKisin.gB, PadicHodge.W.σ_t, mul_pow, map_mul, map_pow, ← CoefficientPeriodRings.aB_alg, JJ_aB_eq_algebraMap₂,
        Units.val_pow_eq_pow_val, map_pow]
      congr 2
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (Qp p) (EichlerShimuraIwahori.BQ p), map_pow]
      rfl
    have h2 := congrArg (coeffTensorMap (Qp p) (σB g)) hv
    rw [map_mul, map_one, h1] at h2
    calc _ = coeffTensorMap (Qp p) (σB g) v * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((epsL g ^ a : (Qp p)ˣ) : Qp p) *
          (v * BmaxToBcrisHom (tB p ℤ_[p] ^ a)) := by rw [hv, mul_one]
      _ = v := by linear_combination v * h2
  set M := (W⁻¹).val * (v • Y) with hM
  have WM : W.val * M = v • Y := by rw [hM, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have σZ : ∀ g ∈ H, (ρx g).val.map (algebraMap _ (EichlerShimuraIwahori.BQ p)) * (v • Y).map (coeffTensorMap (Qp p) (σB g)) = v • Y :=
    fun g hg => by
      rw [matrix_map_smul_of_map_mul (coeffTensorMap (Qp p) (σB g)) _ _ (map_mul _ _), Matrix.mul_smul, σY g hg, smul_smul, σv]
  have Mfix : ∀ g ∈ H, M.map (coeffTensorMap (Qp p) (σB g)) = M := fun g hg => by
    have h1 := σZ g hg
    rw [← WM, Matrix.map_mul, ← Matrix.mul_assoc] at h1
    have h2 : (ρx g).val.map (algebraMap _ (EichlerShimuraIwahori.BQ p)) * W.val.map (coeffTensorMap (Qp p) (σB g)) = W.val := hW g hg
    rw [h2] at h1
    have := congrArg ((W⁻¹).val * ·) h1
    simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using this
  have Mphi : M.map (pr f) = M := by
    ext r s
    rw [Matrix.map_apply, bcrisComponent_eq_frobenius_apply]
    exact (EichlerShimuraIwahori.fixPhi p H f ho hr).1 _ fun g hg => by
      have := congrFun (congrFun (Mfix g hg) r) s
      rwa [Matrix.map_apply] at this
  have hA' : W.val.map (pr f) = W.val * A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
    rw [← hA]; ext r s; simp only [Matrix.map_apply, bcrisComponent_eq_frobenius_apply]
  have pv : pr f v * (p : EichlerShimuraIwahori.BQ p) ^ (a * f) = v := by
    have h1 := congrArg (pr f) hv
    rw [map_mul, map_one, dataPairing_shift_configurationSum, show (fB ℤ_[p])^[f] (tB p ℤ_[p] ^ a) = ((fB ℤ_[p])^[f] (tB p ℤ_[p])) ^ a from
      iterate_map_pow (fB ℤ_[p]) f _ a, t_iter, mul_pow, map_mul, map_pow, map_pow, map_natCast, ← pow_mul,
      mul_comm f a] at h1
    calc _ = pr f v * (p : EichlerShimuraIwahori.BQ p) ^ (a * f) * (v * BmaxToBcrisHom (tB p ℤ_[p] ^ a)) := by rw [hv, mul_one]
      _ = v := by linear_combination v * h1
  have prY : Y.map (pr f) = (p : EichlerShimuraIwahori.BQ p) ^ (a * f) • (Φ * Y) := by
    have h1 : (v • Y).map (pr f) = Φ * (v • Y) := by
      rw [← WM, Matrix.map_mul, Mphi, hA', hΦ]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (W⁻¹).val, Units.inv_mul, Matrix.one_mul]
    rw [matrix_map_smul_of_map_mul (pr f) _ _ (map_mul _ _), Matrix.mul_smul] at h1
    have h2 := congrArg ((p : EichlerShimuraIwahori.BQ p) ^ (a * f) • ·) h1
    simp only [smul_smul] at h2
    rw [mul_comm _ (pr f v), pv, mul_comm _ v, ← smul_smul] at h2
    have h3 := congrArg (BmaxToBcrisHom (tB p ℤ_[p] ^ a) • ·) h2
    have hv' : BmaxToBcrisHom (tB p ℤ_[p] ^ a) * v = 1 := by rw [mul_comm, hv]
    simpa only [smul_smul (BmaxToBcrisHom (tB p ℤ_[p] ^ a)) v, hv', one_smul] using h3
  have h4 : Y.map (pr f) = (PointEvaluationMatrix (n := n) e x i) * (P.map (fB ℤ_[p])^[f]).map BmaxToBcrisHom := by
    rw [hY, Matrix.map_mul, cm_U]
    congr 1
    ext r s; simp only [Matrix.map_apply, dataPairing_shift_configurationSum]
  rw [Matrix.map_mul, ← Matrix.mul_assoc ((PointEvaluationMatrix (n := n) e x i)), ← h4, prY, Matrix.smul_mul, Matrix.mul_assoc Φ, hY,
    Matrix.mul_assoc ((PointEvaluationMatrix (n := n) e x i)), ← Matrix.map_mul, hPQ, matrix_map_smul_of_map_mul BmaxToBcrisHom _ _ (map_mul _ _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc Φ, pointEvaluationMatrix_auxMatrix, Matrix.mul_one, smul_smul]
  congr 1
  simp only [map_mul, map_pow, map_natCast, pow_add]
  ring

theorem coeff_bd (h c a f n k : ℕ) : ∃ c₁ : ℕ, ∀ {C : Type} [CommRing C] [Algebra ℤ_[p] C] {d : ℕ}
    (e : Module.Basis (Fin d) ℤ_[p] C) {ι : Type} [Fintype ι] (x : ι → C →ₐ[ℤ_[p]] Qp p),
    LinearIndependent ℤ_[p] (fun j i => x i (e j)) → ∀ {H : Subgroup (Γ p)}, IsOpen (H : Set (Γ p)) → EichlerShimuraIwahori.ResidueFieldDegreeDivides H f →
    k ≤ n → ∀ {ρ : Γ p → GL (Fin n) C} {ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]},
      (∀ g, (ρ₀ g).val = rM e (ρ g).val) → ∀ {P Q : Matrix (Fin (n * d)) (Fin (n * d)) (BmaxPlusWithCoefficients p ℤ_[p])},
      Inv H ρ₀ P → P * Q = ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ c * tB p ℤ_[p] ^ h) • (1 : Matrix _ _ (BmaxPlusWithCoefficients p ℤ_[p])) →
      (∀ r s, IsPowMultipleOfAmax p _ 0 (P r s) ∧ IsPowMultipleOfAmax p _ 0 (Q r s)) → ∀ (ρx : ι → LRep p n),
      (∀ i, ∀ g ∈ H, (ρ g).val.map (x i) = ((epsL g ^ (-(a : ℤ)) : (Qp p)ˣ) : Qp p) • (ρx i g).val) →
      ∀ A : ι → Matrix (Fin n) (Fin n) (Qp p), (∀ i, EichlerShimuraIwahori.HasFrobeniusMatrix H (ρx i) f (A i)) →
      ∃ r : C, ∀ i, x i r = (p : Qp p) ^ c₁ * (A i).charpoly.coeff k := by
  set τ : BmaxPlusWithCoefficients p ℤ_[p] := (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ (a * f + c) * tB p ℤ_[p] ^ h with hτ
  have τu : IsUnit (psB τ) := by
    rw [map_mul, map_pow, map_pow, map_natCast]; exact (isUnit_p_bcris.pow _).mul (isUnit_frobeniusBmaxToBcris_period.pow _)
  have nt : Nontrivial (Bcris p) := nontrivial_of_ne (psB 1) (psB 0) fun h => one_ne_zero (frobeniusBmaxToBcris_injective h)
  obtain ⟨c₁, hc⟩ := span_bd (τ ^ (n - k)) fun h0 => (τu.pow (n - k)).ne_zero (by rw [← map_pow, h0, map_zero])
  refine ⟨c₁, fun {C} _ _ {d} e {ι} _ x li {H} ho hr hk {ρ ρ₀} h0 {P Q} hP hPQ sm ρx hρ A hA => ?_⟩
  let Ψ : Matrix (Fin n) (Fin n) (ι → EichlerShimuraIwahori.BQ p) := Matrix.of fun r s i =>
    ((PointEvaluationMatrix (n := n) e x i) * (P.map (fB ℤ_[p])^[f] * Q).map BmaxToBcrisHom * (um (n := n) e).map (algebraMap ℤ_[p] (EichlerShimuraIwahori.BQ p))) r s
  have hm : ∀ y, IsPowMultipleOfAmax p ℤ_[p] 0 y → ∃ z, y = mB p ℤ_[p] z := fun y ⟨z, hz⟩ => ⟨z, by rw [hz, pow_zero, one_mul]⟩
  have J_mem : ∀ z, (fun _ : ι => BmaxToBcrisHom (mB p ℤ_[p] z)) ∈ PeriodFamilySubring x := fun z =>
    Subring.subset_closure ⟨1, z, funext fun i => by rw [map_one]; rfl⟩
  have Ψ_mem : ∀ r s, Ψ r s ∈ PeriodFamilySubring x := fun r s => by
    have eq : Ψ r s = ∑ J, (∑ I, (fun i => (PointEvaluationMatrix (n := n) e x i) r I) * fun _ => BmaxToBcrisHom ((P.map (fB ℤ_[p])^[f] * Q) I J)) *
        fun _ => algebraMap ℤ_[p] (EichlerShimuraIwahori.BQ p) (um e J s) := by
      funext i; simp [Ψ, Matrix.mul_apply, Finset.sum_apply]
    rw [eq]
    refine sum_mem fun J _ => mul_mem (sum_mem fun I _ => mul_mem ?_ ?_) ?_
    · exact Subring.subset_closure ⟨bb n e I r, 1, funext fun i => by simp [PointEvaluationMatrix]⟩
    · rw [Matrix.mul_apply]
      choose PP hPP using fun r s => hm _ (sm r s).1
      choose QQ hQQ using fun r s => hm _ (sm r s).2
      choose PF hPF using fun r s => exists_fB_iterate_mB_eq f (PP r s)
      convert J_mem (∑ l, PF I l * QQ l J) using 2
      simp only [Matrix.map_apply, hPP, hQQ, hPF, map_sum, map_mul]
    · convert J_mem ((aM p ℤ_[p]).comp (aR p ℤ_[p]) (um e J s)) using 2
      exact (JJ_aB_eq_algebraMap₂ _).symm
  let Ψ' : Matrix (Fin n) (Fin n) (PeriodFamilySubring x) := Matrix.of fun r s => ⟨Ψ r s, Ψ_mem r s⟩
  obtain ⟨m, hm'⟩ := exists_eq_of_mem_periodFamilySubring e x ((Ψ'.charpoly.coeff k).2)
  have eq : ∀ i, ∑ j, x i (e j) ⊗ₜ[ℤ_[p]] psB (mB p ℤ_[p] (m j)) =
      (A i).charpoly.coeff k ⊗ₜ[ℤ_[p]] psB (τ ^ (n - k)) := fun i => by
    obtain ⟨W, hW, hWA⟩ := hA i
    have h1 : Ψ'.map ((Pi.evalRingHom (fun _ : ι => EichlerShimuraIwahori.BQ p) i).comp (PeriodFamilySubring x).subtype) =
        BmaxToBcrisHom τ • (W.val * (A i).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * (W⁻¹).val) := by
      rw [← key e x ho hr h0 hP hPQ i (hρ i) hW hWA]; rfl
    have h2 := congrArg (fun M : Matrix _ _ _ => M.charpoly.coeff k) h1
    simp only [Matrix.charpoly_map, Polynomial.coeff_map] at h2
    rw [charpoly_smul (s := BmaxToBcrisHom τ) _ (τu.map bcrisIncludeRight) hk, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_map, Polynomial.coeff_map,
      ← map_pow] at h2
    change (Ψ'.charpoly.coeff k).1 i = _ at h2
    rw [hm'] at h2
    refine (show _ = _ from h2).trans ?_
    simp [Algebra.TensorProduct.algebraMap_apply]
  obtain ⟨z, hz⟩ := hc _ li _ m eq
  refine ⟨∑ j, z j • e j, fun i => ?_⟩
  have := congrFun hz i
  simp only [Pi.smul_apply, Finset.sum_apply] at this
  simp only [map_sum, map_smul, ← this]
  simp [Algebra.smul_def]

end
end ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
