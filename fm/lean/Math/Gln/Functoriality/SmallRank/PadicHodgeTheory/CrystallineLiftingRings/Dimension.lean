import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.TateTheorem
import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Module

namespace PerfectRingCohomology.CrystallineLiftingDimension
noncomputable section

variable {p : ℕ} [Fact p.Prime]
theorem fix_F {F : PadicCoeffField p} {κ : Qp p} (h : ∀ g ∈ F.fixingSubgroup, g κ = κ) : κ ∈ F := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup F]
  exact fun g => h g.1 g.2
theorem tmod (F : PadicCoeffField p) [FiniteDimensional ℚ_[p] F] (a b : ℕ) (u : BdRPlus p)
    (h : ∀ g ∈ F.fixingSubgroup, Z.tD p ^ b ∣ σDp g u - fD p (epsL g) ^ a * u) :
    ∃ κ : F, Z.tD p ^ b ∣ u - Z.tD p ^ a * fD p κ := by
  have o := F.fixingSubgroup_isOpen
  refine tate_theorem_mod_pow (· ∈ F.fixingSubgroup) tBdRPlus_ne_zero σDp σC (thD p) (fun g => fD p (epsL g))
    ((fD p).comp F.val.toRingHom) galois_tBdRPlus_eq_cyclotomic_mul thetaBdR_galois
    (fun x => ⟨t_dvd, fun h => (thetaBdR_eq_zero_iff_xi_dvd _).2 (associated_tBdRPlus_xi.symm.dvd.trans h)⟩)
    (fun g => ?_) (fun g hg κ => ?_) (fun x hx => ?_) (fun x i hi hx => ?_) a b u h
  · rw [thetaBdR_algClosureToBdRPlus]; exact cyclotomicCharacter_padicComplex_ne_zero g
  · exact (galois_algClosureToBdRPlus g _).trans (congrArg (fD p) ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ κ.2))
  · obtain ⟨κ, k1, k2⟩ := (tate _ o x).1 hx
    exact ⟨⟨κ, fix_F k1⟩, (thetaBdR_algClosureToBdRPlus _).trans k2.symm⟩
  · refine (tate _ o x).2 i hi fun g hg => ?_
    rw [hx g hg, thetaBdR_algClosureToBdRPlus, coe_epsL_zpow_eq_eC_zpow]; rfl

variable (F : PadicCoeffField p)
@[reducible] def algebraBdRPlus : Algebra F (BdRPlus p) := ((fD p).comp F.val.toRingHom).toAlgebra
@[reducible] def algebraIntegersField : Algebra (OE F) F := (toE F).toRingHom.toAlgebra
attribute [local instance] algebraBdRPlus algebraIntegersField
theorem locO : IsLocalization.Away (p : OE F) F :=
  (isLocalization_iff _ _).2 ⟨by
    rintro ⟨_, k, rfl⟩
    simpa using (IsUnit.mk0 (p : F) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow k,
  fun x => by
    obtain ⟨k, a, ha⟩ := exists_OE_coe_eq_pow_mul x
    exact ⟨⟨a, _, k, rfl⟩, Subtype.ext (by
      change (x : Qp p) * (((p : OE F) ^ k : OE F) : Qp p) = a
      rw [ha, mul_comm]; simp)⟩,
  fun h => ⟨1, congrArg _ (Subtype.ext (congrArg (fun x : F => (x : Qp p)) h))⟩⟩
attribute [local instance] locO
def coefficientFieldToPeriodRing₂ : F →+* BmaxPlusWithCoefficients p (OE F) := IsLocalization.Away.lift (p : OE F) (g := aB _) (by simpa using isUnit_p_bmaxPlusWithCoefficients)
theorem aF_toE (a : OE F) : coefficientFieldToPeriodRing₂ F (toE F a) = aB _ a := IsLocalization.Away.lift_eq _ _ a
theorem F_ext {T : Type} [CommRing T] {f g : F →+* T} (h : ∀ a, f (toE F a) = g (toE F a)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : OE F)) (RingHom.ext h)
@[reducible] def algB : Algebra F (BmaxPlusWithCoefficients p (OE F)) := (coefficientFieldToPeriodRing₂ F).toAlgebra
attribute [local instance] algB
def gF (g : Γ p) : BmaxPlusWithCoefficients p (OE F) →ₐ[F] BmaxPlusWithCoefficients p (OE F) := ⟨gB _ g, RingHom.congr_fun
  (F_ext F (f := (gB _ g).comp (coefficientFieldToPeriodRing₂ F)) fun a => by rw [RingHom.comp_apply, aF_toE]; exact (W.σ_a g a).trans (aF_toE F a).symm)⟩
def fF : BmaxPlusWithCoefficients p (OE F) →ₐ[F] BmaxPlusWithCoefficients p (OE F) := ⟨fB _, RingHom.congr_fun
  (F_ext F (f := (fB _).comp (coefficientFieldToPeriodRing₂ F)) fun a => by rw [RingHom.comp_apply, aF_toE]; exact (ART.f_aB (p := p) a).trans (aF_toE F a).symm)⟩
variable [FiniteDimensional ℚ_[p] F]
def cD (γ : Γ p) : BdRPlusWithCoefficients p (OE F) →+* BdRPlus p := (piD F.val).comp (gD _ γ)
def cF (γ : Γ p) : BmaxPlusWithCoefficients p (OE F) →ₐ[F] BdRPlus p := ⟨(cD F γ).comp (io (integers_isCoefficientRing F)), RingHom.congr_fun
  (F_ext F (f := ((cD F γ).comp (io (integers_isCoefficientRing F))).comp (coefficientFieldToPeriodRing₂ F)) fun a => by
    simp only [RingHom.comp_apply, aF_toE, io_rB_eq_rD, cD, gD_rD_eq_rD_galois, Mor.morphism_map_coeff, deRhamProj_coeff]; rfl)⟩
variable {F}
theorem crystallineComponent_eq_deRhamComponent (γ : Γ p) (y) : cF F γ y = cD F γ (io (integers_isCoefficientRing F) y) := rfl
theorem cD_gD (γ g : Γ p) (y) : cD F γ (gD _ g y) = cD F (γ * g) y :=
  congrArg (piD F.val) (gD_mul_apply γ g y).symm
theorem cD_fixing_mul {u : Γ p} (hu : u ∈ F.fixingSubgroup) (γ : Γ p) (y) :
    cD F (u * γ) y = σDp u (cD F γ y) := by
  have e : (u : Qp p →ₐ[ℚ_[p]] Qp p).comp F.val = F.val :=
    AlgHom.ext fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _ a.2
  have := deRhamProj_galois u F.val (gD _ γ y)
  rw [e, ← gD_mul_apply] at this
  exact this
theorem cF_gB (γ g : Γ p) (y) : cF F γ (gB _ g y) = cF F (γ * g) y := by
  rw [crystallineComponent_eq_deRhamComponent, ART.io_gB_eq_gD_io₂, cD_gD, crystallineComponent_eq_deRhamComponent]
theorem cF_gB_conj {u : Γ p} (hu : u ∈ F.fixingSubgroup) (γ : Γ p) (y) :
    cF F γ (gB _ (γ⁻¹ * u * γ) y) = σDp u (cF F γ y) := by
  rw [cF_gB, crystallineComponent_eq_deRhamComponent, crystallineComponent_eq_deRhamComponent, ← cD_fixing_mul hu]; congr 2; group
theorem cD_eq_piD (γ : Γ p) (y) :
    cD F γ y = σDp γ (piD (((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp F.val) y) := by
  rw [← deRhamProj_galois]
  exact congrArg (fun s => piD s (gD _ γ y)) (AlgHom.ext fun a => (γ.apply_symm_apply _).symm)
theorem cD_jD (γ : Γ p) (b) : cD F γ (jD p _ b) = σDp γ b := by rw [cD_eq_piD, deRhamProj_inclusion]
theorem cF_tB (γ : Γ p) : cF F γ (tB p _) = fD p (epsL γ) * Z.tD p := by
  rw [crystallineComponent_eq_deRhamComponent, ← ART.jD_tD_eq_io_tB, cD_jD, galois_tBdRPlus_eq_cyclotomic_mul]
omit [FiniteDimensional ℚ_[p] F] in
theorem ex_γ (σ : Sg F) : ∃ γ : Γ p, ((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp F.val = σ :=
  have ⟨δ, h⟩ := ex_ext σ
  ⟨δ⁻¹, AlgHom.ext h⟩
theorem eps_unit (g : Γ p) : IsUnit (fD p (epsL g)) := (Units.isUnit _).map _
theorem σ_dvd (g : Γ p) {m : ℕ} {x : BdRPlus p} (h : Z.tD p ^ m ∣ x) : Z.tD p ^ m ∣ σDp g x := by
  have := map_dvd (σDp g) h
  rw [map_pow, galois_tBdRPlus_eq_cyclotomic_mul, mul_pow] at this
  exact (dvd_mul_left _ _).trans this
theorem xi_pow_dvd_of_deRhamComponent {m : ℕ} {y} (h : ∀ γ, Z.tD p ^ m ∣ cD F γ y) : xiD p (OE F) ^ m ∣ y := by
  have : ∀ σ : Sg F, xiBdRPlus p ^ m ∣ piD σ y := fun σ => by
    obtain ⟨γ, rfl⟩ := ex_γ σ
    have := σ_dvd γ⁻¹ (h γ)
    rw [cD_eq_piD, ← σDp_mul, inv_mul_cancel, σDp_one] at this
    exact (associated_tBdRPlus_xi.pow_pow.symm.dvd).trans this
  choose v hv using this
  obtain ⟨w, hw⟩ := deRhamProj_bijective.2 v
  exact ⟨w, deRhamProj_ext fun σ => by rw [map_mul, map_pow, deRhamProj_xi, hv]; exact congrArg _ (congrFun hw σ).symm⟩
theorem t_pow_dvd_deRhamComponent_of_xi_pow_dvd {m : ℕ} {y} (h : xiD p (OE F) ^ m ∣ y) (γ) : Z.tD p ^ m ∣ cD F γ y := by
  rw [cD_eq_piD]
  refine σ_dvd _ (associated_tBdRPlus_xi.pow_pow.dvd.trans ?_)
  simpa only [map_pow, deRhamProj_xi] using map_dvd (piD _) h
omit [FiniteDimensional ℚ_[p] F] in
variable (F) in
theorem ex_l (c : ℕ) : ∃ l : BdRPlus p →ₗ[F] F, l (Z.tD p ^ c) = 1 ∧ ∀ b, Z.tD p ^ (c + 1) ∣ b → l b = 0 :=
  ex_l0 tBdRPlus_ne_zero (fun h => (h.map (thD p)).ne_zero th_t) c
end
end PerfectRingCohomology.CrystallineLiftingDimension
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Module

namespace PerfectRingCohomology.CrystallineLiftingDimension
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB

theorem eq_t_pow_mul_of_frobenius_eigen {c : ℕ} {x : BmaxPlusWithCoefficients p (OE F)} (h1 : fB _ x = (p : BmaxPlusWithCoefficients p (OE F)) ^ c * x)
    (h2 : ∀ γ, Z.tD p ^ c ∣ cF F γ x) : ∃ y : F, x = tB p (OE F) ^ c * coefficientFieldToPeriodRing₂ F y := by
  obtain ⟨a, k, e⟩ := (fs _ (integers_isCoefficientRing F)).fs2 c x h1 (by rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing F)]; exact xi_pow_dvd_of_deRhamComponent h2)
  have p0 : (p : F) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨((p : F) ^ k)⁻¹ * toE F a, (isUnit_p_bmaxPlusWithCoefficients.pow k).mul_left_cancel ?_⟩
  rw [e, mul_left_comm, ← map_natCast (coefficientFieldToPeriodRing₂ F), ← map_pow (coefficientFieldToPeriodRing₂ F), ← map_mul (coefficientFieldToPeriodRing₂ F),
    mul_inv_cancel_left₀ p0, aF_toE]
  rfl

theorem fs1' (h : ℕ) (b : BmaxPlusWithCoefficients p (OE F)) (y : BdRPlusWithCoefficients p (OE F)) : ∃ x : BmaxPlusWithCoefficients p (OE F),
    fB _ x - (p : BmaxPlusWithCoefficients p (OE F)) ^ h * x = b ∧ xiD p (OE F) ^ h ∣ io (integers_isCoefficientRing F) x - y := by
  have hO := integers_isCoefficientRing F
  obtain ⟨c, hc⟩ := (rg p _ hO).surj h
  obtain ⟨k, z, hz⟩ := exists_p_pow_mul_eq_mB b
  obtain ⟨w, -, w1, w2⟩ := hc ((p : BmaxPlusWithCoefficients p (OE F)) ^ (c + k) * b) ⟨z, by rw [pow_add, mul_assoc, hz]⟩
  obtain ⟨k', r, d, e⟩ := PadicHodge.D_bdd h y
  obtain ⟨_, hf⟩ := (fs _ hO).fs1 h
  obtain ⟨x, -, x1, x2⟩ := hf r
  rw [← coe_bmaxToDeRham_eq_iota hO] at w1 x2
  obtain ⟨u, hu⟩ := isUnit_p_bmaxPlusWithCoefficients (p := p) (A := OE F)
  have u1 : (p : BmaxPlusWithCoefficients p (OE F)) * u⁻¹.val = 1 := by rw [← hu, Units.mul_inv]
  have u2 : fB _ u⁻¹.val = u⁻¹.val := isUnit_p_bmaxPlusWithCoefficients.mul_left_cancel (by
    rw [u1, ← map_natCast (fB (OE F)), ← map_mul, u1, map_one])
  have u3 : ∀ m, u⁻¹.val ^ m * (p : BmaxPlusWithCoefficients p (OE F)) ^ m = 1 := fun m => by
    rw [← mul_pow, mul_comm, u1, one_pow]
  refine ⟨u⁻¹.val ^ (c + k) * w + u⁻¹.val ^ k' * x, ?_, ?_⟩
  · simp only [map_add, map_mul, map_pow, u2]
    have x1 : fB _ x = _ := x1
    linear_combination u⁻¹.val ^ (c + k) * w2 + u⁻¹.val ^ k' * x1 + b * u3 (c + k)
  · obtain ⟨a, ha⟩ := w1
    obtain ⟨a', ha'⟩ := x2
    have u4 := congrArg (io hO) (u3 k')
    simp only [map_add, map_mul, map_pow, map_natCast, map_one] at u4 ⊢
    refine ⟨io hO u⁻¹.val ^ (c + k) * a + io hO u⁻¹.val ^ k' * (a' - d), ?_⟩
    linear_combination io hO u⁻¹.val ^ (c + k) * ha + io hO u⁻¹.val ^ k' * (ha' - e) + y * u4

theorem exists_deRhamComponent_eq_of_equivariant (f : Γ p → BdRPlus p) (h : ∀ u ∈ F.fixingSubgroup, ∀ γ, f (u * γ) = σDp u (f γ)) :
    ∃ y : BdRPlusWithCoefficients p (OE F), ∀ γ, cD F γ y = f γ := by
  choose s hs using ex_γ (F := F)
  obtain ⟨y, hy⟩ := deRhamProj_bijective.2 fun σ => σDp (s σ)⁻¹ (f (s σ))
  refine ⟨y, fun γ => ?_⟩
  have hy : ∀ σ, piD σ y = _ := congrFun hy
  rw [cD_eq_piD, hy, ← σDp_mul, ← h, inv_mul_cancel_right]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => ?_
  have := AlgHom.congr_fun (hs (((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp F.val)) ⟨a, ha⟩
  exact (congrArg γ this).trans (γ.apply_symm_apply a)

variable {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))} {c : ℕ} {A0 : GL (Fin n) (BmaxPlusWithCoefficients p (OE F))}
theorem frobenius_inverse_periodMatrix (PQ : P * Q = tB p (OE F) ^ c • 1) (φP : P.map (fB _) = P * A0.val) :
    A0.val * Q.map (fB _) = (p : BmaxPlusWithCoefficients p (OE F)) ^ c • Q :=
  ART.matrix_left_cancel_of_mul_eq_smul_one (pow_mem (max _ (integers_isCoefficientRing F)).t_nzd c) PQ (by
    rw [← Matrix.mul_assoc, ← φP, ← Matrix.map_mul, PQ, map_smul_one, map_pow,
      (max _ (integers_isCoefficientRing F)).t_phi, Matrix.mul_smul, PQ, smul_smul, mul_pow,
      Matrix.map_one _ (map_zero _) (map_one _)])
theorem cPQ (PQ : P * Q = tB p (OE F) ^ c • 1) (s : Γ p) :
    P.map (cF F s) * Q.map (cF F s) = (fD p (epsL s) * Z.tD p) ^ c • 1 := by
  rw [← Matrix.map_mul, PQ, ← cF_tB (F := F), ← map_pow]
  ext i j; by_cases e : i = j <;> simp [e]
theorem eq_map_mul_periodMatrix_of_frobenius (PQ : P * Q = tB p (OE F) ^ c • 1) (φP : P.map (fB _) = P * A0.val)
    (Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))) (h1 : Y.map (fB _) = Y * A0.val)
    (h2 : ∀ s, ∃ X, Y.map (cF F s) = X * P.map (cF F s)) :
    ∃ x : Matrix (Fin n) (Fin n) F, Y = x.map (coefficientFieldToPeriodRing₂ F) * P := by
  have ht := pow_mem (max _ (integers_isCoefficientRing F)).t_nzd c
  have e1 : (Y * Q).map (fB _) = (p : BmaxPlusWithCoefficients p (OE F)) ^ c • (Y * Q) := by
    rw [Matrix.map_mul, h1, Matrix.mul_assoc, frobenius_inverse_periodMatrix PQ φP, Matrix.mul_smul]
  choose x hx using fun i j => eq_t_pow_mul_of_frobenius_eigen (x := (Y * Q) i j) (congrFun (congrFun e1 i) j) fun s => by
    obtain ⟨X, hX⟩ := h2 s
    have : (Y * Q).map (cF F s) = (fD p (epsL s) * Z.tD p) ^ c • X := by
      rw [Matrix.map_mul, hX, Matrix.mul_assoc, cPQ PQ, Matrix.mul_smul, Matrix.mul_one]
    refine Dvd.dvd.trans ?_ (dvd_of_eq (congrFun (congrFun this i) j).symm)
    exact (pow_dvd_pow_of_dvd (dvd_mul_left _ _) c).mul_right _
  refine ⟨.of x, right_cancel ht (mul_comm_of_smul ht PQ) ?_⟩
  rw [Matrix.mul_assoc, PQ, Matrix.mul_smul, Matrix.mul_one]
  exact Matrix.ext hx

theorem exists_matrix_frobenius_eq_and_component_eq (PQ : P * Q = tB p (OE F) ^ c • 1) (φP : P.map (fB _) = P * A0.val)
    (d : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))) (y : Γ p → Matrix (Fin n) (Fin n) (BdRPlus p))
    (hy : ∀ u ∈ F.fixingSubgroup, ∀ γ, y (u * γ) = (y γ).map (σDp u)) :
    ∃ Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)), Y.map (fB _) = (Y + d) * A0.val ∧
      ∀ s, ∃ X, Y.map (cF F s) = P.map (cF F s) * y s + X * P.map (cF F s) := by
  have hO := integers_isCoefficientRing F
  have ht := pow_mem (max _ hO).t_nzd c
  have QP := mul_comm_of_smul ht PQ
  choose w hw using fun i j => exists_deRhamComponent_eq_of_equivariant (F := F) (fun γ => y γ i j) fun u hu γ => by rw [hy u hu]; rfl
  choose X x1 x2 using fun i j => fs1' c ((p : BmaxPlusWithCoefficients p (OE F)) ^ c * (d * Q) i j)
    ((P.map (io hO) * Matrix.of w * Q.map (io hO)) i j)
  choose X' x2 using x2
  have x1 : (Matrix.of X).map (fB _) = (p : BmaxPlusWithCoefficients p (OE F)) ^ c • (Matrix.of X + d * Q) :=
    Matrix.ext fun i j => (sub_eq_iff_eq_add.1 (x1 i j)).trans (by simp [mul_add, add_comm])
  have x2 : (Matrix.of X).map (io hO) = P.map (io hO) * Matrix.of w * Q.map (io hO) +
      xiD p (OE F) ^ c • Matrix.of X' := Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (x2 i j)
  have x3 : (Matrix.of X * P).map (fB _) = (p : BmaxPlusWithCoefficients p (OE F)) ^ c •
      ((Matrix.of X * P + tB p (OE F) ^ c • d) * A0.val) := by
    rw [Matrix.map_mul, x1, φP, Matrix.smul_mul, ← Matrix.mul_assoc, add_mul, Matrix.mul_assoc d, QP,
      Matrix.mul_smul, Matrix.mul_one]
  have x4 : (Matrix.of X * P).map (io hO) = io hO (tB p (OE F)) ^ c • (P.map (io hO) * Matrix.of w) +
      xiD p (OE F) ^ c • (Matrix.of X' * P.map (io hO)) := by
    rw [Matrix.map_mul, x2, add_mul, Matrix.mul_assoc, ← Matrix.map_mul, QP, map_smul_one, map_pow,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have tx := (associated_io_tB_xiD hO).pow_pow (n := c)
  have x5 : ∀ m, ∃ a e, (Matrix.of X * P).map (fB (OE F))^[m] = Matrix.of X * P * a + tB p (OE F) ^ c • e :=
    fun m => by
      induction m with
      | zero => exact ⟨1, 0, by simp⟩
      | succ m ih =>
        obtain ⟨a, e, h⟩ := ih
        refine ⟨(p : BmaxPlusWithCoefficients p (OE F)) ^ c • (A0.val * a.map (fB _)),
          (p : BmaxPlusWithCoefficients p (OE F)) ^ c • (d * A0.val * a.map (fB _) + e.map (fB _)), ?_⟩
        rw [Function.iterate_succ', ← Matrix.map_map, h, Matrix.map_add _ (map_add _), Matrix.map_mul, x3,
          map_smul_one, map_pow, (max _ hO).t_phi, mul_pow]
        simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, smul_add, smul_smul, Matrix.mul_assoc,
          mul_comm, add_assoc]
  choose Y hY using fun i j => (rg p _ hO).tcrit c ((Matrix.of X * P) i j) fun m => by
    obtain ⟨a, e, h⟩ := x5 m
    have := congrFun (congrFun (congrArg (·.map (io hO)) h) i) j
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, x4, map_smul_one, map_pow, add_mul,
      Matrix.smul_mul, Matrix.smul_mul] at this
    rw [← coe_bmaxToDeRham_eq_iota hO]
    refine Dvd.dvd.trans ?_ (dvd_of_eq this.symm)
    exact dvd_add (dvd_add (tx.symm.dvd.mul_right _) (dvd_mul_right _ _)) (tx.symm.dvd.mul_right _)
  have hY : Matrix.of X * P = tB p (OE F) ^ c • Matrix.of Y := Matrix.ext hY
  refine ⟨.of Y, ?_, fun s => ?_⟩
  · rw [hY, map_smul_one, map_pow, (max _ hO).t_phi, mul_pow, ← smul_add, Matrix.smul_mul,
      smul_smul] at x3
    exact smul_cancel (mul_mem (isUnit_p_bmaxPlusWithCoefficients.pow c).mem_nonZeroDivisors ht) x3
  · obtain ⟨v, hv⟩ := tx
    rw [hY, map_smul_one, map_pow, ← hv, ← smul_smul, ← smul_add] at x4
    have nz := pow_mem (drs _ hO).nzd c
    rw [← hv] at nz
    have := congrArg (·.map (cD F s)) (smul_cancel (mul_mem_nonZeroDivisors.1 nz).1 x4)
    simp only [Matrix.map_add _ (map_add _), Matrix.map_mul, map_smul_one] at this
    refine ⟨cD F s v • (Matrix.of X').map (cD F s), this.trans ?_⟩
    rw [Matrix.smul_mul, show (Matrix.of w).map (cD F s) = y s from Matrix.ext fun i j => hw i j s]
    rfl
end
end PerfectRingCohomology.CrystallineLiftingDimension
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Module Matrix.GeneralLinearGroup

namespace PerfectRingCohomology.CrystallineLiftingDimension
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB
variable {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))} {c : ℕ} {H : Subgroup (Γ p)}
  {ρ : Γ p → GL (Fin n) (OE F)}

theorem cF_aF (γ : Γ p) (a : F) : cF F γ (coefficientFieldToPeriodRing₂ F a) = fD p a := (cF F γ).commutes a
theorem cF_aB (γ : Γ p) (a : OE F) : cF F γ (aB _ a) = fD p a := by rw [← aF_toE, cF_aF]; rfl
theorem c_act (γ : Γ p) {u : Γ p} (hu : u ∈ F.fixingSubgroup) (x : Matrix (Fin n) (Fin n) (OE F))
    (Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))) :
    (x.map (aB _) * Y.map (gB _ (γ⁻¹ * u * γ))).map (cF F γ) =
      x.map ((fD p).comp (OE F).val.toRingHom) * (Y.map (cF F γ)).map (σDp u) := by
  rw [Matrix.map_mul]
  congr 1 <;> ext i j
  exacts [cF_aB γ _, cF_gB_conj hu γ _]

theorem shape (γ : Γ p) (hH : ∀ u ∈ F.fixingSubgroup, γ⁻¹ * u * γ ∈ H) (inv : Inv H ρ P)
    (PQ : P * Q = tB p (OE F) ^ c • 1) (ht : IsHodgeTateLocal H (toL ρ)) (hom : Hom H ρ) :
    ∃ (lam : Fin n → ℕ) (G M : GL (Fin n) (BdRPlus p)),
      (∀ u ∈ F.fixingSubgroup, G.val.map (σDp u) = G.val) ∧
      P.map (cF F γ) * G.val = M.val * Matrix.diagonal (fun l => Z.tD p ^ lam l) ∧
      (∀ u ∈ F.fixingSubgroup, (ρ (γ⁻¹ * u * γ)).val.map ((fD p).comp (OE F).val.toRingHom) *
        M.val.map (σDp u) * Matrix.diagonal (fun l => fD p (epsL u) ^ lam l) = M.val) ∧
      HasHT H (toL ρ) γ (Finset.univ.val.map fun l => (lam l : ℤ)) := by
  have o := F.fixingSubgroup_isOpen
  have h1 : ∀ u ∈ F.fixingSubgroup, (ρ (γ⁻¹ * u * γ)).val.map ((fD p).comp (OE F).val.toRingHom) *
      (P.map (cF F γ)).map (σDp u) = P.map (cF F γ) := fun u hu => by
    rw [← c_act γ hu, inv _ (hH u hu)]
  obtain ⟨v, hv⟩ := ((associated_unit_mul_left _ _ (eps_unit γ)).trans associated_tBdRPlus_xi).pow_pow (n := c)
  obtain ⟨G, M₀, lam, -, g1, g2⟩ := core (bdRPlusProperties_holds p) n c _ (P.map (cF F γ)) (v.val • Q.map (cF F γ)) o
    (by rw [Matrix.mul_smul, cPQ PQ, smul_smul, mul_comm, hv]) fun u hu => ⟨map _ (ρ _), h1 u hu⟩
  obtain ⟨w, hw⟩ := associated_tBdRPlus_xi (p := p)
  let D : GL (Fin n) (BdRPlus p) := ⟨.diagonal fun l => w.val ^ lam l, .diagonal fun l => w⁻¹.val ^ lam l,
    by simp [← mul_pow], by simp [← mul_pow]⟩
  have g1' : ∀ u ∈ F.fixingSubgroup, (map (fD p) G).val.map (σDp u) = (map (fD p) G).val :=
    fun u hu => Matrix.ext fun i j =>
      (galois_algClosureToBdRPlus u _).trans (congrArg (fD p) (congrFun (congrFun (g1 u hu) i) j))
  have g2' : P.map (cF F γ) * (map (fD p) G).val =
      (M₀ * D).val * Matrix.diagonal (fun l => Z.tD p ^ lam l) := by
    rw [← coe_algClosureToBdRPlus] at g2
    rw [Units.val_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [← mul_pow, mul_comm w.val, hw]
    exact g2
  generalize M₀ * D = M at g2'
  have g3 : ∀ u ∈ F.fixingSubgroup, (ρ (γ⁻¹ * u * γ)).val.map ((fD p).comp (OE F).val.toRingHom) *
      M.val.map (σDp u) * Matrix.diagonal (fun l => fD p (epsL u) ^ lam l) = M.val := fun u hu => by
    have := congrArg (· * (map (fD p) G).val) (h1 u hu)
    rw [g2', Matrix.mul_assoc, ← g1' u hu, ← Matrix.map_mul, g2', Matrix.map_mul, ← Matrix.mul_assoc,
      Matrix.diagonal_map (map_zero _)] at this
    ext i l
    have e := congrFun (congrFun this i) l
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, map_pow, galois_tBdRPlus_eq_cyclotomic_mul, mul_pow, ← mul_assoc] at e
    rw [Matrix.mul_diagonal]
    exact mul_right_cancel₀ (pow_ne_zero _ tBdRPlus_ne_zero) e
  refine ⟨lam, _, M, g1', g2', g3, ?_⟩
  have := (((local_admissibility_laws p).res n H _ (toL ρ) (fun u => toL ρ (γ⁻¹ * u * γ)) 1 γ o hH (by simp)).2.2.2.1 ht).2 1
  rw [one_mul] at this
  refine (this _).2 (hasHT_of_invariant_columns 1 o (fun a ha b hb => ?_) o (fun v hv g _ => Matrix.ext fun i j =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hv _ ((ρ _).val i j).2.1) o le_rfl
    (M.val.map (thD p)) (M.isUnit.map (thD p).mapMatrix) _ fun g hg l => ?_)
  · rw [show γ⁻¹ * (a * b) * γ = γ⁻¹ * a * γ * (γ⁻¹ * b * γ) by group]
    simp only [toL, hom _ (hH a ha) _ (hH b hb), map_mul]
  · ext i
    have e6 := congrArg (thD p) (congrFun (congrFun (g3 g hg) i) l)
    rw [Matrix.mul_diagonal, mul_comm] at e6
    simp only [map_mul, map_pow, thetaBdR_algClosureToBdRPlus, Matrix.mul_apply, map_sum, Matrix.map_apply, thetaBdR_galois,
      RingHom.comp_apply] at e6
    simp only [twistedSemilinearAction, zpow_natCast, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact e6

theorem umod {T : Type} [CommRing T] (σ : T →+* T) {r Y X Pm : Matrix (Fin n) (Fin n) T}
    (G M : GL (Fin n) T) {e d : Fin n → T} (h1 : G.val.map σ = G.val)
    (h2 : Pm * G.val = M.val * Matrix.diagonal d) (h3 : r * M.val.map σ * Matrix.diagonal e = M.val)
    (h4 : Y - r * Y.map σ = X * Pm) (a b : Fin n) :
    d b ∣ σ ((M⁻¹.val * Y * G.val) a b) - e a * (M⁻¹.val * Y * G.val) a b := by
  have k1 : Matrix.diagonal e * (M⁻¹.val * r * M.val.map σ) = 1 := mul_eq_one_comm.1 (by
    rw [Matrix.mul_assoc _ r, Matrix.mul_assoc, h3, Units.inv_mul])
  have k2 : M⁻¹.val.map σ = Matrix.diagonal e * (M⁻¹.val * r) := by
    rw [← Matrix.one_mul (M⁻¹.val.map σ), ← k1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul,
      Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have k3 : (M⁻¹.val * Y * G.val).map σ - Matrix.diagonal e * (M⁻¹.val * Y * G.val) =
      -(Matrix.diagonal e * M⁻¹.val * X * M.val) * Matrix.diagonal d := by
    rw [Matrix.map_mul, Matrix.map_mul, h1, k2, neg_mul, Matrix.mul_assoc _ M.val, ← h2,
      sub_eq_iff_eq_add.1 h4]
    rw [← sub_eq_iff_eq_add.1 h4]
    have : r * Y.map σ = Y - X * Pm := by rw [← h4, sub_sub_cancel]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc r, this]
    simp only [sub_mul, mul_sub, Matrix.mul_assoc]
    abel
  have := congrFun (congrFun k3 a) b
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at this
  exact ⟨_, this.trans (mul_comm _ _)⟩

abbrev mA (F : PadicCoeffField p) (n : ℕ) : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)) :=
  (Algebra.ofId F _).mapMatrix
def rF (ρ : Γ p → GL (Fin n) (OE F)) (g : Γ p) : GL (Fin n) F := map (toE F).toRingHom (ρ g)
omit [FiniteDimensional ℚ_[p] F] in
theorem mA_rF (g : Γ p) : mA F n (rF ρ g).val = (ρ g).val.map (aB _) := Matrix.ext fun _ _ => aF_toE F _

theorem periodInvariants_finite {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K)
    (hH : ∀ γ : Γ p, ∀ u ∈ F.fixingSubgroup, γ⁻¹ * u * γ ∈ K.fixingSubgroup)
    (inv : Inv K.fixingSubgroup ρ P) (PQ : P * Q = tB p (OE F) ^ c • 1) :
    Module.Finite F (DD K.fixingSubgroup (mA F n) (fun g => (gF F g).mapMatrix) (rF ρ)) := by
  have hO := integers_isCoefficientRing F
  have I := iv' p _ K (PointClosedness.ffO (E := F) inferInstance) hK
  have QP := mul_comm_of_smul (pow_mem (max _ hO).t_nzd c) PQ
  choose s hs using ex_γ (F := F)
  let θ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)) →ₗ[F] (Sg F → Fin n → Fin n → BdRPlus p) :=
    LinearMap.pi fun σ => (cF F (s σ)).mapMatrix.toLinearMap ∘ₗ LinearMap.mulLeft F Q
  let L : (Sg F → Fin n → Fin n → F) →ₗ[F] (Sg F → Fin n → Fin n → BdRPlus p) :=
    LinearMap.pi fun σ => LinearMap.pi fun i => LinearMap.pi fun j =>
      LinearMap.toSpanSingleton F _ (cF F (s σ) (tB p _ ^ c)) ∘ₗ LinearMap.proj j ∘ₗ LinearMap.proj i ∘ₗ
        LinearMap.proj σ
  refine .of_injective ((θ ∘ₗ Submodule.subtype _).codRestrict (LinearMap.range L) fun Y => ?_)
    ((injective_iff_map_eq_zero _).2 fun Y h => Subtype.ext ?_)
  · obtain ⟨r, r1, r2⟩ := ART.exists_eq_mul_of_invariant hO I inv PQ (X := Y.1) fun g hg => by
      rw [← mA_rF]; exact Y.2 g hg
    choose x x1 x2 using fun σ i j => BreuilKisin.GaloisInvariantsOfPeriods.exists_eq_of_invariant_BdR F.fixingSubgroup_isOpen (x := cF F (s σ) (r i j))
      fun u hu => by rw [← cF_gB_conj hu, (I.fix _ (r1 i j)).2.2 _ (hH _ u hu)]
    refine ⟨fun σ i j => ⟨x σ i j, fix_F (x1 σ i j)⟩, funext fun σ => funext fun i => funext fun j => ?_⟩
    change (⟨x σ i j, fix_F (x1 σ i j)⟩ : F) • cF F (s σ) (tB p _ ^ c) = cF F (s σ) ((Q * Y.1) i j)
    rw [r2, ← Matrix.mul_assoc, QP, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
      map_mul, x2, mul_comm, Algebra.smul_def]
    rfl
  · have : Q * Y.1 = Q * 0 := Matrix.ext fun i j => by
      rw [Matrix.mul_zero]
      refine bmaxToDeRham_injective hO (deRhamProj_ext fun σ => ?_)
      have := congrArg (σDp (s σ)⁻¹) (show cF F (s σ) ((Q * Y.1) i j) = 0 from
        congrFun (congrFun (congrFun (congrArg Subtype.val h) σ) i) j)
      rw [crystallineComponent_eq_deRhamComponent, cD_eq_piD, ← σDp_mul, inv_mul_cancel, σDp_one, map_zero, hs] at this
      rw [this, Matrix.zero_apply, map_zero, map_zero]
    exact ART.matrix_left_cancel_of_mul_eq_smul_one (pow_mem (max _ hO).t_nzd c) QP this
end
end PerfectRingCohomology.CrystallineLiftingDimension
end
section

open Module

namespace PerfectRingCohomology.CrystallineLiftingDimension
noncomputable section
variable {Z R O L : Type} [CommRing Z] [CommRing R] [CommRing O] [CommRing L]
def dlift (x : R →+* O) (D : R →+ O) (h : ∀ a b, D (a * b) = x a * D b + D a * x b) :
    R →+* DualNumber O where
  toFun r := (x r, D r)
  map_one' := TrivSqZeroExt.ext (map_one x) (by simpa using h 1 1)
  map_mul' a b := TrivSqZeroExt.ext (map_mul x a b) ((h a b).trans (DualNumber.snd_mul (R := O) (x a, D a) (x b, D b)).symm)
  map_zero' := TrivSqZeroExt.ext (map_zero x) (map_zero D)
  map_add' a b := TrivSqZeroExt.ext (map_add x a b) (map_add D a b)
def dmap (φ : O →+* L) : DualNumber O →+* DualNumber L :=
  dlift (φ.comp (TrivSqZeroExt.fstHom O O O).toRingHom)
    (φ.toAddMonoidHom.comp (TrivSqZeroExt.sndHom O O).toAddMonoidHom) fun a b => by simp

def Der (x : R →+* L) (S : Set R) : Submodule L (R → L) where
  carrier := {D | (∀ a b, D (a * b) = x a * D b + D a * x b) ∧ (∀ a ∈ S, D a = 0) ∧
    ∀ a b, D (a + b) = D a + D b}
  add_mem' := fun {D D'} h h' => ⟨fun a b => by simp only [Pi.add_apply, h.1, h'.1]; ring,
    fun a ha => by simp [h.2.1 a ha, h'.2.1 a ha],
    fun a b => by simp only [Pi.add_apply, h.2.2, h'.2.2]; ring⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl, by simp⟩
  smul_mem' := fun c D h => ⟨fun a b => by simp only [Pi.smul_apply, h.1, smul_eq_mul]; ring,
    fun a ha => by simp [h.2.1 a ha], fun a b => by simp [h.2.2, mul_add]⟩

theorem exists_finite_family_derivation_eq_sum [Algebra Z R] [Algebra Z O] [IsNoetherianRing Z] [IsNoetherianRing R] [Module.Finite Z O]
    (x : R →ₐ[Z] O) (φ : O →+* L) {S : Set R} (hS : ∀ z : Z, algebraMap Z R z ∈ S) :
    ∃ (m : ℕ) (e : Fin m → R), ∀ r, ∃ c : Fin m → O, ∀ D ∈ Der (φ.comp x.toRingHom) S,
      D r = ∑ i, φ (c i) * D (e i) := by
  classical
  let := φ.toAlgebra
  let ev : R →+ (Der (φ.comp x.toRingHom) S → L) :=
    .mk' (fun r D => D.1 r) fun a b => funext fun D => D.2.2.2 a b
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (RingHom.ker x))
  obtain ⟨m', t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.range x.toLinearMap))
  choose u hu using fun i => (ht.le (Submodule.subset_span ⟨i, rfl⟩) : t i ∈ _)
  let N := Submodule.span O (Set.range (ev ∘ Fin.append s u))
  have h1 : ∀ r ∈ RingHom.ker x, ev r ∈ N := fun r hr => by
    rw [← hs] at hr
    induction hr using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact Submodule.subset_span ⟨Fin.castAdd _ i, by simp⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a b hb h =>
      have : x b = 0 := hs.le hb
      convert N.smul_mem (x a) h using 1
      exact funext fun D => (D.2.1 a b).trans (by simp [this, ev]; rfl)
  refine ⟨_, Fin.append s u, fun r => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (ht.ge ⟨r, rfl⟩)
  have h2 := h1 (r - ∑ i, c i • u i) (by
    simp only [RingHom.mem_ker, map_sub, map_sum, map_smul]
    exact sub_eq_zero.2 (hc.symm.trans (Finset.sum_congr rfl fun i _ => congrArg _ (hu i).symm)))
  have h3 : ev (∑ i, c i • u i) ∈ N := by
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    convert N.smul_mem (algebraMap Z O (c i)) (Submodule.subset_span ⟨Fin.natAdd _ i, rfl⟩) using 1
    refine funext fun D => ?_
    rw [Algebra.smul_def]
    refine (D.2.1 _ _).trans ?_
    simp [D.2.2.1 _ (hS _), ev]; rfl
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (add_mem h2 h3)
  rw [← map_add, sub_add_cancel] at ha
  refine ⟨a, fun D hD => ?_⟩
  have := congrFun ha ⟨D, hD⟩
  rw [Finset.sum_apply] at this
  exact this.symm

theorem finrank_derivations_baseChange {F L : Type} [Field F] [Field L] [Algebra F L] (x : R →+* F) (S : Set R)
    [Module.Finite F (Der x S)] {m : ℕ} (e : Fin m → R) (he : ∀ r, ∃ c : Fin m → F,
      ∀ D ∈ Der ((algebraMap F L).comp x) S, D r = ∑ i, c i • D (e i)) :
    finrank L (Der ((algebraMap F L).comp x) S) = finrank F (Der x S) := by
  classical
  let b := Module.finBasis F (Der x S)
  let ι : Der x S → Der ((algebraMap F L).comp x) S := fun D =>
    ⟨fun r => algebraMap F L (D.1 r), fun a b => by simp [D.2.1], fun a ha => by
      simp [D.2.2.1 a ha], fun a b => by simp [D.2.2.2]⟩
  have li : LinearIndependent L (ι ∘ b) := Fintype.linearIndependent_iff.2 fun l hl i => by
    refine (Module.forall_dual_apply_eq_zero_iff F _).1 fun f => ?_
    refine Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => f (l i))
      (Subtype.ext (funext fun r => ?_)) i
    have := congrArg (fun D : Der ((algebraMap F L).comp x) S => f (D.1 r)) hl
    simp only [ι, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, mul_comm (l _), ← Algebra.smul_def, map_sum, map_smul, Submodule.coe_zero,
      Pi.zero_apply, map_zero] at this ⊢
    simpa only [smul_eq_mul, mul_comm] using this
  have sp : ⊤ ≤ Submodule.span L (Set.range (ι ∘ b)) := fun D _ => by
    have m : ∀ D', ι D' ∈ Submodule.span L (Set.range (ι ∘ b)) := fun D' => by
      have : ι D' = ∑ i, algebraMap F L (b.repr D' i) • ι (b i) := Subtype.ext (funext fun r => by
        have := congrArg (fun D : Der x S => algebraMap F L (D.1 r)) (b.sum_repr D')
        simp only [ι, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          map_sum, map_mul] at this ⊢
        exact this.symm)
      rw [this]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let β := Basis.ofVectorSpace F L
    let κ : _ → Der x S := fun k => ⟨fun r => β.coord k (D.1 r), fun a b => by
      simp only [D.2.1, RingHom.comp_apply, mul_comm (D.1 a), ← Algebra.smul_def, map_add, map_smul]
      simp only [smul_eq_mul, mul_comm], fun a ha => by simp [D.2.2.1 a ha],
      fun a b => by simp [D.2.2.2]⟩
    let T := Finset.univ.biUnion fun i => (β.repr (D.1 (e i))).support
    have : D = ∑ k ∈ T, β k • ι (κ k) := Subtype.ext (funext fun r => by
      obtain ⟨c, hc⟩ := he r
      have h1 : (β.repr (D.1 r)).support ⊆ T := by
        rw [hc _ D.2, map_sum]
        refine Finsupp.support_finsetSum.trans (Finset.biUnion_mono fun i _ => ?_)
        rw [map_smul]; exact Finsupp.support_smul
      conv_lhs => rw [← β.linearCombination_repr (D.1 r), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ h1 _ (by simp)]
      simp [ι, κ, Finset.sum_apply, Algebra.smul_def, mul_comm])
    rw [this]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (m _)
  rw [finrank_eq_card_basis (Basis.mk li sp), Fintype.card_fin]
end
end PerfectRingCohomology.CrystallineLiftingDimension
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Module Matrix.GeneralLinearGroup

namespace PerfectRingCohomology.CrystallineLiftingDimension
noncomputable section
theorem inv_map {ι : Type} [Fintype ι] (f : ι → ℤ) :
    inv (Finset.univ.val.map f) = Fintype.card {ab : ι × ι // f ab.1 < f ab.2} := by
  have : ∀ s t : Multiset ι, s.map f ×ˢ t.map f = (s ×ˢ t).map (Prod.map f f) := fun s t => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, Multiset.map_map]
  rw [inv, this, Multiset.filter_map, Multiset.card_map, Fintype.card_subtype, ← Finset.product_val,
    Finset.univ_product_univ]
  rfl
theorem inv_shift (M : Multiset ℤ) (a : ℤ) : inv (M.map (· + a)) = inv M := by
  induction M using Quotient.inductionOn with
  | _ L =>
    have e : (L : Multiset ℤ) = Finset.univ.val.map L.get := by
      rw [Fin.univ_val_map, List.ofFn_get]
    change inv ((L : Multiset ℤ).map _) = inv (L : Multiset ℤ)
    rw [e, Multiset.map_map, inv_map, inv_map]
    simp

variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB
variable {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))} {c : ℕ} {ρ : Γ p → GL (Fin n) (OE F)}
abbrev CR (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE F)) (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))) :
    Submodule F (H → Matrix (Fin n) (Fin n) F) :=
  TrivializableCocycles H (mA F n) (fun g => (gF F g).mapMatrix) (rF ρ) P

theorem crDim {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K)
    (hH : ∀ γ : Γ p, ∀ u ∈ F.fixingSubgroup, γ⁻¹ * u * γ ∈ K.fixingSubgroup)
    (iP : Inv K.fixingSubgroup ρ P) (PQ : P * Q = tB p (OE F) ^ c • 1)
    (ht : IsHodgeTateLocal K.fixingSubgroup (toL ρ)) (hom : Hom K.fixingSubgroup ρ)
    {ι : Type} [Fintype ι] (γ : ι → Γ p) (cov : ∀ s, ∃ i, ∃ g ∈ K.fixingSubgroup, s = γ i * g)
    (uq : ∀ i i', ∀ g ∈ K.fixingSubgroup, γ i = γ i' * g → i = i') (μ : ι → Multiset ℤ)
    (hμ : ∀ i, HasHT K.fixingSubgroup (toL ρ) (γ i) (μ i)) :
    Module.Finite F (CR K.fixingSubgroup ρ P) ∧
      finrank F (CR K.fixingSubgroup ρ P) = n ^ 2 + ∑ i, inv (μ i) := by
  classical
  have hO := integers_isCoefficientRing F
  have tz := pow_mem (max _ hO).t_nzd c
  have I := iv' p _ K (PointClosedness.ffO (E := F) inferInstance) hK
  obtain ⟨A0, φP, a0⟩ := I.phi n c ρ P Q iP PQ
  choose lam G M g1 g2 g3 g4 using fun i => shape (γ i) (hH _) iP PQ ht hom
  choose l l1 l2 using ex_l F
  have := periodInvariants_finite hK hH iP PQ
  let U : ι → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)) →ₗ[F] Matrix (Fin n) (Fin n) (BdRPlus p) := fun i =>
    LinearMap.mulRight F (G i).val ∘ₗ LinearMap.mulLeft F (M i)⁻¹.val ∘ₗ (cF F (γ i)).mapMatrix.toLinearMap
  have hU : ∀ i Y, U i Y = (M i)⁻¹.val * Y.map (cF F (γ i)) * (G i).val := fun _ _ => rfl
  let J := Σ i : ι, {ab : Fin n × Fin n // (lam i ab.1 : ℤ) < lam i ab.2}
  let β : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)) →ₗ[F] (J → F) := LinearMap.pi fun x =>
    l (lam x.1 x.2.1.1) ∘ₗ Matrix.entryLinearMap F _ x.2.1.1 x.2.1.2 ∘ₗ U x.1
  have hβ : ∀ Y x, β Y x = l (lam x.1 x.2.1.1) (U x.1 Y x.2.1.1 x.2.1.2) := fun _ _ => rfl
  have lk : ∀ a b (κ : F) u, a < b → Z.tD p ^ b ∣ u - Z.tD p ^ a * fD p κ → l a u = κ :=
    fun a b κ u h e => by
      have := l2 a _ ((pow_dvd_pow _ h).trans e)
      rw [map_sub, mul_comm, show fD p κ * Z.tD p ^ a = κ • Z.tD p ^ a from rfl, map_smul, l1,
        smul_eq_mul, mul_one] at this
      exact sub_eq_zero.1 this
  have UP : ∀ i (X : Matrix (Fin n) (Fin n) (BdRPlus p)) a b, Z.tD p ^ lam i b ∣
      ((M i)⁻¹.val * (X * P.map (cF F (γ i))) * (G i).val) a b := fun i X a b => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_diagonal]
    exact dvd_mul_left _ _
  have key := finrank_trivializableCocycles_le K.fixingSubgroup (mA F n) (fun g => (gF F g).mapMatrix) (rF ρ) P (fF F).mapMatrix
    (fun s => (cF F s).mapMatrix) A0 γ β
    (fun g x => Matrix.ext fun i j => (gF F g).commutes _) (fun x => Matrix.ext fun i j => (fF F).commutes _)
    (fun g x => Matrix.ext fun i j => σB_φB g _) (fun s g x => Matrix.ext fun i j => cF_gB s g _)
    (fun g hg => by rw [mA_rF]; exact iP g hg) φP
    (fun g hg => Matrix.ext fun i j => (I.fix _ (a0 i j).1).2.2 g hg)
    (fun x hx => by
      have : mA F n x = 0 := right_cancel tz PQ (hx.trans (zero_mul _).symm)
      ext1 i j
      refine Subtype.ext ((fD p).injective ?_)
      rw [← cF_aF 1, show coefficientFieldToPeriodRing₂ F (x i j) = 0 from congrFun (congrFun this i) j, map_zero]
      exact (map_zero _).symm) cov (eq_map_mul_periodMatrix_of_frobenius PQ φP)
    (fun w hw h0 i => by
      have : ∀ a b, Z.tD p ^ lam i b ∣ U i w.2 a b := fun a b => by
        obtain ⟨κ, hκ⟩ := tmod F (lam i a) (lam i b) (U i w.2 a b) fun u hu =>
          umod (σDp u) (Y := w.2.map (cF F (γ i))) (X := (mA F n (w.1 ⟨_, hH (γ i) u hu⟩)).map (cF F (γ i)))
            (G i) (M i) (g1 i u hu) (g2 i) (g3 i u hu) (by
            have := congrArg (·.map (cF F (γ i))) (hw ⟨_, hH (γ i) u hu⟩)
            simp only [mA_rF, Matrix.map_sub _ (map_sub _)] at this
            rw [← c_act _ hu]
            exact this.trans Matrix.map_mul) a b
        by_cases h : lam i a < lam i b
        · have e := (lk _ _ _ _ h hκ).symm.trans (congrFun h0 ⟨i, (a, b), by exact_mod_cast h⟩)
          rwa [e, Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, mul_zero, sub_zero] at hκ
        · exact (dvd_sub_left ((pow_dvd_pow _ (not_lt.1 h)).mul_right _)).1 hκ
      choose V hV using this
      have e : (M i)⁻¹.val * w.2.map (cF F (γ i)) * (G i).val =
          Matrix.of V * Matrix.diagonal fun l => Z.tD p ^ lam i l := Matrix.ext fun a b => by
        rw [Matrix.mul_diagonal, mul_comm]; exact hV a b
      refine ⟨(M i).val * Matrix.of V * (M i)⁻¹.val, (G i).mul_left_inj.1 ?_⟩
      change w.2.map (cF F (γ i)) * _ = _ * P.map (cF F (γ i)) * _
      rw [Matrix.mul_assoc, g2, Matrix.mul_assoc, Units.inv_mul_cancel_left, Matrix.mul_assoc, ← e,
        Matrix.mul_assoc, Units.mul_inv_cancel_left])
    (fun Y hY => funext fun x => by
      obtain ⟨X, hX⟩ := hY x.1
      refine l2 _ _ ((pow_dvd_pow _ (by exact_mod_cast x.2.2)).trans (?_ : _ ∣ U x.1 Y _ _))
      rw [hU, show Y.map (cF F (γ x.1)) = _ from hX]
      exact UP _ _ _ _)
  refine ⟨key.1, (key.2.2 fun d v => ?_).trans ?_⟩
  · choose ix g hg e using cov
    have e1 : ∀ s, ∀ h ∈ K.fixingSubgroup, ix (s * h) = ix s := fun s h hh =>
      uq _ _ (g s * h * (g (s * h))⁻¹) (mul_mem (mul_mem (hg _) hh) (inv_mem (hg _))) (by
        rw [← mul_assoc, ← mul_assoc, ← e s, eq_mul_inv_iff_mul_eq, ← e])
    have e2 : ∀ i, ix (γ i) = i := fun i => (uq _ _ _ (hg _) (e _)).symm
    let V : ι → Matrix (Fin n) (Fin n) (BdRPlus p) := fun i => .of fun a b =>
      fD p (if h : (lam i a : ℤ) < lam i b then v ⟨i, (a, b), h⟩ else 0 : F)
    obtain ⟨Y, y1, y2⟩ := exists_matrix_frobenius_eq_and_component_eq PQ φP d (fun s => (G (ix s)).val * V (ix s) * (G (ix s))⁻¹.val)
      fun u hu s => by
        rw [show u * s = s * (s⁻¹ * u * s) by group, e1 _ _ (hH s u hu), Matrix.map_mul, Matrix.map_mul,
          g1 _ u hu]
        congr 2
        · ext a b
          exact ((galois_algClosureToBdRPlus u _).trans (congrArg (fD p)
            ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _ (Subtype.prop _)))).symm
        · refine Units.inv_eq_of_mul_eq_one_right ?_
          rw [← g1 _ u hu, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    refine ⟨Y, _, y1, y2, fun s h hh => by simp only [e1 s h hh], funext fun ⟨i, ⟨a, b⟩, h⟩ => ?_⟩
    obtain ⟨X, hX⟩ := y2 (γ i)
    refine lk _ (lam i b) _ _ (by exact_mod_cast h) ?_
    change _ ∣ U i Y a b - _
    rw [hU, hX, e2, mul_add, add_mul, Matrix.add_apply, add_sub_right_comm]
    refine dvd_add (dvd_of_eq ?_ |> (dvd_zero _).trans) (UP _ _ _ _)
    simp only [← Matrix.mul_assoc]
    rw [Units.inv_mul_cancel_right, Matrix.mul_assoc _ _ (G i).val, g2, Units.inv_mul_cancel_left,
      Matrix.diagonal_mul, eq_comm, sub_eq_zero]
    simp only [V, Matrix.of_apply, dif_pos h]
  · rw [finrank_matrix, finrank_pi, Fintype.card_sigma, finrank_self, Fintype.card_fin, mul_one, _root_.sq]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← inv_map fun a => (lam i a : ℤ)]
    exact congrArg inv (Multiset.ext.2 fun a => (g4 i a).trans (hμ i a).symm)
end
end PerfectRingCohomology.CrystallineLiftingDimension
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Module Matrix.GeneralLinearGroup

namespace PerfectRingCohomology.CrystallineLiftingDimension
noncomputable section
section
variable {G R A A' T₀ T T' : Type} [Group G] [CommRing R] [CommRing A] [Algebra R A] [CommRing T₀]
  [CommRing A'] [Algebra R A'] [CommRing T] [CommRing T'] {d d' : ℕ}
  {e : Basis (Fin d) R A} {e' : Basis (Fin d') R A'} {z : R →+* T₀} {σ₀ : G → T₀ →+* T₀}
theorem ex_S {X : TensorByCoordinates e z σ₀ T} {X' : TensorByCoordinates e' z σ₀ T'} {x : A →+* A'} {f : T →+* T'}
    (h : X.IsTensorOneMorphism X' x f) (l : A →ₗ[R] A') (hl : ∀ a b, l (a * b) = x a * l b + l a * x b) :
    ∃ S : T →+ T', (∀ a, S (X.a a) = X'.a (l a)) ∧ (∀ g t, S (X.σ g t) = X'.σ g (S t)) ∧
      ∀ t t', S (t * t') = f t * S t' + S t * f t' := by
  let S : T →+ T' := (AddMonoidHom.mk' (fun b : Fin d → T₀ => ∑ i, X'.a (l (e i)) * X'.j (b i))
    fun b b' => by simp [mul_add, Finset.sum_add_distrib]).comp X.co.symm.toAddMonoidHom
  have hS : ∀ a b, S (X.a a * X.j b) = X'.a (l a) * X'.j b := fun a b => by
    rw [X.co_pure]
    conv_rhs => rw [← e.sum_repr a]
    simp only [map_sum, map_smul]
    simp only [S, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
      AddMonoidHom.mk'_apply, Algebra.smul_def, map_mul, X'.alg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨S, fun a => by simpa using hS a 1, fun g => X.ext (f := S.comp (X.σ g).toAddMonoidHom)
    (g := (X'.σ g).toAddMonoidHom.comp S) fun a b => by simp [hS, TensorByCoordinates.σa, TensorByCoordinates.σj], fun t t' => ?_⟩
  obtain ⟨b, rfl⟩ := X.co.surjective t
  obtain ⟨b', rfl⟩ := X.co.surjective t'
  simp only [TensorByCoordinates.co_eq, Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, ← map_mul X.a, ← map_mul X.j, hS, hS, hS, hl]
  simp only [map_mul, map_add, h.1, h.2]
  ring
theorem S_mul {n : ℕ} {f : T →+* T'} {S : T →+ T'} (h : ∀ t t', S (t * t') = f t * S t' + S t * f t')
    (X Y : Matrix (Fin n) (Fin n) T) : (X * Y).map S = X.map f * Y.map S + X.map S * Y.map f := by
  ext i j; simp [Matrix.mul_apply, h, Finset.sum_add_distrib]
theorem dvd_mulM {n : ℕ} {a : T} {X : Matrix (Fin n) (Fin n) T} (h : ∀ i j, a ∣ X i j)
    (Y : Matrix (Fin n) (Fin n) T) (i j) : a ∣ (X * Y) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => (h i k).mul_right _
end

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem hom_inv {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) {H : Subgroup (Γ p)}
    {ρ : Γ p → GL (Fin n) A} {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {c : ℕ} (h : Inv H ρ P)
    (PQ : P * Q = tB p A ^ c • 1) : Hom H ρ := fun a ha b hb => by
  have e : (ρ (a * b)).val.map (aB A) * P.map (gB A (a * b)) =
      (ρ a * ρ b).val.map (aB A) * P.map (gB A (a * b)) := by
    rw [h _ (mul_mem ha hb), Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
    conv_lhs => rw [← h a ha, ← h b hb, Matrix.map_mul]
    congr 2 <;> ext i j
    exacts [W.σ_a a _, (σB_mul a b _).symm]
  have nz : gB A (a * b) (tB p A ^ c) ∈ nonZeroDivisors (BmaxPlusWithCoefficients p A) := by
    rw [map_pow, W.σ_t]
    exact pow_mem (mul_mem (isUnit_bmaxPlus_padicInt_of_ne_zero (W.chi_ne _)).mem_nonZeroDivisors (max A hA).t_nzd) c
  have := right_cancel nz (Q := Q.map (gB A (a * b))) (by
    rw [← Matrix.map_mul, PQ, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _)]) e
  exact Units.ext (Matrix.map_injective ((max A hA).inj.comp (coord A hA).inj) this)

variable (F : PadicCoeffField p)
def IntegerDualNumber : Type := DualNumber (OE F)
instance : CommRing (IntegerDualNumber F) := inferInstanceAs (CommRing (DualNumber (OE F)))
instance : Algebra ℤ_[p] (IntegerDualNumber F) := inferInstanceAs (Algebra _ (DualNumber (OE F)))
def yD : IntegerDualNumber F →ₐ[ℤ_[p]] OE F := TrivSqZeroExt.fstHom _ _ _
def integerDualNumberInl : OE F →ₐ[ℤ_[p]] IntegerDualNumber F := TrivSqZeroExt.inlAlgHom _ _ _
def sD : IntegerDualNumber F →ₗ[ℤ_[p]] OE F := (TrivSqZeroExt.sndHom (OE F) (OE F)).restrictScalars ℤ_[p]
def eN : IntegerDualNumber F := DualNumber.eps
theorem sD_mul (a b : IntegerDualNumber F) : sD F (a * b) = yD F a * sD F b + sD F a * yD F b :=
  (DualNumber.snd_mul a b).trans rfl
theorem yD_oD (a) : yD F (integerDualNumberInl F a) = a := rfl
theorem sD_o (a) : sD F (integerDualNumberInl F a) = 0 := rfl
theorem yD_eN : yD F (eN F) = 0 := rfl
theorem sD_e : sD F (eN F) = 1 := rfl
theorem eN_mul_self : eN F * eN F = 0 := DualNumber.eps_mul_eps
theorem integerDualNumber_ext {a b : IntegerDualNumber F} (h : yD F a = yD F b) (h' : sD F a = sD F b) : a = b :=
  TrivSqZeroExt.ext h h'
variable [FiniteDimensional ℚ_[p] F]
theorem integerDualNumber_thickening : Thick (integerDualNumberInl F) (yD F) :=
  ⟨⟨inferInstanceAs (Module.Finite ℤ_[p] (OE F × OE F)), inferInstanceAs (Module.Free ℤ_[p] (OE F × OE F))⟩,
    AlgHom.ext fun _ => rfl, fun c hc => ⟨2, integerDualNumber_ext F (by simp [hc]) (by simp [_root_.sq, sD_mul, hc])⟩⟩
variable {F}
attribute [local instance] algebraBdRPlus algB
variable {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))} {c : ℕ}
def firstOrderDeformationCocycle (ρ : Γ p → GL (Fin n) (IntegerDualNumber F)) (g : Γ p) : Matrix (Fin n) (Fin n) F :=
  ((ρ g).val.map fun a => toE F (sD F a)) * (rF (psh (yD F).toRingHom ρ) g)⁻¹.val

theorem cocycle_mem_crystalline {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) {ρ : Γ p → GL (Fin n) (IntegerDualNumber F)} {h : ℕ}
    (a : TPowMemSpanInvariants K.fixingSubgroup ρ h) (iP : Inv K.fixingSubgroup (psh (yD F).toRingHom ρ) P)
    (PQ : P * Q = tB p (OE F) ^ c • 1) :
    (fun g : K.fixingSubgroup => firstOrderDeformationCocycle ρ g) ∈ CR K.fixingSubgroup (psh (yD F).toRingHom ρ) P := by
  have th := integerDualNumber_thickening F
  have ffO := PointClosedness.ffO (E := F) inferInstance
  have := th.ff.1
  have := th.ff.2
  have F1 := (fn p _ th.ff).2 _ (Module.finBasis ℤ_[p] (IntegerDualNumber F))
  have F2 := (fn p _ ffO).2 _ (Module.finBasis ℤ_[p] (OE F))
  obtain ⟨P', p1, p2⟩ := exists_invariant_matrix_lift hK (integers_isCoefficientRing F) F2 (iv' p _ K ffO hK) _ _ th.sec a iP PQ
  obtain ⟨S, s1, s2, s3⟩ := ex_S (mrB F1 F2 (yD F)) (sD F) (sD_mul F)
  refine (mem_trivializableCocycles _ _ _ _ _).2 ⟨P'.map S, fun g => ?_⟩
  have e := congrArg (·.map S) (p1 g g.2)
  simp only [S_mul s3] at e
  have e1 : (P'.map (gB _ g)).map (mx (yD F)).B = P.map (gB _ g) := by
    rw [← p2]; ext i j; exact coeffMap_galois_comm _ _ _
  have e2 : mA F n (rF (psh (yD F).toRingHom ρ) g)⁻¹.val * P = P.map (gB _ g) := by
    conv_lhs => rw [← iP g g.2, ← mA_rF, ← Matrix.mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [firstOrderDeformationCocycle, map_mul, Matrix.mul_assoc, e2, sub_eq_iff_eq_add', mA_rF]
  refine e.symm.trans ?_
  rw [e1]
  congr 2 <;> ext i j
  exacts [x_aB _ _, s2 _ _, (s1 _).trans (aF_toE F _).symm]

theorem intF (c : ℕ) : ∃ κ, ∀ (m : ℕ) (z : AmaxWithCoefficients p (OE F)) (x : F), (p : AmaxWithCoefficients p (OE F)) ^ (m + κ) ∣ z →
    mB p _ z = tB p _ ^ c * coefficientFieldToPeriodRing₂ F x → ∃ a : OE F, x = toE F ((p : OE F) ^ m * a) := by
  obtain ⟨κ, hκ⟩ := (max _ (integers_isCoefficientRing F)).fs3 c
  refine ⟨κ, fun m z x ⟨w, hw⟩ e => ?_⟩
  obtain ⟨k, a, ha⟩ := exists_OE_coe_eq_pow_mul x
  have ha : toE F a = (p : F) ^ k * x := Subtype.ext (ha.trans (by simp))
  obtain ⟨b, hb⟩ := hκ a (k + m) ⟨w, by
    change _ * aB _ a = _ * mB p _ w
    rw [← aF_toE, ha, map_mul, map_pow, map_natCast, mul_left_comm, ← e, hw, map_mul, map_pow, map_natCast]
    ring⟩
  refine ⟨b, mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) ?_⟩
  rw [← ha, hb]; simp only [map_mul, map_pow, map_natCast]; ring
omit [FiniteDimensional ℚ_[p] F] in
theorem exists_integral_matrix_p_pow_smul (Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))) : ∃ (k : ℕ) (Z : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p (OE F))),
    Z.map (mB p _) = (p : BmaxPlusWithCoefficients p (OE F)) ^ k • Y := by
  choose k z h using fun i : Fin n × Fin n => exists_p_pow_mul_eq_mB (Y i.1 i.2)
  obtain ⟨c, hc⟩ := (Set.finite_range k).bddAbove
  refine ⟨c, .of fun i j => p ^ (c - k (i, j)) * z (i, j), Matrix.ext fun i j => ?_⟩
  simp only [Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast, ← h, Matrix.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hc ⟨_, rfl⟩)]

theorem exists_integral_cocycle_of_crystalline {H : Subgroup (Γ p)} {τ : Γ p → GL (Fin n) (OE F)} (PQ : P * Q = tB p (OE F) ^ c • 1)
    (ct : IsPadicContinuousAtOne H τ) {x} (hx : x ∈ CR H τ P) : ∃ (N : ℕ) (a : H → Matrix (Fin n) (Fin n) (OE F)),
      (∀ g, (a g).map (toE F) = (p : F) ^ N • x g) ∧ ∀ k : ℕ, ∃ U : Subgroup (Γ p),
        IsOpen (U : Set (Γ p)) ∧ ∀ g : H, g.1 ∈ U → ∀ i j, (p : OE F) ^ k ∣ a g i j := by
  obtain ⟨Y, hY⟩ := (mem_trivializableCocycles _ _ _ _ _).1 hx
  obtain ⟨k, Y', y1⟩ := exists_integral_matrix_p_pow_smul Y
  obtain ⟨k', Q', q1⟩ := exists_integral_matrix_p_pow_smul Q
  obtain ⟨κ, hκ⟩ := intF (F := F) c
  let α : OE F →+* AmaxWithCoefficients p (OE F) := (algebraMap (AinfWithCoefficients p _) _).comp (aR p _)
  let Z : H → Matrix (Fin n) (Fin n) (AmaxWithCoefficients p (OE F)) := fun g =>
    (Y' - (τ g).val.map α * Y'.map (mσ _ g.1).M) * Q'
  have hZ : ∀ g i j, mB p _ ((p : AmaxWithCoefficients p (OE F)) ^ κ * Z g i j) = tB p _ ^ c * coefficientFieldToPeriodRing₂ F (((p : F) ^ (κ + (k + k')) • x g) i j) :=
    fun g i j => by
      have e1 : (Y'.map (mσ _ g.1).M).map (mB p _) = (p : BmaxPlusWithCoefficients p (OE F)) ^ k • Y.map (gB _ g) := by
        rw [← map_natCast (gB (OE F) g.1), ← map_pow, ← map_smul_one, ← y1]
        ext i j; exact (Mor.B_alg _ _).symm
      have e2 : (Z g).map (mB p _) = ((p : BmaxPlusWithCoefficients p (OE F)) ^ (k + k') * tB p _ ^ c) • mA F n (x g) := by
        have := hY g
        rw [mA_rF] at this
        rw [Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_mul, y1, q1, e1, Matrix.mul_smul,
          Matrix.mul_smul, ← smul_sub, Matrix.smul_mul, smul_smul]
        refine (congrArg (fun u => _ • (u * Q)) this).trans ?_
        rw [Matrix.mul_assoc, PQ, Matrix.mul_smul, Matrix.mul_one, smul_smul, pow_add, mul_comm (_ ^ k')]
      have e3 : mB p _ (Z g i j) = _ * coefficientFieldToPeriodRing₂ F (x g i j) := congrFun (congrFun e2 i) j
      simp only [map_mul, map_pow, map_natCast, e3, Matrix.smul_apply, smul_eq_mul]
      ring
  choose a ha using fun g i j => hκ 0 _ _ (by simp) (hZ g i j)
  simp only [pow_zero, one_mul] at ha
  refine ⟨_, fun g => .of (a g), fun g => Matrix.ext fun i j => (ha g i j).symm, fun m => ?_⟩
  obtain ⟨U, u1, u2⟩ := ct m
  obtain ⟨V, v1, v2⟩ := open_fin fun i : Fin n × Fin n => (max _ (integers_isCoefficientRing F)).cont (Y' i.1 i.2) m
  refine ⟨U ⊓ V, u1.inter v1, fun g hg i j => ?_⟩
  obtain ⟨b, hb⟩ := hκ m _ _ (by
    rw [pow_add, mul_comm]
    refine mul_dvd_mul_left _ (dvd_mulM (fun i j => ?_) _ _ _)
    have : Y' - (τ g).val.map α * Y'.map (mσ _ g.1).M =
        -(Y'.map (mσ _ g.1).M - Y') - ((τ g).val - 1).map α * Y'.map (mσ _ g.1).M := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), sub_mul, one_mul]; abel
    rw [this]
    exact dvd_sub (dvd_neg.2 (v2 _ hg.2 (i, j))) (dvd_mulM (fun i j => by
      simpa using map_dvd α (u2 _ hg.1 g.2 i j)) _ _ _)) (hZ g i j)
  exact ⟨b, Subtype.ext (congrArg (fun y : F => (y : Qp p)) ((ha g i j).symm.trans hb))⟩
end
end PerfectRingCohomology.CrystallineLiftingDimension
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Module Matrix.GeneralLinearGroup

namespace PerfectRingCohomology.CrystallineLiftingDimension
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F]
attribute [local instance] algebraBdRPlus algB
variable {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))} {c : ℕ}

theorem unit_eps {T : Type} [CommRing T] {e : T} (h : e * e = 0) (a : Matrix (Fin n) (Fin n) T) :
    (1 + e • a) * (1 - e • a) = 1 := by
  simp [mul_sub, add_mul, smul_smul, h]

theorem inv_eps {T T' : Type} [CommRing T] [CommRing T'] (s : T →+* T') {e : T'} (h : e * e = 0)
    {τ a P Y P₁ Y₁ : Matrix (Fin n) (Fin n) T} (h1 : τ * P₁ = P) (h2 : Y = a * P + τ * Y₁) :
    (τ.map s + e • (a * τ).map s) * (P₁.map s + e • Y₁.map s) = P.map s + e • Y.map s := by
  subst h2 h1
  simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, h, zero_smul,
    add_zero, Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.mul_assoc, add_assoc]

theorem exists_deformation_of_crystalline_cocycle {H : Subgroup (Γ p)} {τ : Γ p → GL (Fin n) (OE F)} (iP : Inv H τ P)
    (PQ : P * Q = tB p (OE F) ^ c • 1) (ct : IsPadicContinuousAtOne H τ) {x} (hx : x ∈ CR H τ P) :
    ∃ (N h : ℕ) (ρ : Γ p → GL (Fin n) (IntegerDualNumber F)), psh (yD F).toRingHom ρ = τ ∧ IsCrystallineWithBasis H ρ h ∧ IsCrystallineWithBasis H τ h ∧
      Hom H ρ ∧ IsPadicContinuousAtOne H ρ ∧ ∀ g : H, firstOrderDeformationCocycle ρ g = (p : F) ^ N • x g := by
  classical
  obtain ⟨N, a, a1, a2⟩ := exists_integral_cocycle_of_crystalline PQ ct hx
  obtain ⟨Y, hY⟩ := (mem_trivializableCocycles _ _ _ _ _).1 (Submodule.smul_mem _ ((p : F) ^ N) hx)
  have th := integerDualNumber_thickening F
  have ffO := PointClosedness.ffO (E := F) inferInstance
  have := th.ff.1
  have := th.ff.2
  have F1 := (fn p _ th.ff).2 _ (Module.finBasis ℤ_[p] (IntegerDualNumber F))
  have F2 := (fn p _ ffO).2 _ (Module.finBasis ℤ_[p] (OE F))
  have b1 := (mrB F1 F2 (yD F)).sec (mrB F2 F1 (integerDualNumberInl F)) fun _ => rfl
  have b2 := fun t => (mrB F1 F2 (yD F)).nil (mrB F2 F1 (integerDualNumberInl F)) (fun _ => rfl) th.nil (t := t)
  let ε := eN F
  have εε : ε * ε = 0 := eN_mul_self F
  let a' : Γ p → Matrix (Fin n) (Fin n) (OE F) := fun g => if h : g ∈ H then a ⟨g, h⟩ else 0
  have ha : ∀ g : H, a' g = a g := fun g => dif_pos g.2
  let ρ : Γ p → GL (Fin n) (IntegerDualNumber F) := fun g => ⟨1 + ε • (a' g).map (integerDualNumberInl F), _, unit_eps εε _,
    mul_eq_one_comm.1 (unit_eps εε _)⟩ * map (integerDualNumberInl F).toRingHom (τ g)
  have hρ : ∀ g, (ρ g).val = (τ g).val.map (integerDualNumberInl F) + ε • (a' g * (τ g).val).map (integerDualNumberInl F) := fun g => by
    rw [Matrix.map_mul, ← Matrix.smul_mul, Units.val_mul, add_mul, one_mul]; rfl
  have r1 : psh (yD F).toRingHom ρ = τ := funext fun g => Units.ext (Matrix.ext fun i j => by
    change yD F ((ρ g).val i j) = _
    rw [hρ]; simp [ε, yD_oD, yD_eN])
  have r2 : ∀ g i j, sD F ((ρ g).val i j) = (a' g * (τ g).val) i j := fun g i j => by
    rw [hρ, Matrix.add_apply, Matrix.smul_apply, map_add, smul_eq_mul, sD_mul]
    simp [ε, yD_oD, yD_eN, sD_o, sD_e]
  let s := (mx (p := p) (integerDualNumberInl F)).B
  let P' := P.map s + aB (p := p) _ ε • Y.map s
  have sg : ∀ g (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))), (X.map s).map (gB _ g) = (X.map (gB _ g)).map s :=
    fun g X => Matrix.ext fun i j => (coeffMap_galois_comm _ g _).symm
  have sa : ∀ X : Matrix (Fin n) (Fin n) (OE F), 
      (X.map (integerDualNumberInl F)).map (aB (p := p) (IntegerDualNumber F)) = (X.map (aB (OE F))).map s :=
    fun X => Matrix.ext fun i j => (x_aB (p := p) (integerDualNumberInl F) (X i j)).symm
  have i' : Inv H ρ P' := fun g hg => by
    have e := hY ⟨g, hg⟩
    rw [mA_rF, Pi.smul_apply, ← a1, ← ha, show mA F n ((a' g).map (toE F)) = (a' g).map (aB _) from
      Matrix.ext fun i j => aF_toE F _, sub_eq_iff_eq_add] at e
    have e1 : (ρ g).val.map (aB _) = ((τ g).val.map (aB _)).map s + aB (p := p) _ ε •
        ((a' g).map (aB _) * (τ g).val.map (aB _)).map s := by
      rw [hρ, Matrix.map_add _ (map_add _), map_smul_one, sa, sa, Matrix.map_mul]
    have e2 : P'.map (gB _ g) = (P.map (gB _ g)).map s + aB (p := p) _ ε • (Y.map (gB _ g)).map s := by
      rw [← sg, ← sg]
      refine (Matrix.map_add _ (map_add _) _ _).trans (congrArg _ ((map_smul_one _ _ _).trans ?_))
      exact congrArg (· • _) (W.σ_a g ε)
    rw [e1, e2]
    exact inv_eps s (by rw [← map_mul, εε, map_zero]) (iP g hg) e
  have p1 : P'.map (mx (yD F)).B = P := by
    rw [Matrix.map_add _ (map_add _), map_smul_one, x_aB, show yD F ε = 0 from rfl, map_zero, zero_smul,
      add_zero]
    ext i j; exact b1 _
  obtain ⟨k, Q', PQ'⟩ := lift_inv b1 b2 P' Q _ (by rw [p1]; exact PQ)
  rw [map_pow, coeffMap_period_t, ← pow_mul] at PQ'
  refine ⟨N, _, ρ, r1, ⟨P', Q', i', PQ'⟩, ⟨P, Q'.map (mx (yD F)).B, iP, ?_⟩,
    hom_inv (fn p _ th.ff).1 i' PQ', fun m => ?_, fun g => ?_⟩
  · rw [← p1, ← Matrix.map_mul, PQ', map_smul_one, map_pow, coeffMap_period_t,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · obtain ⟨U, u1, u2⟩ := ct m
    obtain ⟨V, v1, v2⟩ := a2 m
    refine ⟨U ⊓ V, u1.inter v1, fun g hg hH i j => ?_⟩
    rw [hρ, add_sub_right_comm, ← Matrix.map_one (integerDualNumberInl F) (map_zero _) (map_one _),
      ← Matrix.map_sub _ (map_sub _)]
    refine dvd_add ?_ (Dvd.dvd.mul_left ?_ _)
    · simpa using map_dvd (integerDualNumberInl F) (u2 g hg.1 hH i j)
    · have := dvd_mulM (v2 ⟨g, hH⟩ hg.2) (τ g).val i j
      rw [← ha] at this
      simpa using map_dvd (integerDualNumberInl F) this
  · rw [firstOrderDeformationCocycle, r1, ← a1, ← ha, Units.mul_inv_eq_iff_eq_mul]
    exact (Matrix.ext fun i j => congrArg (toE F) (r2 g i j)).trans (Matrix.map_mul (f := toE F))
end
end PerfectRingCohomology.CrystallineLiftingDimension
end
section

open scoped Matrix
open IsLocalRing Ideal PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.PointClosedness CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink Module

namespace PerfectRingCohomology.CrystallineLiftingDimension
noncomputable section
attribute [local instance] padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld} {h : LocalLiftingRing.HodgeTateWeightFamily p}
section
variable (F : PadicCoeffField p)
def FieldDualNumber : Type := DualNumber F
instance : CommRing (FieldDualNumber F) := inferInstanceAs (CommRing (DualNumber F))
def integerToFieldDualNumber : IntegerDualNumber F →+* FieldDualNumber F := dmap (toE F).toRingHom
def oB : F →+* FieldDualNumber F := (TrivSqZeroExt.inlAlgHom F F F).toRingHom
def yB : FieldDualNumber F →+* F := (TrivSqZeroExt.fstHom F F F).toRingHom
def sB : FieldDualNumber F →+ F := (TrivSqZeroExt.sndHom F F).toAddMonoidHom
theorem fieldDualNumber_snd_mul (a b : FieldDualNumber F) : sB F (a * b) = yB F a * sB F b + sB F a * yB F b :=
  (DualNumber.snd_mul a b).trans rfl
theorem qB_oD (a) : integerToFieldDualNumber F (integerDualNumberInl F a) = oB F (toE F a) := TrivSqZeroExt.ext rfl (map_zero (toE F))
end
def xF (z : FiniteExtensionPoint R) : R.R →+* z.F := (toE z.F).toRingHom.comp z.x.toRingHom
def DerivationVanishingSet (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (I : Ideal R.R) : Set R.R := Set.range (oR R) ∪ I

theorem keyA (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (hj : Ind j P) (z : FiniteExtensionPoint R) (gd : z.Gd ρ j k k P h) {a : ℤ} {h₀ : ℕ} {ρ' : Γ p → GL (Fin n) (IntegerDualNumber z.F)}
    (ey : psh (yD z.F).toRingHom ρ' = psh z.x.toRingHom (BreuilKisin.tw (-a) (rG j ρ)))
    (c1 : IsCrystallineWithBasis (localGaloisComap j k P) ρ' h₀) (c2 : IsCrystallineWithBasis (localGaloisComap j k P) (psh (yD z.F).toRingHom ρ') h₀)
    (c3 : Hom (localGaloisComap j k P) ρ') (c4 : IsPadicContinuousAtOne (localGaloisComap j k P) ρ') :
    ∃ D ∈ Der (xF z) (DerivationVanishingSet R (CrystallineQuotientIdeal R ρ k k P h)), ∀ g ∈ localGaloisComap j k P, ∀ b c,
      D ((BreuilKisin.tw (-a) (rG j ρ) g).val b c) = toE z.F (sD _ ((ρ' g).val b c)) := by
  have := t.1
  have := z.fd
  obtain ⟨A, _, _, oA, ρA, a1, a2, a3, a4, a5, a6⟩ :=
    BreuilKisin.loc (rg p) (fn p) (tat p) (fPt p) (art (fn p) (iv' p)) z.F n h₀ _ _ _ _ _ ρ' z.fd (isOpen_localGaloisSubgroup hj k)
      (isOpen_localGaloisSubgroup hj k) le_rfl (integerDualNumber_thickening z.F) c3 c4 (admS_imp_adm1 c1) c2
  have inv : ∀ g, cz (a : ℤ) g * cz (-a) g = (1 : ℤ_[p]) := fun g => by
    rw [← cyclotomicZPow_add, add_neg_cancel, cyclotomicZPow_zero]
  have ey' : ∀ g b c, yD _ ((ρ' g).val b c) = z.x ((BreuilKisin.tw (-a) (rG j ρ) g).val b c) := fun g b c =>
    congrArg (fun u => (u g).val b c) ey
  obtain ⟨F₀, f1, f2, f3⟩ := ext_A t fd u hj z oA a1 (hom_tw a2 a) (isPadicContinuousAtOne_tw a3 a) fun g hg b c => by
    have := (a4 g hg b c).mul_left (algebraMap ℤ_[p] A (cz a g))
    rw [ey', tw_val_apply, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, mul_sub, ← mul_assoc, ← map_mul,
      inv, map_one, one_mul] at this
    rw [tw_val_apply]; exact this
  obtain ⟨F, F1, F2, F3⟩ := a6 (FieldDualNumber z.F) (FieldDualNumber z.F) (RingHom.id _) ((oB _).comp (toE _).toRingHom) (integerToFieldDualNumber _)
    (by simpa using (IsUnit.mk0 (p : z.F) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map (oB _))
    Function.surjective_id (fun b hb => (show b = 0 from hb).symm ▸ IsNilpotent.zero)
    (RingHom.ext fun x => (qB_oD _ x).symm)
  have F1' : ∀ x, F (oA x) = oB _ (toE _ x) := fun x => DFunLike.congr_fun F1 x
  have f1' : ∀ x, F₀ (oR R x) = oA (inc z.le x) := fun x => DFunLike.congr_fun f1 x
  have e : ∀ g ∈ localGaloisComap j k P, ∀ b c,
      F (F₀ ((BreuilKisin.tw (-a) (rG j ρ) g).val b c)) = integerToFieldDualNumber _ ((ρ' g).val b c) := fun g hg b c => by
    have e1 : F₀ ((rG j ρ g).val b c) = (BreuilKisin.tw a ρA g).val b c :=
      congrArg (fun u => u.val b c) (f3 g hg)
    rw [tw_val_apply, map_mul, e1, tw_val_apply, AlgHom.commutes, ← mul_assoc, ← map_mul, mul_comm (cz _ _), inv,
      map_one, one_mul]
    exact congrArg (fun u => u.val b c) (F3 g hg)
  have y1 : ∀ r, yB _ (F (F₀ r)) = xF z r :=
    uniq (F := (yB _).comp F) (F' := (toE z.F).toRingHom) (o := (toE z.F).toRingHom) (f := F₀.toRingHom)
      (f' := z.x.toRingHom) fd u hj z.fd (by
        obtain ⟨m, b, hb⟩ := F2
        refine ⟨m, fun i => yB _ (b i), fun x => (hb x).imp fun c e => ?_⟩
        rw [RingHom.comp_apply, e, map_sum]
        simp only [map_mul]; rfl) ⟨1, fun _ => 1, fun x => ⟨fun _ => x, by simp⟩⟩ f2 z.nil
      (fun x => by
        change yB _ (F (F₀ _)) = toE _ (z.x _)
        rw [f1', F1']
        exact congrArg (toE _) (DFunLike.congr_fun z.comp x).symm)
      fun g hg b c => by
        change yB _ (F (F₀ _)) = toE _ (z.x _)
        rw [← tw_tw a (rG j ρ), tw_val_apply, map_mul, map_mul, map_mul, map_mul, map_mul, e g hg, ← ey',
          AlgHom.commutes, AlgHom.commutes, ← oA.commutes, F1']
        rfl
  refine ⟨fun r => sB _ (F (F₀ r)), ⟨fun b c => by simp only [map_mul, fieldDualNumber_snd_mul, y1], ?_,
    fun b c => by simp only [map_add]⟩, fun g hg b c => congrArg (sB _) (e g hg b c)⟩
  rintro r (⟨o, rfl⟩ | hr)
  · beta_reduce; rw [f1', F1']; rfl
  · have : F₀ r = 0 := by_contra fun c => by
      obtain ⟨E', l, x, x1, x2, x3, -, x4⟩ := a5 _ c
      refine x3 ((mem_IS t fd u hj t.1 le_rfl).1 hr ⟨E', z.le.trans l, x1, x.comp F₀,
        AlgHom.ext fun s => (congrArg x (f1' s)).trans (DFunLike.congr_fun x2 _)⟩ ?_)
      have s := (SL.tw_iff a _).1 gd
      rw [← psh_tw _ z.x.commutes, ← ey] at s
      have s' := s.like le_rfl x4
      rw [← tw_tw (-a) (psh x.toRingHom ρA), neg_neg, ← psh_tw _ x.commutes a] at s'
      exact ((SL.tw_iff a _).2 s').congr le_rfl fun g hg =>
        congrArg (fun u => Matrix.GeneralLinearGroup.map (OE E').val.toRingHom
          (Matrix.GeneralLinearGroup.map x.toRingHom u)) (f3 g hg)
    beta_reduce; rw [this, map_zero, map_zero]

theorem algebraMap_mem_derivationVanishingSet (I : Ideal R.R) (c : ℤ_[p]) : algebraMap _ R.R c ∈ DerivationVanishingSet R I := .inl ⟨_, (oR R).commutes c⟩
theorem scale (z : FiniteExtensionPoint R) {I : Ideal R.R} (hz : I ≤ RingHom.ker z.x) {D} (hD : D ∈ Der (xF z) (DerivationVanishingSet R I)) :
    ∃ (N : ℕ) (f : R.R →+* IntegerDualNumber z.F), (∀ r, yD _ (f r) = z.x r) ∧
      (∀ r, toE _ (sD _ (f r)) = (p : z.F) ^ N * D r) ∧ I ≤ RingHom.ker f ∧
      (∀ o, f (oR R o) = integerDualNumberInl _ (inc z.le o)) ∧
      ∀ r ∈ maximalIdeal R.R, ∃ m, (p : IntegerDualNumber z.F) ∣ f r ^ m := by
  have := z.fd
  have inj : Function.Injective (toE z.F) := fun a b h => Subtype.ext (congrArg (fun x : z.F => (x : Qp p)) h)
  have p0 : ∀ N, (p : z.F) ^ N ≠ 0 := fun N => pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨m, e, he⟩ := exists_finite_family_derivation_eq_sum z.x (toE z.F).toRingHom (algebraMap_mem_derivationVanishingSet I)
  choose k a ha using fun i => exists_OE_coe_eq_pow_mul (D (e i))
  obtain ⟨N, hN⟩ := (Set.finite_range k).bddAbove
  have : ∀ r, ∃ d, toE z.F d = (p : z.F) ^ N * D r := fun r => by
    obtain ⟨c, hc⟩ := he r
    refine ⟨∑ i, c i * (p ^ (N - k i) * a i), ?_⟩
    rw [hc D hD, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : toE z.F (a i) = (p : z.F) ^ k i * D (e i) := Subtype.ext ((ha i).trans (by simp))
    rw [map_mul, map_mul, map_pow, map_natCast, this, ← mul_assoc (_ ^ _), ← pow_add,
      Nat.sub_add_cancel (hN ⟨i, rfl⟩), mul_left_comm]
    rfl
  choose d hd using this
  let f : R.R →+* IntegerDualNumber z.F := dlift z.x.toRingHom (.mk' d fun a b => inj (by
    rw [map_add, hd, hd, hd, hD.2.2, mul_add])) fun a b => inj (by
      change toE _ (d _) = toE _ (z.x a * d b + d a * z.x b)
      rw [map_add, map_mul, map_mul, hd, hd, hd, hD.1]
      change _ = xF z a * _ + _ * xF z b
      ring)
  have d0 : ∀ r ∈ DerivationVanishingSet R I, d r = 0 := fun r hr => inj (by rw [hd, hD.2.1 r hr, mul_zero, map_zero])
  refine ⟨N, f, fun _ => rfl, hd, fun r hr => integerDualNumber_ext _ (hz hr) (d0 r (.inr hr)),
    fun o => integerDualNumber_ext _ (DFunLike.congr_fun z.comp o) (d0 _ (.inl ⟨o, rfl⟩)), fun r hr => ?_⟩
  obtain ⟨m, c, hc⟩ := z.nil r hr
  obtain ⟨N, hN⟩ := (integerDualNumber_thickening z.F).nil (f r ^ m - p * integerDualNumberInl _ c) (by
    rw [map_sub, map_pow, map_mul, map_natCast]; exact sub_eq_zero.2 hc)
  have := sub_dvd_pow_sub_pow (f r ^ m) (f r ^ m - p * integerDualNumberInl _ c) N
  rw [hN, sub_zero, sub_sub_cancel, ← pow_mul] at this
  exact ⟨_, (dvd_mul_right _ _).trans this⟩
end
end PerfectRingCohomology.CrystallineLiftingDimension
end
section

open scoped Matrix
open IsLocalRing Ideal PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.PointClosedness CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink Module

namespace PerfectRingCohomology.CrystallineLiftingDimension
noncomputable section
attribute [local instance] padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld} {h : LocalLiftingRing.HodgeTateWeightFamily p}

theorem cl' : BreuilKisin.T.Cl := cl fn (fun p _ => BreuilKisin.sq (rg p) (fn p)) int' ops
  (fun p _ => lim (fn p) (iv' p) (ops p) (ub' p))
  fun p _ => typ (fn p) (BreuilKisin.sq (rg p) (fn p)) (ops p) (ub' p)
theorem mem_localSubgroup_iff₃ (hj : Ind j P) {g : Γ p} : g ∈ localGaloisComap j k P ↔ ∀ a : k, g (j a) = j a := by
  rw [mem_localGaloisSubgroup_iff hj, Gal, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h a => by rw [← res_spec, h a a.2], fun h a ha => j.injective (by
    rw [res_spec]; exact h ⟨a, ha⟩)⟩
theorem finEmb (fd : FiniteDimensional ℚ k) : (Emb p k P).Finite :=
  have : NumberField k := ⟨⟩
  Set.toFinite _
theorem ext_spec {τ} (h : τ ∈ Emb p k P) : LocalLiftingRing.Induces (ext k P τ) P ∧ ∀ a : k, ext k P τ a = τ a :=
  Classical.epsilon_spec h

theorem derDim (S : UniversalLiftingRingData k P E ρb R ρ) (hj : Ind j P) (z : FiniteExtensionPoint R)
    (hz : CrystallineQuotientIdeal R ρ k k P h ≤ RingHom.ker z.x) :
    Module.Finite z.F (Der (xF z) (DerivationVanishingSet R (CrystallineQuotientIdeal R ρ k k P h))) ∧
      finrank z.F (Der (xF z) (DerivationVanishingSet R (CrystallineQuotientIdeal R ρ k k P h))) = dm n k P h := by
  obtain ⟨t, fd, L, u⟩ := S
  have := t.1
  have := z.fd
  have C := cl' n p k k P E ρb R ρ h t fd L u le_rfl t.1
  have gd : z.Gd ρ j k k P h := by
    obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt p E R z.pt fd).2.2 n _ ρb ρ u.1).1
    exact (z.iff hj t.1 t.1 le_rfl hσ).1 ((C.1.pts _ σ hσ).1 (z.ker ▸ hz))
  obtain ⟨a, h₀, hc⟩ := C.2 j hj
  obtain ⟨c1, c2⟩ := hc _ z.x.toRingHom (ffO z.fd) z.nil hz
  obtain ⟨Pm, Q, iP, PQ⟩ := BreuilKisin.sq (rg p) (fn p) _ n _ _ _ (ffO z.fd) inferInstance (isOpen_localGaloisSubgroup hj k) c1 c2
  have sl := (SL.tw_iff a _).1 gd
  have hom := hom_tw (hom_psh_rG_of_isHom z.x.toRingHom (j := j) u.1.hom) (-a)
  have cts := isPadicContinuousAtOne_tw (Cts_psh_rG z.x.toRingHom (j := j) u.1.cont z.nil) (-a)
  rw [← psh_tw _ z.x.commutes] at iP sl hom cts
  obtain ⟨K, hK, eK⟩ := (trans p).fixed _ (isOpen_localGaloisSubgroup hj k)
  have := (finEmb (p := p) (P := P) t.1).fintype
  choose γ hγ using fun τ : Emb p k P => exists_gal hj.max hj (ext_spec τ.2).1
  have key := crDim (F := z.F) (ρ := psh z.x.toRingHom (BreuilKisin.tw (-a) (rG j ρ))) (P := Pm) (Q := Q) hK
    (fun s v hv => eK ▸ (mem_localSubgroup_iff₃ hj).2 fun b => by
      have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hv _ (z.le (L _ (Ind.gal hj s) b b.2))
      exact s.symm_apply_eq.2 this) (eK ▸ iP) PQ (eK ▸ (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ sl.2.1) (eK ▸ hom) γ
    (fun s => by
      let τ : Emb p k P := ⟨((s : Qp p →+* Qp p).comp j).comp k.val.toRingHom, _, Ind.gal hj s, fun _ => rfl⟩
      refine ⟨τ, (γ τ)⁻¹ * s, eK ▸ (mem_localSubgroup_iff₃ hj).2 fun b => (γ τ).symm_apply_eq.2 ?_, by group⟩
      rw [hγ, (ext_spec τ.2).2]; rfl)
    (fun τ τ' g hg e => Subtype.ext (RingHom.ext fun b => by
      rw [← (ext_spec τ.2).2, ← (ext_spec τ'.2).2, ← hγ, ← hγ, e, AlgEquiv.mul_apply,
        (mem_localSubgroup_iff₃ hj).1 (eK ▸ hg)])) _ fun τ => eK ▸ sl.2.2 (γ τ)
  have T := fun ρ' => cocycle_mem_crystalline (ρ := ρ') (P := Pm) (Q := Q) (c := h₀) (h := h₀) hK
  rw [eK] at key T
  let ρt := BreuilKisin.tw (-a) (rG j ρ)
  let Ψ : Der (xF z) (DerivationVanishingSet R (CrystallineQuotientIdeal R ρ k k P h)) →ₗ[z.F] (localGaloisComap j k P → Matrix (Fin n) (Fin n) z.F) :=
    { toFun := fun D g => (ρt g).val.map D.1 * (rF (psh z.x.toRingHom ρt) g)⁻¹.val
      map_add' := fun D D' => funext fun g => by rw [Pi.add_apply, ← add_mul]; rfl
      map_smul' := fun c D => funext fun g => by rw [Pi.smul_apply, ← Matrix.smul_mul]; rfl }
  have p0 : ∀ N, (p : z.F) ^ N ≠ 0 := fun N =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have cN := (fn p _ (integerDualNumber_thickening z.F).ff).1
  have inj : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun D h0 => by
    obtain ⟨N, f, f1, f2, -, f4, f5⟩ := scale z hz D.2
    have := (integerDualNumber_thickening z.F).ff.1
    refine Subtype.ext (funext fun r => mul_left_cancel₀ (p0 N) ?_)
    have := uniq (F := RingHom.id _) (F' := (integerDualNumberInl z.F).toRingHom) (f := f) (f' := z.x.toRingHom) fd u hj z.fd
      (bdd_fin (integerDualNumberInl _) _) ⟨1, fun _ => 1, fun x => ⟨fun _ => x, by simp⟩⟩ f5 z.nil
      (fun x => (f4 x).trans (congrArg (integerDualNumberInl _) (DFunLike.congr_fun z.comp x).symm)) (fun g hg b c => by
        have e : D.1 ((ρt g).val b c) = 0 :=
          congrFun (congrFun (show (ρt g).val.map D.1 = 0 from
            (Units.mul_left_eq_zero _).1 (congrFun h0 ⟨g, hg⟩)) b) c
        have e' : toE _ (sD _ (f ((rG j ρ g).val b c))) = 0 := by
          rw [f2, ← tw_tw a (rG j ρ), tw_val_apply, D.2.1, e, D.2.2.1 _ (algebraMap_mem_derivationVanishingSet _ _), mul_zero, zero_mul, add_zero,
            mul_zero]
        exact integerDualNumber_ext _ (f1 _) (Subtype.ext (congrArg (fun x : z.F => (x : Qp p)) e'))) r
    rw [← f2, show f r = _ from this]; exact (map_zero _).trans (mul_zero _).symm
  have rg : LinearMap.range Ψ = CR (localGaloisComap j k P) (psh z.x.toRingHom ρt) Pm := le_antisymm (by
    rintro _ ⟨D, rfl⟩
    obtain ⟨N, f, f1, f2, f3, -, f5⟩ := scale z hz D.2
    have e : psh (yD z.F).toRingHom (psh f ρt) = psh z.x.toRingHom ρt :=
      congrArg (psh · ρt) (RingHom.ext f1 : (yD z.F).toRingHom.comp f = _)
    have := T (psh f ρt) (by rw [psh_tw _ (map_algebraMap_padicInt₃ f cN)]; exact (hc _ f (integerDualNumber_thickening _).ff f5 f3).1)
      (e ▸ iP) PQ
    rw [e] at this
    refine (Submodule.smul_mem_iff _ (p0 N)).1 ?_
    convert this using 1
    refine funext fun g => ?_
    rw [firstOrderDeformationCocycle, e]
    refine (Matrix.smul_mul ((p : z.F) ^ N) ((ρt g).val.map D.1) _).symm.trans ?_
    congr 1
    exact Matrix.ext fun b c => (f2 ((ρt g).val b c)).symm)
    fun x hx => by
      obtain ⟨N, h₁, ρ', r1, r2, r3, r4, r5, r6⟩ := exists_deformation_of_crystalline_cocycle iP PQ cts hx
      obtain ⟨D, hD, e⟩ := keyA t fd u hj z gd r1 r2 (r1 ▸ r3) r4 r5
      refine (Submodule.smul_mem_iff _ (p0 N)).1 ⟨⟨D, hD⟩, funext fun g => ?_⟩
      rw [Pi.smul_apply, ← r6, firstOrderDeformationCocycle, r1]
      exact congrArg (· * _) (Matrix.ext (e g g.2))
  have := key.1
  rw [← rg] at this key
  refine ⟨.equiv (LinearEquiv.ofInjective Ψ inj).symm, ?_⟩
  rw [← LinearMap.finrank_range_of_inj inj, key.2, dm, ← finsum_set_coe_eq_finsum_mem,
    finsum_eq_sum_of_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => (inv_shift _ _).trans ?_)
  exact congrArg (fun s => inv (h s)) (RingHom.ext (hγ τ))

theorem eq_IS (S : UniversalLiftingRingData k P E ρb R ρ) {I} (q : LocalLiftingRing.IsQuot (loc k P) R ρ (D.S k k P h) I) :
    I = CrystallineQuotientIdeal R ρ k k P h := le_antisymm (fun _ hr => mem_sInf.2 (by
  rintro _ ⟨x, σ, a, s, rfl⟩
  exact (q.pts x σ a).2 s hr)) (IS_le S.fd S.univ.1 q)

theorem tanDer (z : FiniteExtensionPoint R) (I : Ideal R.R) : finrank (Ql p) (PolarisedDeformation.Tan R I z.pt) =
    finrank (Ql p) (Der ((algebraMap z.F (Ql p)).comp (xF z)) (DerivationVanishingSet R I)) := by
  have e : ∀ r, ((algebraMap z.F (Ql p)).comp (xF z)) r = z.pt r := fun _ => rfl
  generalize (algebraMap z.F (Ql p)).comp (xF z) = x at e
  let f : PolarisedDeformation.Tan R I z.pt →ₗ[Ql p] Der x (DerivationVanishingSet R I) :=
    { toFun := fun D => ⟨D.1, fun a b => (D.2.1 a b).trans (by rw [mul_comm (D.1 a), e, e]), by
        rintro _ (⟨o, rfl⟩ | hr)
        · have h1 : D.1 1 = 0 := by simpa using D.2.1 1 1
          change D.1 (algebraMap _ _ (eO E o)) = 0
          rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
        · exact D.2.2 _ hr, map_add _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (LinearEquiv.ofBijective f ⟨fun a b h => Subtype.ext (DFunLike.coe_injective
    (congrArg Subtype.val h)), fun D => ⟨⟨⟨⟨D.1, D.2.2.2⟩, fun o r => ?_⟩, fun a b =>
      (D.2.1 a b).trans ?_, fun r hr => D.2.2.1 r (.inr hr)⟩, rfl⟩⟩).finrank_eq
  · have : D.1 (algebraMap _ _ o) = 0 := D.2.2.1 _ (.inl ⟨(eO E).symm o, rfl⟩)
    change D.1 (o • r) = o • D.1 r
    rw [Algebra.smul_def, D.2.1, this, zero_mul, add_zero, e, z.pt.commutes, Algebra.smul_def]
  · rw [mul_comm (D.1 a), e, e]; rfl
theorem tanEq (S : UniversalLiftingRingData k P E ρb R ρ) {I} (q : LocalLiftingRing.IsQuot (loc k P) R ρ (D.S k k P h) I)
    {y} (hy : y ∈ PolarisedDeformation.V R I) : finrank (Ql p) (PolarisedDeformation.Tan R I y) = dm n k P h := by
  obtain rfl := eq_IS S q
  obtain ⟨j, hj⟩ := exists_ind S.at'.2.1 S.at'.2.2
  obtain ⟨z, rfl⟩ := exists_finiteExtensionPoint_pt_eq S.at' S.fd S.univ y
  have := z.fd
  obtain ⟨h1, h2⟩ := derDim S hj z (hy.trans z.ker.le)
  obtain ⟨m, e, he⟩ := exists_finite_family_derivation_eq_sum z.x (OE z.F).val.toRingHom (algebraMap_mem_derivationVanishingSet (CrystallineQuotientIdeal R ρ k k P h))
  rw [← h2, tanDer]
  refine finrank_derivations_baseChange _ _ e fun r => ?_
  obtain ⟨c, hc⟩ := he r
  exact ⟨fun i => toE _ (c i), hc⟩
end
end PerfectRingCohomology.CrystallineLiftingDimension

namespace PerfectRingCohomology
open CrystallineLiftingDimension
theorem dimTan : T.DimTan := fun _ _ _ _ _ _ _ _ _ _ _ S q _ hy => (tanEq S q hy).le
theorem dimTanGe : T.DimTanGe := fun _ _ _ _ _ _ _ _ _ _ _ S q _ hy => (tanEq S q hy).ge
theorem dimLe : T.DimLe := fun n l _ k P E ρb R ρ h I S q => by
  have a : ∀ 𝔮 : Ideal R.R, 𝔮.IsPrime → I ≤ 𝔮 → (l : R.R) ∉ 𝔮 →
      PolarisedDeformation.quotientKrullDim R 𝔮 ≤ (dm n k P h + 1 : ℕ) ∧ PolarisedDeformation.quotientKrullDim R (𝔮 ⊔ PolarisedDeformation.lam R) ≤ dm n k P h := fun 𝔮 h1 h2 h3 => by
    obtain ⟨y, hy, -⟩ := (LocalLiftingRing.dens l E R S.fd).1 𝔮 h1 h3 1 ((ne_top_iff_one _).1 h1.ne_top)
    exact (PolarisedDeformation.C.tanDim l E R I y _ S.fd (h2.trans hy)).2.1 (tanEq S q (h2.trans hy)).le 𝔮 h1 h2 hy
  exact ⟨PolarisedDeformation.ca2.clause4 fun 𝔮 m => (a 𝔮 m.1.1 m.1.2 (p_notMem q m)).2, a⟩
end PerfectRingCohomology
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Ideal

namespace PerfectRingCohomology.CrystallineLiftingDimension
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl l)} {P : Ideal Zb} {k : Fld} {H : Subgroup G}

theorem quot_le (fd : FiniteDimensional ℚ_[l] E) (u : IsUniv E H ρb R ρ) {S S' I I'}
    (q : IsQuot H R ρ S I) (q' : IsQuot H R ρ S' I') (h : ∀ σ, S σ → S' σ) : I' ≤ I := fun _ hr =>
  A.alg.quot_mem fd q fun x hx =>
    have ⟨σ, hσ⟩ := ((ptInt l E R x fd).2.2 n _ ρb ρ u.1).1
    (q'.pts x σ hσ).2 (h σ ((q.pts x σ hσ).1 hx)) hr
theorem S_congr {h h' : HodgeTateWeightFamily l} (e : ∀ j, Induces j P → h j = h' j) (σ : Rep n (Ol l))
    (s : PadicHodge.D.S k k P h σ) : PadicHodge.D.S k k P h' σ := ⟨⟨s.1.1, fun j hj => e j hj ▸ s.1.2 j hj⟩, s.2⟩
theorem S_uniq {h h' : HodgeTateWeightFamily l} {σ : Rep n (Ol l)} (s : PadicHodge.D.dR n l k P σ h) (s' : PadicHodge.D.dR n l k P σ h')
    (j) (hj : Induces j P) : h j = h' j := (s.2 j hj).2.uniq (s'.2 j hj).2
theorem prime_inf {ι : Type} [Finite ι] {I : ι → Ideal R.R} {𝔮 : Ideal R.R} (h : 𝔮.IsPrime)
    (e : ⨅ i, I i ≤ 𝔮) : ∃ i, I i ≤ 𝔮 := by
  have := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf] at e
  exact ((h.inf_le').1 e).imp fun _ a => a.2

theorem formallySmooth_quotient_iInf {ι : Type} [Finite ι] {I : ι → Ideal R.R} (s : ∀ i, FSmooth E (R.R ⧸ I i))
    (d : ∀ (x : R.R →ₐ[OE E] Ql l) i i', I i ≤ RingHom.ker x → I i' ≤ RingHom.ker x → I i ≤ I i') :
    FSmooth E (R.R ⧸ ⨅ i, I i) := by
  classical
  intro B C _ _ _ _ aB aC φ hφ f hf
  have := Fintype.ofFinite ι
  obtain ⟨-, _, ⟨π⟩⟩ := id aC
  let g := f.comp (Ideal.Quotient.mk _)
  let x : R.R →ₐ[OE E] Ql l := ⟨E.val.toRingHom.comp (π.toRingHom.comp g), fun o =>
    congrArg Subtype.val ((congrArg π (hf o)).trans (π.commutes _))⟩
  have g0 : ∀ r ∈ ⨅ i, I i, g r = 0 := fun r hr =>
    (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 hr)).trans (map_zero f)
  obtain ⟨i, hi⟩ := prime_inf (RingHom.ker_isPrime x) fun r hr =>
    show E.val (π (g r)) = 0 by rw [g0 r hr, map_zero, map_zero]
  have : ∀ i', ∃ s, x s ≠ 0 ∧ ∀ r ∈ I i, r * s ∈ I i' := fun i' => by
    by_cases c : I i' ≤ RingHom.ker x
    · exact ⟨1, by simp, fun r hr => mul_mem_right _ _ (d x _ _ hi c hr)⟩
    · obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 c
      exact ⟨s, s2, fun r _ => mul_mem_left _ _ s1⟩
  choose t t1 t2 using this
  have u : IsUnit (g (∏ i', t i')) := by_contra fun c => by
    have m := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π fun a => ⟨_, π.commutes a⟩)
    have : π (g (∏ i', t i')) = 0 := m.ge c
    have : x (∏ i', t i') = 0 := (congrArg E.val this).trans (map_zero _)
    rw [map_prod, Finset.prod_eq_zero_iff] at this
    exact this.elim fun i' a => t1 i' a.2
  have k0 : ∀ r ∈ I i, g r = 0 := fun r hr => by
    refine u.mul_left_eq_zero.1 ((map_mul _ _ _).symm.trans (g0 _ (mem_iInf.2 fun i' => ?_)))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i'), ← mul_assoc]
    exact mul_mem_right _ _ (t2 i' r hr)
  obtain ⟨f', a, b⟩ := s i B C aB aC φ hφ (Ideal.Quotient.lift _ g k0) hf
  exact ⟨f'.comp (Ideal.Quotient.factor (iInf_le _ i)), a, Ideal.Quotient.ringHom_ext
    (RingHom.ext fun r => DFunLike.congr_fun b (Ideal.Quotient.mk _ r))⟩

theorem ex_fin {b : ℕ} {M : Multiset ℤ} (h : M.card = n) (h' : ∀ a ∈ M, 0 ≤ a ∧ a ≤ b) :
    ∃ f : Fin n → Fin (b + 1), M = Finset.univ.val.map fun a => ((f a).val : ℤ) := by
  induction M using Quotient.inductionOn with
  | _ L =>
    obtain rfl : L.length = n := h
    have := fun a => h' (L.get a) (List.get_mem L a)
    refine ⟨fun a => ⟨(L.get a).toNat, by have := this a; omega⟩, ?_⟩
    simp only [fun a => Int.toNat_of_nonneg (this a).1]
    rw [Fin.univ_val_map, List.ofFn_get]; rfl
noncomputable def restrictedEmbedding₂ {j : Qb →+* Ql l} (hj : Induces j P) : Emb l k P :=
  ⟨j.comp k.val.toRingHom, j, hj, fun _ => rfl⟩
open Classical in
noncomputable def boxHodgeTateType {b : ℕ} (i : Emb l k P → Fin n → Fin (b + 1)) : HodgeTateWeightFamily l := fun j =>
  if hj : Induces j P then Finset.univ.val.map fun a => ((i (restrictedEmbedding₂ hj) a).val : ℤ) else 0
theorem boxHodgeTateType_apply_ext {b : ℕ} (i : Emb l k P → Fin n → Fin (b + 1)) (τ : Emb l k P) :
    boxHodgeTateType i (ext k P τ) = Finset.univ.val.map fun a => ((i τ a).val : ℤ) := by
  rw [boxHodgeTateType, dif_pos (ext_spec τ.2).1, show restrictedEmbedding₂ (ext_spec τ.2).1 = τ from
    Subtype.ext (RingHom.ext (ext_spec τ.2).2)]

theorem box0 (b : ℕ) (S : UniversalLiftingRingData k P E ρb R ρ) : ∃ I : (Emb l k P → Fin n → Fin (b + 1)) → Ideal R.R,
    (∀ i, IsQuot (loc k P) R ρ (PadicHodge.D.S k k P (boxHodgeTateType i)) (I i)) ∧
    IsQuot (loc k P) R ρ (TameTaylorWilesSystems.Box n b k P) (⨅ i, I i) ∧ FSmooth E (R.R ⧸ ⨅ i, I i) := by
  have := (finEmb (p := l) (P := P) S.at'.1).to_subtype
  choose I q s _ using fun i : Emb l k P → Fin n → Fin (b + 1) => BreuilKisin.kisin_potentially_crystalline_lifting_rings n l k P E ρb R ρ (boxHodgeTateType i)
    S.at'.1 S.at'.2.1 S.at'.2.2 S.fd S.large S.univ k le_rfl S.at'.1
  refine ⟨I, q, ⟨(isRadical_iff_quotient_reduced _).1 (isRadical_iInf _ fun i =>
    (isRadical_iff_quotient_reduced _).2 (q i).red), fun r hr => mem_iInf.2 fun i =>
      (q i).tf r (mem_iInf.1 hr i), fun x σ hσ => ⟨fun h => ?_, fun ⟨c, M, d, hM⟩ => ?_⟩⟩,
    formallySmooth_quotient_iInf s fun x i i' h h' => ?_⟩
  · obtain ⟨i, hi⟩ := prime_inf (RingHom.ker_isPrime x) h
    have t := ((q i).pts x σ hσ).1 hi
    refine ⟨t.2, _, t.1, fun j hj a ha => ?_⟩
    rw [boxHodgeTateType, dif_pos hj] at ha
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
    have := (i (restrictedEmbedding₂ hj) c).2
    omega
  · choose i hi using fun τ : Emb l k P => ex_fin (n := n) (M := M (ext k P τ)) (by
      obtain ⟨M', a, a'⟩ := ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (d.2 _ (ext_spec τ.2).1).1).2 1
      rw [(d.2 _ (ext_spec τ.2).1).2.uniq a', a]) (hM _ (ext_spec τ.2).1)
    refine (iInf_le _ i).trans (((q i).pts x σ hσ).2 (S_congr (fun j hj => ?_) σ ⟨d, c⟩))
    rw [boxHodgeTateType, dif_pos hj, ← hi]
    exact PadicHodge.laws'.dep n l k P σ M S.at' d.1.2.2.2 d _ _ hj (ext_spec (restrictedEmbedding₂ hj).2).1 fun a ha =>
      ((ext_spec (restrictedEmbedding₂ hj).2).2 ⟨a, ha⟩).symm
  · obtain ⟨σ, hσ⟩ := ((ptInt l E R x S.fd).2.2 n _ ρb ρ S.univ.1).1
    exact quot_le S.fd S.univ (q i') (q i)
      (S_congr (S_uniq (((q i').pts x σ hσ).1 h').1 (((q i).pts x σ hσ).1 h).1))

theorem two_inv {ι : Type} [Fintype ι] (f : ι → ℤ) : 2 * inv (Finset.univ.val.map f) +
    Fintype.card {ab : ι × ι // f ab.1 = f ab.2} = Fintype.card ι ^ 2 := by
  have e : Fintype.card {ab : ι × ι // f ab.1 < f ab.2} = Fintype.card {ab : ι × ι // f ab.2 < f ab.1} :=
    Fintype.card_congr ((Equiv.prodComm ι ι).subtypeEquiv fun _ => Iff.rfl)
  rw [inv_map, two_mul, sq, ← Fintype.card_prod]
  nth_rw 2 [e]
  simp only [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
  rw [Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun ab _ => ?_
  split_ifs <;> omega
theorem inv_le {ι : Type} [Fintype ι] (f : ι → ℤ) :
    2 * inv (Finset.univ.val.map f) + Fintype.card ι ≤ Fintype.card ι ^ 2 ∧
    (2 * inv (Finset.univ.val.map f) + Fintype.card ι = Fintype.card ι ^ 2 ↔ Function.Injective f) := by
  let d : ι → {ab : ι × ι // f ab.1 = f ab.2} := fun a => ⟨(a, a), rfl⟩
  have di : Function.Injective d := fun a b h => congrArg (fun x => x.1.1) h
  rw [← two_inv f, add_le_add_iff_left, add_right_inj]
  refine ⟨Fintype.card_le_of_injective d di, fun h a b e => ?_, fun h => Fintype.card_of_bijective
    ⟨di, fun ⟨⟨a, b⟩, e⟩ => ⟨a, Subtype.ext (Prod.ext rfl (h e))⟩⟩⟩
  obtain ⟨c, hc⟩ := ((Fintype.bijective_iff_injective_and_card d).2 ⟨di, h⟩).2 ⟨(a, b), e⟩
  exact (congrArg (fun x => x.1.1) hc).symm.trans (congrArg (fun x => x.1.2) hc)
theorem inv_eta : 2 * inv (Finset.univ.val.map fun i : Fin n => (i.val : ℤ)) + n = n ^ 2 := by
  simpa using (inv_le fun i : Fin n => (i.val : ℤ)).2.2 fun a b h => Fin.ext (Nat.cast_injective (R := ℤ) h)
theorem inv_lt (f : Fin n → Fin (n - 1 + 1))
    (h : (Finset.univ.val.map fun a => ((f a).val : ℤ)) ≠ Finset.univ.val.map fun i : Fin n => (i.val : ℤ)) :
    inv (Finset.univ.val.map fun a => ((f a).val : ℤ)) <
      inv (Finset.univ.val.map fun i : Fin n => (i.val : ℤ)) := by
  obtain ⟨h1, h2⟩ := inv_le fun a => ((f a).val : ℤ)
  have := inv_eta (n := n)
  rw [Fintype.card_fin] at h1 h2
  refine lt_of_le_of_ne (by omega) fun e => h ?_
  have inj := h2.1 (by omega)
  rcases n with _ | n
  · rfl
  have b : Function.Bijective f := Finite.injective_iff_bijective.1 fun a b e => inj (by simp only [e])
  conv_rhs => rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective f b), Multiset.map_map]
  rfl
end PerfectRingCohomology.CrystallineLiftingDimension

namespace PerfectRingCohomology
open CrystallineLiftingDimension
theorem boxCrystallineQuotientExists_holds : T.BoxCrystallineQuotientExists := fun n l _ k P E ρb R ρ b S => by
  obtain ⟨I, q, a, s⟩ := box0 b S
  have := (finEmb (p := l) (P := P) S.at'.1).to_subtype
  refine ⟨_, a, s, _, inferInstance, _, I, q, rfl, fun i j hj => ?_⟩
  rw [boxHodgeTateType, dif_pos hj]
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
  have := (i (restrictedEmbedding₂ hj) c).2
  omega
theorem disj : T.Disj := fun n l _ k P E ρb R ρ h h' I I' S q q' ⟨j, hj, e⟩ => by
  change (l : R.R) ∈ (I ⊔ I').radical
  rw [radical_eq_sInf, mem_sInf]
  refine fun 𝔮 ⟨a, b⟩ => by_contra fun c => ?_
  obtain ⟨x, hx, -⟩ := (dens l E R S.fd).1 𝔮 b c 1 ((ne_top_iff_one _).1 b.ne_top)
  obtain ⟨σ, hσ⟩ := ((ptInt l E R x S.fd).2.2 n _ ρb ρ S.univ.1).1
  exact e (S_uniq ((q.pts x σ hσ).1 (le_sup_left.trans (a.trans hx))).1
    ((q'.pts x σ hσ).1 (le_sup_right.trans (a.trans hx))).1 j hj)
theorem boxEta : T.BoxEta := fun n l _ k P E ρb R ρ J I S qJ q => by
  obtain ⟨I', q', a, -⟩ := box0 (n - 1) S
  have fin := finEmb (p := l) (P := P) S.at'.1
  have := fin.fintype
  have key : ∀ 𝔮 : Ideal R.R, 𝔮.IsPrime → J ≤ 𝔮 → (l : R.R) ∉ 𝔮 → I ≤ 𝔮 ∨ ∃ d < dm n k P (eta l n),
      PolarisedDeformation.quotientKrullDim R 𝔮 ≤ (d + 1 : ℕ) ∧ PolarisedDeformation.quotientKrullDim R (𝔮 ⊔ PolarisedDeformation.lam R) ≤ d := fun 𝔮 h1 h2 h3 => by
    obtain ⟨i, hi⟩ := prime_inf h1 ((quot_le S.fd S.univ qJ a fun _ h => h).trans h2)
    by_cases c : ∀ τ : Emb l k P, (Finset.univ.val.map fun a => ((i τ a).val : ℤ)) =
        Finset.univ.val.map fun i : Fin n => (i.val : ℤ)
    · exact .inl ((quot_le S.fd S.univ (q' i) q (S_congr fun j hj => (dif_pos hj).trans (c _))).trans hi)
    · refine .inr ⟨_, ?_, (dimLe n l k P E ρb R ρ _ _ S (q' i)).2 𝔮 h1 hi h3⟩
      obtain ⟨τ, hτ⟩ := not_forall.1 c
      simp only [dm, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, boxHodgeTateType_apply_ext,
        add_lt_add_iff_left]
      refine Finset.sum_lt_sum (fun τ _ => ?_) ⟨τ, Finset.mem_univ _, inv_lt _ hτ⟩
      by_cases e : (Finset.univ.val.map fun a => ((i τ a).val : ℤ)) =
        Finset.univ.val.map fun i : Fin n => (i.val : ℤ)
      exacts [(congrArg inv e).le, (inv_lt _ e).le]
  refine ⟨?_, quot_le S.fd S.univ q qJ fun σ s => ⟨s.2, _, s.1, fun j _ a ha => ?_⟩,
    fun 𝔮 h1 h2 h3 => (key 𝔮 h1 h2 h3).imp_right fun ⟨d, a, _, b⟩ => b.trans_lt (by exact_mod_cast a),
    fun 𝔮 h1 h2 h3 h4 => (key 𝔮 h1 h2 h3).resolve_right fun ⟨d, a, b, _⟩ => ?_⟩
  · have : inv (Finset.univ.val.map fun i : Fin n => (i.val : ℤ)) = n * (n - 1) / 2 := by
      have := inv_eta (n := n)
      rw [Nat.mul_sub_one, ← sq]; omega
    simp only [dm, eta, this, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, deg]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
    have := c.2
    omega
  · have : dm n k P (eta l n) + 1 ≤ d + 1 := by exact_mod_cast h4.trans b
    omega
end PerfectRingCohomology
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Ideal

namespace PerfectRingCohomology.CrystallineLiftingDimension
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E F : Cf l} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} {R₁ : CompleteNoetherianLocalAlgebra F}
  {ρ₁ : Rep n R₁.R} {ρb : Rep n (kl l)} {H : Subgroup G}

theorem finite_universal_baseChange (le : E ≤ F) (fd : FiniteDimensional ℚ_[l] F) (u : IsUniv F H ρb R₁ ρ₁)
    (ψ : R.R →+* R₁.R) (h1 : ∀ o, ψ (algebraMap _ _ o) = algebraMap _ _ (inc le o))
    (h2 : ∀ r ∈ maximalIdeal R.R, ψ r ∈ maximalIdeal R₁.R) (h3 : ∀ g ∈ H, push ψ ρ g = ρ₁ g) :
    ψ.Finite := by
  let := ψ.toAlgebra
  let J := (maximalIdeal R.R).map (algebraMap R.R R₁.R)
  have J1 : J ≤ maximalIdeal _ := map_le_iff_le_comap.2 h2
  have a : ∀ b N, ∃ o : OE F, b - algebraMap _ _ o ∈ J ⊔ maximalIdeal R₁.R ^ N := fun b N => by
    obtain ⟨s, hs, d⟩ := A.univ_gen fd u b N
    have : ∃ o : OE F, s - algebraMap _ _ o ∈ J := by
      clear d
      induction hs using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨g, hg, i, j, rfl⟩ := hy
        obtain ⟨o, ho⟩ := R.res ((ρ g).val i j)
        refine ⟨inc le o, ?_⟩
        rw [← h3 g hg, ← h1, push_val_apply, ← map_sub]
        exact mem_map_of_mem _ ho
      | algebraMap o => exact ⟨o, by simp⟩
      | add x y _ _ p q =>
        obtain ⟨o, p⟩ := p; obtain ⟨o', q⟩ := q
        exact ⟨o + o', by convert add_mem p q using 1; rw [map_add]; ring⟩
      | mul x y _ _ p q =>
        obtain ⟨o, p⟩ := p; obtain ⟨o', q⟩ := q
        exact ⟨o * o', by
          convert add_mem (J.mul_mem_right y p) (J.mul_mem_left (algebraMap _ _ o) q) using 1
          rw [map_mul]; ring⟩
    obtain ⟨o, ho⟩ := this
    exact ⟨o, by simpa using add_mem (mem_sup_right (S := J) d) (mem_sup_left ho)⟩
  obtain ⟨ϖ, -, w1, w2⟩ := unif fd
  obtain ⟨k, hk⟩ := exists_pow_le_of_le_radical_of_fg (I := maximalIdeal R₁.R) (J := J) (fun b hb => by
    have : b ∈ J.radical ⊔ span {algebraMap _ _ ϖ} :=
      BreuilKisin.PointClosedness.mem_of_sup (maximalIdeal.isMaximal _).ne_top fun N => by
        obtain ⟨o, ho⟩ := a b (N + 1)
        have m := sub_mem hb ((sup_le J1 (pow_le_self N.succ_ne_zero) :
          J ⊔ _ ^ (N + 1) ≤ maximalIdeal _) ho)
        rw [sub_sub_cancel] at m
        have : algebraMap _ R₁.R o ∈ span {algebraMap _ R₁.R ϖ} := mem_span_singleton.2 (map_dvd _
          (w2 o (by_contra fun c => m ((unit_iff.2 c).map _))))
        rw [← sub_add_cancel b (algebraMap _ _ o)]
        exact add_mem (SetLike.le_def.1
          (sup_le_sup (le_radical.trans le_sup_left) (pow_le_pow_right N.le_succ)) ho)
          (mem_sup_left (mem_sup_right this))
    refine SetLike.le_def.1 (sup_le le_rfl ((span_singleton_le_iff_mem _).2 ?_)) this
    obtain ⟨m, c, hc⟩ := BreuilKisin.PointClosedness.O_nil (a := (BreuilKisin.PointClosedness.eO F).symm ϖ) w1
    have e : ϖ ^ m = l * BreuilKisin.PointClosedness.eO F c := by simpa using congrArg (BreuilKisin.PointClosedness.eO F) hc
    refine ⟨m, ?_⟩
    rw [← map_pow, e, map_mul, map_natCast, ← map_natCast (algebraMap R.R R₁.R)]
    exact mul_mem_right _ _ (mem_map_of_mem _ (by simpa using R.lam l norm_natCast_coefficientRing_lt_one)))
    (fg_of_isNoetherianRing _)
  obtain ⟨m, e, he⟩ := Module.Finite.exists_fin (R := ℤ_[l]) (M := PadicHodge.OE F)
  let T := Submodule.span R.R (Set.range fun i => algebraMap _ R₁.R (BreuilKisin.PointClosedness.eO F (e i)))
  have := R.complete
  have : IsHausdorff (maximalIdeal R.R) R₁.R := IsHausdorff.map_algebraMap_iff.1
    (.of_isLocalRing _ _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top J1))
  have : Module.Finite R.R T := .span_of_finite _ (Set.finite_range _)
  have : IsPrecomplete (maximalIdeal R.R) T := by apply prec_fin
  refine Module.Finite.of_surjective T.subtype
    (surjective_of_mkQ_comp_surjective (I := maximalIdeal R.R) fun b => ?_)
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  obtain ⟨o, ho⟩ := a b k
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (he.ge (Submodule.mem_top (x := (BreuilKisin.PointClosedness.eO F).symm o)))
  refine ⟨⟨algebraMap _ _ o, ?_⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
  · rw [← (BreuilKisin.PointClosedness.eO F).apply_symm_apply o, ← hc, map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    convert T.smul_mem (algebraMap (OE E) _ (BreuilKisin.PointClosedness.eO E (algebraMap _ _ (c i))))
      (Submodule.subset_span ⟨i, rfl⟩) using 1
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
    exact congrArg (· * _) (h1 (BreuilKisin.PointClosedness.eO E (algebraMap _ _ (c i)))).symm
  · rw [smul_top_eq_map]
    exact sup_le le_rfl hk ho
end PerfectRingCohomology.CrystallineLiftingDimension

namespace PerfectRingCohomology
open CrystallineLiftingDimension
theorem dimEq : T.DimEq := fun n l _ k P E ρb R ρ h I S q 𝔮 m => by
  have nl := BreuilKisin.PointClosedness.p_notMem q m
  refine le_antisymm ((dimLe n l k P E ρb R ρ h I S q).2 𝔮 m.1.1 m.1.2 nl).1 ?_
  have fin := (finite_minimalPrimes_of_isNoetherianRing _ I).subset (Set.sdiff_subset (t := {𝔮}))
  obtain ⟨r, r1, r2⟩ : ∃ r ∈ fin.toFinset.inf id, r ∉ 𝔮 := SetLike.not_le_iff_exists.1 fun c => by
    obtain ⟨𝔭, a, b⟩ := m.1.1.inf_le'.1 c
    rw [Set.Finite.mem_toFinset] at a
    exact a.2 (le_antisymm b (m.2 a.1.1 b))
  obtain ⟨y, y1, y2⟩ := (dens l E R S.fd).1 𝔮 m.1.1 nl r r2
  obtain ⟨σ, hσ⟩ := ((ptInt l E R y S.fd).2.2 n _ ρb ρ S.univ.1).1
  obtain ⟨z, rfl⟩ := BreuilKisin.PointClosedness.exists_finiteExtensionPoint_pt_eq S.at' S.fd S.univ y
  have g := goodLoc l k P Fact.out S.at'.1 S.at'.2.1
  obtain ⟨R₁, ρ₁, u⟩ := univEx l n z.F _ ρb z.fd g (S.univ.1.over.mono z.le)
  obtain ⟨ψ, h1, h2, h3⟩ := A.alg.ext z.le S.fd g.1 S.univ R₁.complete R₁.lam u.1
  obtain ⟨I₁, q₁, s, -⟩ := BreuilKisin.kisin_potentially_crystalline_lifting_rings n l k P z.F ρb R₁ ρ₁ h S.at'.1 S.at'.2.1 S.at'.2.2 z.fd
    (S.large.mono z.le) u k le_rfl S.at'.1
  have pt : ∀ (x : R₁.R →ₐ[OE z.F] Ql l) τ, IsPt (loc k P) ρ₁ (x : R₁.R →+* Ql l) τ →
      IsPt (loc k P) ρ (resPt z.le ψ h1 x : R.R →+* Ql l) τ := fun x τ p g hg => by
    rw [← p g hg, push, push, ← h3 g hg]; ext i j; rfl
  obtain ⟨x, x1, x2⟩ := A.alg.pt_in z.fd u (A.alg.pt_lift S.fd S.univ.1 hσ) fun g hg i j => by
    rw [← hσ g hg]; exact (z.x _).2.1
  have e := A.alg.pt_uniq S.fd g.1 S.univ (pt x σ x1) hσ fun _ _ => rfl
  have x3 : I₁ ≤ RingHom.ker x := (q₁.pts x σ x1).2 ((q.pts _ σ hσ).1 (m.1.2.trans y1))
  have := RingHom.ker_isPrime x
  obtain ⟨P₁, m₁, p1⟩ := exists_minimalPrimes_le x3
  have d := (PolarisedDeformation.C.tanDim l _ R₁ I₁ x _ z.fd x3).2.2.1 x2 s
    (tanEq ⟨S.at', z.fd, S.large.mono z.le, u⟩ q₁ x3).ge P₁ m₁ p1
  have := m₁.1.1
  have i1 : I ≤ P₁.comap ψ := fun a ha => m₁.1.2 (A.alg.quot_mem z.fd q₁ fun x' hx' => by
    obtain ⟨τ, p⟩ := ((ptInt l _ R₁ x' z.fd).2.2 n _ ρb ρ₁ u.1).1
    exact (q.pts _ τ (pt x' τ p)).2 ((q₁.pts x' τ p).1 hx') ha)
  obtain ⟨𝔭, m', p2⟩ := exists_minimalPrimes_le i1
  obtain rfl : 𝔭 = 𝔮 := by_contra fun c => y2 (by
    rw [← e]
    exact p1 (p2 (Finset.inf_le (f := id) (fin.mem_toFinset.2 ⟨m', c⟩) r1)))
  refine d.trans (le_trans ?_ (PolarisedDeformation.ca1.quotientKrullDim_antitone p2))
  let := (quotientMap P₁ ψ le_rfl).toAlgebra
  have : Algebra.IsIntegral (R.R ⧸ P₁.comap ψ) (R₁.R ⧸ P₁) :=
    ⟨(finite_universal_baseChange z.le z.fd u ψ h1 h2 h3).to_isIntegral.quotient⟩
  exact PolarisedDeformation.ca1.dim_int
end PerfectRingCohomology
end
