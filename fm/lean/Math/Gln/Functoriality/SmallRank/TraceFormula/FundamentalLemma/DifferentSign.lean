import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.TraceDual
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.OrbitalIntegralKernel
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon

variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F} {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F}

lemma star_mk0 (c : A) : star (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) = ⟨c, 0⟩ := by ext <;> simp

lemma bU1 (x y : QuadraticBaseChange₂ a b A) : bU lam 1 x y = lam (trB (star x * y)) := by
  unfold bU
  congr 2
  show (1 : QuadraticBaseChange₂ a b A) * star x * y = star x * y
  rw [one_mul]

theorem perp_integralClosure_one (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) {δ : Aˣ}
    (hδ : Dlt lam δ) : perp (bU (a := a) (b := b) lam 1) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) = sc (uB δ) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
  haveI := hF.ultra
  have g1 := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hF hq hnd 1
  rw [Units.val_one] at g1
  ext y
  rw [LatticeVolumeRatio.mem_perp g1, mem_sc]
  have ei : (((uB (a := a) (b := b) δ)⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = ⟨((δ⁻¹ : Aˣ) : A), 0⟩ := rfl
  rw [ei]
  constructor
  · intro H
    show IsIntegral (oF F) _
    apply isIntegral_of_forall_isIntegral_quadraticTrace hF hq
    intro x hx
    have e1 : trB (star x * ((⟨((δ⁻¹ : Aˣ) : A), 0⟩ : QuadraticBaseChange₂ a b A) * y)) = ((δ⁻¹ : Aˣ) : A) * trB (star x * y) := by
      rw [← quadraticTrace_scalar_mul]; congr 1; ring
    rw [e1]
    apply (hδ _).1
    intro x' hx'
    have e2 : x' * trB (star x * y) = trB (star ((⟨x', 0⟩ : QuadraticBaseChange₂ a b A) * x) * y) := by
      rw [← quadraticTrace_scalar_mul, star_mul, star_mk0]; congr 1; ring
    rw [e2, ← bU1]
    exact H _ ((int_AB (a := a) (b := b) hx').mul hx)
  · intro hz x hx
    have hz' : IsIntegral (oF F) ((⟨((δ⁻¹ : Aˣ) : A), 0⟩ : QuadraticBaseChange₂ a b A) * y) := hz
    have ey : y = (⟨(δ : A), 0⟩ : QuadraticBaseChange₂ a b A) * ((⟨((δ⁻¹ : Aˣ) : A), 0⟩ : QuadraticBaseChange₂ a b A) * y) := by
      rw [← mul_assoc]
      have : (⟨(δ : A), 0⟩ : QuadraticBaseChange₂ a b A) * ⟨((δ⁻¹ : Aˣ) : A), 0⟩ = 1 := by
        ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      rw [this, one_mul]
    rw [bU1, ey]
    have e3 : trB (star x * ((⟨(δ : A), 0⟩ : QuadraticBaseChange₂ a b A) * ((⟨((δ⁻¹ : Aˣ) : A), 0⟩ : QuadraticBaseChange₂ a b A) * y))) =
        (δ : A) * trB (star x * ((⟨((δ⁻¹ : Aˣ) : A), 0⟩ : QuadraticBaseChange₂ a b A) * y)) := by
      rw [← quadraticTrace_scalar_mul]; congr 1; ring
    rw [e3, mul_comm]
    have hT := isIntegral_quadraticTrace_of_unramified hF hq ((star_int hx).mul hz')
    exact (hδ (δ : A)).2 (by rw [Units.inv_mul]; exact isIntegral_one) _ hT

theorem epsilon_one_of_dual_generator (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) [FiniteDimensional F A]
    [IsReduced A] {δ : Aˣ} (hδ : Dlt lam δ) : eps (a := a) (b := b) q lam 1 = unitNormParitySign ϖ δ := by
  haveI := hF.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) (a := a) (b := b) hF hq
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hF
  have c1 := chi_sc (q := q) hF (uB (a := a) (b := b) δ) hO
  have n1 : ‖Algebra.norm F (((uB (a := a) (b := b) δ : (QuadraticBaseChange₂ a b A)ˣ)) : QuadraticBaseChange₂ a b A)‖ = ‖ϖ‖ ^ (2 * algebraNormValuation ϖ δ) := by
    show ‖Algebra.norm F (⟨(δ : A), 0⟩ : QuadraticBaseChange₂ a b A)‖ = _
    rw [norm_B, norm_pow, LatticeQuotientRepresentatives.normValuation_spec hF δ, ← zpow_natCast, ← zpow_mul, mul_comm]
    rfl
  have c2 := norm_uniformizer_zpow_injective hF (c1.symm.trans n1)
  unfold eps unitNormParitySign QuadraticIntegralClosure
  show (-1 : ℤ) ^ (chi q (perp (bU lam 1) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) / 2).natAbs = _
  rw [perp_integralClosure_one hF hq hnd hδ]
  have e : chi q (sc (uB (a := a) (b := b) δ) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) = - (2 * algebraNormValuation ϖ δ) := by
    rw [← c2]; unfold chi; ring
  rw [e, show -(2 * algebraNormValuation ϖ δ) / 2 = - algebraNormValuation ϖ δ by omega, Int.natAbs_neg]

theorem eps_val (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) [FiniteDimensional F A]
    [IsReduced A] {δ : Aˣ} (hδ : Dlt lam δ) (h : Aˣ) : eps (a := a) (b := b) q lam (h : A) = unitNormParitySign ϖ δ * unitNormParitySign ϖ h := by
  rw [eps_h hF hq hnd h, epsilon_one_of_dual_generator hF hq hnd hδ]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon

variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F} {A : Type} [Field A] [Algebra F A] {lam : A →ₗ[F] F}
  {r : A}

def e1 (r : A) (z : QuadraticBaseChange₂ a b A) : A := z.re + z.im * r
def e2 (r : A) (z : QuadraticBaseChange₂ a b A) : A := z.re + z.im * (algebraMap F A b - r)

section
variable (hr : r ^ 2 = algebraMap F A a + algebraMap F A b * r)
include hr

lemma e1_mul (z w : QuadraticBaseChange₂ a b A) : e1 r (z * w) = e1 r z * e1 r w := by
  unfold e1; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; linear_combination (-(z.im * w.im)) * hr

lemma e2_mul (z w : QuadraticBaseChange₂ a b A) : e2 r (z * w) = e2 r z * e2 r w := by
  unfold e2; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; linear_combination (-(z.im * w.im)) * hr

lemma norm_e (z : QuadraticBaseChange₂ a b A) : QuadraticAlgebra.norm z = e1 r z * e2 r z := by
  rw [QuadraticAlgebra.norm_def]; unfold e1 e2; linear_combination (z.im ^ 2) * hr

lemma two_mul_root_sub_sq_eq_discriminant : (2 * r - algebraMap F A b) ^ 2 = algebraMap F A (b ^ 2 + 4 * a) := by
  simp only [map_add, map_mul, map_pow, map_ofNat]; linear_combination 4 * hr
end

lemma e1_star (z : QuadraticBaseChange₂ a b A) : e1 r (star z) = e2 r z := by
  unfold e1 e2; simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring

lemma e2_star (z : QuadraticBaseChange₂ a b A) : e2 r (star z) = e1 r z := by
  unfold e1 e2; simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring

lemma quadraticTrace_eq_evalFst_add_evalSnd (z : QuadraticBaseChange₂ a b A) : trB z = e1 r z + e2 r z := by
  rw [quadraticTrace_eq_two_mul_re_add]; unfold e1 e2; ring

lemma e1_mk0 (c : A) : e1 r (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) = c := by unfold e1; simp
lemma e2_mk0 (c : A) : e2 r (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) = c := by unfold e2; simp
lemma e1_one : e1 r (1 : QuadraticBaseChange₂ a b A) = 1 := by unfold e1; simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
lemma e2_one : e2 r (1 : QuadraticBaseChange₂ a b A) = 1 := by unfold e2; simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
lemma e1_add (z w : QuadraticBaseChange₂ a b A) : e1 r (z + w) = e1 r z + e1 r w := by unfold e1; simp; ring
lemma e2_add (z w : QuadraticBaseChange₂ a b A) : e2 r (z + w) = e2 r z + e2 r w := by unfold e2; simp; ring
lemma e1_smul (c : F) (z : QuadraticBaseChange₂ a b A) : e1 r (c • z) = c • e1 r z := by
  unfold e1; simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_add, smul_mul_assoc]
lemma e2_smul (c : F) (z : QuadraticBaseChange₂ a b A) : e2 r (c • z) = c • e2 r z := by
  unfold e2; simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_add, smul_mul_assoc]

section
variable (hd : 2 * r - algebraMap F A b ≠ 0)
include hd

def mkB (b : F) (r : A) (u v : A) : QuadraticBaseChange₂ a b A :=
  ⟨u - (u - v) * (2 * r - algebraMap F A b)⁻¹ * r, (u - v) * (2 * r - algebraMap F A b)⁻¹⟩

lemma evalFst_splitMk (u v : A) : e1 r (mkB (a := a) b r u v) = u := by unfold e1 mkB; simp only; ring
lemma evalSnd_splitMk (u v : A) : e2 r (mkB (a := a) b r u v) = v := by
  unfold e2 mkB; simp only; field_simp; ring

lemma ext_e {z w : QuadraticBaseChange₂ a b A} (h1 : e1 r z = e1 r w) (h2 : e2 r z = e2 r w) : z = w := by
  unfold e1 e2 at *
  have him : z.im = w.im := by
    have : z.im * (2 * r - algebraMap F A b) = w.im * (2 * r - algebraMap F A b) := by linear_combination h1 - h2
    exact mul_right_cancel₀ hd this
  ext
  · rw [him] at h1; linear_combination h1
  · exact him

lemma eq_splitMk_evalFst_evalSnd (z : QuadraticBaseChange₂ a b A) : z = mkB b r (e1 r z) (e2 r z) := ext_e hd (by rw [evalFst_splitMk hd]) (by rw [evalSnd_splitMk hd])
end

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon

variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F} {A : Type} [Field A] [Algebra F A] {lam : A →ₗ[F] F}
  {r : A}

section
variable (hr : r ^ 2 = algebraMap F A a + algebraMap F A b * r) (hd : 2 * r - algebraMap F A b ≠ 0)

def iota (hh : Aˣ) : QuadraticBaseChange₂ a b A ≃ₗ[F] A × A where
  toFun z := (e1 r z, (hh : A) * e2 r z)
  invFun p := mkB b r p.1 (((hh⁻¹ : Aˣ) : A) * p.2)
  map_add' z w := Prod.ext (e1_add z w) (by simp only [e2_add, mul_add, Prod.snd_add])
  map_smul' c z := Prod.ext (e1_smul c z) (by simp only [e2_smul, RingHom.id_apply, Prod.smul_snd]; exact mul_smul_comm _ _ _)
  left_inv z := by
    apply ext_e hd
    · rw [evalFst_splitMk hd]
    · rw [evalSnd_splitMk hd, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv p := by
    refine Prod.ext (evalFst_splitMk hd _ _) ?_
    show (hh : A) * e2 r (mkB (a := a) b r p.1 (((hh⁻¹ : Aˣ) : A) * p.2)) = p.2
    rw [evalSnd_splitMk hd, ← mul_assoc, Units.mul_inv, one_mul]

lemma iota_apply (hh : Aˣ) (z : QuadraticBaseChange₂ a b A) : iota hd hh z = (e1 r z, (hh : A) * e2 r z) := rfl
lemma iota_symm_apply (hh : Aˣ) (p : A × A) : (iota (a := a) hd hh).symm p = mkB b r p.1 (((hh⁻¹ : Aˣ) : A) * p.2) := rfl

include hr in
theorem iota_iso (hh : Aˣ) (x y : QuadraticBaseChange₂ a b A) : splitPairing lam (iota hd hh x) (iota hd hh y) = bU lam (hh : A) x y := by
  unfold splitPairing bU
  rw [iota_apply, iota_apply, quadraticTrace_eq_evalFst_add_evalSnd (r := r), e1_mul hr, e1_mul hr, e2_mul hr, e2_mul hr, e1_mk0, e2_mk0, e1_star, e2_star]
  congr 1; ring

def AntidiagonalUnit (x : Aˣ) : (QuadraticBaseChange₂ a b A)ˣ where
  val := mkB b r x ((x⁻¹ : Aˣ) : A)
  inv := mkB b r ((x⁻¹ : Aˣ) : A) x
  val_inv := by
    apply ext_e hd
    · rw [e1_mul hr, evalFst_splitMk hd, evalFst_splitMk hd, e1_one, Units.mul_inv]
    · rw [e2_mul hr, evalSnd_splitMk hd, evalSnd_splitMk hd, e2_one, Units.inv_mul]
  inv_val := by
    apply ext_e hd
    · rw [e1_mul hr, evalFst_splitMk hd, evalFst_splitMk hd, e1_one, Units.inv_mul]
    · rw [e2_mul hr, evalSnd_splitMk hd, evalSnd_splitMk hd, e2_one, Units.mul_inv]

lemma evalFst_antidiagonalUnit (x : Aˣ) : e1 r ((AntidiagonalUnit hr hd x : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = x := evalFst_splitMk hd _ _
lemma evalSnd_antidiagonalUnit (x : Aˣ) : e2 r ((AntidiagonalUnit hr hd x : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = ((x⁻¹ : Aˣ) : A) := evalSnd_splitMk hd _ _

def UbH : Aˣ →* (QuadraticBaseChange₂ a b A)ˣ where
  toFun := AntidiagonalUnit hr hd
  map_one' := by
    ext1; apply ext_e hd
    · rw [evalFst_antidiagonalUnit, Units.val_one, Units.val_one, e1_one]
    · rw [evalSnd_antidiagonalUnit, inv_one, Units.val_one, Units.val_one, e2_one]
  map_mul' x y := by
    ext1; apply ext_e hd
    · rw [Units.val_mul, e1_mul hr, evalFst_antidiagonalUnit, evalFst_antidiagonalUnit, evalFst_antidiagonalUnit, Units.val_mul]
    · rw [Units.val_mul, e2_mul hr, evalSnd_antidiagonalUnit, evalSnd_antidiagonalUnit, evalSnd_antidiagonalUnit, mul_inv_rev, Units.val_mul, mul_comm]

lemma antidiagonalUnitHom_apply (x : Aˣ) : UbH (a := a) hr hd x = AntidiagonalUnit hr hd x := rfl

lemma Ub_unit_TT (x : Aˣ) : AntidiagonalUnit (a := a) hr hd x ∈ TT a b A := by
  rw [mem_TT]
  apply ext_e hd
  · rw [e1_mul hr, e1_star, evalSnd_antidiagonalUnit, evalFst_antidiagonalUnit, e1_one, Units.inv_mul]
  · rw [e2_mul hr, e2_star, evalFst_antidiagonalUnit, evalSnd_antidiagonalUnit, e2_one, Units.mul_inv]

end

section int
variable [IsUltrametricDist F] [FiniteDimensional F A] (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hr : r ^ 2 = algebraMap F A a + algebraMap F A b * r)
include hF hq hr

lemma r_int : IsIntegral (oF F) r := by
  let a' : oF F := ⟨a, (mem_integers_iff_norm_le_one₁₈ hF).2 hq.1⟩
  let b' : oF F := ⟨b, (mem_integers_iff_norm_le_one₁₈ hF).2 hq.2.1⟩
  refine ⟨Polynomial.X ^ 2 - (Polynomial.C b' * Polynomial.X + Polynomial.C a'), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Polynomial.eval₂_C]
    have e1 : algebraMap (oF F) A a' = algebraMap F A a := rfl
    have e2 : algebraMap (oF F) A b' = algebraMap F A b := rfl
    rw [e1, e2, hr]; ring

lemma int_iff_e (hd : 2 * r - algebraMap F A b ≠ 0) (z : QuadraticBaseChange₂ a b A) :
    IsIntegral (oF F) z ↔ IsIntegral (oF F) (e1 r z) ∧ IsIntegral (oF F) (e2 r z) := by
  have hri := r_int hF hq hr
  have hb := int_F (A := A) hq.2.1
  rw [isIntegral_iff_isIntegral_re_and_im hF hq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.add (h2.mul hri), h1.add (h2.mul (hb.sub hri))⟩
  · rintro ⟨h1, h2⟩
    have hD := disc_unit hF hq
    have h2' : IsIntegral (oF F) (2 : A) := by
      have : (2 : A) = algebraMap F A 2 := (map_ofNat _ 2).symm
      rw [this]; exact int_F (by simpa using IsUltrametricDist.norm_natCast_le_one F 2)
    have hdi : IsIntegral (oF F) (2 * r - algebraMap F A b)⁻¹ := by
      have e : (2 * r - algebraMap F A b)⁻¹ = (2 * r - algebraMap F A b) * algebraMap F A (b ^ 2 + 4 * a)⁻¹ := by
        rw [map_inv₀, ← two_mul_root_sub_sq_eq_discriminant hr]; field_simp
      rw [e]
      exact ((h2'.mul hri).sub hb).mul (int_F (by rw [norm_inv, hD, inv_one]))
    have eim : z.im = (e1 r z - e2 r z) * (2 * r - algebraMap F A b)⁻¹ := by
      have : e1 r z - e2 r z = z.im * (2 * r - algebraMap F A b) := by unfold e1 e2; ring
      rw [this, mul_assoc, mul_inv_cancel₀ hd, mul_one]
    have him : IsIntegral (oF F) z.im := by rw [eim]; exact (h1.sub h2).mul hdi
    refine ⟨?_, him⟩
    have ere : z.re = e1 r z - z.im * r := by unfold e1; ring
    rw [ere]; exact h1.sub (him.mul hri)

lemma Ub_T0_of_mem_OAu (hd : 2 * r - algebraMap F A b ≠ 0) {x : Aˣ} (hx : x ∈ OAu (F := F) A) : AntidiagonalUnit (a := a) hr hd x ∈ T0 a b A := by
  apply Subgroup.subset_closure
  refine ⟨(mem_TT.1 (Ub_unit_TT hr hd x)), ?_⟩
  rw [int_iff_e hF hq hr hd, evalFst_antidiagonalUnit, evalSnd_antidiagonalUnit]
  exact (UnitaryTraceFormula.IntegralClosureIndex.mem_integralUnits (F := F) (E := A)).1 hx

theorem inv_iota (hd : 2 * r - algebraMap F A b ≠ 0) (hh : Aˣ) {φ : QuadraticBaseChange₂ a b A → ℂ} (hI : IsCompactTorusInvariant (F := F) φ) :
    IsIntegralUnitInvariant (F := F) (fun z => φ ((iota (a := a) hd hh).symm z)) := by
  intro t ht x y
  show φ ((iota hd hh).symm ((t : A) * x, ((t⁻¹ : Aˣ) : A) * y)) = φ ((iota hd hh).symm (x, y))
  have e : (iota hd hh).symm ((t : A) * x, ((t⁻¹ : Aˣ) : A) * y) =
      ((AntidiagonalUnit hr hd t : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * (iota hd hh).symm (x, y) := by
    apply (iota (a := a) hd hh).injective
    rw [LinearEquiv.apply_symm_apply, iota_apply, e1_mul hr, e2_mul hr, evalFst_antidiagonalUnit, evalSnd_antidiagonalUnit]
    have h1 := congrArg Prod.fst ((iota (a := a) hd hh).apply_symm_apply (x, y))
    have h2 := congrArg Prod.snd ((iota (a := a) hd hh).apply_symm_apply (x, y))
    rw [iota_apply] at h1 h2
    simp only at h1 h2
    refine Prod.ext ?_ ?_
    · simp only; rw [h1]
    · simp only; rw [mul_left_comm, h2]
  rw [e]
  exact hI _ (Ub_T0_of_mem_OAu hF hq hr hd ht) _

end int

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F} {r : A}
variable (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hr : r ^ 2 = algebraMap F A a + algebraMap F A b * r)
  (hd : 2 * r - algebraMap F A b ≠ 0)
include hF hq hr hd

lemma e2_TT {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) : e1 r (t : QuadraticBaseChange₂ a b A) * e2 r (t : QuadraticBaseChange₂ a b A) = 1 := by
  have := congrArg (e1 r) (mem_TT.1 ht)
  rw [e1_mul hr, e1_star, e1_one] at this
  rw [mul_comm]; exact this

lemma T0_e {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ T0 a b A) : IsIntegral (oF F) (e1 r (t : QuadraticBaseChange₂ a b A)) ∧
    IsIntegral (oF F) (e2 r (t : QuadraticBaseChange₂ a b A)) := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) (a := a) (b := b) hF hq
  have h1 := (UnitaryTraceFormula.IntegralClosureIndex.mem_integralUnits (F := F) (E := QuadraticBaseChange₂ a b A)).1 (T0_int ht)
  exact (int_iff_e hF hq hr hd _).1 h1.1

theorem unitaryOrbitalIntegral_split (ub : UnitaryTraceFormula.OrbitalIntegralFormula.IsNormUniformizer ϖ) {p : Aˣ} (hp0 : 0 < algebraNormValuation ϖ p) (hp : ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p)
    {φ : QuadraticBaseChange₂ a b A → ℂ} (hI : IsCompactTorusInvariant (F := F) φ) (w : QuadraticBaseChange₂ a b A) :
    UnitaryTorusOrbitalIntegral φ w = ∑ᶠ j : ℤ, φ (((AntidiagonalUnit hr hd (p ^ j) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w) := by
  let g : ℤ → TT a b A := fun j => ⟨AntidiagonalUnit hr hd (p ^ j), Ub_unit_TT hr hd _⟩
  let E : ℤ → TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A) := fun j => (g j : TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A))
  have hg : ∀ i j : ℤ, ((g i)⁻¹ * g j : TT a b A) = (⟨AntidiagonalUnit hr hd (p ^ (j - i)), Ub_unit_TT hr hd _⟩ : TT a b A) := by
    intro i j
    apply Subtype.ext
    show (AntidiagonalUnit hr hd (p ^ i))⁻¹ * AntidiagonalUnit hr hd (p ^ j) = AntidiagonalUnit hr hd (p ^ (j - i))
    rw [← antidiagonalUnitHom_apply, ← antidiagonalUnitHom_apply, ← antidiagonalUnitHom_apply, ← map_inv, ← map_mul, zpow_sub, mul_comm]
  have hE : Function.Bijective E := by
    constructor
    · intro i j hij
      have h1 := QuotientGroup.eq.1 hij
      rw [hg, Subgroup.mem_subgroupOf] at h1
      have h2 := T0_e hF hq hr hd h1
      rw [evalFst_antidiagonalUnit, evalSnd_antidiagonalUnit] at h2
      have h3 : p ^ (j - i) ∈ OAu (F := F) A := Subgroup.subset_closure h2
      rw [UnitaryTraceFormula.OrbitalIntegralFormula.mem_integralUnits_iff ub, UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub ub] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · omega
      · omega
    · intro x
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
      have ht := e2_TT hF hq hr hd t.2
      have hne : e1 r ((t : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ≠ 0 := left_ne_zero_of_mul_eq_one ht
      let x0 : Aˣ := Units.mk0 _ hne
      obtain ⟨j, hj⟩ := hp x0
      refine ⟨j, QuotientGroup.eq.2 ?_⟩
      rw [Subgroup.mem_subgroupOf]
      apply Subgroup.subset_closure
      refine ⟨(mem_TT.1 ((g j)⁻¹ * t).2), ?_⟩
      rw [int_iff_e hF hq hr hd]
      show IsIntegral (oF F) (e1 r (((AntidiagonalUnit hr hd (p ^ j))⁻¹ * (t : (QuadraticBaseChange₂ a b A)ˣ) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A)) ∧
        IsIntegral (oF F) (e2 r (((AntidiagonalUnit hr hd (p ^ j))⁻¹ * (t : (QuadraticBaseChange₂ a b A)ˣ) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A))
      rw [← antidiagonalUnitHom_apply, ← map_inv, antidiagonalUnitHom_apply, Units.val_mul, e1_mul hr, e2_mul hr, evalFst_antidiagonalUnit, evalSnd_antidiagonalUnit, inv_inv]
      let u0 : Aˣ := (p ^ j)⁻¹ * x0
      have hu0 : u0 ∈ OAu (F := F) A := by
        rw [UnitaryTraceFormula.OrbitalIntegralFormula.mem_integralUnits_iff ub, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub ub, UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub ub, hj]; ring
      have h5 := (UnitaryTraceFormula.IntegralClosureIndex.mem_integralUnits (F := F) (E := A)).1 hu0
      have e5 : ((u0⁻¹ : Aˣ) : A) = ((p ^ j : Aˣ) : A) * e2 r ((t : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) := by
        show ((((p ^ j)⁻¹ * x0)⁻¹ : Aˣ) : A) = _
        rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm]
        congr 1
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_eq_of_mul_eq_one_right ht]
      exact ⟨h5.1, e5 ▸ h5.2⟩
  unfold UnitaryTorusOrbitalIntegral
  symm
  refine finsum_eq_of_bijective E hE fun j => ?_
  · obtain ⟨⟨u, hu⟩, hout⟩ := QuotientGroup.mk_out_eq_mul ((T0 a b A).subgroupOf (TT a b A)) (g j)
    show φ ((((AntidiagonalUnit hr hd (p ^ j)) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w) =
      φ (((Quotient.out (s := QuotientGroup.leftRel _) (E j) : TT a b A) : (QuadraticBaseChange₂ a b A)ˣ) * w)
    have e : Quotient.out (s := QuotientGroup.leftRel _) (E j) = g j * u := hout
    rw [e]
    have hu' : (u : (QuadraticBaseChange₂ a b A)ˣ) ∈ T0 a b A := Subgroup.mem_subgroupOf.1 hu
    show _ = φ (((AntidiagonalUnit hr hd (p ^ j) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * ((u : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w)
    rw [mul_assoc, mul_left_comm, hI _ hu']

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon

section gen
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ a b : F} {A : Type} [CommRing A] [Algebra F A]
  [FiniteDimensional F A] {lam : A →ₗ[F] F} {ψ : AddChar F ℂ}

theorem invariant_fourier_unitary (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (hψ : HasUnitConductor₂ ϖ ψ)
    (hh : Aˣ) {φ : QuadraticBaseChange₂ a b A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) φ) (hI : IsCompactTorusInvariant (F := F) φ) :
    IsCompactTorusInvariant (F := F) (four (bU lam (hh : A)) ψ φ) := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  intro t ht w
  have hg : ∀ x y, bU lam (hh : A) (lmul (F := F) t x) (lmul (F := F) t y) = bU lam (hh : A) x y :=
    fun x y => bU_mul_mul_of_mem_Un lam _ (T0_le ht) x y
  have e := UnitaryTraceFormula.OrbitalIntegralFormula.four_comp hF (LatticeVolumeRatio.good_unitaryPairing hF hq hnd hh) hψ hg hS w
  have e2 : (fun x => φ (lmul (F := F) t x)) = φ := funext fun x => hI t ht x
  rw [e2] at e
  exact e.symm

theorem exists_dual_generator (hF : LF F q ϖ) [IsReduced A] (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) : ∃ δ : Aˣ, Dlt lam δ := by
  have gb := good_b0 (lam := lam) hnd
  have hO := isLattice_integralClosureLattice (E := A) hF
  have hM := LatticeVolumeRatio.lat_perp hF gb hO
  obtain ⟨t, ht⟩ := fractionalIdeal_principal₂ hF hM
  have hmul : IntegralClosureLattice F A * perp (b0 lam) (IntegralClosureLattice F A) = perp (b0 lam) (IntegralClosureLattice F A) := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm n hn
      rw [LatticeVolumeRatio.mem_perp gb] at hn ⊢
      intro x hx
      have := hn (x * m) ((integralClosure (oF F) A).mul_mem hx hm)
      unfold b0 at this ⊢
      rwa [mul_assoc] at this
    · intro y hy
      have := Submodule.mul_mem_mul (show (1 : A) ∈ IntegralClosureLattice F A from (integralClosure (oF F) A).one_mem) hy
      rwa [one_mul] at this
  rw [hmul] at ht
  refine ⟨t, fun y => ?_⟩
  have e1 : y ∈ perp (b0 lam) (IntegralClosureLattice F A) ↔ ∀ x : A, IsIntegral (oF F) x → ‖lam (x * y)‖ ≤ 1 := by
    rw [LatticeVolumeRatio.mem_perp gb]; rfl
  rw [← e1, ht, mem_sc]; rfl

end gen

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F} {r : A}
  {ψ : AddChar F ℂ}
variable (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hr : r ^ 2 = algebraMap F A a + algebraMap F A b * r)
  (hd : 2 * r - algebraMap F A b ≠ 0)
include hF hq hr hd

theorem matching_split (ub : UnitaryTraceFormula.OrbitalIntegralFormula.IsNormUniformizer ϖ) {p : Aˣ} (hp0 : 0 < algebraNormValuation ϖ p) (hp : ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p)
    (hev : Even (algebraNormValuation ϖ p)) (hh : Aˣ) {φ : QuadraticBaseChange₂ a b A → ℂ} (hI : IsCompactTorusInvariant (F := F) φ) :
    OrbitalIntegralsMatch₂ ϖ lam (hh : A) (fun z => φ ((iota (a := a) hd hh).symm z)) φ := by
  set Ψ : A × A → ℂ := fun z => φ ((iota (a := a) hd hh).symm z) with hΨdef
  have hΨ : IsIntegralUnitInvariant (F := F) Ψ := inv_iota hF hq hr hd hh hI
  refine ⟨fun w => ?_, fun c hc => ?_⟩
  · rw [UnitaryTraceFormula.OrbitalIntegralFormula.orb_formula ub hp0 hp hΨ, unitaryOrbitalIntegral_split hF hq hr hd ub hp0 hp hI]
    have s1 : ((-1 : ℂ) ^ algebraNormValuation ϖ p) = 1 := hev.neg_one_zpow
    simp only [s1, one_zpow, one_mul]
    have hN : QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) = e1 r (w : QuadraticBaseChange₂ a b A) * e2 r (w : QuadraticBaseChange₂ a b A) := norm_e hr _
    have hNu : IsUnit (QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) := (w.isUnit).map QuadraticAlgebra.norm
    have h1ne : e1 r (w : QuadraticBaseChange₂ a b A) ≠ 0 := by
      intro e; rw [hN, e, zero_mul] at hNu; exact not_isUnit_zero hNu
    let x0 : Aˣ := Units.mk0 _ h1ne
    obtain ⟨j0, hj0⟩ := hp x0
    let u0 : Aˣ := x0 * (p ^ j0)⁻¹
    have hu0 : u0 ∈ OAu (F := F) A := by
      rw [UnitaryTraceFormula.OrbitalIntegralFormula.mem_integralUnits_iff ub, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub ub, UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub ub, hj0]; ring
    have hP : (p : A) ≠ 0 := p.ne_zero
    have key : ∀ j : ℤ, φ (((AntidiagonalUnit hr hd (p ^ j) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w) =
        Ψ ((p : A) ^ (j + j0), ((hh : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) * (p : A) ^ (-(j + j0))) := by
      intro j
      have e : ((AntidiagonalUnit hr hd (p ^ j) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w = (iota (a := a) hd hh).symm
          ((u0 : A) * (p : A) ^ (j + j0), ((u0⁻¹ : Aˣ) : A) * (((hh : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) *
            (p : A) ^ (-(j + j0)))) := by
        apply (iota (a := a) hd hh).injective
        rw [LinearEquiv.apply_symm_apply, iota_apply, e1_mul hr, e2_mul hr, evalFst_antidiagonalUnit, evalSnd_antidiagonalUnit, hN]
        simp only [u0, x0, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]
        refine Prod.ext ?_ ?_
        · simp only; rw [zpow_add₀ hP]; field_simp
        · simp only; rw [neg_add, zpow_add₀ hP, zpow_neg, zpow_neg]; field_simp
      rw [e]
      exact hΨ u0 hu0 _ _
    rw [finsum_congr key]
    exact (UnitaryTraceFormula.OrbitalIntegralFormula.finsum_shift (fun k : ℤ => Ψ ((p : A) ^ k, ((hh : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) *
      (p : A) ^ (-k))) j0).symm
  · exfalso
    apply hc
    set z : QuadraticBaseChange₂ a b A := mkB b r ((c : A) * ((hh⁻¹ : Aˣ) : A)) 1 with hz
    have hNz : QuadraticAlgebra.norm z = (c : A) * ((hh⁻¹ : Aˣ) : A) := by
      rw [norm_e hr, hz, evalFst_splitMk hd, evalSnd_splitMk hd, mul_one]
    have hzu : IsUnit z := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hNz]
      exact (c.isUnit.mul (hh⁻¹).isUnit)
    refine ⟨hzu.unit, ?_⟩
    rw [IsUnit.unit_spec, hNz, ← mul_assoc, mul_comm (hh : A), mul_assoc, Units.mul_inv, mul_one]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F} {r : A}
  {ψ : AddChar F ℂ}

lemma two_mul_root_sub_ne_zero (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hr : r ^ 2 = algebraMap F A a + algebraMap F A b * r) :
    2 * r - algebraMap F A b ≠ 0 := by
  intro e
  have h1 := two_mul_root_sub_sq_eq_discriminant hr
  rw [e, zero_pow two_ne_zero] at h1
  exact LatticeVolumeRatio.disc_ne hF hq ((map_eq_zero_iff _ (algebraMap F A).injective).1 h1.symm)

theorem matching_fourier_split (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (hψ : HasUnitConductor₂ ϖ ψ)
    (hr : r ^ 2 = algebraMap F A a + algebraMap F A b * r) (hev : ∀ t : Aˣ, Even (algebraNormValuation ϖ t)) (hh : Aˣ)
    {φ : QuadraticBaseChange₂ a b A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) φ) (hI : IsCompactTorusInvariant (F := F) φ) :
    ∃ Ψ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Ψ ∧ IsIntegralUnitInvariant (F := F) Ψ ∧ OrbitalIntegralsMatch₂ ϖ lam (hh : A) Ψ φ ∧
      OrbitalIntegralsMatch₂ ϖ lam (hh : A) (four (splitPairing lam) ψ Ψ) (fun x => (eps (a := a) (b := b) q lam (hh : A) : ℂ) * four (bU lam (hh : A)) ψ φ x) := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  have ub : UnitaryTraceFormula.OrbitalIntegralFormula.IsNormUniformizer ϖ := ⟨hF.ne, hF.lt, hF.disc⟩
  obtain ⟨p, hp0, hp⟩ := UnitaryTraceFormula.OrbitalIntegralFormula.unif (A := A) ub
  have hd := two_mul_root_sub_ne_zero hF hq hr
  obtain ⟨δ, hδ⟩ := exists_dual_generator hF hnd
  have heps : eps (a := a) (b := b) q lam (hh : A) = 1 := by
    rw [eps_val hF hq hnd hδ hh]
    unfold unitNormParitySign
    rw [(Int.natAbs_even.2 (hev δ)).neg_one_pow, (Int.natAbs_even.2 (hev hh)).neg_one_pow, one_mul]
  refine ⟨fun z => φ ((iota (a := a) hd hh).symm z), schwartz_comp_linearEquiv hF _ hS, inv_iota hF hq hr hd hh hI,
    matching_split hF hq hr hd ub hp0 hp (hev p) hh hI, ?_⟩
  have hg : ∀ x y, bU lam (hh : A) ((iota (a := a) hd hh).symm x) ((iota (a := a) hd hh).symm y) = splitPairing lam x y := by
    intro x y
    rw [← iota_iso hr hd hh, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hfour : four (splitPairing lam) ψ (fun z => φ ((iota (a := a) hd hh).symm z)) =
      fun z => four (bU lam (hh : A)) ψ φ ((iota (a := a) hd hh).symm z) :=
    funext fun z => four_comp2 hF (LatticeVolumeRatio.good_splitPairing hnd) (LatticeVolumeRatio.good_unitaryPairing hF hq hnd hh) hψ hg hS z
  have e2 : (fun x => (eps (a := a) (b := b) q lam (hh : A) : ℂ) * four (bU lam (hh : A)) ψ φ x) =
      four (bU lam (hh : A)) ψ φ := by
    funext x; rw [heps]; simp
  rw [hfour, e2]
  exact matching_split hF hq hr hd ub hp0 hp (hev p) hh (invariant_fourier_unitary hF hq hnd hψ hh hS hI)

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
