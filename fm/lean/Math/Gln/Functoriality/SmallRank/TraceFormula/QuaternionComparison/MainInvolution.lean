import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.SimilitudeGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.CMEmbeddings
import Gln.Functoriality.SmallRank.ClassFieldTheory.HasseNorm.UnramifiedInvolution
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.SimilitudeFactor
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Main
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.ParahoricCells
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField Matrix
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Ch
variable {d : CMQuaternionData} {s : AutomorphyLiftingStatement.Pl d.K} (A : InvolutiveAlgebraData d s)

def cj (x : A.B0) : A.B0 := algebraMap d.F A.B0 (A.trd x) - x

theorem i_inj : Function.Injective A.i := A.i.injective

theorem st_i (x : A.B0) : st A.C (A.i x) = A.i (cj A x) := by
  rw [st, mul_assoc, A.bar x, Units.inv_mul_cancel_left]; rfl

theorem quaternion_conj_mul_rev (x y : A.B0) : cj A (x * y) = cj A y * cj A x :=
  i_inj A (by rw [← st_i, map_mul, st_mul, st_i, st_i, map_mul])

theorem quaternion_conj_conj (x : A.B0) : cj A (cj A x) = x := i_inj A (by rw [← st_i, ← st_i, st_st])

theorem quaternion_conj_one : cj A 1 = 1 := by rw [cj, A.reducedTraceOne, map_ofNat]; norm_num

theorem add_quaternion_conj_eq_trd (x : A.B0) : x + cj A x = algebraMap d.F A.B0 (A.trd x) := by rw [cj]; abel

theorem cj_mul_self_eq_nrd (x : A.B0) : cj A x * x = algebraMap d.F A.B0 (A.reducedNorm₂ x) := by
  rw [← A.cay x, ← cj, show cj A x = algebraMap d.F A.B0 (A.trd x) - x from rfl, sub_mul, mul_sub,
    Algebra.commutes]

def cjL : A.B0 →ₗ[d.F] A.B0 where
  toFun := cj A
  map_add' x y := by simp only [cj, map_add]; abel
  map_smul' a x := by
    show cj A (a • x) = a • cj A x
    rw [cj, cj, map_smul, smul_eq_mul, map_mul, smul_sub, Algebra.smul_def a x, Algebra.smul_def a (algebraMap _ _ _)]

theorem i_smul (a : d.F) (x : A.B0) : A.i (a • x) = algebraMap d.F d.K a • A.i x := by
  rw [Algebra.smul_def, map_mul, A.i_alg, Algebra.smul_def]

theorem inclusion_algebraMap_eq_algebraMap (a : d.F) : A.i (algebraMap d.F A.B0 a) = algebraMap d.K A.B (algebraMap d.F d.K a) := A.i_alg a

def bb : Module.Basis (Fin 4) d.F A.B0 := A.bas.choose
def bb' : Module.Basis (Fin 4) d.K A.B := A.bas.choose_spec.choose
theorem bb'_eq (n : Fin 4) : bb' A n = A.i (bb A n) := (A.bas.choose_spec.choose_spec.choose_spec n).1

theorem i_sum (f : Fin 4 → d.F) : A.i (∑ n, f n • bb A n) = ∑ n, algebraMap d.F d.K (f n) • bb' A n := by
  simp [map_sum, i_smul, bb'_eq]

theorem ext_i {M : Type} [AddCommGroup M] [Module d.K M] {f g : A.B →ₗ[d.K] M}
    (h : ∀ x, f (A.i x) = g (A.i x)) : f = g := (bb' A).ext fun n => by rw [bb'_eq]; exact h _

def bar : A.B →ₗ[d.K] A.B := (bb' A).constr d.K fun n => A.i (cj A (bb A n))

theorem bar_i (x : A.B0) : bar A (A.i x) = A.i (cj A x) := by
  conv_lhs => rw [← (bb A).sum_repr x, i_sum, map_sum]
  conv_rhs => rw [← (bb A).sum_repr x, show cj A = cjL A from rfl, map_sum]
  simp only [map_smul, bar, Module.Basis.constr_basis, map_sum, i_smul]
  rfl

theorem bar_mul (y z : A.B) : bar A (y * z) = bar A z * bar A y := by
  have h1 : ∀ a c : A.B0, bar A (A.i a * A.i c) = bar A (A.i c) * bar A (A.i a) := fun a c => by
    rw [← map_mul, bar_i, bar_i, bar_i, quaternion_conj_mul_rev, map_mul]
  have h2 : ∀ a (z : A.B), bar A (A.i a * z) = bar A z * bar A (A.i a) := fun a => LinearMap.congr_fun
    (ext_i A (f := bar A ∘ₗ LinearMap.mulLeft d.K (A.i a)) (g := LinearMap.mulRight d.K (bar A (A.i a)) ∘ₗ bar A)
      fun c => h1 a c)
  exact LinearMap.congr_fun (ext_i A (f := bar A ∘ₗ LinearMap.mulRight d.K z)
    (g := LinearMap.mulLeft d.K (bar A z) ∘ₗ bar A) fun a => h2 a z) y

theorem bar_bar (y : A.B) : bar A (bar A y) = y :=
  LinearMap.congr_fun (ext_i A (f := bar A ∘ₗ bar A) (g := LinearMap.id) fun x => by
    simp [bar_i, quaternion_conj_conj]) y

theorem bar_one : bar A 1 = 1 := by rw [← map_one A.i, bar_i, quaternion_conj_one]

theorem bar_alg (z : d.K) : bar A (algebraMap d.K A.B z) = algebraMap d.K A.B z := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, bar_one]

theorem alg_inj : Function.Injective (algebraMap d.K A.B) := (algebraMap d.K A.B).injective

theorem pair (y z : A.B) : ∃ t : d.K, y * bar A z + z * bar A y = algebraMap d.K A.B t := by
  let S := LinearMap.range (Algebra.linearMap d.K A.B)
  let Φ : A.B →ₗ[d.K] A.B →ₗ[d.K] A.B := LinearMap.mk₂ d.K (fun y z => y * bar A z + z * bar A y)
    (fun a b c => by simp only [map_add, add_mul, mul_add]; abel)
    (fun r a b => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add])
    (fun a b c => by simp only [map_add, add_mul, mul_add]; abel)
    (fun r a b => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add])
  have base : ∀ a c : A.B0, Φ (A.i a) (A.i c) ∈ S := fun a c => by
    refine ⟨algebraMap d.F d.K (A.trd (a * cj A c)), ?_⟩
    have e : a * cj A c + c * cj A a = algebraMap d.F A.B0 (A.trd (a * cj A c)) := by
      rw [show c * cj A a = cj A (a * cj A c) by rw [quaternion_conj_mul_rev, quaternion_conj_conj], add_quaternion_conj_eq_trd]
    simp only [Φ, LinearMap.mk₂_apply, bar_i, ← map_mul, ← map_add, e, inclusion_algebraMap_eq_algebraMap, Algebra.linearMap_apply]
  have h0 : Φ.compr₂ S.mkQ = 0 := (bb' A).ext fun m => (bb' A).ext fun n => by
    simp only [LinearMap.compr₂_apply, Submodule.mkQ_apply, LinearMap.zero_apply, bb'_eq,
      Submodule.Quotient.mk_eq_zero]
    exact base _ _
  have := LinearMap.congr_fun (LinearMap.congr_fun h0 y) z
  simp only [LinearMap.compr₂_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero] at this
  obtain ⟨t, ht⟩ := this
  exact ⟨t, ht.symm⟩

theorem norm_ex (y : A.B) : ∃ t : d.K, y * bar A y = algebraMap d.K A.B t := by
  obtain ⟨t, ht⟩ := pair A y y
  refine ⟨2⁻¹ * t, ?_⟩
  rw [map_mul, ← ht, ← two_mul, ← mul_assoc, ← map_ofNat (algebraMap d.K A.B) 2, ← map_mul,
    inv_mul_cancel₀ two_ne_zero, map_one, one_mul]

def nB (y : A.B) : d.K := (norm_ex A y).choose
theorem mul_bar_eq_nB (y : A.B) : y * bar A y = algebraMap d.K A.B (nB A y) := (norm_ex A y).choose_spec

theorem bar_mul_eq_nB (y : A.B) : bar A y * y = algebraMap d.K A.B (nB A y) := by
  by_cases h : y = 0
  · rw [← mul_bar_eq_nB, h, map_zero, zero_mul]
  · have e : bar A y = y⁻¹ * algebraMap d.K A.B (nB A y) := by rw [← mul_bar_eq_nB, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
    rw [e, mul_assoc, Algebra.commutes, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem baseChange_reducedNorm_mul (y z : A.B) : nB A (y * z) = nB A y * nB A z := by
  apply alg_inj A
  rw [← mul_bar_eq_nB, bar_mul, mul_assoc, ← mul_assoc z, mul_bar_eq_nB, ← mul_assoc, ← Algebra.commutes, mul_assoc, mul_bar_eq_nB,
    ← map_mul, mul_comm (nB A z)]

theorem nB_i_eq_nrd (x : A.B0) : nB A (A.i x) = algebraMap d.F d.K (A.reducedNorm₂ x) := by
  apply alg_inj A
  rw [← mul_bar_eq_nB, bar_i, ← map_mul, show x * cj A x = algebraMap _ _ (A.reducedNorm₂ x) from A.cay x, inclusion_algebraMap_eq_algebraMap]

theorem nB_algebraMap (z : d.K) : nB A (algebraMap d.K A.B z) = z * z := by
  apply alg_inj A; rw [← mul_bar_eq_nB, bar_alg, map_mul]

def cA : A.B →+ A.B := AddMonoidHom.mk' (fun y => st A.C (bar A y)) fun y z => by rw [map_add, st_add]

theorem cA_eq_st_bar (y : A.B) : cA A y = st A.C (bar A y) := rfl
theorem st_eq (y : A.B) : st A.C y = cA A (bar A y) := by rw [cA_eq_st_bar, bar_bar]
theorem cA_i_eq_self (x : A.B0) : cA A (A.i x) = A.i x := by rw [cA_eq_st_bar, bar_i, st_i, quaternion_conj_conj]
theorem cA_smul_eq_star_smul (z : d.K) (y : A.B) : cA A (z • y) = star z • cA A y := by rw [cA_eq_st_bar, map_smul, st_smul]; rfl
theorem localFactor_mul (y z : A.B) : cA A (y * z) = cA A y * cA A z := by simp only [cA_eq_st_bar, bar_mul, st_mul]
theorem cA_algebraMap (z : d.K) : cA A (algebraMap d.K A.B z) = algebraMap d.K A.B (star z) := by
  rw [Algebra.algebraMap_eq_smul_one, cA_smul_eq_star_smul, ← map_one A.i, cA_i_eq_self, map_one, ← Algebra.algebraMap_eq_smul_one]

theorem cA_sum_smul (r : Fin 4 → d.K) : cA A (∑ n, r n • bb' A n) = ∑ n, star (r n) • bb' A n := by
  simp [map_sum, cA_smul_eq_star_smul, bb'_eq, cA_i_eq_self]

theorem cA_cA_eq_self (y : A.B) : cA A (cA A y) = y := by
  conv_lhs => rw [← (bb' A).sum_repr y]
  rw [cA_sum_smul, cA_sum_smul]; simp

theorem cA_bar_comm (y : A.B) : cA A (bar A y) = bar A (cA A y) := by
  conv_lhs => rw [← (bb' A).sum_repr y]
  conv_rhs => rw [← (bb' A).sum_repr y, cA_sum_smul]
  simp [map_sum, cA_smul_eq_star_smul, bb'_eq, bar_i, cA_i_eq_self]

theorem fixF {t : d.K} (h : star t = t) : ∃ a : d.F, t = algebraMap d.F d.K a := by
  obtain ⟨δ, s0, -, hs, -, hx⟩ := QuaternionJacquetLanglands.AdelicConjugation₂.gen (F := d.F) (L := d.K) d.two
  obtain ⟨a, b, rfl⟩ := hx t
  refine ⟨a, ?_⟩
  rw [star_add, star_mul, QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, hs] at h
  have h2 : (2 : d.K) * (algebraMap d.F d.K b * s0) = 0 := by linear_combination -h
  rw [(mul_eq_zero.1 h2).resolve_left two_ne_zero, add_zero]

theorem fix_i {y : A.B} (h : cA A y = y) : ∃ x : A.B0, y = A.i x := by
  have hr : ∀ n, star ((bb' A).repr y n) = (bb' A).repr y n := fun n => by
    have e := congrArg (fun t => (bb' A).repr t n) h
    conv at e => lhs; rw [← (bb' A).sum_repr y, cA_sum_smul, Module.Basis.repr_sum_self]
    exact e
  choose f hf using fun n => fixF (hr n)
  refine ⟨∑ n, f n • bb A n, ?_⟩
  rw [i_sum, ← (bb' A).sum_repr y]
  simp [hf]

theorem phi_F (φ : d.K →+* ℂ) (a : d.F) : φ (algebraMap d.F d.K a) = (reF d φ a : ℂ) := by
  have h := RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap d.F d.K))) a
  rw [ComplexEmbedding.conjugate_coe_eq] at h
  exact (Complex.conj_eq_iff_re.1 h).symm

theorem adj2 (M : Matrix (Fin 2) (Fin 2) ℂ) : M.adjugate = Matrix.scalar (Fin 2) M.trace - M := by
  rw [adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]

section arch
variable {φ : d.K →+* ℂ} {ψ : A.B →+* Matrix (Fin 2) (Fin 2) ℂ} (hψ : _root_.UnitarySimilitudeShimura.IsArch φ ψ)
include hψ

theorem psi_smul (z : d.K) (y : A.B) : ψ (z • y) = φ z • ψ y := by
  rw [Algebra.smul_def, map_mul, hψ.1, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem psi_bar (y : A.B) : ψ (bar A y) = (ψ y).adjugate := by
  let f : A.B →+ Matrix (Fin 2) (Fin 2) ℂ := ψ.toAddMonoidHom.comp (bar A).toAddMonoidHom
  let g : A.B →+ Matrix (Fin 2) (Fin 2) ℂ := (AddMonoidHom.mk' (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    Matrix.scalar (Fin 2) M.trace - M) fun M N => by simp only [Matrix.trace_add, map_add]; abel).comp ψ.toAddMonoidHom
  have e : ∀ n, f (bb' A n) = g (bb' A n) := fun n => by
    simp only [f, g, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe, bb'_eq, bar_i, cj, map_sub, inclusion_algebraMap_eq_algebraMap, hψ.1]
    rw [(A.det φ ψ hψ (bb A n)).2, ← phi_F]
  have key : f y = g y := by
    rw [← (bb' A).sum_repr y, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f, g, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      LinearMap.toAddMonoidHom_coe, AddMonoidHom.mk'_apply, map_smul, psi_smul A hψ] at e ⊢
    rw [e n]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two] <;> ring
  rw [adj2]; exact key

theorem psi_det (y : A.B) : (ψ y).det = φ (nB A y) := by
  have h := congrArg ψ (mul_bar_eq_nB A y)
  rw [map_mul, psi_bar A hψ, Matrix.mul_adjugate, hψ.1] at h
  have := congrFun (congrFun h 0) 0
  simpa [Matrix.scalar_apply] using this

end arch
end Ch
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain
open HilbertGaloisRepresentation.A (CMQuaternionData)
open AutomorphyLiftingStatement (Ad Pl conjPlace)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Ch
variable {d : CMQuaternionData} {s : Pl d.K} (A : InvolutiveAlgebraData d s)

def adelicMainInvolution : Ad d.K ⊗[d.K] A.B →ₗ[Ad d.K] Ad d.K ⊗[d.K] A.B := (bar A).baseChange (Ad d.K)

theorem adelicMainInvolution_tmul (a : Ad d.K) (y : A.B) : adelicMainInvolution A (a ⊗ₜ y) = a ⊗ₜ bar A y := rfl

theorem adelicMainInvolution_mul_rev (X Y : Ad d.K ⊗[d.K] A.B) : adelicMainInvolution A (X * Y) = adelicMainInvolution A Y * adelicMainInvolution A X := by
  induction X with
  | zero => simp
  | add X X' h h' => simp only [add_mul, mul_add, map_add, h, h']
  | tmul a y =>
    induction Y with
    | zero => simp
    | add Y Y' h h' => simp only [add_mul, mul_add, map_add, h, h']
    | tmul a' y' => simp only [Algebra.TensorProduct.tmul_mul_tmul, adelicMainInvolution_tmul, bar_mul, mul_comm a]

theorem tmul_algebraMap_eq_mul_tmul_one (a : Ad d.K) (t : d.K) : a ⊗ₜ[d.K] algebraMap d.K A.B t = (a * algebraMap d.K (Ad d.K) t) ⊗ₜ 1 := by
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]

theorem exists_polar_adelicMainInvolution_eq_tmul_one (X Y : Ad d.K ⊗[d.K] A.B) : ∃ e : Ad d.K, X * adelicMainInvolution A Y + Y * adelicMainInvolution A X = e ⊗ₜ 1 := by
  induction X with
  | zero => exact ⟨0, by simp⟩
  | add X X' h h' =>
    obtain ⟨e, he⟩ := h; obtain ⟨e', he'⟩ := h'
    exact ⟨e + e', by rw [TensorProduct.add_tmul, ← he, ← he', map_add]; noncomm_ring⟩
  | tmul a y =>
    induction Y with
    | zero => exact ⟨0, by simp⟩
    | add Y Y' h h' =>
      obtain ⟨e, he⟩ := h; obtain ⟨e', he'⟩ := h'
      exact ⟨e + e', by rw [TensorProduct.add_tmul, ← he, ← he', map_add]; noncomm_ring⟩
    | tmul a' y' =>
      obtain ⟨t, ht⟩ := pair A y y'
      refine ⟨a * a' * algebraMap d.K (Ad d.K) t, ?_⟩
      rw [adelicMainInvolution_tmul, adelicMainInvolution_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm a' a, ← TensorProduct.tmul_add, ht, tmul_algebraMap_eq_mul_tmul_one]

theorem exists_mul_adelicMainInvolution_eq_tmul_one (X : Ad d.K ⊗[d.K] A.B) : ∃ e : Ad d.K, X * adelicMainInvolution A X = e ⊗ₜ 1 := by
  obtain ⟨e, he⟩ := exists_polar_adelicMainInvolution_eq_tmul_one A X X
  refine ⟨algebraMap d.K (Ad d.K) 2⁻¹ * e, ?_⟩
  have : (algebraMap d.K (Ad d.K) 2⁻¹ * e) ⊗ₜ[d.K] (1 : A.B) = (2⁻¹ : d.K) • (e ⊗ₜ 1) := by
    rw [TensorProduct.smul_tmul', Algebra.smul_def]
  rw [this, ← he, ← two_smul d.K, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

def eN (X : Ad d.K ⊗[d.K] A.B) : Ad d.K := (exists_mul_adelicMainInvolution_eq_tmul_one A X).choose
theorem mul_barA_eq_eN_tmul (X : Ad d.K ⊗[d.K] A.B) : X * adelicMainInvolution A X = eN A X ⊗ₜ 1 := (exists_mul_adelicMainInvolution_eq_tmul_one A X).choose_spec

theorem adele_eq_of_tmul_one_eq {a b : Ad d.K} (h : a ⊗ₜ[d.K] (1 : A.B) = b ⊗ₜ 1) : a = b :=
  Algebra.TensorProduct.includeLeft_injective (S := d.K) (alg_inj A) h

theorem adelic_reducedNorm_mul (X Y : Ad d.K ⊗[d.K] A.B) : eN A (X * Y) = eN A X * eN A Y := by
  apply adele_eq_of_tmul_one_eq A
  rw [← mul_barA_eq_eN_tmul, adelicMainInvolution_mul_rev, mul_assoc, ← mul_assoc Y, mul_barA_eq_eN_tmul, ← mul_assoc, ← _root_.UnitarySimilitudeShimura.cen, mul_assoc, mul_barA_eq_eN_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm]

theorem eN_one_tmul (y : A.B) : eN A (1 ⊗ₜ y) = algebraMap d.K (Ad d.K) (nB A y) := by
  apply adele_eq_of_tmul_one_eq A
  rw [← mul_barA_eq_eN_tmul, adelicMainInvolution_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_bar_eq_nB, tmul_algebraMap_eq_mul_tmul_one, one_mul]

theorem eN_tmul_one (a : Ad d.K) : eN A (a ⊗ₜ 1) = a * a := by
  apply adele_eq_of_tmul_one_eq A
  rw [← mul_barA_eq_eN_tmul, adelicMainInvolution_tmul, bar_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem barA_mul_eq_eN_tmul (X : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B) : adelicMainInvolution A X.val * X.val = eN A X.val ⊗ₜ 1 := by
  have e : adelicMainInvolution A X.val = (X⁻¹).val * (eN A X.val ⊗ₜ 1) := by
    rw [← mul_barA_eq_eN_tmul, ← mul_assoc, Units.inv_mul, one_mul]
  rw [e, mul_assoc, _root_.UnitarySimilitudeShimura.cen, ← mul_assoc, Units.inv_mul, one_mul]

theorem st_bar (y : A.B) : st A.C (bar A y) = bar A (st A.C y) := by
  rw [st_eq, st_eq, bar_bar, cA_bar_comm, bar_bar]

theorem dg_barA_comm (X : Ad d.K ⊗[d.K] A.B) : dg A.C (adelicMainInvolution A X) = adelicMainInvolution A (dg A.C X) := by
  induction X with
  | zero => simp
  | add X Y h h' => simp only [map_add, h, h']
  | tmul a y => rw [adelicMainInvolution_tmul, dg_apply_tmul, dg_apply_tmul, adelicMainInvolution_tmul, st_bar]

theorem eN_dg_eq_conj (X : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B) : eN A (dg A.C X.val) = A.C.c (eN A X.val) := by
  apply adele_eq_of_tmul_one_eq A
  rw [← mul_barA_eq_eN_tmul, ← dg_barA_comm, ← twistedAdjoint_mul, barA_mul_eq_eN_tmul, twistedAdjoint_tmul_one]

theorem loc_sq {x : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B} {β : A.B} {ν : (_root_.UnitarySimilitudeShimura.RationalFiniteAdeles d.K)ˣ} (h : TwistedShimuraCohomology.Sim A.C β x ν) (w : Pl d.K)
    (hw : conjPlace d.K w = w) : ∃ t, w.valuation d.K (nB A (((A.C.b0⁻¹ : A.Bˣ) : A.B) * β)) = t * t := by
  set β' := ((A.C.b0⁻¹ : A.Bˣ) : A.B) * β
  have h1 : dg A.C x.val * (1 ⊗ₜ β') * x.val = ((ν : _root_.UnitarySimilitudeShimura.RationalFiniteAdeles d.K) : Ad d.K) ⊗ₜ 1 := by
    have e : (bA A.C).val * (1 ⊗ₜ β') = 1 ⊗ₜ β := by
      rw [bA_val_eq_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
    rw [twistedAdjoint_eq, mul_assoc _ (bA A.C).val, e, mul_assoc, mul_assoc, ← mul_assoc _ _ x.val, h, bA_inv_val_eq_one_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.inv_mul]
  have h2 := congrArg (eN A) h1
  rw [adelic_reducedNorm_mul, adelic_reducedNorm_mul, eN_dg_eq_conj, eN_one_tmul, eN_tmul_one] at h2
  have h3 := congrArg (fun z : Ad d.K => Valued.v (z w)) h2
  simp only [DefiniteUnitaryGroup.ad_mul, map_mul] at h3
  have hc := A.C.val (eN A x.val) w
  rw [hw] at hc
  rw [hc, show (algebraMap d.K (Ad d.K) (nB A β')) w = algebraMap d.K (DefiniteUnitaryGroup.Ew d.K w) (nB A β') from rfl,
    DefiniteUnitaryGroup.v_alg] at h3
  have hν : Valued.v (((ν : _root_.UnitarySimilitudeShimura.RationalFiniteAdeles d.K) : Ad d.K) w) ≠ 0 := by
    intro h0
    have := congrArg (fun z : Ad d.K => Valued.v (z w)) (show ((ν⁻¹ : (_root_.UnitarySimilitudeShimura.RationalFiniteAdeles d.K)ˣ) : _root_.UnitarySimilitudeShimura.RationalFiniteAdeles d.K).1 *
      ((ν : _root_.UnitarySimilitudeShimura.RationalFiniteAdeles d.K) : Ad d.K) = 1 by rw [← Subring.coe_mul, Units.inv_mul]; rfl)
    simp only [DefiniteUnitaryGroup.ad_mul, map_mul, h0, mul_zero] at this
    exact zero_ne_one (this.trans (by rw [show (1 : Ad d.K) w = 1 from rfl, map_one]))
  set P := Valued.v (eN A x.val w)
  set Q := Valued.v (((ν : _root_.UnitarySimilitudeShimura.RationalFiniteAdeles d.K) : Ad d.K) w)
  have hP : P ≠ 0 := fun h0 => hν (by rw [← mul_self_eq_zero, ← h3, h0]; simp)
  refine ⟨Q / P, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hP hP), ← h3]; ac_rfl

theorem norm_u {x : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B} {β : A.B} {ν : (_root_.UnitarySimilitudeShimura.RationalFiniteAdeles d.K)ˣ} (h : TwistedShimuraCohomology.Sim A.C β x ν)
    (hs : star (nB A (((A.C.b0⁻¹ : A.Bˣ) : A.B) * β)) = nB A (((A.C.b0⁻¹ : A.Bˣ) : A.B) * β))
    (h0 : nB A (((A.C.b0⁻¹ : A.Bˣ) : A.B) * β) ≠ 0)
    (hpos : ∀ φ : d.K →+* ℂ, 0 < φ (nB A (((A.C.b0⁻¹ : A.Bˣ) : A.B) * β))) :
    ∃ u : d.K, nB A (((A.C.b0⁻¹ : A.Bˣ) : A.B) * β) = star u * u := by
  refine UnitaryBaseChange.LandherrOddDegree.hasseU (E := d.K) (M := d.K) d.unr hs h0 hpos fun w V e _ hw hV => ?_
  obtain ⟨t, ht⟩ := loc_sq A h w hw
  obtain ⟨b, hb⟩ := HeightOneSpectrum.valuation_surjective d.K w t
  refine ⟨b, ?_⟩
  have hV' : ∀ z : d.K, V z = w.valuation d.K z ^ e := fun z => by rw [← hV z, Algebra.algebraMap_self_apply]
  rw [hV', hV', map_mul, UnitaryTraceComparison.LandherrPencil.v_star, hw, hb, ht]
end Ch
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField Matrix
open HilbertGaloisRepresentation.A (CMQuaternionData)
open AutomorphyLiftingStatement (Ad Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Ch

theorem qf (M H : Matrix (Fin 2) (Fin 2) ℂ) (v y : Fin 2 → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (H *ᵥ (M *ᵥ y)) = star v ⬝ᵥ ((Mᴴ * H * M) *ᵥ y) := by
  rw [star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]

theorem q_im {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : Hᴴ = H) (x : Fin 2 → ℂ) : (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
  have e : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
    rw [← Matrix.star_dotProduct, star_mulVec, hH, ← Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.1 e

theorem det_neg {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : Hᴴ = H) {v : Fin 2 → ℂ}
    (h1 : 0 < (star v ⬝ᵥ (H *ᵥ v)).re)
    (h2 : ∀ y : Fin 2 → ℂ, y ≠ 0 → star v ⬝ᵥ (H *ᵥ y) = 0 → (star y ⬝ᵥ (H *ᵥ y)).re < 0) : H.det.re < 0 := by
  set w := H *ᵥ v with hw
  let y : Fin 2 → ℂ := ![-star (w 1), star (w 0)]
  have hz : star v ⬝ᵥ (H *ᵥ y) = 0 := by
    have e : star v ᵥ* H = star w := by rw [hw, star_mulVec, hH]
    rw [Matrix.dotProduct_mulVec, e]
    simp [y, dotProduct, Fin.sum_univ_two]; ring
  have hy : y ≠ 0 := fun h0 => by
    have a0 : w 1 = 0 := by simpa [y] using congrFun h0 0
    have a1 : w 0 = 0 := by simpa [y] using congrFun h0 1
    have : w = 0 := by ext i; fin_cases i <;> simp [a0, a1]
    rw [this] at h1; simp at h1
  have h3 := h2 y hy hz
  have id : (star v ⬝ᵥ (H *ᵥ v)) * (star y ⬝ᵥ (H *ᵥ y)) - (star v ⬝ᵥ (H *ᵥ y)) * (star y ⬝ᵥ (H *ᵥ v)) =
      H.det * (star (v 0 * y 1 - v 1 * y 0) * (v 0 * y 1 - v 1 * y 0)) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, det_fin_two, Pi.star_apply, star_sub, star_mul']
    ring
  rw [hz, zero_mul, sub_zero, show star (v 0 * y 1 - v 1 * y 0) * (v 0 * y 1 - v 1 * y 0) =
    (Complex.normSq (v 0 * y 1 - v 1 * y 0) : ℂ) from Complex.normSq_eq_conj_mul_self.symm] at id
  have h4 := congrArg Complex.re id
  rw [Complex.mul_re, q_im hH, q_im hH, mul_zero, sub_zero, Complex.re_mul_ofReal] at h4
  by_contra hc
  have := mul_nonneg (not_lt.1 hc) (Complex.normSq_nonneg (v 0 * y 1 - v 1 * y 0))
  have := mul_neg_of_pos_of_neg h1 h3
  linarith

variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s}

theorem herm_bar {y : A.B} (h : st A.C y = y) : cA A y = bar A y := by
  have := congrArg (cA A) ((st_eq A y).symm.trans h)
  rwa [cA_cA_eq_self, eq_comm] at this

theorem n_fix {y : A.B} (h : st A.C y = y) : star (nB A y) = nB A y := by
  have e : cA A (y * bar A y) = bar A y * y := by rw [localFactor_mul, ← st_eq, h, herm_bar h]
  apply alg_inj A
  rw [← cA_algebraMap, ← mul_bar_eq_nB, e, bar_mul_eq_nB, mul_bar_eq_nB]

theorem tr_ex {y : A.B} (h : st A.C y = y) : ∃ t : d.K, star t = t ∧ y + bar A y = algebraMap d.K A.B t := by
  obtain ⟨t, ht⟩ := pair A y 1
  rw [bar_one, mul_one, one_mul] at ht
  refine ⟨t, alg_inj A ?_, ht⟩
  rw [← cA_algebraMap, ← ht, map_add, ← st_eq, h, herm_bar h, add_comm]

theorem nB_ne_zero {y : A.B} (h : y ≠ 0) : nB A y ≠ 0 := fun h0 => by
  have e := mul_bar_eq_nB A y
  rw [h0, map_zero] at e
  have hb : bar A y ≠ 0 := fun hb => h (by rw [← bar_bar A y, hb, map_zero])
  exact (mul_ne_zero h hb) e

theorem st_alg (u : d.K) : st A.C (algebraMap d.K A.B u) = algebraMap d.K A.B (star u) := by
  rw [Algebra.algebraMap_eq_smul_one, st_smul, st_one, ← Algebra.algebraMap_eq_smul_one]

theorem st_g {y : A.B} (h : st A.C y = y) {t u : d.K} (ht : y + bar A y = algebraMap d.K A.B t)
    (hu : nB A y = star u * u) : st A.C (y + algebraMap d.K A.B u) * (y + algebraMap d.K A.B u) =
      algebraMap d.K A.B (t + u + star u) * y := by
  have hb : bar A y = algebraMap d.K A.B t - y := by rw [← ht]; abel
  have e1 : y * y = t • y - nB A y • (1 : A.B) := by
    have e0 := mul_bar_eq_nB A y
    rw [hb, mul_sub, ← Algebra.commutes] at e0
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, ← e0]; abel
  rw [st_add, h, st_alg, ← Algebra.smul_def _ y]
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, e1, hu]
  module

theorem pick {T u : d.K} (h0 : u ≠ 0) :
    ∃ u' : d.K, star u' * u' = star u * u ∧ T + u' + star u' ≠ 0 := by
  by_cases c1 : T + u + star u = 0
  swap
  · exact ⟨u, rfl, c1⟩
  by_cases c2 : T + -u + star (-u) = 0
  swap
  · exact ⟨-u, by simp, c2⟩
  rw [star_neg] at c2
  have hT0 : T = 0 := by linear_combination (c1 + c2) / 2
  have hs : star u = -u := by linear_combination c1 - hT0
  have n1 : 1 - u ≠ 0 := fun h => by
    have e : u = 1 := by linear_combination -h
    rw [e, star_one] at hs; norm_num at hs
  have n2 : 1 + u ≠ 0 := fun h => by
    have e : u = -1 := by linear_combination h
    rw [e, star_neg, star_one] at hs; norm_num at hs
  have hc : star (u * (1 + u) / (1 - u)) = -u * (1 - u) / (1 + u) := by
    rw [star_div₀, star_mul', star_add, star_sub, star_one, hs]; ring
  refine ⟨u * (1 + u) / (1 - u), ?_, ?_⟩
  · rw [hc, hs]; field_simp
  · rw [hc, hT0]
    have : (0 : d.K) + u * (1 + u) / (1 - u) + -u * (1 - u) / (1 + u) = 4 * u ^ 2 / ((1 - u) * (1 + u)) := by
      field_simp; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0)) (mul_ne_zero n1 n2)

theorem realEmbedding_eq_of_infinitePlace_eq {φ φ₀ : d.K →+* ℂ} (h : InfinitePlace.mk φ = InfinitePlace.mk φ₀) (m : d.F) :
    reF d φ m = reF d φ₀ m := by
  rcases InfinitePlace.mk_eq_iff.1 h with rfl | rfl
  · rfl
  · simp [reF, ComplexEmbedding.conjugate_coe_eq]

theorem realEmbedding_mul (φ : d.K →+* ℂ) (a b : d.F) : reF d φ (a * b) = reF d φ a * reF d φ b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← phi_F, ← phi_F, ← phi_F, map_mul, map_mul]

theorem realEmbedding_ne_zero (φ : d.K →+* ℂ) {a : d.F} (h : a ≠ 0) : reF d φ a ≠ 0 := fun h0 => by
  have := phi_F φ a
  rw [h0, Complex.ofReal_zero, map_eq_zero, map_eq_zero] at this
  exact h this

variable (A) in
abbrev p0 : d.K →+* ℂ := A.I.φ.comp (algebraMap d.K CharactersWithLocalConditions.Qb)

theorem exists_nrd_eq_of_pos {m : d.F} (hm : m ≠ 0)
    (hp : ∀ φ : d.K →+* ℂ, InfinitePlace.mk φ ≠ InfinitePlace.mk (p0 A) → 0 < reF d φ m) : ∃ y, A.reducedNorm₂ y = m := by
  rcases lt_or_gt_of_ne (realEmbedding_ne_zero (p0 A) hm) with r0 | r0
  · obtain ⟨x, hx⟩ := A.neg
    have z0 : A.reducedNorm₂ 0 = 0 := by
      have := A.cay 0
      rw [zero_mul, eq_comm, map_eq_zero] at this
      exact this
    have hx0 : x ≠ 0 := fun h => by
      rw [h, z0] at hx; simp [reF] at hx
    have hn : A.reducedNorm₂ x ≠ 0 := fun h => by rw [h] at hx; simp [reF] at hx
    have hq : m * (A.reducedNorm₂ x)⁻¹ * A.reducedNorm₂ x = m := by field_simp
    obtain ⟨y, hy⟩ := A.nrm (m * (A.reducedNorm₂ x)⁻¹) fun φ => by
      have e := realEmbedding_mul φ (m * (A.reducedNorm₂ x)⁻¹) (A.reducedNorm₂ x)
      rw [hq] at e
      by_cases c : InfinitePlace.mk φ = InfinitePlace.mk (p0 A)
      · have e' := realEmbedding_mul (p0 A) (m * (A.reducedNorm₂ x)⁻¹) (A.reducedNorm₂ x)
        rw [hq] at e'
        rw [realEmbedding_eq_of_infinitePlace_eq c]
        by_contra hc
        have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) hx.le
        linarith
      · have h1 := hp φ c
        have h2 := A.reducedNormPos φ c x hx0
        rw [e] at h1
        exact (mul_pos_iff_of_pos_right h2).1 h1
    exact ⟨y * x, by rw [map_mul, hy, hq]⟩
  · exact A.nrm m fun φ => by
      by_cases c : InfinitePlace.mk φ = InfinitePlace.mk (p0 A)
      · rw [realEmbedding_eq_of_infinitePlace_eq c]; exact r0
      · exact hp φ c

theorem sign_other {β g : A.B} {m : d.F}
    (hβ : β = algebraMap d.K A.B (algebraMap d.F d.K m) * (star g * A.C.b0 * g)) (hg : g ≠ 0)
    {φ : d.K →+* ℂ} {ψ : A.B →+* Matrix (Fin 2) (Fin 2) ℂ} (hψ : _root_.UnitarySimilitudeShimura.IsArch φ ψ) (h1 : (ψ β).PosDef)
    (h2 : (ψ A.C.b0).PosDef) : 0 < reF d φ m := by
  let v0 : Fin 2 → ℂ := Pi.single 0 1
  have hv : v0 ≠ 0 := fun h => by simpa [v0] using congrFun h 0
  have hx : ψ g *ᵥ v0 ≠ 0 := fun h => hv (by
    have e : ψ g⁻¹ * ψ g = 1 := by rw [← map_mul, inv_mul_cancel₀ hg, map_one]
    rw [← one_mulVec v0, ← e, ← mulVec_mulVec, h, mulVec_zero])
  have hq := qf (ψ g) (ψ A.C.b0) v0 v0
  have hb : ψ β = φ (algebraMap d.F d.K m) • ((ψ g)ᴴ * ψ A.C.b0 * ψ g) := by
    rw [hβ, map_mul, hψ.1, map_mul, map_mul, hψ.2, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have a1 := h1.dotProduct_mulVec_pos hv
  have a2 := h2.dotProduct_mulVec_pos hx
  rw [hb, smul_mulVec, dotProduct_smul, ← hq, phi_F, smul_eq_mul] at a1
  have b1 := (Complex.pos_iff.1 a1).1
  have b2 := (Complex.pos_iff.1 a2).1
  rw [Complex.re_ofReal_mul] at b1
  exact (mul_pos_iff_of_pos_right b2).1 b1

variable (τ : TwistedShimuraCohomology.Tri A.C A.I)

theorem pos_n {m : d.F} (hm : nB A (((A.C.b0⁻¹ : A.Bˣ) : A.B) * τ.β) = algebraMap d.F d.K m) (φ : d.K →+* ℂ) :
    0 < reF d φ m := by
  have key : ∀ {φ : d.K →+* ℂ} {ψ : A.B →+* Matrix (Fin 2) (Fin 2) ℂ}, _root_.UnitarySimilitudeShimura.IsArch φ ψ →
      (ψ τ.β).det = (ψ A.C.b0).det * (reF d φ m : ℂ) := fun {φ ψ} hψ => by
    rw [← phi_F, ← hm, ← psi_det A hψ, ← det_mul, ← map_mul, Units.mul_inv_cancel_left]
  by_cases c : InfinitePlace.mk φ = InfinitePlace.mk (p0 A)
  · rw [realEmbedding_eq_of_infinitePlace_eq c]
    have hH : (A.I.ψ τ.β)ᴴ = A.I.ψ τ.β := by rw [← A.I.arch.2, τ.herm]
    have h1 := det_neg hH τ.line τ.perp
    have h2 := congrArg Complex.re (key A.I.arch)
    rw [Complex.re_mul_ofReal] at h2
    by_contra hc
    have := mul_nonneg_of_nonpos_of_nonpos A.ind.le (not_lt.1 hc)
    linarith
  · obtain ⟨ψ, hψ⟩ := A.dat.definite φ
    have h1 := Complex.pos_iff.1 (τ.defn φ ψ hψ c).det_pos
    have h2 := Complex.pos_iff.1 (A.pos φ ψ hψ c).det_pos
    have h3 := congrArg Complex.re (key hψ)
    rw [Complex.re_mul_ofReal] at h3
    rw [h3] at h1
    exact (mul_pos_iff_of_pos_left h2.1).1 h1.1

theorem land : ∃ γ : A.Bˣ, (τ.β : A.B) = star (γ : A.B) * A.C.b0 * γ := by
  obtain ⟨ν, hν⟩ := τ.sim
  set b : A.B := ((A.C.b0 : A.Bˣ) : A.B) with hb
  set y : A.B := ((A.C.b0⁻¹ : A.Bˣ) : A.B) * τ.β with hy
  have hβ : (τ.β : A.B) = b * y := by rw [hy, hb, Units.mul_inv_cancel_left]
  have y0 : y ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hst : st A.C y = y := by
    rw [hy, st, star_mul, τ.herm, herm_inv, mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  have hn := n_fix hst
  obtain ⟨m, hm⟩ := fixF hn
  have hn0 := nB_ne_zero y0
  obtain ⟨u, hu⟩ := norm_u A hν hn hn0 fun φ => by
    rw [hm, phi_F]; exact Complex.zero_lt_real.2 (pos_n τ hm φ)
  obtain ⟨t, ht, hty⟩ := tr_ex hst
  have u0 : u ≠ 0 := fun h => hn0 (by rw [hu, h, mul_zero])
  obtain ⟨u', hu', ha⟩ := pick (T := t) u0
  set a := t + u' + star u' with hadef
  have hafix : star a = a := by rw [hadef, star_add, star_add, star_star, ht]; ring
  obtain ⟨a0, ha0⟩ := fixF hafix
  set g := y + algebraMap d.K A.B u' with hg
  have hsg : st A.C g * g = algebraMap d.K A.B a * y := st_g hst hty (hu.trans hu'.symm)
  have g0 : g ≠ 0 := fun h => by
    rw [h, mul_zero, eq_comm] at hsg
    exact mul_ne_zero (fun h' => ha ((map_eq_zero _).1 h')) y0 hsg
  have e1 : b * st A.C g = star g * b := by
    rw [st, hb, mul_assoc (((A.C.b0⁻¹ : A.Bˣ) : A.B)), Units.mul_inv_cancel_left]
  have e2 : algebraMap d.K A.B a * (τ.β : A.B) = star g * b * g := calc
    _ = algebraMap d.K A.B a * (b * y) := by rw [← hβ]
    _ = b * (algebraMap d.K A.B a * y) := by rw [← mul_assoc (algebraMap d.K A.B a), Algebra.commutes, mul_assoc]
    _ = _ := by rw [← hsg, ← mul_assoc, e1]
  have e3 : (τ.β : A.B) = algebraMap d.K A.B (algebraMap d.F d.K a0⁻¹) * (star g * b * g) := by
    rw [← e2, ← mul_assoc, ← map_mul, map_inv₀, ← ha0, inv_mul_cancel₀ ha, map_one, one_mul]
  have a00 : a0 ≠ 0 := fun h => ha (by rw [ha0, h, map_zero])
  obtain ⟨z, hz⟩ := exists_nrd_eq_of_pos (A := A) (inv_ne_zero a00) fun φ c => by
    obtain ⟨ψ, hψ⟩ := A.dat.definite φ
    exact sign_other e3 g0 hψ (τ.defn φ ψ hψ c) (A.pos φ ψ hψ c)
  have z0 : z ≠ 0 := fun h => by
    have := A.cay z
    rw [h, zero_mul, eq_comm, map_eq_zero] at this
    rw [← h] at this
    exact inv_ne_zero a00 (by rw [← hz, this])
  refine ⟨Units.mk0 (A.i z * g) (mul_ne_zero (fun h => z0 ((map_eq_zero _).1 h)) g0), ?_⟩
  have e4 : star (A.i z) * b = b * A.i (cj A z) := A.bar z
  have e5 : star (A.i z) * b * A.i z = algebraMap d.K A.B (algebraMap d.F d.K a0⁻¹) * b := by
    rw [e4, mul_assoc, ← map_mul, cj_mul_self_eq_nrd, hz, inclusion_algebraMap_eq_algebraMap, ← Algebra.commutes]
  rw [Units.val_mk0, star_mul, mul_assoc (star g),
    show star g * (star (A.i z) * b) * (A.i z * g) = star g * (star (A.i z) * b * A.i z) * g by simp only [mul_assoc],
    e5, ← mul_assoc (star g), ← Algebra.commutes]
  simpa only [mul_assoc] using e3
end Ch
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField Matrix DefiniteUnitaryGroup
open HilbertGaloisRepresentation.A (CMQuaternionData)
open AutomorphyLiftingStatement (Ad Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Ch
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s}

def move (τ : TwistedShimuraCohomology.Tri A.C A.I) (γ : A.Bˣ) (h : (τ.β : A.B) = star (γ : A.B) * A.C.b0 * γ) : TwistedShimuraCohomology.Tri A.C A.I where
  β := A.C.b0
  v := A.I.ψ γ *ᵥ τ.v
  x := UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x
  herm := A.C.herm
  line := by
    have hM : (A.I.ψ γ)ᴴ * A.I.ψ A.C.b0 * A.I.ψ γ = A.I.ψ τ.β := by rw [h, map_mul, map_mul, A.I.arch.2]
    rw [qf, hM]; exact τ.line
  perp y y0 hp := by
    have hM : (A.I.ψ γ)ᴴ * A.I.ψ A.C.b0 * A.I.ψ γ = A.I.ψ τ.β := by rw [h, map_mul, map_mul, A.I.arch.2]
    have hy : A.I.ψ γ *ᵥ (A.I.ψ ((γ⁻¹ : A.Bˣ) : A.B) *ᵥ y) = y := by
      rw [mulVec_mulVec, ← map_mul, Units.mul_inv, map_one, one_mulVec]
    have y1 : A.I.ψ ((γ⁻¹ : A.Bˣ) : A.B) *ᵥ y ≠ 0 := fun h0 => y0 (by rw [← hy, h0, mulVec_zero])
    have := τ.perp _ y1 (by rw [← hM, ← qf, hy]; exact hp)
    rw [← hM, ← qf, hy] at this
    exact this
  defn φ ψ hψ c := A.pos φ ψ hψ c
  sim := by
    obtain ⟨ν, hν⟩ := τ.sim
    refine ⟨ν, ?_⟩
    have e : dag A.B (adc A.C.toAdConj) (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ).val * (1 ⊗ₜ[d.K] (A.C.b0 : A.B)) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ).val = 1 ⊗ₜ[d.K] (τ.β : A.B) := by
      show dag A.B (adc A.C.toAdConj) (1 ⊗ₜ[d.K] (γ : A.B)) * _ * (1 ⊗ₜ[d.K] (γ : A.B)) = _
      rw [dagger_tmul₂, show (adc A.C.toAdConj).c 1 = 1 from map_one A.C.c, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, h]
    simp only [TwistedShimuraCohomology.Sim, Units.val_mul, adjointInvolution_mul] at hν ⊢
    rw [← hν, ← e]
    simp only [mul_assoc]

theorem h90 {u : d.K} (h : star u * u = 1) : ∃ z : d.K, z ≠ 0 ∧ star z = u * z := by
  by_cases c : 1 + star u = 0
  · obtain ⟨x, hx⟩ : ∃ x : d.K, star x ≠ x := by
      by_contra! h'
      exact IsCMField.complexConj_ne_one d.K (AlgEquiv.ext h')
    have hu : u = -1 := by
      have e : star u = -1 := by linear_combination c
      rw [← star_star u, e, star_neg, star_one]
    exact ⟨x - star x, sub_ne_zero.2 hx.symm, by rw [star_sub, star_star, hu]; ring⟩
  · exact ⟨1 + star u, c, by rw [star_add, star_one, star_star]; linear_combination -h⟩

theorem rat_form {g : A.B} (g0 : g ≠ 0) {s0 : d.K} (h : st A.C g * g = algebraMap d.K A.B s0) (s00 : s0 ≠ 0) :
    ∃ (z : d.K) (x : A.B0), z ≠ 0 ∧ x ≠ 0 ∧ g = z • A.i x ∧
      algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star z) = s0 := by
  have e1 : cA A g * st A.C g = algebraMap d.K A.B (star (nB A g)) := by
    rw [st_eq, ← localFactor_mul, mul_bar_eq_nB, cA_algebraMap]
  have hE : s0 • cA A g = star (nB A g) • g := by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.commutes, ← h, ← mul_assoc, e1]
  set u := s0⁻¹ * star (nB A g) with hudef
  have hc : cA A g = u • g := by
    rw [hudef, mul_smul, ← hE, smul_smul, inv_mul_cancel₀ s00, one_smul]
  have hu : star u * u = 1 := by
    have e2 := cA_cA_eq_self A g
    rw [hc, cA_smul_eq_star_smul, hc, smul_smul] at e2
    have e3 : (star u * u - 1) • g = 0 := by rw [sub_smul, e2, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e3).resolve_right g0)
  have u0 : u ≠ 0 := fun h' => by rw [h', mul_zero] at hu; exact zero_ne_one hu
  obtain ⟨z, z0, hz⟩ := h90 hu
  have hy : cA A (z⁻¹ • g) = z⁻¹ • g := by
    rw [cA_smul_eq_star_smul, hc, smul_smul, star_inv₀, hz]
    congr 1
    field_simp
  obtain ⟨x, hx⟩ := fix_i A hy
  have hg : g = z • A.i x := by rw [← hx, smul_smul, mul_inv_cancel₀ z0, one_smul]
  have x0 : x ≠ 0 := fun h' => g0 (by rw [hg, h', map_zero, smul_zero])
  refine ⟨z, x, z0, x0, hg, alg_inj A ?_⟩
  rw [← h, hg, st_smul, st_i, smul_mul_smul_comm, ← map_mul, cj_mul_self_eq_nrd, inclusion_algebraMap_eq_algebraMap, Algebra.smul_def, ← map_mul]
  congr 1
  ring

theorem del_iff (δ : A.G) : δ ∈ TwistedShimuraCohomology.Del A.B A.C ↔ ∃ (x : A.B0ˣ) (z : d.Kˣ) (c : ℚ), 0 < c ∧
    δ.1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x) ∧ algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star (z : d.K)) = c := by
  constructor
  · intro hδ
    obtain ⟨γ, hγ⟩ := Subgroup.mem_subgroupOf.1 hδ
    obtain ⟨ν, hν⟩ := δ.2
    have hv : δ.1.val = 1 ⊗ₜ[d.K] (γ : A.B) := by rw [← hγ]; rfl
    rw [TwistedShimuraCohomology.auxiliary_characterisation, hv, dg_apply_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hν
    obtain ⟨s0, h1, h2⟩ := _root_.UnitarySimilitudeShimura.Ex.exists_scalar_of_one_tmul_eq_tmul_one hν
    obtain ⟨r, hr⟩ := _root_.UnitarySimilitudeShimura.Ex.exists_rat_of_mem_rationalFiniteAdeles₂ (x := s0) (h2 ▸ (ν : _root_.UnitarySimilitudeShimura.RationalFiniteAdeles d.K).2)
    have g0 : (γ : A.B) ≠ 0 := Units.ne_zero γ
    have s00 : s0 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h1
      have e : st A.C (γ : A.B) ≠ 0 := fun e => g0 (by rw [← st_st A.C (γ : A.B), e]; simp [st])
      exact mul_ne_zero e g0 h1
    obtain ⟨z, x, z0, x0, hg, hn⟩ := rat_form g0 h1 s00
    obtain ⟨φ, hφ⟩ := A.oth
    have hc : (r : d.K) = s0 := by rw [hr, eq_ratCast]
    refine ⟨Units.mk0 x x0, Units.mk0 z z0, r, ?_, by rw [hv, hg]; rfl, by simpa [hc] using hn⟩
    have e := congrArg φ (hn.trans (hr.trans (eq_ratCast _ r)))
    rw [map_mul, map_mul, phi_F, map_ratCast,
      show φ (star z) = starRingEnd ℂ (φ z) from IsCMField.complexEmbedding_complexConj d.K φ z,
      Complex.mul_conj] at e
    have e' : reF d φ (A.reducedNorm₂ x) * Complex.normSq (φ z) = r := by exact_mod_cast e
    have p1 := A.reducedNormPos φ hφ x x0
    have p2 : 0 < Complex.normSq (φ z) := Complex.normSq_pos.2 ((map_ne_zero φ).2 z0)
    have : (0 : ℝ) < r := e' ▸ mul_pos p1 p2
    exact_mod_cast this
  · rintro ⟨x, z, c, -, hv, -⟩
    refine Subgroup.mem_subgroupOf.2 ⟨Units.mk0 ((z : d.K) • A.i x)
      (smul_ne_zero z.ne_zero (fun h => x.ne_zero (map_eq_zero A.i |>.1 h))), Units.ext ?_⟩
    rw [hv]; rfl
end Ch

theorem uni : QuaternionAlgebraUniformity := fun _ _ A => ⟨fun τ => by
  obtain ⟨γ, h⟩ := Ch.land τ
  exact ⟨Ch.move τ γ h, γ, 1, rfl, ⟨1, one_pos, by simpa [Ch.move] using h⟩, by simp [Ch.move], by simp [Ch.move]⟩,
  Ch.del_iff⟩
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
open AutomorphicRepresentationsGL (RP reE)
open scoped Topology
namespace HilbertGaloisRepresentation.RationalSimilitudes
variable {d : CMQuaternionData}

abbrev sc (z : (FiniteAdeles₄ d.K)ˣ) : FiniteAdelicGL2 d.K := GeneralLinearGroup.scalar (Fin 2) z
abbrev rationalIdeleInclusion (ν : (RationalFiniteAdeles d.K)ˣ) : (FiniteAdeles₄ d.K)ˣ := Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom ν

theorem sc_comm (z : (FiniteAdeles₄ d.K)ˣ) (g : FiniteAdelicGL2 d.K) : sc z * g = g * sc z :=
  Units.ext (Matrix.scalar_commute (z : FiniteAdeles₄ d.K) (fun _ => Commute.all _ _) g.val)

theorem θ_sc (z : (FiniteAdeles₄ d.K)ˣ) : QuaternionJacquetLanglands.θ d.C (sc z) = sc (d.C.u z)⁻¹ := by
  have h1 : GeneralLinearGroup.map d.C.c.toRingHom (sc z) = sc (d.C.u z) := by
    ext i j; simp [sc, Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp [AdConj.u]
  have h2 : GeneralLinearGroup.det (sc (d.C.u z)) = d.C.u z ^ 2 := by
    ext; simp [sc, sq]
  change GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom (sc z)))⁻¹ *
    GeneralLinearGroup.map d.C.c.toRingHom (sc z) = _
  rw [h1, h2, ← map_mul]
  congr 1; group

theorem S2_one_iff (g : FiniteAdelicGL2 d.K) : S2 d g 1 ↔ g ∈ QuaternionJacquetLanglands.U2 d.C := by
  simp [S2]; exact Iff.rfl

theorem S2_mul {g h : FiniteAdelicGL2 d.K} {ν μ : (RationalFiniteAdeles d.K)ˣ} (hg : S2 d g ν) (hh : S2 d h μ) : S2 d (g * h) (ν * μ) := by
  unfold S2 at *
  rw [map_mul, map_mul, map_mul]
  calc _ = (QuaternionJacquetLanglands.θ d.C g * sc (rationalIdeleInclusion ν)) * (QuaternionJacquetLanglands.θ d.C h * sc (rationalIdeleInclusion μ)) := by
        simp only [sc, rationalIdeleInclusion, mul_assoc]; congr 1; rw [← mul_assoc, ← mul_assoc]; congr 1; exact (sc_comm _ _).symm
    _ = g * h := by rw [hg, hh]

theorem S2_inv {g : FiniteAdelicGL2 d.K} {ν : (RationalFiniteAdeles d.K)ˣ} (hg : S2 d g ν) : S2 d g⁻¹ ν⁻¹ := by
  unfold S2 at *
  rw [map_inv, map_inv, map_inv]
  calc _ = (QuaternionJacquetLanglands.θ d.C g * sc (rationalIdeleInclusion ν))⁻¹ := by
        rw [_root_.mul_inv_rev, ← map_inv, ← map_inv]; exact (sc_comm _ _).symm
    _ = g⁻¹ := by rw [hg]

theorem S2_uniq {g : FiniteAdelicGL2 d.K} {ν μ : (RationalFiniteAdeles d.K)ˣ} (hν : S2 d g ν) (hμ : S2 d g μ) : ν = μ := by
  unfold S2 at *
  have h := mul_left_cancel (hν.trans hμ.symm)
  have h2 := congrArg (fun x : FiniteAdelicGL2 d.K => x.val 0 0) h
  simp at h2
  exact Units.ext h2

def G2s : Subgroup (FiniteAdelicGL2 d.K) where
  carrier := {g | ∃ ν, S2 d g ν}
  one_mem' := ⟨1, (S2_one_iff 1).2 (one_mem _)⟩
  mul_mem' := fun ⟨ν, h⟩ ⟨μ, h'⟩ => ⟨ν * μ, S2_mul h h'⟩
  inv_mem' := fun ⟨ν, h⟩ => ⟨ν⁻¹, S2_inv h⟩

theorem G2_eq : G2 d = G2s := Subgroup.closure_eq (G2s (d := d))

theorem mem_G2 {g : FiniteAdelicGL2 d.K} : g ∈ G2 d ↔ ∃ ν, S2 d g ν := by rw [G2_eq]; rfl

theorem U2_le : (QuaternionJacquetLanglands.U2 d.C) ≤ G2 d := fun g hg => mem_G2.2 ⟨1, (S2_one_iff g).2 hg⟩

def nu : G2 d →* (RationalFiniteAdeles d.K)ˣ where
  toFun g := (mem_G2.1 g.2).choose
  map_one' := S2_uniq (mem_G2.1 (one_mem (G2 d))).choose_spec ((S2_one_iff 1).2 (one_mem _))
  map_mul' g h := S2_uniq (mem_G2.1 (g * h).2).choose_spec
    (S2_mul (mem_G2.1 g.2).choose_spec (mem_G2.1 h.2).choose_spec)

theorem S2_nu (g : G2 d) : S2 d g.1 (nu g) := (mem_G2.1 g.2).choose_spec

theorem nu_eq {g : G2 d} {ν : (RationalFiniteAdeles d.K)ˣ} (h : S2 d g.1 ν) : nu g = ν := S2_uniq (S2_nu g) h

theorem nu_one_iff (g : G2 d) : nu g = 1 ↔ g.1 ∈ QuaternionJacquetLanglands.U2 d.C :=
  ⟨fun h => (S2_one_iff _).1 (h ▸ S2_nu g), fun h => nu_eq ((S2_one_iff _).2 h)⟩

def iU : QuaternionJacquetLanglands.U2 d.C →* G2 d := Subgroup.inclusion U2_le

theorem continuous_iU : Continuous (iU (d := d)) := continuous_inclusion U2_le

theorem top : IsTopologicalGroup (G2 d) := inferInstance

end HilbertGaloisRepresentation.RationalSimilitudes

namespace HilbertGaloisRepresentation.RationalSimilitudes
variable {d : CMQuaternionData}

theorem adelic_conj_eq_self_of_mem_QA {x : FiniteAdeles₄ d.K} (hx : x ∈ RationalFiniteAdeles d.K) : d.C.c x = x := by
  have hcl : IsClosed {x : FiniteAdeles₄ d.K | d.C.c x = x} := isClosed_eq (cont_c d.C) continuous_id
  refine closure_minimal (fun y hy => ?_) hcl hx
  obtain ⟨q, rfl⟩ := hy
  simp [d.C.ext]

def dg : (FiniteAdeles₄ d.K)ˣ →* FiniteAdelicGL2 d.K where
  toFun z := ⟨diagonal ![(z : FiniteAdeles₄ d.K), 1], diagonal ![((z⁻¹ : (FiniteAdeles₄ d.K)ˣ) : FiniteAdeles₄ d.K), 1],
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem continuous_dg₂ : Continuous (dg (d := d)) := by
  refine Units.continuous_iff.2 ⟨Continuous.matrix_diagonal (continuous_pi fun i => ?_),
    Continuous.matrix_diagonal (continuous_pi fun i => ?_)⟩ <;> fin_cases i
  · exact Units.continuous_val
  · exact continuous_const
  · exact Units.continuous_coe_inv
  · exact continuous_const

theorem map_conj_dg_qu (ν : (RationalFiniteAdeles d.K)ˣ) : GeneralLinearGroup.map d.C.c.toRingHom (dg (rationalIdeleInclusion ν)) = dg (rationalIdeleInclusion ν) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, adelic_conj_eq_self_of_mem_QA (ν : RationalFiniteAdeles d.K).2]

theorem S2_dg_qu (ν : (RationalFiniteAdeles d.K)ˣ) : S2 d (dg (rationalIdeleInclusion ν)) ν := by
  have h2 : GeneralLinearGroup.det (dg (rationalIdeleInclusion ν)) = rationalIdeleInclusion ν := by ext; simp [dg]
  change GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom (dg (rationalIdeleInclusion ν))))⁻¹ *
    GeneralLinearGroup.map d.C.c.toRingHom (dg (rationalIdeleInclusion ν)) * sc (rationalIdeleInclusion ν) = _
  rw [map_conj_dg_qu, h2, mul_assoc, ← sc_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

def dgG : (RationalFiniteAdeles d.K)ˣ →* G2 d :=
  MonoidHom.codRestrict (dg.comp (Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom)) _ fun ν => mem_G2.2 ⟨ν, S2_dg_qu ν⟩

theorem val_dgG_eq_dg_qu (ν : (RationalFiniteAdeles d.K)ˣ) : (dgG ν).1 = dg (rationalIdeleInclusion ν) := rfl

theorem nu_dgG_eq_self (ν : (RationalFiniteAdeles d.K)ˣ) : nu (dgG ν) = ν := nu_eq (S2_dg_qu ν)

theorem continuous_dgG : Continuous (dgG (d := d)) :=
  (continuous_dg₂.comp (Continuous.units_map _ continuous_subtype_val)).subtype_mk _

theorem ext_of_components {g g' : FiniteAdelicGL2 d.K} (h : ∀ u, SimpleTraceFormula.cp u g = SimpleTraceFormula.cp u g') : g = g' := AutomorphicRepresentationsGL.Loc.gl_ext h

theorem continuous_component₂ (u : Pl d.K) : Continuous (SimpleTraceFormula.cp (K := d.K) (n := 2) u) := AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ u

theorem component_sc_eq_scalar (u : Pl d.K) (z : (FiniteAdeles₄ d.K)ˣ) :
    SimpleTraceFormula.cp u (sc z) = GeneralLinearGroup.scalar (Fin 2) (Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom z) := by
  ext i j; by_cases hij : i = j <;> simp [SimpleTraceFormula.cp, sc, hij, Matrix.scalar_apply]

theorem cp_map_conj {w u : Pl d.K} (h : conjPlace d.K w = u) (g : FiniteAdelicGL2 d.K) :
    SimpleTraceFormula.cp u (GeneralLinearGroup.map d.C.c.toRingHom g) = GeneralLinearGroup.map (cw d.C h) (SimpleTraceFormula.cp w g) := by
  ext i j; simp [SimpleTraceFormula.cp]; exact congrArg _ (c_apply d.C h _)

theorem cp_theta_eq_one {w u : Pl d.K} (h : conjPlace d.K w = u) (g : FiniteAdelicGL2 d.K) (hg : SimpleTraceFormula.cp w g = 1) : SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C g) = 1 := by
  change SimpleTraceFormula.cp u (GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom g))⁻¹ *
    GeneralLinearGroup.map d.C.c.toRingHom g) = 1
  have e : SimpleTraceFormula.cp u (GeneralLinearGroup.map d.C.c.toRingHom g) = 1 := by rw [cp_map_conj h, hg, map_one]
  rw [map_mul, e, mul_one, component_sc_eq_scalar, map_inv, map_inv]
  have : Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom g)) = 1 := by
    have := AutomorphicRepresentationsGL.det_map' (AutomorphicRepresentationsGL.ev u) (GeneralLinearGroup.map d.C.c.toRingHom g)
    rw [← this]; change GeneralLinearGroup.det (SimpleTraceFormula.cp u _) = 1; rw [e, map_one]
  rw [this, map_one, inv_one]

end HilbertGaloisRepresentation.RationalSimilitudes

namespace HilbertGaloisRepresentation.RationalSimilitudes
variable {d : CMQuaternionData}

theorem inc (K : HilbertGaloisRepresentation.A.AdelicUnitaryGroupFacts d) (w : Pl d.K) (hw : conjPlace d.K w ≠ w) :
    ∃ i : GLw w 2 →* G2 d, I2 d w i ∧ Continuous i ∧ Continuous (p2 d w) ∧
      (∀ h g, p2 d w g = 1 → Commute (i h) g) ∧ ∀ i', I2 d w i' → i' = i := by
  obtain ⟨i₀, hI, hc, -, -, huniq, -, -⟩ := K.inc w hw
  refine ⟨iU.comp i₀, fun h => ⟨(hI h).1, (S2_one_iff _).2 (i₀ h).2, fun u hu hu' => (hI h).2 u hu hu'⟩,
    continuous_iU.comp hc, (continuous_component₂ w).comp continuous_subtype_val, fun h g hg => ?_, fun i' hi' => ?_⟩
  · refine Subtype.ext (ext_of_components fun u => ?_)
    change SimpleTraceFormula.cp u ((i₀ h).1 * g.1) = SimpleTraceFormula.cp u (g.1 * (i₀ h).1)
    rw [map_mul, map_mul]
    by_cases huw : u = w
    · subst huw; rw [show SimpleTraceFormula.cp u g.1 = 1 from hg, one_mul, mul_one]
    by_cases huc : u = conjPlace d.K w
    · subst huc
      have e : SimpleTraceFormula.cp (conjPlace d.K w) g.1 = SimpleTraceFormula.cp (conjPlace d.K w) (sc (rationalIdeleInclusion (nu g))) := by
        conv_lhs => rw [← S2_nu g]
        rw [map_mul, cp_theta_eq_one rfl g.1 hg, one_mul]
      rw [e, ← map_mul, ← map_mul, sc_comm]
    · rw [show SimpleTraceFormula.cp u (i₀ h).1 = 1 from (hI h).2 u huw huc, one_mul, mul_one]
  · let j : GLw w 2 →* QuaternionJacquetLanglands.U2 d.C := MonoidHom.codRestrict ((G2 d).subtype.comp i') _
      fun h => (S2_one_iff _).1 (hi' h).2.1
    have e := huniq j fun h => ⟨(hi' h).1, (hi' h).2.2⟩
    ext h : 1
    exact Subtype.ext (congrArg (fun f : GLw w 2 →* QuaternionJacquetLanglands.U2 d.C => (f h).1) e)

theorem cz (w : Pl d.K) (a : ℚ) (hs : SplitE d.E₀ w) (ha : a ≠ 0) : conjPlace d.K w ≠ w ∧
    ∃ c, IsOppositeCentralElement d w a c ∧ c ∈ Subgroup.center (G2 d) ∧ ∀ c', IsOppositeCentralElement d w a c' → c' = c := by
  refine ⟨UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hs, ?_⟩
  obtain ⟨p, hp, hpw⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.ex_prime w
  set z := UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO d.E₀ w hp hpw a
  set z' := UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO d.E₀ w hp hpw a⁻¹
  have hzz : z * z' = 1 := UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_mul_zO_inv w hp hpw ha
  let Z : (FiniteAdeles₄ d.K)ˣ := ⟨z, z', hzz, by rw [mul_comm]; exact hzz⟩
  let ν : (RationalFiniteAdeles d.K)ˣ := ⟨⟨d.C.c z * z, UnitarySimilitudeShimura.AdelicSimilitudeGroup.nu_mem (C := d.C) d.base hs hp hpw a⟩,
    ⟨d.C.c z' * z', UnitarySimilitudeShimura.AdelicSimilitudeGroup.nu_mem (C := d.C) d.base hs hp hpw a⁻¹⟩,
    Subtype.ext (by
      change (d.C.c z * z) * (d.C.c z' * z') = 1
      rw [mul_mul_mul_comm, ← map_mul, hzz, map_one, one_mul]),
    Subtype.ext (by
      change (d.C.c z' * z') * (d.C.c z * z) = 1
      rw [mul_mul_mul_comm, ← map_mul, mul_comm z', hzz, map_one, one_mul])⟩
  have hS : S2 d (sc Z) ν := by
    unfold S2; rw [θ_sc, ← map_mul]; congr 1
    rw [inv_mul_eq_iff_eq_mul]; ext; rfl
  let c : G2 d := ⟨sc Z, mem_G2.2 ⟨ν, hS⟩⟩
  have hc : IsOppositeCentralElement d w a c := fun u => by
    rw [show p2 d u c = SimpleTraceFormula.cp u (sc Z) from rfl, component_sc_eq_scalar]
    change (Matrix.scalar (Fin 2) (z u) : Matrix (Fin 2) (Fin 2) _) = _
    rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_apply_eq_ite]
  refine ⟨c, hc, Subgroup.mem_center_iff.2 fun g => Subtype.ext (sc_comm Z g.1).symm, fun c' hc' => ?_⟩
  exact Subtype.ext (ext_of_components fun u => Units.ext ((hc' u).trans (hc u).symm))

end HilbertGaloisRepresentation.RationalSimilitudes
end
end
