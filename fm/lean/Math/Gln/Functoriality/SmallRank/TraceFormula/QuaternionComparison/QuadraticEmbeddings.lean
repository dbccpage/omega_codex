import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.SimilitudeGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.CMEmbeddings
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.PrescribedNormClasses
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.MainInvolution
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
section
open scoped NumberField Quaternion Classical TensorProduct
open NumberField Polynomial AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory QuadraticAlgebra
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuadraticEmbeddings
section fld
variable {k : Type} [Field k] [CharZero k]
theorem exists_sq_sub_mul_sq_eq_of_isotropic {a b μ x y z : k} (ha : a ≠ 0) (hμ : μ ≠ 0)
    (e : μ ^ 2 - a * x ^ 2 = b * (y ^ 2 - a * z ^ 2)) : ∃ X Y : k, X ^ 2 - a * Y ^ 2 = b := by
  by_cases h : ∃ r, r ^ 2 = a
  · obtain ⟨r, hr⟩ := h
    exact QuaternionJacquetLanglands.CMFieldEmbedding₂.sq_case ha hr
  have N : y ^ 2 - a * z ^ 2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at e
    have x0 : x ≠ 0 := by
      rintro rfl
      exact hμ (by simpa using e)
    exact h ⟨μ / x, by field_simp; linear_combination e⟩
  refine ⟨(μ * y - a * x * z) / (y ^ 2 - a * z ^ 2), (x * y - μ * z) / (y ^ 2 - a * z ^ 2), ?_⟩
  field_simp
  linear_combination (y ^ 2 - a * z ^ 2) * e
def Ani (a b : k) : Prop := ∀ x : Fin 4 → k,
  x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + (a * b) * x 3 ^ 2 = 0 → x = 0
theorem unit_q {a b : k} (h : Ani a b) (q : ℍ[k,a,0,b]) (q0 : q ≠ 0) : IsUnit q := by
  have N : q.re ^ 2 - a * q.imI ^ 2 - b * q.imJ ^ 2 + a * b * q.imK ^ 2 ≠ 0 := fun e => q0 (by
    have := h ![q.re, q.imI, q.imJ, q.imK] e
    have e0 := congrFun this 0
    have e1 := congrFun this 1
    have e2 := congrFun this 2
    have e3 := congrFun this 3
    simp at e0 e1 e2 e3
    ext <;> simpa)
  refine ⟨⟨q, (q.re ^ 2 - a * q.imI ^ 2 - b * q.imJ ^ 2 + a * b * q.imK ^ 2)⁻¹ • star q, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, inv_smul_eq_iff₀ N]; ext <;> simp <;> ring
  · rw [smul_mul_assoc, inv_smul_eq_iff₀ N]; ext <;> simp <;> ring
theorem central_q {a b : k} (ha : a ≠ 0) : Algebra.IsCentral k ℍ[k,a,0,b] := ⟨fun q hq => by
  have h1 := Subalgebra.mem_center_iff.1 hq ⟨0, 1, 0, 0⟩
  have h2 := Subalgebra.mem_center_iff.1 hq ⟨0, 0, 1, 0⟩
  simp only [QuaternionAlgebra.ext_iff] at h1 h2
  simp at h1 h2
  have e1 : q.imI = 0 := by linear_combination (-1 / 2 : k) * h2.2
  have e2 : q.imJ = 0 := by linear_combination (1 / 2 : k) * h1.2
  have e3 : q.imK = 0 := mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := k)) ha) (by linear_combination h1.1)
  exact Algebra.mem_bot.2 ⟨q.re, by ext <;> simp [e1, e2, e3]⟩⟩
theorem pure_quaternion_represents_of_not_square {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {a b m : AdelicSymplecticBasics.Fv F v} (h : Ani a b)
    (hm : ∀ r, r ^ 2 ≠ m) : ∃ x y z, a * x ^ 2 + b * y ^ 2 - a * b * z ^ 2 = m := by
  have ha : a ≠ 0 := fun h0 => by simpa using congrFun (h ![0, 1, 0, 0] (by simp [h0])) 1
  have hu := unit_q h
  have : Nontrivial ℍ[AdelicSymplecticBasics.Fv F v,a,b] := inferInstance
  let DR : DivisionRing ℍ[AdelicSymplecticBasics.Fv F v,a,b] := DivisionRing.ofIsUnitOrEqZero fun q =>
    (em (q = 0)).elim Or.inr fun h => Or.inl (hu q h)
  have := central_q (b := b) ha
  obtain ⟨r, hr⟩ := SimpleTraceFormula.BrauerLocalSplitting.root_in (D := ℍ[AdelicSymplecticBasics.Fv F v,a,b]) (n := 2) two_pos
    (QuaternionAlgebra.finrank_eq_four _ _ _) (monic_X_pow_sub_C m two_ne_zero)
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two hm) (natDegree_X_pow_sub_C)
  simp only [map_sub, map_pow, aeval_X, aeval_C] at hr
  have e := congrArg QuaternionAlgebra.re hr
  have e1 := congrArg QuaternionAlgebra.imI hr
  have e2 := congrArg QuaternionAlgebra.imJ hr
  have e3 := congrArg QuaternionAlgebra.imK hr
  simp [sq] at e e1 e2 e3
  by_cases t : r.re = 0
  · exact ⟨r.imI, r.imJ, r.imK, by rw [t] at e; linear_combination e⟩
  have f1 : r.imI = 0 := (mul_eq_zero.1 (by linear_combination e1 / 2 : r.re * r.imI = 0)).resolve_left t
  have f2 : r.imJ = 0 := (mul_eq_zero.1 (by linear_combination e2 / 2 : r.re * r.imJ = 0)).resolve_left t
  have f3 : r.imK = 0 := (mul_eq_zero.1 (by linear_combination e3 / 2 : r.re * r.imK = 0)).resolve_left t
  exact absurd (by rw [f1, f2, f3] at e; linear_combination e) (hm r.re)
end fld
section tr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem ext_C {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] (ψ : F →+* ℂ) :
    ∃ φ : K →+* ℂ, φ.comp (algebraMap F K) = ψ := by
  let _ := ψ.toAlgebra
  exact ⟨(IsAlgClosed.lift : K →ₐ[F] ℂ).toRingHom, RingHom.ext fun a => (IsAlgClosed.lift : K →ₐ[F] ℂ).commutes a⟩
theorem tr1 (w : AdelicSymplecticBasics.Pl E) {a b : F} (h : ∃ x y : FinitePlaceCompletion (und (algebraMap F E) w),
    x ^ 2 - algebraMap F _ a * y ^ 2 = algebraMap F _ b) :
    ∃ x y : AdelicSymplecticBasics.Fv E w, x ^ 2 - algebraMap E _ (algebraMap F E a) * y ^ 2 = algebraMap E _ (algebraMap F E b) := by
  obtain ⟨x, y, e⟩ := h
  have hg := (ex_algebraMap_fu (E := F) w).2
  refine ⟨UnitaryTraceComparison.CMClassFieldTheory.fu w x, UnitaryTraceComparison.CMClassFieldTheory.fu w y, ?_⟩
  have e' := congrArg (UnitaryTraceComparison.CMClassFieldTheory.fu (E := F) w) e
  simp only [map_sub, map_mul, map_pow, hg] at e'
  exact e'
theorem tr0 (w : AdelicSymplecticBasics.Pl E) {a b m : F} (a0 : a ≠ 0) (m0 : m ≠ 0) {μ : E} (hμ : algebraMap F E m = μ * μ)
    (h : ∃ x y z : FinitePlaceCompletion (und (algebraMap F E) w), algebraMap F _ a * x ^ 2 + algebraMap F _ b * y ^ 2 -
      algebraMap F _ a * algebraMap F _ b * z ^ 2 = algebraMap F _ m) :
    ∃ x y : AdelicSymplecticBasics.Fv E w, x ^ 2 - algebraMap E _ (algebraMap F E a) * y ^ 2 = algebraMap E _ (algebraMap F E b) := by
  obtain ⟨x, y, z, e⟩ := h
  have hg := (ex_algebraMap_fu (E := F) w).2
  have e' := congrArg (UnitaryTraceComparison.CMClassFieldTheory.fu (E := F) w) e
  simp only [map_add, map_sub, map_mul, map_pow, hg] at e'
  have h2 : (algebraMap E (AdelicSymplecticBasics.Fv E w) μ) ^ 2 = algebraMap E _ (algebraMap F E m) := by
    rw [sq, ← map_mul, hμ]
  refine exists_sq_sub_mul_sq_eq_of_isotropic (μ := algebraMap E _ μ) (x := UnitaryTraceComparison.CMClassFieldTheory.fu w x) (y := UnitaryTraceComparison.CMClassFieldTheory.fu w y) (z := UnitaryTraceComparison.CMClassFieldTheory.fu w z)
    ((_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 a0)) (fun h0 => m0 ?_) (by linear_combination h2 - e')
  rw [h0, zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ (algebraMap E _).injective,
    map_eq_zero_iff _ (algebraMap F E).injective] at h2
  exact h2
end tr
open QuaternionJacquetLanglands.CMFieldEmbedding₂ in
theorem arEmb : HilbertGaloisRepresentation.CMFieldEmbedding := by
  intro d s φ₀ a b hs h m hm hns
  have a0 : a ≠ 0 := fun e => by have := h.neg φ₀; simp [e, HilbertGaloisRepresentation.reF] at this
  have b0 : b ≠ 0 := fun e => by have := h.pos; simp [e, HilbertGaloisRepresentation.reF] at this
  have m0 : m ≠ 0 := fun e => by have := hm φ₀; simp [e, HilbertGaloisRepresentation.reF] at this
  have : Fact (∀ r : d.F, r ^ 2 ≠ m + 0 * r) := ⟨fun r hr => hns ⟨HilbertGaloisRepresentation.fu d s r, by
    rw [zero_mul, add_zero] at hr; rw [← hr, map_pow, sq]⟩⟩
  let E := QuadraticAlgebra d.F m 0
  have : NumberField E := NumberField.of_module_finite d.F E
  have key : ∀ p q r t : d.F, p ^ 2 - a * q ^ 2 - b * r ^ 2 + a * b * t ^ 2 = 0 → p = 0 ∧ q = 0 ∧ r = 0 ∧ t = 0 :=
    fun p q r t e => by
      have z := h.anisotropicAtPair s (Or.inl rfl) ![HilbertGaloisRepresentation.fu d s p, HilbertGaloisRepresentation.fu d s q, HilbertGaloisRepresentation.fu d s r, HilbertGaloisRepresentation.fu d s t]
        (by have := congrArg (HilbertGaloisRepresentation.fu d s) e; simpa using this)
      exact ⟨by simpa using congrFun z 0, by simpa using congrFun z 1, by simpa using congrFun z 2,
        by simpa using congrFun z 3⟩
  have hf := ex_algebraMap_fu (E := d.F) s
  have hf2 : ∀ a, UnitaryTraceComparison.CMClassFieldTheory.fu s (algebraMap d.F (FinitePlaceCompletion (und (algebraMap d.F d.K) s)) a) = HilbertGaloisRepresentation.fu d s a := hf.2
  have loc0 : ∀ v, v = und (algebraMap d.F d.K) s → ∃ x y z : FinitePlaceCompletion v, algebraMap d.F _ a * x ^ 2 + algebraMap d.F _ b * y ^ 2 -
      algebraMap d.F _ a * algebraMap d.F _ b * z ^ 2 = algebraMap d.F _ m := by
    rintro v rfl
    refine pure_quaternion_represents_of_not_square (fun x hx => ?_) fun r hr => hns ⟨UnitaryTraceComparison.CMClassFieldTheory.fu s r, ?_⟩
    · have z := h.anisotropicAtPair s (Or.inl rfl) (fun i => UnitaryTraceComparison.CMClassFieldTheory.fu s (x i))
        (by have e := congrArg (UnitaryTraceComparison.CMClassFieldTheory.fu (E := d.F) s) hx; simp only [map_add, map_sub, map_mul, map_pow,
          map_zero, hf2] at e; rw [map_mul]; exact e)
      exact funext fun i => by simpa using congrFun z i
    · rw [← hf2, ← hr, map_pow, sq]
  obtain ⟨X, Y, hXY⟩ := h.nm
  have loc1 : ∀ v, v ≠ und (algebraMap d.F d.K) s → ∃ x y : FinitePlaceCompletion v, x ^ 2 - algebraMap d.F _ a * y ^ 2 = algebraMap d.F _ b := by
    intro v hv
    obtain ⟨u, hu⟩ := exists_place_above₅ (algebraMap d.F d.K) v
    obtain ⟨f, hf⟩ := hu.ex
    refine ⟨X v, Y v, f.injective ?_⟩
    have e := hXY u (fun e => hv (by subst e; exact (placeUnder_eq_of_liesOver₂ hu).symm)) (fun e => hv (by
      have := QuaternionJacquetLanglands.AdelicConjugation₂.liesOver_conjPlace hu; rw [e, cPl_cPl] at this; exact (placeUnder_eq_of_liesOver₂ this).symm))
    rw [Ph_apply_place hf hu, Ph_apply_place hf hu] at e
    simp only [map_sub, map_mul, map_pow, hf.2]
    simpa [HilbertGaloisRepresentation.fu] using e
  have inj := (algebraMap d.F E).injective
  have hK : IsEmpty (E →+* ℝ) := ⟨fun φ => by
    have : FiniteDimensional d.F d.K := Module.finite_of_finrank_eq_succ d.two
    obtain ⟨φ', hφ⟩ := ext_C (K := d.K) (Complex.ofRealHom.comp (φ.comp (algebraMap d.F E)))
    have h1 := hm φ'
    rw [HilbertGaloisRepresentation.reF, ← RingHom.comp_apply φ', hφ] at h1
    simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re] at h1
    rw [show algebraMap d.F E m = ω * ω from omega_mul_omega_eq_mk.symm, map_mul] at h1
    exact absurd h1 (not_lt.2 (mul_self_nonneg _))⟩
  obtain ⟨x, y, e⟩ := hasse hK ((_root_.map_ne_zero _).2 a0 : algebraMap d.F E a ≠ 0)
    ((_root_.map_ne_zero _).2 b0 : algebraMap d.F E b ≠ 0) fun w => by
      rcases eq_or_ne (und (algebraMap d.F E) w) (und (algebraMap d.F d.K) s) with hv | hv
      · exact tr0 w a0 m0 omega_mul_omega_eq_mk.symm (loc0 _ hv)
      · exact tr1 w (loc1 _ hv)
  have e1 := congrArg QuadraticAlgebra.re e
  have e2 := congrArg QuadraticAlgebra.im e
  simp [E, sq] at e1 e2
  have N0 : x.im ^ 2 - a * y.im ^ 2 ≠ 0 := fun h0 => by
    obtain ⟨hx, hy, -⟩ := key x.im y.im 0 0 (by linear_combination h0)
    rw [hx, hy] at e1
    exact one_ne_zero (key x.re y.re 1 0 (by linear_combination e1)).2.2.1
  have e3 : x.re * x.im - a * (y.re * y.im) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := d.F)); linear_combination e2
  refine ⟨(y.re * x.im - x.re * y.im) / (x.im ^ 2 - a * y.im ^ 2), x.im / (x.im ^ 2 - a * y.im ^ 2),
    y.im / (x.im ^ 2 - a * y.im ^ 2), ?_⟩
  field_simp
  linear_combination (-(x.im ^ 2 - a * y.im ^ 2)) * e1 + (x.re * x.im - a * (y.re * y.im)) * e3
end HilbertGaloisRepresentation.QuadraticEmbeddings
namespace HilbertGaloisRepresentation
theorem arEmb : CMFieldEmbedding := QuadraticEmbeddings.arEmb
end HilbertGaloisRepresentation
end
end
section
open scoped Quaternion Matrix ComplexOrder
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionNorm
open HilbertGaloisRepresentation.QuadraticEmbeddings (Ani unit_q central_q)
variable {k : Type} [Field k] [CharZero k] {a b : k}
def nq (x : ℍ[k,a,0,b]) : k := x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2
theorem star_mul_self' (x : ℍ[k,a,0,b]) : star x * x = algebraMap k _ (nq x) := by
  rw [QuaternionAlgebra.algebraMap_eq]; ext <;> simp [nq] <;> ring
theorem mul_star_self' (x : ℍ[k,a,0,b]) : x * star x = algebraMap k _ (nq x) := by
  rw [QuaternionAlgebra.algebraMap_eq]; ext <;> simp [nq] <;> ring
theorem quaternion_norm_mul (x y : ℍ[k,a,0,b]) : nq (x * y) = nq x * nq y := by simp [nq]; ring
theorem nq_algebraMap (c : k) : nq (algebraMap k ℍ[k,a,0,b] c) = c ^ 2 := by simp [nq]
theorem re_alg (c : k) : (algebraMap k ℍ[k,a,0,b] c).re = c := by simp
theorem cay (x : ℍ[k,a,0,b]) : x * x - algebraMap k _ (2 * x.re) * x + algebraMap k _ (nq x) = 0 := by
  rw [QuaternionAlgebra.algebraMap_eq, QuaternionAlgebra.algebraMap_eq]; ext <;> simp [nq] <;> ring
theorem anisotropic_left_ne_zero (h : Ani a b) : a ≠ 0 := fun h0 => by simpa using congrFun (h ![0, 1, 0, 0] (by simp [h0])) 1
theorem anisotropic_right_ne_zero (h : Ani a b) : b ≠ 0 := fun h0 => by simpa using congrFun (h ![0, 0, 1, 0] (by simp [h0])) 2
theorem eq_zero_of_nq_eq_zero (h : Ani a b) {x : ℍ[k,a,0,b]} (hx : nq x = 0) : x = 0 := by
  have := h ![x.re, x.imI, x.imJ, x.imK] (by simpa [nq] using hx)
  have e0 := congrFun this 0
  have e1 := congrFun this 1
  have e2 := congrFun this 2
  have e3 := congrFun this 3
  simp at e0 e1 e2 e3
  ext <;> simpa
theorem anisotropic_of_map_anisotropic {k' : Type} [Field k'] (f : k →+* k') (h : Ani (f a) (f b)) : Ani a b := fun x hx => by
  have := h (fun n => f (x n)) (by simpa [map_sub, map_add, map_mul, map_pow] using congrArg f hx)
  funext n; exact f.injective (by simpa using congrFun this n)
theorem inj_of {R : Type} [Ring R] [Nontrivial R] (h : Ani a b) (ψ : ℍ[k,a,0,b] →+* R) {y : ℍ[k,a,0,b]}
    (hy : ψ y = 0) : y = 0 := by
  by_contra y0
  have := (unit_q h y y0).map ψ
  rw [hy] at this
  exact not_isUnit_zero this
theorem ch2 (X : Matrix (Fin 2) (Fin 2) ℂ) : X * X - X.trace • X + X.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, trace_fin_two] <;> ring
theorem det_tr (h : Ani a b) (φ : k →+* ℂ) (ψ : ℍ[k,a,0,b] →+* Matrix (Fin 2) (Fin 2) ℂ)
    (hψ : ∀ c, ψ (algebraMap k _ c) = Matrix.scalar _ (φ c)) (x : ℍ[k,a,0,b]) :
    (ψ x).det = φ (nq x) ∧ (ψ x).trace = φ (2 * x.re) := by
  have sm : ∀ c, ψ (algebraMap k _ c) = φ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun c => by
    rw [hψ]; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  set X := ψ x
  have hc := congrArg ψ (cay x)
  rw [map_add, map_sub, map_mul, map_mul, sm, sm, map_zero, smul_mul_assoc, one_mul] at hc
  have hd : (X.trace - φ (2 * x.re)) • X = (X.det - φ (nq x)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have e1 : X * X = X.trace • X - X.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← sub_eq_zero, ← ch2 X]; abel
    have e2 : X * X = φ (2 * x.re) • X - φ (nq x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← sub_eq_zero, ← hc]; abel
    rw [sub_smul, sub_smul, sub_eq_sub_iff_sub_eq_sub, ← e1, ← e2]
  by_cases ht : X.trace = φ (2 * x.re)
  · refine ⟨?_, ht⟩
    rw [ht, sub_self, zero_smul] at hd
    have := congrFun (congrFun hd 0) 0
    simp at this
    exact sub_eq_zero.1 this.symm
  exfalso
  have hX : X = ((X.det - φ (nq x)) / (X.trace - φ (2 * x.re))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [div_eq_inv_mul, mul_smul, ← hd, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 ht), one_smul]
  have cen : x ∈ Subalgebra.center k ℍ[k,a,0,b] := Subalgebra.mem_center_iff.2 fun w => by
    refine sub_eq_zero.1 (inj_of h ψ ?_)
    rw [map_sub, map_mul, map_mul]
    change ψ w * X - X * ψ w = 0
    rw [hX, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
  have := central_q (b := b) (anisotropic_left_ne_zero h)
  obtain ⟨c, hcx⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out cen)
  apply ht
  change (ψ x).trace = _
  rw [← hcx, sm, re_alg, trace_smul, trace_one]
  simp [map_mul, map_ofNat]; ring
end HilbertGaloisRepresentation.QuaternionNorm
end
end
section
open scoped Quaternion Matrix ComplexOrder
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionNorm
open HilbertGaloisRepresentation.QuadraticEmbeddings (Ani unit_q central_q)
variable {k : Type} [Field k] [CharZero k] {a b : k}
theorem anti (ha : a ≠ 0) (hb : b ≠ 0) (w : ℍ[k,a,0,b]) (hw : w.re = 0) :
    ∃ z : ℍ[k,a,0,b], z ≠ 0 ∧ z * w = -(w * z) := by
  by_cases hp : w.imI = 0 ∧ w.imJ = 0
  · refine ⟨⟨0, 1, 0, 0⟩, fun e => by simpa using congrArg QuaternionAlgebra.imI e, ?_⟩
    ext <;> simp [hw, hp.1, hp.2]
  refine ⟨⟨0, b * w.imJ, -a * w.imI, 0⟩, fun e => hp ?_, ?_⟩
  · have e1 := congrArg QuaternionAlgebra.imI e
    have e2 := congrArg QuaternionAlgebra.imJ e
    simp at e1 e2
    exact ⟨e2.resolve_left ha, e1.resolve_left hb⟩
  · ext <;> simp [hw] <;> ring
theorem pure_ne {x : ℍ[k,a,0,b]} (hx : x ∉ Set.range (algebraMap k _)) : x - algebraMap k _ x.re ≠ 0 := fun e =>
  hx ⟨x.re, (sub_eq_zero.1 e).symm⟩
theorem commute_iff_mem_span_of_noncentral (ha : a ≠ 0) (hb : b ≠ 0) {x : ℍ[k,a,0,b]} (hx : x ∉ Set.range (algebraMap k _)) (y : ℍ[k,a,0,b]) :
    y * x = x * y ↔ ∃ c d : k, y = algebraMap k _ c + d • x := by
  constructor
  · intro h
    have e1 := congrArg QuaternionAlgebra.imI h
    have e2 := congrArg QuaternionAlgebra.imJ h
    have e3 := congrArg QuaternionAlgebra.imK h
    simp at e1 e2 e3
    have f1 : x.imJ * y.imK - x.imK * y.imJ = 0 :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hb) (by linear_combination e1)
    have f2 : x.imI * y.imK - x.imK * y.imI = 0 :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) (by linear_combination (-1 : k) * e2)
    have f3 : x.imI * y.imJ - x.imJ * y.imI = 0 :=
      mul_left_cancel₀ (two_ne_zero (α := k)) (by linear_combination (-1 : k) * e3)
    have nz : x.imI ≠ 0 ∨ x.imJ ≠ 0 ∨ x.imK ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx ⟨x.re, by ext <;> simp [hc.1, hc.2.1, hc.2.2]⟩
    rcases nz with n | n | n
    · refine ⟨y.re - y.imI / x.imI * x.re, y.imI / x.imI, ?_⟩
      ext <;> simp <;> field_simp <;> first | ring1 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3
    · refine ⟨y.re - y.imJ / x.imJ * x.re, y.imJ / x.imJ, ?_⟩
      ext <;> simp <;> field_simp <;> first | ring1 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3
    · refine ⟨y.re - y.imK / x.imK * x.re, y.imK / x.imK, ?_⟩
      ext <;> simp <;> field_simp <;> first | ring1 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3
  · rintro ⟨c, d, rfl⟩
    rw [add_mul, mul_add, Algebra.commutes, smul_mul_assoc, mul_smul_comm]
theorem conj_ex (h : Ani a b) {x x' : ℍ[k,a,0,b]} (hx : x ∉ Set.range (algebraMap k _)) (ht : x'.re = x.re)
    (hn : nq x' = nq x) : ∃ y : ℍ[k,a,0,b], y ≠ 0 ∧ x' * y = y * x := by
  have hn' : a * x'.imI ^ 2 + b * x'.imJ ^ 2 - a * b * x'.imK ^ 2 = a * x.imI ^ 2 + b * x.imJ ^ 2 - a * b * x.imK ^ 2 := by
    simp only [nq, ht] at hn; linear_combination (-1 : k) * hn
  set w := x - algebraMap k _ x.re
  set w' := x' - algebraMap k _ x.re
  by_cases hs : w' + w = 0
  · obtain ⟨z, z0, hz⟩ := anti (anisotropic_left_ne_zero h) (anisotropic_right_ne_zero h) w (by simp [w])
    refine ⟨z, z0, ?_⟩
    have e : x' = algebraMap k _ x.re - w := by rw [← sub_eq_zero, ← hs]; simp only [w']; abel
    have e2 : x = algebraMap k _ x.re + w := by simp only [w]; abel
    rw [e, sub_mul, Algebra.commutes, sub_eq_add_neg, ← hz]
    conv_rhs => rw [e2]
    rw [mul_add]
  refine ⟨w' + w, hs, ?_⟩
  ext <;> simp [w, w', ht] <;> first | ring1 | linear_combination hn' | linear_combination -hn'
theorem pd2 {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (hd : 0 < M.det.re) (ht : 0 < M.trace.re) :
    M.PosDef := by
  rw [hM.posDef_iff_eigenvalues_pos]
  have e1 : M.det.re = hM.eigenvalues 0 * hM.eigenvalues 1 := by
    rw [hM.det_eq_prod_eigenvalues, Fin.prod_univ_two]; simp
  have e2 : M.trace.re = hM.eigenvalues 0 + hM.eigenvalues 1 := by
    rw [hM.trace_eq_sum_eigenvalues, Fin.sum_univ_two]; simp
  exact Fin.forall_fin_two.2 ⟨by nlinarith, by nlinarith⟩
end HilbertGaloisRepresentation.QuaternionNorm
end
end
section
open scoped Quaternion Matrix ComplexOrder ComplexConjugate
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionNorm
variable {K : Type} [Field K] {a b : K}
def quaternionComplexMatrix (φ : K →+* ℂ) (r s t : ℂ) (x : ℍ[K,a,0,b]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![φ x.re + r * φ x.imI, s * (φ x.imJ + r * φ x.imK); t * (φ x.imJ - r * φ x.imK), φ x.re - r * φ x.imI]
theorem m2_ext {p q u v p' q' u' v' : ℂ} (h1 : p = p') (h2 : q = q') (h3 : u = u') (h4 : v = v') :
    !![p, q; u, v] = !![p', q'; u', v'] := by rw [h1, h2, h3, h4]
def arc (φ : K →+* ℂ) (r s t : ℂ) (hr : r ^ 2 = φ a) (hs : s * t = φ b) : ℍ[K,a,0,b] →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := quaternionComplexMatrix φ r s t
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [quaternionComplexMatrix]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [quaternionComplexMatrix]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [quaternionComplexMatrix] <;> ring
  map_mul' x y := by
    simp only [quaternionComplexMatrix, Matrix.mul_fin_two, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, map_add, map_sub, map_mul, map_zero, zero_mul, mul_zero, add_zero, sub_zero, map_neg]
    rw [← hr, ← hs]
    refine m2_ext ?_ ?_ ?_ ?_ <;> ring
theorem arc_apply (φ : K →+* ℂ) (r s t : ℂ) (hr : r ^ 2 = φ a) (hs : s * t = φ b) (x : ℍ[K,a,0,b]) :
    arc φ r s t hr hs x = quaternionComplexMatrix φ r s t x := rfl
theorem arc_alg (φ : K →+* ℂ) (r s t : ℂ) (hr : r ^ 2 = φ a) (hs : s * t = φ b) (c : K) :
    arc φ r s t hr hs (algebraMap K _ c) = Matrix.scalar _ (φ c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [arc_apply, quaternionComplexMatrix]
variable [StarRing K]
def dg0 (x : ℍ[K,a,0,b]) : ℍ[K,a,0,b] := ⟨star x.re, -star x.imI, -star x.imJ, -star x.imK⟩
theorem dg0_dg0 (x : ℍ[K,a,0,b]) : dg0 (dg0 x) = x := by ext <;> simp only [dg0, star_neg, star_star, neg_neg]
theorem dg0_add (x y : ℍ[K,a,0,b]) : dg0 (x + y) = dg0 x + dg0 y := by
  ext <;> simp only [dg0, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, star_add, neg_add]
theorem dg0_mul (ha : star a = a) (hb : star b = b) (x y : ℍ[K,a,0,b]) : dg0 (x * y) = dg0 y * dg0 x := by
  ext <;> simp only [dg0, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, star_add, star_sub, star_mul', star_neg, ha, hb, star_zero, mul_zero, zero_mul,
    add_zero, zero_add, sub_zero] <;> ring
theorem dg0_one : dg0 (1 : ℍ[K,a,0,b]) = 1 := by
  ext <;> simp only [dg0, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
    QuaternionAlgebra.imK_one, star_one, star_zero, neg_zero]
theorem dg0_smul (c : K) (x : ℍ[K,a,0,b]) : dg0 (c • x) = star c • dg0 x := by
  ext <;> simp only [dg0, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul, star_mul', mul_neg]
theorem dg0_alg (c : K) : dg0 (algebraMap K ℍ[K,a,0,b] c) = algebraMap K _ (star c) := by
  simp only [QuaternionAlgebra.algebraMap_eq, dg0, star_zero, neg_zero]
theorem arc_dg0 (φ : K →+* ℂ) (hφ : ∀ c, φ (star c) = conj (φ c)) (r s t : ℂ) (hr : r ^ 2 = φ a)
    (hs : s * t = φ b) (cr : conj r = -r) (cs : conj s = s) (ct : conj t = t) (e δ : K)
    (p0 : conj (φ e + r * φ δ) = φ e + r * φ δ) (p1 : conj (φ e - r * φ δ) = φ e - r * φ δ)
    (hp : t * (φ e - r * φ δ) = -(s * (φ e + r * φ δ))) (x : ℍ[K,a,0,b]) :
    arc φ r s t hr hs ⟨e, δ, 0, 0⟩ * arc φ r s t hr hs (dg0 x) = (arc φ r s t hr hs x)ᴴ * arc φ r s t hr hs ⟨e, δ, 0, 0⟩ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [arc_apply, quaternionComplexMatrix, dg0, Matrix.mul_apply, Fin.sum_univ_two, hφ, cr, cs, ct, conjTranspose_apply]
  · rw [← p0]; simp [cr]; ring
  · linear_combination (-(conj (φ x.imJ)) - r * conj (φ x.imK)) * hp
  · linear_combination (-(conj (φ x.imJ)) + r * conj (φ x.imK)) * hp
  · rw [← p1]; simp [cr]; ring
end HilbertGaloisRepresentation.QuaternionNorm
end
end
section
open scoped Quaternion Matrix ComplexOrder ComplexConjugate
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionNorm
open HilbertGaloisRepresentation.QuadraticEmbeddings (Ani unit_q central_q)
variable {K : Type} [Field K] [CharZero K] [StarRing K]
structure Gd (a b e δ : K) : Prop where
  anisotropic₂ : Ani a b
  sa : star a = a
  sb : star b = b
  se : star e = e
  sδ : star δ = -δ
  ne : (⟨e, δ, 0, 0⟩ : ℍ[K,a,0,b]) ≠ 0
variable {a b e δ : K} (G : Gd a b e δ)
abbrev quaternionDivisionRing (h : Ani a b) : DivisionRing ℍ[K,a,0,b] := DivisionRing.ofIsUnitOrEqZero fun q =>
  (em (q = 0)).elim Or.inr fun h' => Or.inl (unit_q h q h')
def bq (a b e δ : K) : ℍ[K,a,0,b] := ⟨e, δ, 0, 0⟩
def bi (a b e δ : K) : ℍ[K,a,0,b] := (nq (bq a b e δ))⁻¹ • star (bq a b e δ)
include G
theorem nq_bq_ne_zero : nq (bq a b e δ) ≠ 0 := fun h => G.ne (eq_zero_of_nq_eq_zero G.anisotropic₂ h)
theorem bq_mul_bi : bq a b e δ * bi a b e δ = 1 := by
  rw [bi, mul_smul_comm, mul_star_self', Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ (nq_bq_ne_zero G), one_smul]
theorem bi_mul_bq_eq_one : bi a b e δ * bq a b e δ = 1 := by
  rw [bi, smul_mul_assoc, star_mul_self', Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ (nq_bq_ne_zero G), one_smul]
theorem dg0_bq_eq_self : dg0 (bq a b e δ) = bq a b e δ := by
  simp only [bq, dg0, G.se, G.sδ, neg_neg, star_zero, neg_zero]
theorem dg0_bi : dg0 (bi a b e δ) = bi a b e δ := by
  have h := dg0_mul G.sa G.sb (bi a b e δ) (bq a b e δ)
  rw [bi_mul_bq_eq_one G, dg0_one, dg0_bq_eq_self G] at h
  calc dg0 (bi a b e δ) = bi a b e δ * (bq a b e δ * dg0 (bi a b e δ)) := by
        rw [← mul_assoc, bi_mul_bq_eq_one G, one_mul]
    _ = bi a b e δ := by rw [← h, mul_one]
omit G
def tw (a b e δ : K) (x : ℍ[K,a,0,b]) : ℍ[K,a,0,b] := bq a b e δ * dg0 x * bi a b e δ
include G
theorem tw_tw (x : ℍ[K,a,0,b]) : tw a b e δ (tw a b e δ x) = x := by
  simp only [tw, dg0_mul G.sa G.sb, dg0_bq_eq_self G, dg0_bi G, dg0_dg0, mul_assoc, bi_mul_bq_eq_one G, mul_one]
  rw [← mul_assoc, bq_mul_bi G, one_mul, mul_one]
theorem tw_mul (x y : ℍ[K,a,0,b]) : tw a b e δ (x * y) = tw a b e δ y * tw a b e δ x := by
  simp only [tw, dg0_mul G.sa G.sb, mul_assoc]
  rw [← mul_assoc (bi a b e δ) (bq a b e δ), bi_mul_bq_eq_one G, one_mul]
omit G in
theorem tw_add (x y : ℍ[K,a,0,b]) : tw a b e δ (x + y) = tw a b e δ x + tw a b e δ y := by
  simp only [tw, dg0_add, mul_add, add_mul]
omit G in
theorem tw_smul (c : K) (x : ℍ[K,a,0,b]) : tw a b e δ (c • x) = star c • tw a b e δ x := by
  simp only [tw, dg0_smul, mul_smul_comm, smul_mul_assoc]
theorem tw_bq_eq_self : tw a b e δ (bq a b e δ) = bq a b e δ := by
  rw [tw, dg0_bq_eq_self G, mul_assoc, bq_mul_bi G, mul_one]
abbrev twS : StarRing ℍ[K,a,0,b] where
  star := tw a b e δ
  star_involutive := tw_tw G
  star_mul := tw_mul G
  star_add := tw_add
theorem twM : @StarModule K ℍ[K,a,0,b] _ (twS G).toStar _ := @StarModule.mk K ℍ[K,a,0,b] _ (twS G).toStar _ tw_smul
theorem arc_tw {R : Type} [Ring R] [StarRing R] (ψ : ℍ[K,a,0,b] →+* R)
    (h : ∀ x, ψ (bq a b e δ) * ψ (dg0 x) = star (ψ x) * ψ (bq a b e δ)) (x : ℍ[K,a,0,b]) :
    ψ (tw a b e δ x) = star (ψ x) := by
  rw [tw, map_mul, map_mul, h, mul_assoc, ← map_mul, bq_mul_bi G, map_one, mul_one]
end HilbertGaloisRepresentation.QuaternionNorm
end
end
section
open scoped Quaternion Matrix TensorProduct
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionMatrixModel
section ring
variable {A : Type} [CommRing A]
def mq (a X Y : A) (c : Fin 4 → A) : Matrix (Fin 2) (Fin 2) A :=
  !![c 0 + c 2 * X + c 3 * a * Y, a * c 1 - c 2 * a * Y - c 3 * a * X;
    c 1 + c 2 * Y + c 3 * X, c 0 - c 2 * X - c 3 * a * Y]
theorem map_mq {A' : Type} [CommRing A'] (f : A →+* A') (a X Y : A) (c : Fin 4 → A) :
    (mq a X Y c).map f = mq (f a) (f X) (f Y) fun n => f (c n) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mq]
theorem trace_splitting_matrix (a X Y : A) (c : Fin 4 → A) : (mq a X Y c).trace = 2 * c 0 := by
  simp [mq, trace_fin_two]; ring
theorem det_splitting_matrix (a X Y : A) (c : Fin 4 → A) : (mq a X Y c).det =
    c 0 ^ 2 - a * c 1 ^ 2 - (X ^ 2 - a * Y ^ 2) * c 2 ^ 2 + a * (X ^ 2 - a * Y ^ 2) * c 3 ^ 2 := by
  simp [mq, det_fin_two]; ring
def co (a X Y h a' N' : A) (M : Matrix (Fin 2) (Fin 2) A) : Fin 4 → A :=
  ![h * (M 0 0 + M 1 1), h * (M 1 0 + a' * M 0 1),
    N' * (X * (h * (M 0 0 - M 1 1)) - a * Y * (h * (M 1 0 - a' * M 0 1))),
    N' * (X * (h * (M 1 0 - a' * M 0 1)) - Y * (h * (M 0 0 - M 1 1)))]
theorem bq {a X Y h a' N' : A} (h2 : 2 * h = 1) (ha : a * a' = 1) (hN : (X ^ 2 - a * Y ^ 2) * N' = 1) :
    ∃ b : Module.Basis (Fin 4) A (Matrix (Fin 2) (Fin 2) A), ∀ n, b n = mq a X Y (Pi.single n 1) := by
  let e : (Fin 4 → A) ≃ₗ[A] Matrix (Fin 2) (Fin 2) A :=
    { toFun := mq a X Y
      invFun := co a X Y h a' N'
      map_add' := fun c c' => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mq] <;> ring
      map_smul' := fun r c => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mq] <;> ring
      left_inv := fun c => by
        have R : c 2 * Y + c 3 * X = c 2 * Y + c 3 * X := rfl
        funext n; fin_cases n <;> simp [co, mq]
        · linear_combination c 0 * h2
        · linear_combination h * (c 1 - (c 2 * Y + c 3 * X)) * ha + c 1 * h2
        · linear_combination c 2 * hN + N' * (X * (c 2 * X + c 3 * a * Y) - a * Y * (c 2 * Y + c 3 * X)) * h2 +
            N' * a * Y * h * (c 1 - (c 2 * Y + c 3 * X)) * ha
        · linear_combination c 3 * hN + N' * (X * (c 2 * Y + c 3 * X) - Y * (c 2 * X + c 3 * a * Y)) * h2 -
            N' * X * h * (c 1 - (c 2 * Y + c 3 * X)) * ha
      right_inv := fun M => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [co, mq]
        · linear_combination h * (M 0 0 - M 1 1) * hN + M 0 0 * h2
        · linear_combination -a * h * (M 1 0 - a' * M 0 1) * hN + 2 * h * M 0 1 * ha + M 0 1 * h2
        · linear_combination h * (M 1 0 - a' * M 0 1) * hN + M 1 0 * h2
        · linear_combination -h * (M 0 0 - M 1 1) * hN + M 1 1 * h2 }
  exact ⟨Module.Basis.ofEquivFun e.symm, fun n => by simp [e]⟩
end ring
section tens
variable {K E : Type} [Field K] [Field E] [Algebra K E]
theorem bij {B M : Type} [Ring B] [Algebra K B] [AddCommGroup M] [Module E M] (bB : Module.Basis (Fin 4) K B)
    (bM : Module.Basis (Fin 4) E M) (L : E ⊗[K] B →ₗ[E] M) (h : ∀ n, L (1 ⊗ₜ bB n) = bM n) :
    Function.Bijective L := by
  have : L = ((bB.baseChange E).equiv bM (Equiv.refl _)).toLinearMap := (bB.baseChange E).ext fun n => by
    change L _ = ((bB.baseChange E).equiv bM (Equiv.refl _)) (bB.baseChange E n)
    rw [Module.Basis.equiv_apply, Module.Basis.baseChange_apply, h]; rfl
  rw [this]; exact LinearEquiv.bijective _
variable {aK bK : K} {B C : Type} [Ring B] [Algebra K B] [Ring C] [Algebra K C] [Algebra E C] [IsScalarTower K E C]
def tl (e : B ≃ₐ[K] ℍ[K,aK,0,bK]) (q : QuaternionAlgebra.Basis C aK 0 bK) : E ⊗[K] B →ₐ[E] C :=
  Algebra.TensorProduct.lift (Algebra.ofId E C) (q.liftHom.comp e.toAlgHom) fun x _ => by
    rw [Algebra.ofId_apply]; exact Algebra.commutes x _
theorem transfer_one_tmul (e : B ≃ₐ[K] ℍ[K,aK,0,bK]) (q : QuaternionAlgebra.Basis C aK 0 bK) (x : B) :
    tl (E := E) e q (1 ⊗ₜ x) = q.lift (e x) := by
  rw [tl, Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
def spl (e : B ≃ₐ[K] ℍ[K,aK,0,bK]) (q : QuaternionAlgebra.Basis C aK 0 bK) (bB : Module.Basis (Fin 4) K B)
    (bM : Module.Basis (Fin 4) E C) (h : ∀ n, q.lift (e (bB n)) = bM n) : E ⊗[K] B ≃ₐ[E] C :=
  AlgEquiv.ofBijective (tl e q) (bij bB bM (tl e q).toLinearMap fun n => (transfer_one_tmul e q _).trans (h n))
theorem spl_one (e : B ≃ₐ[K] ℍ[K,aK,0,bK]) (q : QuaternionAlgebra.Basis C aK 0 bK) (bB : Module.Basis (Fin 4) K B)
    (bM : Module.Basis (Fin 4) E C) (h : ∀ n, q.lift (e (bB n)) = bM n) (x : B) :
    spl e q bB bM h (1 ⊗ₜ x) = q.lift (e x) := transfer_one_tmul e q x
end tens
section qb
def bH {R : Type} [CommRing R] (c₁ c₂ c₃ : R) : Module.Basis (Fin 4) R ℍ[R,c₁,c₂,c₃] :=
  Module.Basis.ofEquivFun (QuaternionAlgebra.linearEquivTuple c₁ c₂ c₃)
theorem quaternion_basis_apply {R : Type} [CommRing R] (c₁ c₂ c₃ : R) (n : Fin 4) : bH c₁ c₂ c₃ n =
    ⟨(Pi.single n 1 : Fin 4 → R) 0, (Pi.single n 1 : Fin 4 → R) 1, (Pi.single n 1 : Fin 4 → R) 2,
      (Pi.single n 1 : Fin 4 → R) 3⟩ := by
  simp only [bH, Module.Basis.coe_ofEquivFun]; rfl
variable {K E : Type} [Field K] [Field E] [Algebra K E] {aK bK : K}
def matrixQuaternionBasis (X Y : E) (h : X ^ 2 - algebraMap K E aK * Y ^ 2 = algebraMap K E bK) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) E) aK 0 bK where
  i := !![0, algebraMap K E aK; 1, 0]
  j := !![X, -algebraMap K E aK * Y; Y, -X]
  k := !![algebraMap K E aK * Y, -algebraMap K E aK * X; X, -algebraMap K E aK * Y]
  i_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.smul_def (R := K) (A := E)]
  j_mul_j := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.smul_def (R := K) (A := E)]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  i_mul_j := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem qM_lift_eq_mq (X Y : E) (h : X ^ 2 - algebraMap K E aK * Y ^ 2 = algebraMap K E bK) (x : ℍ[K,aK,0,bK]) :
    (matrixQuaternionBasis X Y h).lift x = mq (algebraMap K E aK) X Y ![algebraMap K E x.re, algebraMap K E x.imI,
      algebraMap K E x.imJ, algebraMap K E x.imK] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [QuaternionAlgebra.Basis.lift, matrixQuaternionBasis, mq, Algebra.smul_def (R := K) (A := E), Matrix.algebraMap_matrix_apply] <;> ring
def qH : QuaternionAlgebra.Basis ℍ[E,algebraMap K E aK,0,algebraMap K E bK] aK 0 bK where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, 1, 0⟩
  k := ⟨0, 0, 0, 1⟩
  i_mul_i := by ext <;> simp [Algebra.smul_def (R := K) (A := E)]
  j_mul_j := by ext <;> simp [Algebra.smul_def (R := K) (A := E)]
  i_mul_j := by ext <;> simp
  j_mul_i := by ext <;> simp
theorem qH_lift (x : ℍ[K,aK,0,bK]) : (qH (E := E)).lift x = ⟨algebraMap K E x.re, algebraMap K E x.imI,
    algebraMap K E x.imJ, algebraMap K E x.imK⟩ := by
  ext <;> simp [QuaternionAlgebra.Basis.lift, qH, Algebra.smul_def (R := K) (A := E),
    Algebra.algebraMap_eq_smul_one (R := K) (A := ℍ[E,algebraMap K E aK,0,algebraMap K E bK])]
variable {B : Type} [Ring B] [Algebra K B]
def bE (e : B ≃ₐ[K] ℍ[K,aK,0,bK]) : Module.Basis (Fin 4) K B := (bH aK 0 bK).map e.symm.toLinearEquiv
theorem map_bE_eq_quaternion_basis (e : B ≃ₐ[K] ℍ[K,aK,0,bK]) (n : Fin 4) : e (bE e n) = bH aK 0 bK n := by
  simp [bE]
theorem coords_bH_eq_single {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c₁ c₂ c₃ : R) (n : Fin 4) :
    ![f (bH c₁ c₂ c₃ n).re, f (bH c₁ c₂ c₃ n).imI, f (bH c₁ c₂ c₃ n).imJ, f (bH c₁ c₂ c₃ n).imK] = Pi.single n 1 := by
  rw [quaternion_basis_apply]; funext m; fin_cases n <;> fin_cases m <;> simp
theorem spl_m [CharZero E] (e : B ≃ₐ[K] ℍ[K,aK,0,bK]) (X Y : E) (a0 : algebraMap K E aK ≠ 0)
    (b0 : algebraMap K E bK ≠ 0) (h : X ^ 2 - algebraMap K E aK * Y ^ 2 = algebraMap K E bK) :
    ∃ ψ : E ⊗[K] B ≃ₐ[E] Matrix (Fin 2) (Fin 2) E, ∀ y, ψ (1 ⊗ₜ y) = mq (algebraMap K E aK) X Y
      ![algebraMap K E (e y).re, algebraMap K E (e y).imI, algebraMap K E (e y).imJ, algebraMap K E (e y).imK] := by
  obtain ⟨bM, hM⟩ := bq (A := E) (a := algebraMap K E aK) (X := X) (Y := Y) (h := 2⁻¹)
    (a' := (algebraMap K E aK)⁻¹) (N' := (algebraMap K E bK)⁻¹) (mul_inv_cancel₀ two_ne_zero) (mul_inv_cancel₀ a0)
    (by rw [h]; exact mul_inv_cancel₀ b0)
  refine ⟨spl e (matrixQuaternionBasis X Y h) (bE e) bM fun n => ?_, fun y => ?_⟩
  · rw [map_bE_eq_quaternion_basis, qM_lift_eq_mq, hM, coords_bH_eq_single]
  · rw [spl_one, qM_lift_eq_mq]
theorem unit_m [CharZero E] (e : B ≃ₐ[K] ℍ[K,aK,0,bK])
    (h : HilbertGaloisRepresentation.QuadraticEmbeddings.Ani (algebraMap K E aK) (algebraMap K E bK)) (x : E ⊗[K] B) (x0 : x ≠ 0) : IsUnit x := by
  let ψ : E ⊗[K] B ≃ₐ[E] ℍ[E,algebraMap K E aK,0,algebraMap K E bK] :=
    spl e qH (bE e) (bH _ 0 _) fun n => by
      rw [map_bE_eq_quaternion_basis, qH_lift, quaternion_basis_apply, quaternion_basis_apply]
      fin_cases n <;> ext <;> simp
  have := HilbertGaloisRepresentation.QuadraticEmbeddings.unit_q h (ψ x) ((map_ne_zero_iff _ ψ.injective).2 x0)
  exact (MulEquiv.isUnit_map ψ.toMulEquiv).1 this
end qb

end HilbertGaloisRepresentation.QuaternionMatrixModel
end
end
section
open scoped NumberField Quaternion Matrix ComplexOrder ComplexConjugate
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionNorm
open HilbertGaloisRepresentation.A (CMQuaternionData)
open HilbertGaloisRepresentation.QuadraticEmbeddings (Ani)
variable {d : CMQuaternionData}
theorem phi_star (φ : d.K →+* ℂ) (x : d.K) : φ (star x) = conj (φ x) :=
  IsCMField.complexEmbedding_complexConj d.K φ x
theorem phi_im (φ : d.K →+* ℂ) {δ : d.K} (h : star δ = -δ) : φ δ = ((φ δ).im : ℂ) * Complex.I := by
  have e := phi_star φ δ
  rw [h, map_neg] at e
  have e1 := congrArg Complex.re e
  simp at e1
  apply Complex.ext <;> simp; linarith
theorem arch_ex (a b e : d.F) (δ : d.K)
    (G : Gd (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) δ) (φ : d.K →+* ℂ)
    (ha : reF d φ a < 0)
    (hs : reF d φ b * (φ (algebraMap d.F d.K e ^ 2 - algebraMap d.F d.K a * δ ^ 2)).re < 0) :
    ∃ ψ : ℍ[d.K,algebraMap d.F d.K a,0,algebraMap d.F d.K b] →+* Matrix (Fin 2) (Fin 2) ℂ,
      (∀ c, ψ (algebraMap d.K _ c) = Matrix.scalar _ (φ c)) ∧
      ∀ x, ψ (tw (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) δ x) = (ψ x)ᴴ := by
  set A := reF d φ a
  set E := reF d φ e
  set Bv := reF d φ b
  set D := (φ δ).im
  have hδ := phi_im φ G.sδ
  set w := Real.sqrt (-A)
  have hw : w ^ 2 = -A := Real.sq_sqrt (by linarith)
  set P0 := E - w * D
  set P1 := E + w * D
  have key : (φ (algebraMap d.F d.K e ^ 2 - algebraMap d.F d.K a * δ ^ 2)).re = P0 * P1 := by
    rw [map_sub, map_mul, map_pow, map_pow, Ch.phi_F, Ch.phi_F, hδ]
    simp only [P0, P1]
    simp [sq]; nlinarith [hw]
  rw [key] at hs
  have n0 : P0 ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have n1 : P1 ≠ 0 := fun h => by rw [h] at hs; simp at hs
  set q := -Bv * P1 / P0
  have hq : 0 ≤ q := by
    have : q = -(Bv * (P0 * P1)) / P0 ^ 2 := by simp only [q]; field_simp
    rw [this]; exact div_nonneg (by linarith) (sq_nonneg _)
  set r : ℂ := Complex.I * (w : ℂ)
  set s : ℂ := (Real.sqrt q : ℂ)
  set t : ℂ := -(Real.sqrt q : ℂ) * P0 / P1
  have hr : r ^ 2 = φ (algebraMap d.F d.K a) := by
    rw [Ch.phi_F]; simp only [r, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hw]; simp [A]
  have hst : s * t = φ (algebraMap d.F d.K b) := by
    rw [Ch.phi_F]
    have : (Real.sqrt q : ℂ) ^ 2 = q := by rw [← Complex.ofReal_pow, Real.sq_sqrt hq]
    simp only [s, t, q] at this ⊢
    rw [show (Real.sqrt (-Bv * P1 / P0) : ℂ) * (-(Real.sqrt (-Bv * P1 / P0) : ℂ) * P0 / P1) =
      -((Real.sqrt (-Bv * P1 / P0) : ℂ) ^ 2) * P0 / P1 by ring, this]
    push_cast; field_simp; rfl
  have p0 : φ (algebraMap d.F d.K e) + r * φ δ = (P0 : ℂ) := by
    rw [Ch.phi_F, hδ]; simp only [r, P0]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have p1 : φ (algebraMap d.F d.K e) - r * φ δ = (P1 : ℂ) := by
    rw [Ch.phi_F, hδ]; simp only [r, P1]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  refine ⟨arc φ r s t hr hst, arc_alg φ r s t hr hst, fun x => ?_⟩
  rw [arc_tw G (arc φ r s t hr hst), Matrix.star_eq_conjTranspose]
  intro y
  refine arc_dg0 φ (phi_star φ) r s t hr hst (by simp [r]) (by simp [s]) (by simp [t]) _ δ
    (by rw [p0]; simp) (by rw [p1]; simp) (by rw [p0, p1]; simp only [t, s]; field_simp) y
end HilbertGaloisRepresentation.QuaternionNorm
end
end
section
open scoped Quaternion Matrix
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionNorm
open HilbertGaloisRepresentation.QuadraticEmbeddings (Ani unit_q central_q)
variable {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K] (f : F →+* K) {a b : F}
def im : ℍ[F,a,0,b] →+* ℍ[K,f a,0,f b] where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp
theorem im_apply (x : ℍ[F,a,0,b]) : im f x = ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩ := rfl
theorem im_alg (c : F) : im f (algebraMap F ℍ[F,a,0,b] c) = algebraMap K ℍ[K,f a,0,f b] (f c) := by
  ext <;> simp [im_apply]
theorem nq_im_eq_map_nq (x : ℍ[F,a,0,b]) : nq (im f x) = f (nq x) := by simp [nq, im_apply]
def quaternionReducedTrace : ℍ[F,a,0,b] →ₗ[F] F where
  toFun x := 2 * x.re
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp; ring
def quaternionReducedNormHom : ℍ[F,a,0,b] →* F where
  toFun := nq
  map_one' := by simp [nq]
  map_mul' := quaternion_norm_mul
theorem cayley_quaternion_mul_trace_sub_eq_reducedNorm (x : ℍ[F,a,0,b]) : x * (algebraMap F _ (quaternionReducedTrace x) - x) = algebraMap F _ (quaternionReducedNormHom x) := by
  simp only [quaternionReducedTrace, quaternionReducedNormHom, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [QuaternionAlgebra.algebraMap_eq, QuaternionAlgebra.algebraMap_eq]
  ext <;> simp [nq] <;> ring
theorem quaternion_trace_one : quaternionReducedTrace (1 : ℍ[F,a,0,b]) = 2 := by simp [quaternionReducedTrace]
theorem dg0_im [StarRing K] (hf : ∀ c, star (f c) = f c) (x : ℍ[F,a,0,b]) :
    dg0 (im f x) = im f (algebraMap F _ (quaternionReducedTrace x) - x) := by
  simp only [quaternionReducedTrace, LinearMap.coe_mk, AddHom.coe_mk]
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp [dg0, im_apply, hf, map_ofNat] <;> ring
theorem emb_q {t n x y z : F} (h : a * x ^ 2 + b * y ^ 2 - a * b * z ^ 2 = t ^ 2 - 4 * n) :
    quaternionReducedTrace (⟨t / 2, x / 2, y / 2, z / 2⟩ : ℍ[F,a,0,b]) = t ∧ quaternionReducedNormHom (⟨t / 2, x / 2, y / 2, z / 2⟩ : ℍ[F,a,0,b]) = n := by
  simp only [quaternionReducedTrace, quaternionReducedNormHom, nq, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  constructor
  · ring
  · linear_combination (-1 : F) * h / 4
theorem disc_q (x : ℍ[F,a,0,b]) : quaternionReducedTrace x ^ 2 - 4 * quaternionReducedNormHom x = 4 * (a * x.imI ^ 2 + b * x.imJ ^ 2 - a * b * x.imK ^ 2) := by
  simp only [quaternionReducedTrace, quaternionReducedNormHom, nq, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; ring
theorem pure_zero {x : ℍ[F,a,0,b]} (hx : x ∉ Set.range (algebraMap F _)) : ¬ (x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0) :=
  fun h => hx ⟨x.re, by ext <;> simp [h.1, h.2.1, h.2.2]⟩
theorem conj_u (h : Ani a b) {x x' : ℍ[F,a,0,b]} (hx : x ∉ Set.range (algebraMap F _)) (ht : quaternionReducedTrace x' = quaternionReducedTrace x)
    (hn : quaternionReducedNormHom x' = quaternionReducedNormHom x) : ∃ y : ℍ[F,a,0,b]ˣ, x' = y * x * y⁻¹.val := by
  have ht' : x'.re = x.re := mul_left_cancel₀ (two_ne_zero (α := F)) ht
  obtain ⟨y, hy, e⟩ := conj_ex h hx ht' hn
  refine ⟨(unit_q h y hy).unit, ?_⟩
  calc x' = x' * ((unit_q h y hy).unit * ((unit_q h y hy).unit)⁻¹ : ℍ[F,a,0,b]ˣ).val := by
        rw [mul_inv_cancel, Units.val_one, mul_one]
    _ = _ := by rw [Units.val_mul, ← mul_assoc, IsUnit.unit_spec, e]
theorem not_isSquare_discr_of_anisotropic {L : Type} [Field L] [CharZero L] (g : F →+* L) (hL : Ani (g a) (g b)) {x : ℍ[F,a,0,b]}
    (hx : x ∉ Set.range (algebraMap F _)) : ¬ IsSquare (g (quaternionReducedTrace x ^ 2 - 4 * quaternionReducedNormHom x)) := by
  rintro ⟨c, hc⟩
  rw [disc_q] at hc
  have := hL ![c / 2, g x.imI, g x.imJ, g x.imK] (by
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat] at hc
    simp; linear_combination (-1 / 4 : L) * hc)
  have e1 := congrFun this 1
  have e2 := congrFun this 2
  have e3 := congrFun this 3
  simp at e1 e2 e3
  exact pure_zero hx ⟨e1, e2, e3⟩
end HilbertGaloisRepresentation.QuaternionNorm
end
end
section
open scoped NumberField Quaternion Matrix ComplexOrder ComplexConjugate
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionNorm
open HilbertGaloisRepresentation.A (CMQuaternionData)
open HilbertGaloisRepresentation.QuadraticEmbeddings (Ani)
variable {d : CMQuaternionData}
theorem star_algebraMap_totallyReal (c : d.F) : star (algebraMap d.F d.K c) = algebraMap d.F d.K c := by
  obtain ⟨φ⟩ : Nonempty (d.K →+* ℂ) := inferInstance
  apply φ.injective
  rw [phi_star, Ch.phi_F, Complex.conj_ofReal]
theorem realEmbedding_conjugate (φ : d.K →+* ℂ) (c : d.F) : reF d (ComplexEmbedding.conjugate φ) c = reF d φ c := by
  simp [reF, ComplexEmbedding.conjugate_coe_eq]
theorem re_sq_sub_mul_sq (φ : d.K →+* ℂ) (e : d.F) (δ : d.K) (a : d.F) :
    (φ (algebraMap d.F d.K e ^ 2 - algebraMap d.F d.K a * δ ^ 2)).re =
      reF d φ e ^ 2 - (φ (algebraMap d.F d.K a * δ ^ 2)).re := by
  rw [map_sub, map_pow, Ch.phi_F, Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re]
theorem sgn (s : AutomorphyLiftingStatement.Pl d.K) (φ₀ : d.K →+* ℂ) {a b e : d.F} {δ : d.K} (h : IsRamificationPair d s φ₀ a b)
    (h1 : reF d φ₀ e ^ 2 < (φ₀ (algebraMap d.F d.K a * δ ^ 2)).re)
    (h2 : ∀ φ : d.K →+* ℂ, InfinitePlace.mk φ ≠ InfinitePlace.mk φ₀ →
      0 < reF d φ e ∧ (φ (algebraMap d.F d.K a * δ ^ 2)).re < reF d φ e ^ 2) (φ : d.K →+* ℂ) :
    reF d φ b * (φ (algebraMap d.F d.K e ^ 2 - algebraMap d.F d.K a * δ ^ 2)).re < 0 := by
  rw [re_sq_sub_mul_sq]
  by_cases hp : InfinitePlace.mk φ = InfinitePlace.mk φ₀
  · rcases InfinitePlace.mk_eq_iff.1 hp with E | E
    · subst E; exact mul_neg_of_pos_of_neg h.pos (by linarith)
    · have hb : reF d φ b = reF d φ₀ b := by rw [← E, realEmbedding_conjugate]
      have he : reF d φ e = reF d φ₀ e := by rw [← E, realEmbedding_conjugate]
      have hz : (φ (algebraMap d.F d.K a * δ ^ 2)).re = (φ₀ (algebraMap d.F d.K a * δ ^ 2)).re := by
        rw [← E, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]
      rw [hb, he, hz]; exact mul_neg_of_pos_of_neg h.pos (by linarith)
  · obtain ⟨-, h3⟩ := h2 φ hp
    exact mul_neg_of_neg_of_pos (h.oth φ hp) (by linarith)
theorem exists_infinitePlace_ne (φ₀ : d.K →+* ℂ) : ∃ φ : d.K →+* ℂ, InfinitePlace.mk φ ≠ InfinitePlace.mk φ₀ := by
  by_contra hc
  push Not at hc
  have sub : ∀ w : InfinitePlace d.K, w = InfinitePlace.mk φ₀ := fun w => by
    rw [← InfinitePlace.mk_embedding w]; exact hc _
  have c1 : Fintype.card (InfinitePlace d.K) ≤ 1 :=
    Fintype.card_le_one_iff.2 fun x y => (sub x).trans (sub y).symm
  have r := InfinitePlace.card_add_two_mul_card_eq_rank d.K
  have c2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := d.K)
  have t : Module.finrank d.F d.K = 2 := d.two
  have m := Module.finrank_mul_finrank ℚ d.F d.K
  have := d.one_lt
  rw [t] at m
  omega
theorem reducedNorm_pos_of_neg (φ : d.K →+* ℂ) {a b : d.F} (ha : reF d φ a < 0) (hb : reF d φ b < 0) (x : ℍ[d.F,a,0,b])
    (hx : x ≠ 0) : 0 < reF d φ (nq x) := by
  have z0 : ∀ c : d.F, reF d φ c = 0 → c = 0 := fun c hc => by
    have := Ch.phi_F φ c
    rw [hc, Complex.ofReal_zero, map_eq_zero, map_eq_zero] at this; exact this
  have key : reF d φ (nq x) = reF d φ x.re ^ 2 - reF d φ a * reF d φ x.imI ^ 2 - reF d φ b * reF d φ x.imJ ^ 2
      + reF d φ a * reF d φ b * reF d φ x.imK ^ 2 := by
    apply Complex.ofReal_injective
    rw [← Ch.phi_F]
    simp only [nq, map_sub, map_add, map_mul, map_pow, Ch.phi_F]
    push_cast; ring
  rw [key]
  by_contra hle
  have p1 := mul_nonneg (neg_nonneg.2 ha.le) (sq_nonneg (reF d φ x.imI))
  have p2 := mul_nonneg (neg_nonneg.2 hb.le) (sq_nonneg (reF d φ x.imJ))
  have p3 := mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg (reF d φ x.imK))
  have p0 := sq_nonneg (reF d φ x.re)
  have q0 : reF d φ x.re ^ 2 = 0 := by nlinarith
  have q1 : reF d φ x.imI ^ 2 = 0 := by nlinarith
  have q2 : reF d φ x.imJ ^ 2 = 0 := by nlinarith
  have q3 : reF d φ x.imK ^ 2 = 0 := by
    have h3 : reF d φ a * reF d φ b * reF d φ x.imK ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left (mul_pos_of_neg_of_neg ha hb).ne'
  exact hx (QuaternionAlgebra.ext (z0 _ (pow_eq_zero_iff two_ne_zero |>.1 q0))
    (z0 _ (pow_eq_zero_iff two_ne_zero |>.1 q1)) (z0 _ (pow_eq_zero_iff two_ne_zero |>.1 q2))
    (z0 _ (pow_eq_zero_iff two_ne_zero |>.1 q3)))
end HilbertGaloisRepresentation.QuaternionNorm
end
end
