import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.ChebyshevPolynomial
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.UnitaryCharacters

open MeasureTheory Matrix Polynomial.Chebyshev
open QuaternionForms (spinChar haarOn)
open GaussianFoundations.Lie (S3)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Pow
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Cuspidal

theorem mean_int {G H : Type} [Group G] [MeasurableSpace H] (μ : Measure H) [IsProbabilityMeasure μ] (i : H → G) {φ : G → ℂ} {r I : ℂ} (h : Mean φ r)
    (k : ∀ g, Integrable (fun x => φ (i x * g)) μ ∧ ∫ x, φ (i x * g) ∂μ = I) : I = r := by
  obtain ⟨ι, s, c, g, a, b⟩ := h
  have : ∫ x, ∑ j ∈ s, c j * φ (i x * g j) ∂μ = r := by simp [fun x => show ∑ j ∈ s, c j * φ (i x * g j) = r by simpa using b (i x) 1]
  rw [← this, integral_finsetSum _ fun j _ => (k _).1.const_mul _]
  simp only [integral_const_mul, (k _).2, ← Finset.sum_mul, a, one_mul]

theorem spin_schur {d m : ℕ} (τ : Param S3 d) (h : ∀ c, trc τ c = spinChar m c) : Schur τ := by
  have : IsClosed ((⊤ : Subgroup S3) : Set S3) := isClosed_univ
  have c := (isChar_traceCharacter τ).continuous
  refine (UnitaryCharacterTheory.irred_schur τ).1 ⟨effective_traceCharacter τ, ?_⟩
  have M := UnitaryCharacterTheory.mean_mul_star_ip (effective_traceCharacter τ) (effective_traceCharacter τ)
  rwa [← mean_int (haarOn ⊤) id (I := 1) M fun g => ⟨QuaternionForms.integrable_haarOn ((c.mul c.star).comp (continuous_id.mul continuous_const)), ?_⟩] at M
  refine (QuaternionForms.integral_haarOn_mul_right (Subgroup.mem_top g) (trc τ * star (trc τ))).trans ?_
  simp [h, ← Complex.ofReal_mul, integral_complex_ofReal, QuaternionForms.integral_spinChar_mul]

theorem mean_zero {Z : GaussianFoundations.Flow} {d : ℕ} (σ : Rep Z d) (h : Schur σ) (s : ∀ t, σ (Z.real t) = 1) (n : d ≠ 1) : ∫ g : Z.ker, trc σ g ∂GaussianFoundations.Zeros.haar Z = 0 := by
  have c := (isChar_traceCharacter σ).continuous
  have z : UnitaryCharacterTheory.ip (trc σ) 1 = 0 := by_contra fun z => n <| by
    have := (isChar_traceCharacter σ).map_one
    rw [UnitaryCharacterTheory.eq_of_innerProduct_ne_zero ((UnitaryCharacterTheory.irred_schur σ).2 h) ⟨eff_one, by rw [star_one, mul_one]; exact SteinbergRankThree.Full.Input.mean_const 1⟩ z] at this
    exact Nat.cast_eq_one.1 this.symm
  have M := UnitaryCharacterTheory.mean_mul_star_ip (effective_traceCharacter σ) eff_one
  rw [z, star_one, mul_one, Nat.cast_zero] at M
  refine mean_int (GaussianFoundations.Zeros.haar Z) Subtype.val M fun g => ⟨Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _), ?_⟩
  rw [← integral_mul_left_eq_self (fun g : Z.ker => trc σ g) ⟨g * Z.real (-Z.pos g), Z.mem_ker.2 (by rw [Z.pos_mul, Z.pos_real, add_neg_cancel])⟩]
  simp only [(isChar_traceCharacter σ).comm _ g]
  simp [trc, s]

theorem roots_two (A : Matrix (Fin 2) (Fin 2) ℂ) : ∃ x y, A.charpoly.roots = {x, y} ∧ A.trace = x + y ∧ A.det = x * y := by
  obtain ⟨x, y, e⟩ := Multiset.card_eq_two.1 ((IsAlgClosed.card_roots_eq_natDegree (p := A.charpoly)).trans (by simp))
  exact ⟨x, y, e, by simp [trace_eq_sum_roots_charpoly, e], by simp [det_eq_prod_roots_charpoly, e]⟩

theorem exists_sym (m : ℕ) : ∃ T : Param (unitaryGroup (Fin 2) ℂ) (m + 1), (∀ u, (T u).1.charpoly.roots = sym m u.1.charpoly.roots) ∧
    (∀ u, u.1.det = 1 → trc T u = (S ℂ m).eval u.1.trace) ∧ ∃ q : S3 →ₜ* unitaryGroup (Fin 2) ℂ, (∀ c, (q c).1.det = 1) ∧ Schur (T.comp q) := by
  obtain ⟨d, T, h⟩ := UnitaryCharacterTheory.functor (ContinuousMonoidHom.id (unitaryGroup (Fin 2) ℂ)) (LanglandsGroupTheory.Forms.isFunctor_symmetric m)
  replace h : ∀ u, (T u).1.charpoly.roots = sym m u.1.charpoly.roots := h
  obtain rfl : d = m + 1 := by
    obtain ⟨x, y, e, -⟩ := roots_two (1 : unitaryGroup (Fin 2) ℂ).1
    have := congrArg Multiset.card (h 1)
    rw [IsAlgClosed.card_roots_eq_natDegree, e, Symm.pair_range] at this
    simpa using this
  have k (u) (n : u.1.det = 1) : trc T u = (S ℂ m).eval u.1.trace := by
    obtain ⟨x, y, e, a, b⟩ := roots_two u.1
    rw [trc, trace_eq_sum_roots_charpoly, h, e, a, Cheb.pair (b.symm.trans n), Symm.pair_range]; rfl
  let q : S3 →ₜ* unitaryGroup (Fin 2) ℂ := ⟨(Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup).comp S3.equivSU2.toMonoidHom,
    (continuous_subtype_val.comp S3.equivSU2.continuous).subtype_mk _⟩
  have n (c) : (q c).1.det = 1 := (S3.equivSU2 c).2.2
  refine ⟨T, h, k, q, n, spin_schur (m := m) _ fun c => (k _ (n c)).trans ?_⟩
  have : (q c).1.trace = 1 * spinChar 1 c := by
    change (GaussianFoundations.Lie.pauli c.1).trace = _
    apply Complex.ext <;> simp [GaussianFoundations.Lie.pauli, spinChar, two_mul]
  rw [this, Cheb.spin (one_pow 2), one_pow, one_mul]

end GeneralLinearForms.ClassicalNewforms.Pow
