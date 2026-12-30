import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.ComponentAverages
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.TraceZeroMatrices

open Matrix MeasureTheory
open ModelCorollaries.Statement (Rep mat mat_inv mat_apply)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (Irr Scalar traceNormSq)
open GeneralLinearForms.Link.ST.Proj (cj unitaryConj_apply₂ T T_apply map_unitaryConjugation)

namespace Form
variable {d : ℕ}
theorem cl (U : UnitaryMatrixGroup₂ d) (X : ComplexSquareMatrix₆ d) : star U.1 * (U.1 * X) = X := by rw [← mul_assoc, U.2.1, one_mul]
theorem cr (U : UnitaryMatrixGroup₂ d) (X : ComplexSquareMatrix₆ d) : U.1 * (star U.1 * X) = X := by rw [← mul_assoc, U.2.2, one_mul]
theorem shift {U : UnitaryMatrixGroup₂ d} {B : ComplexSquareMatrix₆ d} {c : ℂ} (h : U.1ᵀ * B * U.1 = c • B) : U.1ᵀ * B = c • (B * star U.1) := by
  rw [← smul_mul_assoc, ← h, mul_assoc, U.2.2, mul_one]
theorem ne_zero (hd : 0 < d) (B : UnitaryMatrixGroup₂ d) : B.1 ≠ 0 := fun z => by
  have := NeZero.of_pos hd
  simpa [z] using B.2.1

def th (B : UnitaryMatrixGroup₂ d) : ComplexSquareMatrix₆ d →ₗ[ℂ] ComplexSquareMatrix₆ d := cj d B⁻¹ ∘ₗ (transposeLinearEquiv _ _ ℂ ℂ).1
theorem th_apply (B : UnitaryMatrixGroup₂ d) (X : ComplexSquareMatrix₆ d) : th B X = star B.1 * Xᵀ * B.1 := by simp [th, unitaryConj_apply₂]
theorem formInvolution_conj_comm {B U : UnitaryMatrixGroup₂ d} {c : ℂ} (n : ‖c‖ = 1) (h : U.1ᵀ * B.1 * U.1 = c • B.1) (X) : th B (cj d U X) = cj d U (th B X) := by
  have k : star B.1 * star U.1ᵀ = conj c • (U.1 * star B.1) := by simpa using congr(star $(shift h))
  have : star B.1 * (U.1 * X * star U.1)ᵀ * B.1 = star B.1 * (star U.1)ᵀ * Xᵀ * (U.1ᵀ * B.1) := by simp [mul_assoc]
  rw [th_apply, th_apply, unitaryConj_apply₂, unitaryConj_apply₂, this, show (star U.1)ᵀ = star U.1ᵀ from rfl, k, shift h]
  simp [smul_smul, mul_assoc, Complex.mul_conj', n]
theorem th_fix {B : UnitaryMatrixGroup₂ d} {Y : ComplexSquareMatrix₆ d} (h : Yᵀ * B.1 + B.1 * Y = 0) : th B Y = -Y ∧ Y.trace = 0 := by
  have k : th B Y = -Y := by rw [th_apply, mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, cl]
  have := congr(trace $k)
  rw [th_apply, trace_mul_cycle, B.2.2, one_mul, trace_transpose, trace_neg] at this
  exact ⟨k, by linear_combination this / 2⟩

theorem fixes {B : UnitaryMatrixGroup₂ d} (hd : 3 ≤ d) {V : Submodule ℂ (ComplexSquareMatrix₆ d →ₗ[ℂ] ComplexSquareMatrix₆ d)} (r : Module.finrank ℂ V = 3) {P} (p : P ∈ V) (o : LinearMap.id ∈ V) (t : th B ∈ V) (u : T d d ∈ V)
    {X : ComplexSquareMatrix₆ d} (ne : X ≠ 0) (x : Xᵀ * B.1 + B.1 * X = 0) (f : P X = X) {Y : ComplexSquareMatrix₆ d} (y : Yᵀ * B.1 + B.1 * Y = 0) : P Y = Y := by
  have dep : ¬LinearIndependent ℂ ![(⟨_, p⟩ : V), ⟨_, o⟩, ⟨_, t⟩, ⟨_, u⟩] := fun h => by simpa [r] using h.fintype_card_le_finrank
  obtain ⟨c, e, i, hi⟩ := Fintype.not_linearIndependent_iff.1 dep
  have E Z : c 0 • P Z + c 1 • Z + c 2 • th B Z + (c 3 * Z.trace) • (1 : ComplexSquareMatrix₆ d) = 0 := by simpa [Fin.sum_univ_four, T_apply, smul_smul] using congr(($e).1 Z)
  have s : c 0 + c 1 - c 2 = 0 := by
    have := E X
    rw [f, (th_fix x).1, (th_fix x).2] at this
    exact (smul_eq_zero_iff_left ne).1 (by rw [← this]; module)
  by_cases z : c 0 = 0
  · have h3 : c 3 = 0 := (smul_eq_zero_iff_left (ne_zero (by omega) B)).1 <| Matrix.ext fun a b => by
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := Finset.univ) (Finset.card_le_two.trans_lt (by simp; omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have := congr(B.1 * $(E (single k k 1)))
      simp only [z, th_apply, mul_add, mul_smul_comm, mul_assoc, cr] at this
      simpa [Ne.symm hk.1, Ne.symm hk.2] using congr($this a b)
    have h1 : c 1 + c 2 = 0 := by simpa [z, h3, th_apply, B.2.1] using congr($(E 1) ⟨0, by omega⟩ ⟨0, by omega⟩)
    refine absurd ?_ hi
    fin_cases i
    exacts [z, (by linear_combination (s + h1 - z) / 2 : c 1 = 0), (by linear_combination (h1 - s + z) / 2 : c 2 = 0), h3]
  · have := E Y
    rw [(th_fix y).1, (th_fix y).2, show c 2 = c 0 + c 1 by linear_combination -s] at this
    exact sub_eq_zero.1 ((smul_eq_zero_iff_right z).1 (by rw [← this]; module))

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : Rep Γ d}

theorem exists_proj {W : Submodule ℂ (ComplexSquareMatrix₆ d)} (h : ∀ x, Keeps W (ρ x)) :
    ∃ P : ComplexSquareMatrix₆ d →ₗ[ℂ] ComplexSquareMatrix₆ d, (∀ X, P X ∈ W) ∧ (∀ X ∈ W, P X = X) ∧ ∀ g X, P (cj d (ρ g) X) = cj d (ρ g) (P X) := by
  obtain ⟨P, a, b, c⟩ := ST.Proj.exists_proj (n := fun _ : Unit => d) (MonoidHom.pi fun _ => ρ.1).range (W.comap (.proj ())) (by rintro X x _ ⟨g, rfl⟩; exact h g _ x)
  exact ⟨.proj () ∘ₗ P ∘ₗ .pi fun _ => .id, fun X => a _, fun X x => congrFun (b (fun _ => X) x) (), fun g X => congrFun (c _ ⟨g, rfl⟩ fun _ => X) ()⟩

theorem exists_form (h : Irr ρ) {η : Γ → ℂ} (c : Automorphic.IsChar 1 η) (t : ∀ x, (ρ x).1.trace = conj (ρ x).1.trace * η x) :
    ∃ B : UnitaryMatrixGroup₂ d, ∀ x, (ρ x).1ᵀ * B.1 * (ρ x).1 = η x • B.1 := by
  obtain ⟨τ, e⟩ := ST.CompactGroupLaw.exists_smul ρ c.star
  obtain ⟨M, m, k⟩ := ModelCorollaries.Statement.IsIrreducible.meets (ρ := ρ) h (σ := (starRingEnd ℂ).mapMatrix.toMonoidHom.comp (mat τ))
    (fun g => by simp only [MonoidHom.comp_apply, mat_inv]; rfl) (by
      convert ModelCorollaries.Statement.mean_ne (ρ := ρ) h.1 using 5 with g
      rw [t]; simp [mat_apply, e, Matrix.trace, Finset.mul_sum, mul_comm])
  let U : UnitaryMatrixGroup₂ d := ⟨M, mem_unitaryGroup_iff.2 m⟩
  refine ⟨U⁻¹, fun x => ?_⟩
  have k : (ρ x).1 * U.1 = U.1 * (η x • (star (ρ x).1)ᵀ) := by
    convert k x using 2; ext; simp [mat_apply, e]
  have := congr((ρ x).1ᵀ * star U.1 * $k * star U.1)
  simp only [mul_assoc, cl, U.2.2, mul_one, mul_smul_comm, smul_mul_assoc] at this
  rwa [← mul_assoc, ← mul_assoc, ← transpose_mul, (ρ x).2.1, transpose_one, one_mul] at this

theorem sign (h : Irr ρ) {η : Γ → ℂ} (n : ∀ x, ‖η x‖ = 1) {B : UnitaryMatrixGroup₂ d} (b : ∀ x, (ρ x).1ᵀ * B.1 * (ρ x).1 = η x • B.1) : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ B.1ᵀ = ε • B.1 := by
  obtain ⟨ε, e⟩ := ModelCorollaries.Statement.IsIrreducible.schur (ρ := ρ) h (star B.1 * B.1ᵀ) fun g => by
    have k : (ρ g).1ᵀ = η g • (B.1 * star (ρ g).1 * star B.1) := by rw [← smul_mul_assoc, ← shift (b g), mul_assoc, B.2.2, mul_one]
    have := congr((ρ g).1 * star B.1 * $(b g)ᵀ)
    simp only [transpose_mul, transpose_transpose] at this
    simp only [k, transpose_smul, mul_assoc, mul_smul_comm, smul_mul_assoc, cl, cr] at this
    simpa only [Commute, SemiconjBy, mul_assoc, mat_apply] using smul_right_injective _ (norm_ne_zero_iff.1 ((n g).trans_ne one_ne_zero)) this
  have k : B.1ᵀ = ε • B.1 := by simpa [cr] using congr(B.1 * $e)
  have := congr($kᵀ)
  rw [transpose_transpose, transpose_smul, k, smul_smul] at this
  exact ⟨ε, mul_self_eq_one_iff.1 (smul_left_injective ℂ (ne_zero h.1 B) (this.symm.trans (one_smul ..).symm)), k⟩

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

theorem cont (X : ComplexSquareMatrix₆ d) : Continuous fun x => cj d (ρ x) X := by simp only [unitaryConj_apply₂]; fun_prop

open scoped Matrix.Norms.Elementwise in
theorem orth (h : Irr ρ) (X : ComplexSquareMatrix₆ d) (i j) : ∫ x, cj d (ρ x) X i j ∂μ = X.trace / d * (1 : ComplexSquareMatrix₆ d) i j := by
  have I := Continuous.integrable_of_hasCompactSupport (μ := μ) (f := fun x => cj d (ρ x) X) (cont X) (.of_compactSpace _)
  obtain ⟨c, e⟩ := ModelCorollaries.Statement.IsIrreducible.schur (ρ := ρ) h (∫ x, cj d (ρ x) X ∂μ) fun g => by
    have k : ∫ x, cj d (ρ g) (cj d (ρ x) X) ∂μ = cj d (ρ g) _ := (LinearMap.toContinuousLinearMap (cj d (ρ g))).integral_comp_comm I
    simp only [← Module.End.mul_apply, ← map_mul] at k
    rw [integral_mul_left_eq_self (fun x => cj d (ρ x) X), unitaryConj_apply₂] at k
    simpa only [Commute, SemiconjBy, mat_apply, mul_assoc, (ρ g).2.1, mul_one] using congr($k * (ρ g).1)
  have t : ∫ x, (cj d (ρ x) X).trace ∂μ = trace (∫ x, cj d (ρ x) X ∂μ) := (traceLinearMap _ ℂ ℂ).toContinuousLinearMap.integral_comp_comm I
  have (x : Γ) : (cj d (ρ x) X).trace = X.trace := by rw [unitaryConj_apply₂, trace_mul_cycle, (ρ x).2.1, one_mul]
  simp [this, e] at t
  refine ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm I).trans ?_
  rw [e, t, mul_div_cancel_right₀ _ (by exact_mod_cast h.1.ne')]; rfl

theorem indicator (h : Irr ρ) {η : Γ → ℂ} (n : ∀ x, ‖η x‖ = 1) {B : UnitaryMatrixGroup₂ d} (b : ∀ x, (ρ x).1ᵀ * B.1 * (ρ x).1 = η x • B.1) {ε : ℂ} (e : B.1ᵀ = ε • B.1) :
    ∫ x, (ρ (x ^ 2)).1.trace / η x ∂μ = ε := by
  have k (g) : (ρ (g ^ 2)).1.trace / η g = ∑ i, ∑ l, cj d (ρ g) (of fun j k => B.1 i k * star B.1 l j) i l := by
    have k : (ρ g).1 = (η g • (B.1 * star (ρ g).1 * star B.1))ᵀ := by rw [← smul_mul_assoc, ← shift (b g), mul_assoc, B.2.2, mul_one, transpose_transpose]
    rw [div_eq_iff (norm_ne_zero_iff.1 ((n g).trans_ne one_ne_zero)), sq, map_mul, Submonoid.coe_mul]
    nth_rw 2 [k]
    simp only [Matrix.trace, diag, mul_apply, unitaryConj_apply₂, transpose_apply, Matrix.smul_apply, of_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have I (X i l) : Integrable (fun x => cj d (ρ x) X i l) μ := ((cont X).matrix_elem i l).integrable_of_hasCompactSupport (.of_compactSpace _)
  have t : (star B.1 * B.1ᵀ).trace = ε * d := by simp [e, B.2.1]
  simp only [k]
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => I ..]
  simp only [integral_finsetSum _ fun _ _ => I .., orth μ h, one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_div]
  rw [div_eq_iff (by exact_mod_cast h.1.ne'), ← t]
  simp only [Matrix.trace, diag, mul_apply, of_apply, transpose_apply, mul_comm]
end Form

open GeneralLinearForms.Link.SatoTateGroupIdentification.Form in
theorem s_form {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (g : St_gen) (l : St_lie Γ) : St_form Γ μ := fun d ρ η h c t => by
  have n := (Automorphic.isChar_one_iff.1 c).2.1
  obtain ⟨B, b⟩ := exists_form h c t
  obtain ⟨ε, s, e⟩ := sign h n b
  refine ⟨B, ε, s, e, b, indicator μ h n b e, fun hd nf m => ?_⟩
  obtain ⟨W, st, keep, ex, -, fl, w⟩ := l d ρ h
  obtain ⟨P, mem, fix, comm⟩ := exists_proj keep
  obtain ⟨V, v, r⟩ := ST.Proj.exists_space ρ.1 ρ.1
  have r : Module.finrank ℂ V = 3 := by
    have cs := ST.continuous_traceNormSq.comp ρ.2
    simp only [sq] at m
    exact_mod_cast (ModelCorollaries.Statement.SatoTateLaw₂.integral_of_mean μ (cs.mul cs) r).symm.trans m
  obtain ⟨X, x, ns⟩ : ∃ X ∈ W, ¬Scalar X := by by_contra! k; exact nf (fl k)
  obtain ⟨a, k⟩ := Submodule.mem_span_singleton.1 (w B.1 (fun y => b y ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) X x)
  refine (g d W _ ex).2 B ε s e fun Y y => ?_
  rw [← fixes hd r (v P comm) (v _ fun _ _ => rfl) (v _ fun y => formInvolution_conj_comm (n y) (b y)) (v _ fun _ _ => map_unitaryConjugation ..) (X := X - (a / 2) • 1)
    (fun z => ns ⟨_, sub_eq_zero.1 z⟩) _ (fix _ (W.sub_mem x (W.smul_mem _ st.1))) y]
  · exact mem Y
  · simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    linear_combination (norm := module) -k

end GeneralLinearForms.Link.SatoTateGroupIdentification
