import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.ChartSurjective
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.StabiliserChart.RationalCurve

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section lmC51W1

open Polynomial

variable {J : Type} [Fintype J] [DecidableEq J]

theorem complex_values_mem_baseChange_of_rat_values_mem {I : Type} [Fintype I] [DecidableEq I] {W : Submodule ℚ (I → ℚ)} (E : I → ℚ[X])
    (h : ∀ t : ℚ, (fun i => (E i).eval t) ∈ W) (t : ℂ) :
    (fun i => aeval t (E i)) ∈ bc ℂ W := by
  have hk : ∀ k, (fun i => (E i).coeff k) ∈ W := by
    intro k
    have h0 : W.mkQ (fun i => (E i).coeff k) = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_
      let ψ : (I → ℚ) →ₗ[ℚ] ℚ := φ ∘ₗ W.mkQ
      have hψ : ∀ v ∈ W, ψ v = 0 := fun v hv => by
        simp [ψ, (Submodule.Quotient.mk_eq_zero W).2 hv]
      let e : I → ℚ := fun i => ψ (fun j => if i = j then 1 else 0)
      have hrep : ∀ v : I → ℚ, ψ v = ∑ i, v i * e i := fun v => by
        rw [LinearMap.pi_apply_eq_sum_univ ψ v]
        rfl
      let p : ℚ[X] := ∑ i, C (e i) * E i
      have hp : p = 0 := by
        refine Polynomial.funext fun r => ?_
        have : p.eval r = ψ (fun i => (E i).eval r) := by
          rw [hrep]
          simp only [p, eval_finset_sum, eval_mul, eval_C]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [this, hψ _ (h r), eval_zero]
      have : p.coeff k = ψ (fun i => (E i).coeff k) := by
        rw [hrep]
        simp only [p, finset_sum_coeff, coeff_C_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      show ψ _ = 0
      rw [← this, hp, coeff_zero]
    exact (Submodule.Quotient.mk_eq_zero W).1 h0
  let N := (∑ i, (E i).natDegree) + 1
  have hN : ∀ i, (E i).natDegree < N := fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j => (E j).natDegree)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  have heq : (fun i => aeval t (E i))
      = ∑ k ∈ Finset.range N, t ^ k • (fun i => algebraMap ℚ ℂ ((E i).coeff k)) := by
    funext i
    rw [aeval_eq_sum_range' (hN i), Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
    ring
  rw [heq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (algebraMap_mem_baseChange_iff.2 (hk k))

end lmC51W1

section lmC51W1b

open Polynomial

variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def rationalCurvePoint {m : ℕ} (P : Matrix (Fin m) (Fin m) ℚ[X]) (q : ℚ[X]) (t : ℂ) :
    Mat ℂ m :=
  (aeval t q)⁻¹ • P.map (fun p => aeval t p)

theorem mapMatrix_transpose_mul_form_mul_sub_diagonal {K : Type} [CommRing K] (f : ℚ[X] →+* K)
    (P : Matrix (Fin (g + g)) (Fin (g + g)) ℚ[X]) (q : ℚ[X]) :
    f.mapMatrix (Pᵀ * StandardAlternatingMatrix₂ ℚ[X] g * P - Matrix.diagonal (fun _ => q ^ 2) * StandardAlternatingMatrix₂ ℚ[X] g)
      = (P.map f)ᵀ * StandardAlternatingMatrix₂ K g * P.map f - (f q) ^ 2 • StandardAlternatingMatrix₂ K g := by
  rw [map_sub, map_mul, map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.transpose_map, symplecticForm_map,
    Matrix.diagonal_map (map_zero f), Matrix.smul_eq_diagonal_mul]
  simp only [map_pow]

theorem isSymplectic_rationalCurvePoint {X : Mat ℚ (g + g)} {P : Matrix (Fin (g + g)) (Fin (g + g)) ℚ[X]}
    {q : ℚ[X]} {c : ℚ} (hC : IsCurve X P q c) (hX : IsInSymplecticLieAlgebra X) {t : ℂ} (ht : aeval t q ≠ 0) :
    IsSymplecticMatrix (rationalCurvePoint P q t) := by
  obtain ⟨-, -, -, hJ⟩ := hC
  have hE : ∀ r : ℚ, (P.map (eval r))ᵀ * StandardAlternatingMatrix₂ ℚ g * P.map (eval r) = (q.eval r) ^ 2 • StandardAlternatingMatrix₂ ℚ g := by
    intro r
    have hw : der X (fun i : Fin 2 → Fin (g + g) => StandardAlternatingMatrix₂ ℚ g (i 0) (i 1)) = 0 := by
      have hX' : Xᵀ * StandardAlternatingMatrix₂ ℚ g + StandardAlternatingMatrix₂ ℚ g * X = 0 := hX
      rw [der_two, hX']
      rfl
    have h1 := (hJ (Fin 2)).1 _ hw r
    rw [ev_two] at h1
    ext a b
    have h2 := congrFun h1 ![a, b]
    simpa using h2
  let M := Pᵀ * StandardAlternatingMatrix₂ ℚ[X] g * P - Matrix.diagonal (fun _ => q ^ 2) * StandardAlternatingMatrix₂ ℚ[X] g
  have hM : M = 0 := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.zero_apply]
    refine Polynomial.funext (R := ℚ) fun r => ?_
    have h1 := congrFun (congrFun (mapMatrix_transpose_mul_form_mul_sub_diagonal (evalRingHom r) P q) a) b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply] at h1
    simp only [coe_evalRingHom] at h1
    rw [eval_zero, h1, hE r, Matrix.smul_eq_diagonal_mul, sub_self, Matrix.zero_apply]
  have h2 := mapMatrix_transpose_mul_form_mul_sub_diagonal (aeval t).toRingHom P q
  have hM' : Pᵀ * StandardAlternatingMatrix₂ ℚ[X] g * P - Matrix.diagonal (fun _ => q ^ 2) * StandardAlternatingMatrix₂ ℚ[X] g = 0 := hM
  rw [hM', map_zero] at h2
  have h3 : (P.map fun p => aeval t p)ᵀ * StandardAlternatingMatrix₂ ℂ g * P.map (fun p => aeval t p)
      = (aeval t q) ^ 2 • StandardAlternatingMatrix₂ ℂ g := by
    have h4 := (sub_eq_zero.1 h2.symm)
    exact h4
  show (rationalCurvePoint P q t)ᵀ * StandardAlternatingMatrix₂ ℂ g * rationalCurvePoint P q t = StandardAlternatingMatrix₂ ℂ g
  unfold rationalCurvePoint
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h3, smul_smul]
  rw [show (aeval t q)⁻¹ * (aeval t q)⁻¹ * aeval t q ^ 2 = 1 by field_simp, one_smul]

theorem rationalCurvePoint_mem_stabG {X : Mat ℚ (g + g)} {P : Matrix (Fin (g + g)) (Fin (g + g)) ℚ[X]}
    {q : ℚ[X]} {c : ℚ} (hC : IsCurve X P q c) {W : Submodule ℚ (Ten ℚ J (g + g))}
    (hX : X ∈ stabL W) {t : ℂ} (ht : aeval t q ≠ 0) : rationalCurvePoint P q t ∈ stabG (bc ℂ W) := by
  refine ⟨isSymplectic_rationalCurvePoint hC hX.1 ht, fun v hv => ?_⟩
  obtain ⟨-, -, -, hJ⟩ := hC
  obtain ⟨L, hL⟩ := exists_evLin (J := J) (P.map fun p => aeval t p)
  have hle : bc ℂ W ≤ (bc ℂ W).comap L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    show L _ ∈ bc ℂ W
    rw [hL]
    have h1 := ev_map (aeval t).toRingHom (fun i => C (w i)) P
    have e1 : P.map (aeval t).toRingHom = P.map (fun p => aeval t p) := rfl
    have e2 : (fun i => (aeval t).toRingHom (C (w i))) = fun i => algebraMap ℚ ℂ (w i) :=
      funext fun i => aeval_C t (w i)
    rw [e1, e2] at h1
    rw [← h1]
    refine complex_values_mem_baseChange_of_rat_values_mem (fun I => ev (fun i => C (w i)) P I) (fun r => ?_) t
    have h3 := ev_map (evalRingHom r) (fun i => C (w i)) P
    simp only [coe_evalRingHom, eval_C] at h3
    rw [h3]
    exact (hJ J).2 W hX.2 w hw r
  unfold rationalCurvePoint
  rw [ev_smul_right, ← hL]
  exact Submodule.smul_mem _ _ (hle hv)

end lmC51W1b

end MumfordTateTateForms
