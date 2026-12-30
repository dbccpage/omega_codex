import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesGalois

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Matrix Family Polynomial

namespace Subvarieties
variable {m n K : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]

theorem intCast_aeval (φ : Matrix n n ℤ) (f : ℤ[X]) :
    (f.aeval φ).map (Int.cast : ℤ → K) = f.aeval (φ.map (Int.cast : ℤ → K)) :=
  (aeval_algHom_apply ((Algebra.ofId ℤ K).mapMatrix (m := n)) φ f).symm

theorem aeval_mulVec {R : Type} [CommRing R] [Algebra R K] {φ : Matrix n n K} {x : n → K} {z : K}
    (h : φ *ᵥ x = z • x) (f : R[X]) : f.aeval φ *ᵥ x = f.aeval z • x := by
  induction f using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add f f' hf hf' => simp [add_mulVec, hf, hf', add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval z), aeval_X, aeval_X, ← mulVec_mulVec, h,
      mulVec_smul, ih, smul_comm, mul_smul]

theorem intCast_aeval_mulVec {φ : Matrix n n ℤ} {x : n → K} {z : K} (h : φ.map Int.cast *ᵥ x = z • x)
    (f : ℤ[X]) : (f.aeval φ).map Int.cast *ᵥ x = f.aeval z • x := by
  rw [intCast_aeval]
  convert aeval_mulVec h f

theorem mul_aeval {i : Matrix m n K} {u : Matrix n n K} {φ : Matrix m m K} (h : i * u = φ * i) (f : K[X]) :
    i * f.aeval u = f.aeval φ * i := by
  induction f using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add f f' hf hf' => simp [Matrix.mul_add, Matrix.add_mul, hf, hf']
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval φ), aeval_X, aeval_X, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc]

structure IsKernel (φ : Matrix m m ℤ) (f : ℤ[X]) (i : Matrix m n ℤ) (q : Matrix n m ℤ) (c : ℤ) : Prop where
  ne_zero : c ≠ 0
  zero : f.aeval φ * i = 0
  left : q * i = c • 1
  right : ∃ r, i * q + r * f.aeval φ = c • 1

namespace IsKernel
variable {φ : Matrix m m ℤ} {f : ℤ[X]} {i : Matrix m n ℤ} {q : Matrix n m ℤ} {c : ℤ}
  (H : IsKernel φ f i q c) {z : K} {x : m → K}
include H

theorem injective : i.mulVec.Injective := fun x y h => (smul_right_inj H.ne_zero).1 <| by
  simpa only [mulVec_mulVec, H.left, smul_mulVec, one_mulVec] using congr(q *ᵥ $h)

theorem restrict : i * (q * φ * i) = c • φ * i := by
  obtain ⟨r, hr⟩ := H.right
  have comm : Commute (f.aeval φ) φ := by simpa using (Commute.all f X).map (aeval φ)
  have : f.aeval φ * (φ * i) = 0 := by
    rw [← Matrix.mul_assoc, comm.eq, Matrix.mul_assoc, H.zero, Matrix.mul_zero]
  simpa only [Matrix.add_mul, Matrix.mul_assoc, this, Matrix.mul_zero, add_zero, Matrix.smul_mul,
    Matrix.one_mul] using congr($hr * (φ * i))

theorem mulVec_mulVec_eq (hz : f.aeval z = 0) (hx : φ.map Int.cast *ᵥ x = z • x) :
    i.map Int.cast *ᵥ q.map Int.cast *ᵥ x = (c : K) • x := by
  obtain ⟨r, hr⟩ := H.right
  have := congr(($hr).map Int.cast *ᵥ x)
  rw [Matrix.map_add _ Int.cast_add, add_mulVec, intCast_mul, intCast_mul, intCast_smul,
    ← mulVec_mulVec, ← mulVec_mulVec, intCast_aeval_mulVec hx, hz] at this
  simpa [smul_mulVec] using this

variable [CharZero K]

theorem exists_eigenvector_iff (hz : f.aeval z = 0) {y : n → K} :
    (∃ x, φ.map Int.cast *ᵥ x = z • x ∧ q.map Int.cast *ᵥ x = y) ↔
      (q * φ * i).map Int.cast *ᵥ y = (c * z) • y := by
  have hc : (c : K) ≠ 0 := Int.cast_ne_zero.2 H.ne_zero
  refine ⟨?_, fun hy => ⟨(c : K)⁻¹ • i.map Int.cast *ᵥ y, ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [intCast_mul, ← mulVec_mulVec, H.mulVec_mulVec_eq hz hx, mulVec_smul, hx, mul_smul]
  · have := congr(i.map Int.cast *ᵥ $hy)
    rw [mulVec_mulVec, ← intCast_mul, H.restrict, intCast_mul, intCast_smul, ← mulVec_mulVec,
      smul_mulVec, mulVec_smul, mul_smul, smul_right_inj hc] at this
    rw [mulVec_smul, this, smul_comm]
  · rw [mulVec_smul, mulVec_mulVec, ← intCast_mul, H.left, intCast_smul]
    simp [smul_mulVec, hc]

omit H in
theorem irreducible [Nonempty n] (H : IsKernel φ (minpoly ℤ z) i q c) (hz : IsIntegral ℤ z) :
    Irreducible (minpoly ℚ ((q * φ * i).map (Int.cast : ℤ → ℚ))) := by
  have int : IsIntegral ℚ ((c : ℚ) • z) := hz.tower_top.smul _
  suffices (minpoly ℚ ((c : ℚ) • z)).aeval ((q * φ * i).map (Int.cast : ℤ → ℚ)) = 0 from
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible int) this (minpoly.monic int) ▸
      minpoly.irreducible int
  obtain ⟨Q, hQ⟩ : minpoly ℚ z ∣ (minpoly ℚ ((c : ℚ) • z)).comp ((c : ℚ) • X) :=
    minpoly.dvd _ _ (by simp [aeval_comp])
  replace hQ := congr(aeval (φ.map (Int.cast : ℤ → ℚ)) ($hQ) * i.map (Int.cast : ℤ → ℚ))
  have restrict := congr(($H.restrict).map (Int.cast : ℤ → ℚ))
  rw [intCast_mul i, intCast_mul (c • φ), intCast_smul] at restrict
  rw [aeval_comp, map_smul, aeval_X, ← mul_aeval restrict, mul_comm _ Q, map_mul,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, aeval_map_algebraMap, ← intCast_aeval,
    Matrix.mul_assoc (aeval _ Q), ← intCast_mul, H.zero] at hQ
  replace hQ := congr(q.map (Int.cast : ℤ → ℚ) * $hQ)
  rw [← Matrix.mul_assoc, ← intCast_mul, H.left, intCast_smul] at hQ
  simpa [H.ne_zero] using hQ

end IsKernel

theorem aeval_mul_eq_zero [CharZero K] {k N : ℕ} (hk : 0 < k) (hN : 0 < N) {z : K} {ζ : ℂ} {f : ℤ[X]}
    (hz : IsPrimitiveRoot (z / N) k) (hζ : IsPrimitiveRoot ζ k) (h : f.aeval z = 0) :
    f.aeval (N * ζ) = 0 := by
  have : minpoly ℤ (z / N) ∣ f.comp ((N : ℤ[X]) * X) := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hk)
    (by simp [aeval_comp, mul_div_cancel₀, hN.ne', h])
  rw [← cyclotomic_eq_minpoly hz hk, cyclotomic_eq_minpoly hζ hk] at this
  simpa [aeval_comp] using aeval_eq_zero_of_dvd_aeval_eq_zero this (minpoly.aeval ℤ ζ)

end Subvarieties
open Subvarieties

variable {p : ℕ} [Fact p.Prime]

theorem eigenspacesAreParts (hp : p ≠ 2) : EigenspacesAreParts p := by
  intro k _ κ S V _ _ _ R _ A
  let _ := Ring.toIntAlgebra (PadicAlgCl p)
  have hΩ := A.isPeriodMatrix
  have eigen (v) := (A.mem_range _).1 ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have int : IsIntegral ℤ A.eigenvalue := ⟨_, A.φ.charpoly_monic, show aeval _ _ = _ by
    simpa [aeval_self_charpoly, map_eq_zero_iff _ A.injective, hv] using
      (intCast_aeval_mulVec (eigen v) A.φ.charpoly).symm⟩
  have root := minpoly.aeval ℤ A.eigenvalue
  obtain ⟨h, τ, i, q, r, c, hτ, hi, hq, hc, zero, left, right⟩ :=
    exists_kernel hΩ hΩ (isHom_aeval hΩ A.isHom (minpoly ℤ A.eigenvalue))
  have H : IsKernel A.φ _ i q c := ⟨hc.ne', zero, left, r, right⟩
  let incl := (q.map Int.cast).mulVecLin ∘ₗ A.incl
  have inj : Function.Injective incl := fun v w e => A.injective <| by
    rw [← smul_right_inj (Int.cast_ne_zero (α := PadicAlgCl p).2 hc.ne'),
      ← H.mulVec_mulVec_eq root (eigen v), ← H.mulVec_mulVec_eq root (eigen w)]
    exact congrArg _ e
  have := (Function.ne_iff.1 (inj.ne hv)).nonempty
  refine ⟨⟨⟨h, τ, hτ, A.isDefinedOver.of_isHom hΩ hτ hi H.injective, q * A.φ * i,
    isHom_mul (isHom_mul hq A.isHom) hi, c * A.eigenvalue, incl, inj, fun y => ?_, ?_⟩,
    H.irreducible int⟩, ?_⟩
  · rw [← H.exists_eigenvector_iff root]
    simp [← A.mem_range, incl]
  · filter_upwards [A.equivariant, eventually_of_ringEquiv κ
      ((eventually_isConjugate τ).and (eventually_isConjugate A.Ω))] with σ hσ near σ' hσ'
    obtain ⟨γ, hγ, hR⟩ := hσ σ' hσ'
    obtain ⟨fixτ, fixΩ⟩ := near σ' hσ'
    obtain ⟨γ', hγ'⟩ := Varieties.exists_isTateMatrix p hτ hτ fixτ
    have natural := (Varieties.isConjugateHom_self hΩ hτ fixΩ fixτ hq).tate hp hτ hτ hγ hγ'
    refine ⟨γ', hγ', fun v => ?_⟩
    have := congr(extend ($natural) *ᵥ A.incl v)
    simp only [extend, Matrix.map_mul, Matrix.map_map, Function.comp_def, map_intCast,
      ← mulVec_mulVec] at this
    exact (congrArg _ (hR v)).trans this.symm
  · rintro ⟨a, N, ha, hN, primitive, lie⟩
    lift c to ℕ using hc.le
    rw [Int.natCast_pos] at hc
    refine ⟨a, c * N, ha, mul_pos hc hN, by simpa [mul_div_mul_left, hc.ne'], fun ζ hζ => ?_⟩
    obtain ⟨x, hx, hx₀⟩ := lie ζ hζ
    have root := aeval_mul_eq_zero (NeZero.pos _) hN primitive hζ root
    refine ⟨q.map Int.cast *ᵥ x, ?_, fun (h₀ : periods τ *ᵥ _ = 0) => ?_⟩
    · simpa [mul_assoc] using (H.exists_eigenvector_iff root).1 ⟨x, hx, rfl⟩
    obtain ⟨B, hB⟩ := hi
    have := congr($hB *ᵥ q.map Int.cast *ᵥ x)
    rw [← mulVec_mulVec, ← mulVec_mulVec, H.mulVec_mulVec_eq root hx, h₀] at this
    simp [mulVec_smul, hc.ne', hx₀] at this

end MainClauses.AnabelianReciprocity.ProP.Motives
