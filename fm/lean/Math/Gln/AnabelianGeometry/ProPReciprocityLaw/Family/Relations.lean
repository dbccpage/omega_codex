import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix MvPolynomial

namespace Series
open Complex UnitAddTorus

variable {d : Type} [Fintype d]

def exponentialCharacter₆ (T : d → ℤ) (W : d → ℂ) : ℂ := exp (∑ j, 2 * Real.pi * I * T j * W j)

theorem fourierCoeff_eq_zero_of_hasSum {c : (d → ℤ) → ℂ} {W : d → ℂ}
    (h : ∀ x : d → ℝ, HasSum (fun T => c T * exponentialCharacter₆ T fun j => W j + x j) 0) (T) : c T = 0 := by
  classical
  obtain ⟨f, hf⟩ : Summable fun T => (c T * exponentialCharacter₆ T W) • mFourier T :=
    .of_norm (by simpa [norm_smul, mFourier_norm] using (h 0).summable.norm)
  obtain rfl : f = 0 := by
    ext y
    choose x hx using fun j => QuotientAddGroup.mk_surjective (y j)
    refine (ContinuousMap.hasSum_apply hf y).unique ((h x).congr_fun fun T => ?_)
    simp only [ContinuousMap.smul_apply, mFourier, ContinuousMap.coe_mk, ← hx, fourier_coe_apply]
    simp [exponentialCharacter₆, exp_sum, mul_add, exp_add, Finset.prod_mul_distrib, mul_assoc]
  obtain ⟨L, hL⟩ : ∃ L : C(UnitAddTorus d, ℂ) →L[ℂ] MeasureTheory.Lp ℂ 2 _,
      ∀ T : d → ℤ, mFourierLp 2 T = L (mFourier T) := ⟨_, fun _ => rfl⟩
  have := ((innerSL ℂ (mFourierLp 2 T)).comp L).hasSum hf
  simp only [map_smul, map_zero, ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← hL,
    orthonormal_iff_ite.1 orthonormal_mFourier] at this
  simpa [exponentialCharacter₆] using this.tsum_eq

def HasExpansion (U : Set (d → ℂ)) (f : (d → ℂ) → ℂ) : Prop :=
  ∃ c : (d → ℤ) → ℤ, ∀ W ∈ U, HasSum (fun T => c T * exponentialCharacter₆ T W) (f W)

variable {U : Set (d → ℂ)} {f f' : (d → ℂ) → ℂ}

theorem hasExpansion_of_hasSum {ι : Type} (c : ι → ℤ) (T : ι → d → ℤ)
    (h : ∀ W ∈ U, HasSum (fun i => c i * exponentialCharacter₆ (T i) W) (f W)) : HasExpansion U f := by
  have (t : d → ℤ) : ∃ m : ℤ, (m : ℂ) = ∑' i : T ⁻¹' {t}, (c i : ℂ) :=
    tsum_mem (s := (Int.castAddHom ℂ).range) Complex.isClosed_range_intCast fun i => ⟨_, rfl⟩
  choose m hm using this
  refine ⟨m, fun W hW => ((h W hW).tsum_fiberwise T).congr_fun fun t => ?_⟩
  rw [hm, ← tsum_mul_right]
  exact tsum_congr fun i => by rw [show T i = t from i.2]

theorem hasExpansion_intCast (m : ℤ) : HasExpansion U fun _ => m :=
  hasExpansion_of_hasSum (fun _ : Unit => m) 0 (by simp [exponentialCharacter₆])

theorem HasExpansion.add : HasExpansion U f → HasExpansion U f' → HasExpansion U fun W => f W + f' W
  | ⟨c, h⟩, ⟨c', h'⟩ => ⟨c + c', fun W hW => by simpa [add_mul] using (h W hW).add (h' W hW)⟩

theorem HasExpansion.mul : HasExpansion U f → HasExpansion U f' → HasExpansion U fun W => f W * f' W := by
  rintro ⟨c, h⟩ ⟨c', h'⟩
  refine hasExpansion_of_hasSum (fun T : _ × _ => c T.1 * c' T.2) (fun T => T.1 + T.2) fun W hW => ?_
  have := summable_mul_of_summable_norm (h W hW).summable.norm (h' W hW).summable.norm
  refine ((h W hW).mul (h' W hW) this).congr_fun fun T => ?_
  simp [exponentialCharacter₆, mul_add, add_mul, Finset.sum_add_distrib, exp_add]
  ring

variable {g n : ℕ}

def symmetrise (n : ℕ) (W : Fin g × Fin g → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  of fun i j => n * (W (i, j) + W (j, i))

theorem thetaTerm_symmetrise (hn : n ≠ 0) (W) (m : Fin g → ℤ) :
    thetaTerm n (symmetrise n W) 0 m = exponentialCharacter₆ (fun j => m j.1 * m j.2) W := by
  rw [thetaTerm, exponentialCharacter₆, dotProduct_zero, mul_zero, add_zero]
  congr 1
  simp only [symmetrise, dotProduct, mulVec, of_apply, mul_add, add_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => m i * (n * W (j, i) * m j))]
  simp only [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp
  ring

theorem hasExpansion_aeval (hn : n ≠ 0) (c : ℤ) (P : MvPolynomial (Level g n) ℤ) :
    HasExpansion {W | IsPeriodMatrix (symmetrise n W)}
      fun W => aeval ((c : ℂ) • thetaSeries n (symmetrise n W) 0) P := by
  induction P using MvPolynomial.induction_on with
  | C m => simpa using hasExpansion_intCast m
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P a hP =>
    simp only [map_mul, aeval_X, Pi.smul_apply, smul_eq_mul]
    refine hP.mul ((hasExpansion_intCast c).mul (hasExpansion_of_hasSum
      (fun m => if toLevel n m = a then 1 else 0) (fun m j => m j.1 * m j.2) fun W hW => ?_))
    simpa [thetaTerm_symmetrise hn] using hasSum_thetaSeries hn hW 0 a

theorem mem_nullIdeal_of_linearIndependent {ι : Type} [Fintype ι] (hn : n ≠ 0) {b : ι → ℂ}
    (hb : LinearIndependent ℤ b) {P : ι → MvPolynomial (Level g n) ℤ}
    (h : ∀ Ω (c : ℂ), IsPeriodMatrix Ω → ∑ i, b i * aeval (c • thetaSeries n Ω 0) (P i) = 0) (i) :
    P i ∈ nullIdeal g n := by
  refine mem_nullIdeal.2 fun Ω c hΩ => ?_
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℂ, ∀ c : ℂ, aeval (c • thetaSeries n Ω 0) (P i) = Q.eval c := by
    refine ⟨aeval (fun a => .X * .C (thetaSeries n Ω 0 a)) (P i), fun c => ?_⟩
    induction P i using MvPolynomial.induction_on <;> simp [*, -Polynomial.X_mul_C]
  suffices Q = 0 by rw [hQ, this, Polynomial.eval_zero]
  refine Q.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem Int.cast_injective
    fun c => (hQ c).symm.trans ?_)
  obtain ⟨W, rfl⟩ : ∃ W, symmetrise n W = Ω := ⟨fun j => Ω j.1 j.2 / (2 * n), by
    ext j k
    simp only [symmetrise, of_apply, hΩ.1.apply j k]
    field_simp
    ring⟩
  have hW (x : Fin g × Fin g → ℝ) : IsPeriodMatrix (symmetrise n fun j => W j + x j) := by
    refine ⟨.ext fun j k => congrArg ((n : ℂ) * ·) (add_comm _ _), ?_⟩
    convert hΩ.2 using 1
    ext j k
    simp [symmetrise]
  choose m hm using fun i => hasExpansion_aeval hn c (P i)
  have := fourierCoeff_eq_zero_of_hasSum (c := fun T => ∑ i, m i T • b i) (W := W) fun x => by
    rw [← h _ c (hW x)]
    refine (hasSum_sum fun i _ => (hm i _ (hW x)).mul_left (b i)).congr_fun fun T => ?_
    simp only [Finset.sum_mul, zsmul_eq_mul', mul_assoc]
  refine (hm i W hΩ).unique (hasSum_zero.congr_fun fun T => ?_)
  simp [Fintype.linearIndependent_iff.1 hb _ (this T) i]

theorem exists_eq_sum_smul_map {σ : Type} (f : MvPolynomial σ ℂ) :
    ∃ (k : ℕ) (b : Fin k → ℂ) (P : Fin k → MvPolynomial σ ℤ),
      LinearIndependent ℤ b ∧ f = ∑ j, b j • (P j).map (algebraMap ℤ ℂ) := by
  obtain ⟨M, _, hM⟩ : ∃ M : Submodule ℤ ℂ, Module.Finite ℤ M ∧ ∀ m : f.support, f.coeff m.1 ∈ M :=
    ⟨.span ℤ (Set.range fun m : f.support => f.coeff m.1), .span_of_finite ℤ (Set.finite_range _),
      fun m => Submodule.subset_span ⟨m, rfl⟩⟩
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  let x (m : f.support) : M := ⟨_, hM m⟩
  refine ⟨k, M.subtype ∘ b, fun j => ∑ m : f.support, monomial m.1 (b.repr (x m) j),
    b.linearIndependent.map' M.subtype M.ker_subtype, f.as_sum.trans ?_⟩
  simp only [map_sum, Finset.smul_sum, map_monomial, smul_monomial]
  rw [Finset.sum_comm, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : f.coeff m.1 = _ := (congrArg M.subtype (b.sum_repr (x m))).symm
  rw [this, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (zsmul_eq_mul' (b j : ℂ) _)

end Series

variable {g n : ℕ}

theorem exists_integral_relations {σ : Type} (hn : n ≠ 0) (I : σ → Level g n) {f : MvPolynomial σ ℂ}
    (h : ∀ Ω (c : ℂ), IsPeriodMatrix Ω → aeval ((c • thetaSeries n Ω 0) ∘ I) f = 0) :
    ∃ (k : ℕ) (b : Fin k → ℂ) (P : Fin k → MvPolynomial σ ℤ),
      (∀ j, rename I (P j) ∈ nullIdeal g n) ∧ f = ∑ j, b j • (P j).map (algebraMap ℤ ℂ) := by
  obtain ⟨k, b, P, hb, rfl⟩ := Series.exists_eq_sum_smul_map f
  refine ⟨k, b, P, Series.mem_nullIdeal_of_linearIndependent hn hb ?_, rfl⟩
  simpa only [map_sum, map_smul, aeval_map_algebraMap, aeval_rename, smul_eq_mul] using h

theorem IsNull.aeval_complex {R : Type} [CommRing R] [Algebra ℂ R] {θ : Level g n → R} (hθ : IsNull θ)
    (hn : n ≠ 0) {f : MvPolynomial (Level g n) ℂ}
    (h : ∀ Ω (c : ℂ), IsPeriodMatrix Ω → aeval (c • thetaSeries n Ω 0) f = 0) : aeval θ f = 0 := by
  obtain ⟨k, b, P, hP, rfl⟩ := exists_integral_relations hn id h
  have (j : Fin k) : aeval θ (P j) = 0 := isNull_iff.1 hθ _ (by simpa using hP j)
  simp only [map_sum, map_smul, aeval_map_algebraMap, this, smul_zero, Finset.sum_const_zero]

theorem exists_primitive_relation {σ : Type} (hn : n ≠ 0) (I : σ → Level g n) {f : MvPolynomial σ ℂ}
    (hf : f ≠ 0) (h : ∀ Ω (c : ℂ), IsPeriodMatrix Ω → aeval ((c • thetaSeries n Ω 0) ∘ I) f = 0)
    (R : Type) [CommRing R] [Nontrivial R] :
    ∃ P : MvPolynomial σ ℤ, rename I P ∈ nullIdeal g n ∧ P.map (algebraMap ℤ R) ≠ 0 := by
  obtain ⟨k, b, P, hP, rfl⟩ := exists_integral_relations hn I h
  obtain ⟨j, hj⟩ : ∃ j, P j ≠ 0 := by
    contrapose! hf
    simp [hf]
  have hunit : ¬IsUnit (C (ringChar R) : MvPolynomial σ ℤ) := fun h => by
    simpa using h.map (eval₂Hom (algebraMap ℤ R) 0)
  obtain ⟨e, Q, hQ, he⟩ := WfDvdMonoid.max_power_factor' hj hunit
  refine ⟨Q, mem_nullIdeal.2 fun Ω c hΩ => ?_, mt (C_dvd_iff_map_hom_eq_zero _ _
    (fun m => by simpa using CharP.intCast_eq_zero_iff R (ringChar R) m) Q).2 hQ⟩
  have := mem_nullIdeal.1 (hP j) Ω c hΩ
  rw [he, map_mul, map_mul] at this
  refine (mul_eq_zero.1 this).resolve_left fun h0 => hj ?_
  rw [← C_pow, rename_C, aeval_C, eq_intCast, Int.cast_eq_zero] at h0
  rw [he, ← C_pow, h0, C_0, zero_mul]

end MainClauses.AnabelianReciprocity.ProP.Family
