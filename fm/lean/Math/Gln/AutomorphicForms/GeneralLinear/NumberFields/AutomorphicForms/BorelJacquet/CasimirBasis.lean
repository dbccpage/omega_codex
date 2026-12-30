import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Basic
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace CasimirBasis
theorem expand {A : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A] (B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) (s : ∀ x y, B x y = B y x)
    (p : ∀ x ≠ 0, 0 < B x x) : ∃ (r : ℕ) (e : Fin r → A), ∀ x, x = ∑ i, B x (e i) • e i := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨s⟩
  refine ⟨_, fun i => (√(B (v i) (v i)))⁻¹ • v i, fun x => ?_⟩
  conv_lhs => rw [← v.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : B x (v i) = v.repr x i * B (v i) (v i) := by
    conv_lhs => rw [← v.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_single i (fun j _ hj => by rw [show B (v j) (v i) = 0 from hv hj, mul_zero]) (by simp)
  have q := p _ (v.ne_zero i)
  have q' := Real.sqrt_pos.2 q
  have := Real.mul_self_sqrt q.le
  rw [map_smul, smul_smul, h, smul_eq_mul]
  congr 1
  generalize √(B (v i) (v i)) = t at *
  rw [← this]; field_simp

theorem adj {A V : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup V] [Module ℝ V] {B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ} {r : ℕ} {e : Fin r → A}
    (h : ∀ x, x = ∑ i, B x (e i) • e i) (T T' : A → A) (a : ∀ x y, B (T x) y = B (T' y) x) (Φ : A →ₗ[ℝ] A →ₗ[ℝ] V) :
    ∑ i, Φ (T (e i)) (e i) = ∑ i, Φ (e i) (T' (e i)) := by
  calc _ = ∑ i, ∑ j, B (T (e i)) (e j) • Φ (e j) (e i) := Finset.sum_congr rfl fun i _ => by
        conv_lhs => rw [h (T (e i))]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [h (T' (e j))]
        simp only [map_sum, map_smul, a]

theorem rules {A : Type} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] [FiniteDimensional ℝ A] (τ : A →ₗ[ℝ] ℝ)
    (c : ∀ x y, τ (x * y) = τ (y * x)) (s : ∀ x, τ (star x) = τ x) (p : ∀ x ≠ 0, 0 < τ (star x * x)) :
    ∃ (r : ℕ) (e : Fin r → A), Submodule.span ℝ (Set.range e) = ⊤ ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Φ : A →ₗ[ℝ] A →ₗ[ℝ] V),
      ∑ i, Φ (star (e i)) (star (e i)) = ∑ i, Φ (e i) (e i) ∧
      ∀ Y, ∑ i, Φ (Y * e i) (star (e i)) = ∑ i, Φ (e i) (star (e i) * Y) ∧ ∑ i, Φ (e i * Y) (star (e i)) = ∑ i, Φ (e i) (Y * star (e i)) := by
  let σ : A →ₗ[ℝ] A := { toFun := star, map_add' := star_add, map_smul' := fun a x => by simp }
  let B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ := ((LinearMap.mul ℝ A).comp σ).compr₂ τ
  have hB : ∀ x y, B x y = τ (star x * y) := fun _ _ => rfl
  obtain ⟨r, e, h⟩ := expand B (fun x y => by rw [hB, hB, ← s, star_mul, star_star]) p
  refine ⟨r, e, eq_top_iff.2 fun x _ => ?_, fun V _ _ Φ => ⟨?_, fun Y => ⟨?_, ?_⟩⟩⟩
  · rw [h x]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · simpa [σ] using adj h star star (fun x y => by rw [hB, hB, star_star, star_star, c]) (Φ.compl₂ σ)
  · simpa [σ] using adj h (Y * ·) (star Y * ·) (fun x y => by
      rw [hB, hB, ← s]; simp only [star_mul, star_star, mul_assoc]) (Φ.compl₂ σ)
  · simpa [σ] using adj h (· * Y) (· * star Y) (fun x y => by
      rw [hB, hB, ← s]; simp only [star_mul, star_star]; rw [← mul_assoc, c, mul_assoc]) (Φ.compl₂ σ)

def sg (a b : Type) [Fintype a] [Fintype b] : (a → ℝ) × (b → ℂ) →ₗ[ℝ] ℝ where
  toFun x := ∑ w, x.1 w + ∑ w, (x.2 w).re
  map_add' x y := by simp [Finset.sum_add_distrib]; ring
  map_smul' c x := by simp [Finset.mul_sum, mul_add]
theorem mixedFunctional_star {a b : Type} [Fintype a] [Fintype b] (x : (a → ℝ) × (b → ℂ)) : sg a b (star x) = sg a b x := by simp [sg]
theorem mixedFunctional_star_mul_self_pos {a b : Type} [Fintype a] [Fintype b] (x : (a → ℝ) × (b → ℂ)) : 0 ≤ sg a b (star x * x) ∧ (sg a b (star x * x) = 0 → x = 0) := by
  have h : sg a b (star x * x) = ∑ w, x.1 w * x.1 w + ∑ w, Complex.normSq (x.2 w) := by simp [sg, Complex.normSq_apply]
  have h1 : ∀ w ∈ Finset.univ, 0 ≤ x.1 w * x.1 w := fun w _ => mul_self_nonneg _
  have h2 : ∀ w ∈ Finset.univ, 0 ≤ Complex.normSq (x.2 w) := fun w _ => Complex.normSq_nonneg _
  rw [h]
  refine ⟨add_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2), fun z => ?_⟩
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2), Finset.sum_eq_zero_iff_of_nonneg h1,
    Finset.sum_eq_zero_iff_of_nonneg h2] at z
  exact Prod.ext (funext fun w => mul_self_eq_zero.1 (z.1 w (Finset.mem_univ _))) (funext fun w => Complex.normSq_eq_zero.1 (z.2 w (Finset.mem_univ _)))
end CasimirBasis

theorem casimirBasis_holds (hn : 0 < n) :
    ExistsCasimirFamily k n := by
  refine CasimirBasis.rules (A := Lie k n) ((CasimirBasis.sg _ _).comp (Matrix.traceLinearMap (Fin n) ℝ _)) (fun x y => ?_) (fun x => ?_) fun x hx => ?_
  · simp only [LinearMap.comp_apply, traceLinearMap_apply]; rw [trace_mul_comm]
  · simp only [LinearMap.comp_apply, traceLinearMap_apply]; rw [star_eq_conjTranspose, trace_conjTranspose, CasimirBasis.mixedFunctional_star]
  · simp only [LinearMap.comp_apply, traceLinearMap_apply, trace, diag, Matrix.mul_apply, Matrix.star_apply, map_sum]
    have h : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, CasimirBasis.sg _ _ (star (x j i) * x j i) := fun i _ => Finset.sum_nonneg fun j _ => (CasimirBasis.mixedFunctional_star_mul_self_pos _).1
    refine (Finset.sum_nonneg h).lt_of_ne' fun z => hx (Matrix.ext fun j i => (CasimirBasis.mixedFunctional_star_mul_self_pos _).2 ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (CasimirBasis.mixedFunctional_star_mul_self_pos _).1).1 ((Finset.sum_eq_zero_iff_of_nonneg h).1 z i (Finset.mem_univ _)) j (Finset.mem_univ _)
end GeneralLinearForms.BorelJacquet
