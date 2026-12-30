import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.Base
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.Main

open Complex Matrix Filter NumberField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

section
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem coordinateEval_apply (P : MvPolynomial (Fin n) K) (τ : Φ.T) : yK Φ K P τ = MvPolynomial.aeval (Φ.y τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [yK, cst]
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Pi.mul_apply, hp, MvPolynomial.aeval_X]
    simp [yK, yy]

theorem eq_sum_coordinateEval_mul_pow {δ : ℕ} (F : BaseFunction Φ) (P : Fin δ → MvPolynomial (Fin n) K)
    (hP : ∀ τ, F τ = ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ)) :
    F = ∑ i, yK Φ K (P i) * aa Φ i := by
  funext τ
  rw [hP τ, Finset.sum_apply]
  simp only [Pi.mul_apply, coordinateEval_apply, aa]

theorem exists_integral_lift_of_coeff_bound [FiniteDimensional ℚ K] (H : ℝ) (p : MvPolynomial (Fin n) K) (hp : ∀ μ, IsSmallAlgebraicInteger H ((p.coeff μ : K) : ℂ)) :
    ∃ Q : MvPolynomial (Fin n) (𝓞 K), Q.map (algebraMap (𝓞 K) K) = p ∧ Q.totalDegree = p.totalDegree ∧
      ∀ μ (σ : K →+* ℂ), ‖σ (Q.coeff μ : 𝓞 K)‖ ≤ H := by
  have hint : ∀ μ, IsIntegral ℤ (p.coeff μ) := fun μ =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K ℂ) (algebraMap K ℂ).injective).1 (hp μ).1
  have hr : p ∈ Set.range (MvPolynomial.map (algebraMap (𝓞 K) K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, hint μ⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := hr
  refine ⟨Q, rfl, (totalDegree_map_of_injective₂ RingOfIntegers.coe_injective Q).symm, fun μ σ => ?_⟩
  have hq := hp μ
  rw [MvPolynomial.coeff_map] at hq
  show ‖σ (algebraMap (𝓞 K) K (Q.coeff μ))‖ ≤ H
  have hm : ((algebraMap (𝓞 K) K (Q.coeff μ) : K) : ℂ) ∈ IntegersAwayFrom₂ K 1 := mem_localizedIntegers_one_iff.2 ⟨(algebraMap (𝓞 K) K (Q.coeff μ)).2, hq.1⟩
  obtain ⟨σ', hσ'⟩ := exists_ringEquiv_extends_integers_hom (σ.comp (IntegersInclusion₄ K))
  have e : σ (algebraMap (𝓞 K) K (Q.coeff μ)) = σ' ((algebraMap (𝓞 K) K (Q.coeff μ) : K) : ℂ) := hσ' ⟨_, hm⟩
  rw [e]
  exact hq.2 σ'
end

theorem coords : AllF fun {_ n _} Φ K _ _ => ∃ δ C₁ : ℕ, 0 < δ ∧ Bas Φ K δ ∧ (∃ C₀ C : ℕ, ∀ N (X : Tow Φ K N) s (f : X.S), f.1 ∈ RegK Φ K → X.HasIntegralSize s f →
    ∃ P : Fin δ → MvPolynomial (Fin n) K, (∀ τ, (bd Φ ^ (s + C₀) * f.1) τ = ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ)) ∧
      ∀ i, (P i).totalDegree ≤ C * (s + 1) ∧ ∀ μ, IsSmallAlgebraicInteger (2 ^ (C * (s + 1))) ((P i).coeff μ)) ∧
    ∀ N (X : Tow Φ K N) t s (B : X.Frame t s) m, ∀ u ≥ 3 * s + C₁,
    ∀ (c : Option (X.G × Fin δ)) (i : X.G × Fin δ), ∃ P : X.G × Fin δ → MvPolynomial (Fin n) (𝓞 K),
      bd Φ ^ u * B.h.1 * c.elim 1 (frm B m) * frm B m i = ∑ i', yK Φ K ((P i').map (algebraMap _ K)) * frm B m i' ∧
      ∀ i', (P i').totalDegree ≤ C₁ * (u + m + 1) ∧ ∀ μ (σ : K →+* ℂ), ‖σ ((P i').coeff μ : 𝓞 K)‖ ≤ 2 ^ (C₁ * (u + m + 1)) := by
  intro K₀ n g l hl Φ K hF hle hfin hee
  beta_reduce
  have h : Std Φ K l := ⟨hF, hle, hfin⟩
  haveI := hfin
  obtain ⟨δ, C₀, C, hI, hII⟩ := functionFieldBase_holds K₀ n g l Φ K hF hle hfin hee
  obtain ⟨Ct, hCt⟩ := torsionTower_holds K₀ n g l Φ K hF hle hfin hee 2 2 ∅ ∅ ∅ (by simp) (by simp)
  obtain ⟨X₀, -, -⟩ := hCt 1 one_ne_zero
  have haR : ∀ j, aa Φ j ∈ RegK Φ K := fun j => by
    have e : aa Φ j = (fun τ : Φ.T => Φ.a τ) ^ j := by funext τ; simp [aa]
    rw [e]
    exact pow_mem (show (fun τ : Φ.T => Φ.a τ) ∈ RegK Φ K from Subring.subset_closure (Set.mem_union_right _ (by simp))) j
  have hδ : 0 < δ := by
    rcases Nat.eq_zero_or_pos δ with h0 | h0
    · exfalso
      subst h0
      obtain ⟨P, hP, -⟩ := hII _ X₀ 0 1 (RegK Φ K).one_mem (X₀.isSz h).one
      obtain ⟨τ, hτ⟩ := hF.dom.2.1.nonempty
      have h1 := hP ⟨τ, hτ⟩
      simp [bd_ne hF] at h1
    · exact h0
  have hBas : Bas Φ K δ := by
    refine ⟨fun P hP => hI P fun τ hτ => ?_, fun f hf => ?_⟩
    · have h1 := congrFun hP ⟨τ, hτ⟩
      simpa [Finset.sum_apply, coordinateEval_apply, aa] using h1
    · obtain ⟨s, hs⟩ := sz_int h (f := f) (isIntegral_algebraMap (x := (⟨f, hf⟩ : RegK Φ K)))
      obtain ⟨P, hP, -⟩ := hII _ X₀ s ⟨f, X₀.le hf⟩ hf (hs _ X₀ _)
      exact ⟨s + C₀, P, eq_sum_coordinateEval_mul_pow _ P hP⟩
  obtain ⟨sa, hsa⟩ := sz_fin h (fun j : Fin δ => aa Φ j) fun j => haR j
  refine ⟨δ, 2 * sa + C₀ + C, hδ, hBas, ⟨C₀, C, hII⟩, ?_⟩
  intro N X t s B m u hu c i
  obtain ⟨A, hAv⟩ : ∃ A : Fin δ → X.S, ∀ j, (A j).1 = aa Φ j := ⟨fun j => ⟨aa Φ j, X.le (haR j)⟩, fun _ => rfl⟩
  have hA : ∀ j, X.HasIntegralSize sa (A j) := fun j => hsa sa le_rfl j N X (A j) (hAv j)
  have hb : ∀ a, X.HasIntegralSize s (B.b a) := fun a => (B.nice.1 a).sz h
  have key : ∀ (e s' : ℕ) (f : X.S), X.HasIntegralSize s' f → s' + s + C₀ ≤ e → e ≤ u + m →
      ∃ P : X.G × Fin δ → MvPolynomial (Fin n) (𝓞 K),
        bd Φ ^ e * (B.h * f).1 = ∑ i', yK Φ K ((P i').map (algebraMap _ K)) * ((B.b i'.1).1 * aa Φ i'.2) ∧
        ∀ i', (P i').totalDegree ≤ (2 * sa + C₀ + C) * (u + m + 1) ∧
          ∀ μ (σ : K →+* ℂ), ‖σ ((P i').coeff μ : 𝓞 K)‖ ≤ 2 ^ ((2 * sa + C₀ + C) * (u + m + 1)) := by
    intro e s' f hf hse heu
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + C₀ := ⟨e - C₀, by omega⟩
    have hco := fun a => hII N X e' (B.co f a) (B.mem f a) ((X.isSz h).mono (B.sz s' f a hf) (by omega))
    choose P hP hPb using hco
    have e1 : ∀ a, bd Φ ^ (e' + C₀) * (B.co f a).1 = ∑ j, yK Φ K (P a j) * aa Φ j := fun a => eq_sum_coordinateEval_mul_pow _ _ (hP a)
    have hbd := fun i' : X.G × Fin δ => exists_integral_lift_of_coeff_bound _ (P i'.1 i'.2) fun μ => (hPb i'.1 i'.2).2 μ
    choose Q hQ hQd hQc using hbd
    refine ⟨Q, ?_, fun i' => ⟨?_, fun μ σ => (hQc i' μ σ).trans ?_⟩⟩
    · rw [B.sum f]
      simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul]
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, e1 a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hQ]
      ring
    · rw [hQd]
      exact (hPb i'.1 i'.2).1.trans (Nat.mul_le_mul (by omega) (by omega))
    · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
  cases c with
  | none =>
    obtain ⟨P, hP, hPb⟩ := key u (s + sa) (B.b i.1 * A i.2) ((X.isSz h).mul (hb _) (hA _)) (by omega) (by omega)
    refine ⟨P, ?_, hPb⟩
    have e2 : bd Φ ^ u * B.h.1 * Option.elim (none : Option (X.G × Fin δ)) 1 (frm B m) * frm B m i =
        bd Φ ^ m * (bd Φ ^ u * (B.h * (B.b i.1 * A i.2)).1) := by
      simp only [Option.elim, frm, MulMemClass.coe_mul, hAv]
      ring
    rw [e2, hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [frm]
    ring
  | some c =>
    obtain ⟨P, hP, hPb⟩ := key (u + m) (s + s + sa + sa) (B.b c.1 * B.b i.1 * A c.2 * A i.2)
      ((X.isSz h).mul ((X.isSz h).mul ((X.isSz h).mul (hb _) (hb _)) (hA _)) (hA _)) (by omega) le_rfl
    refine ⟨P, ?_, hPb⟩
    have e2 : bd Φ ^ u * B.h.1 * Option.elim (some c : Option (X.G × Fin δ)) 1 (frm B m) * frm B m i =
        bd Φ ^ m * (bd Φ ^ (u + m) * (B.h * (B.b c.1 * B.b i.1 * A c.2 * A i.2)).1) := by
      simp only [Option.elim, frm, MulMemClass.coe_mul, hAv]
      ring
    rw [e2, hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [frm]
    ring

end MumfordTateTateForms.LU
