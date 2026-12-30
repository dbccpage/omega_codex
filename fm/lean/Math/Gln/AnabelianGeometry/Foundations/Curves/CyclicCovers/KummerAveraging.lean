import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements

namespace PadicSections
namespace G

open B

section KummerAveraging₂

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem algEquiv_apply_algebraMap_const (σ : E ≃ₐ[F] E) (c : k) : σ (algebraMap k E c) = algebraMap k E c := by
  rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]

def PlaceComapAut₂ (σ : E ≃ₐ[F] E) (W : HPlace k E) : HPlace k E :=
  ⟨W.1.comap (σ : E →+* E), by
    intro c
    rw [ValuationSubring.mem_comap]
    show σ (algebraMap k E c) ∈ W.1
    rw [algEquiv_apply_algebraMap_const]
    exact W.2.1 c, by
    intro h
    apply W.2.2
    refine eq_top_iff.2 (fun x _ => ?_)
    have hx : σ.symm x ∈ W.1.comap (σ : E →+* E) := by
      rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at hx
    simpa using hx⟩

theorem valuation_placeComapAut_le_iff (σ : E ≃ₐ[F] E) (W : HPlace k E) (a b : E) :
    (PlaceComapAut₂ σ W).1.valuation a ≤ (PlaceComapAut₂ σ W).1.valuation b ↔
      W.1.valuation (σ a) ≤ W.1.valuation (σ b) := by
  show (W.1.comap (σ : E →+* E)).valuation a ≤ (W.1.comap (σ : E →+* E)).valuation b ↔ _
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨σ c, ValuationSubring.mem_comap.1 c.2⟩, ?_⟩
    rw [← hc, map_mul]
  · rintro ⟨c, hc⟩
    refine ⟨⟨σ.symm c, ValuationSubring.mem_comap.2 (by simp [c.2])⟩, ?_⟩
    apply σ.injective
    rw [map_mul, ← hc]
    simp

theorem valuation_placeComapAut_lt_iff (σ : E ≃ₐ[F] E) (W : HPlace k E) (a b : E) :
    (PlaceComapAut₂ σ W).1.valuation a < (PlaceComapAut₂ σ W).1.valuation b ↔
      W.1.valuation (σ a) < W.1.valuation (σ b) := by
  rw [lt_iff_not_ge, lt_iff_not_ge, valuation_placeComapAut_le_iff]

theorem isUnif_placeComapAut_symm (σ : E ≃ₐ[F] E) (W : HPlace k E) (t : E) (ht : IsUnif W t) :
    IsUnif (PlaceComapAut₂ σ W) (σ.symm t) := by
  obtain ⟨h1, h2⟩ := ht
  have e1 : ∀ a, (PlaceComapAut₂ σ W).1.valuation a < 1 ↔ W.1.valuation (σ a) < 1 := by
    intro a
    have := valuation_placeComapAut_lt_iff σ W a 1
    simpa using this
  refine ⟨(e1 _).2 (by simpa using h1), fun a ha => ?_⟩
  rw [valuation_placeComapAut_le_iff, AlgEquiv.apply_symm_apply]
  exact h2 _ ((e1 a).1 ha)

theorem inL_algEquiv_of_invariant_divisor (σ : E ≃ₐ[F] E) (D : HDiv k E)
    (hD : ∀ W : HPlace k E, ∀ W' : HPlace k E, W'.1 = W.1.comap (σ : E →+* E) → D W' = D W)
    (f : E) (hf : InL D f) : InL D (σ f) := by
  intro W t ht
  have hW := hD W (PlaceComapAut₂ σ W) rfl
  have h := hf (PlaceComapAut₂ σ W) (σ.symm t) (isUnif_placeComapAut_symm σ W t ht)
  rw [hW, ← map_zpow₀, valuation_placeComapAut_le_iff, map_zpow₀ σ, AlgEquiv.apply_symm_apply] at h
  rw [← map_zpow₀]
  exact h

theorem aut_mem_riemannRochSpace_of_invariant (σ : E ≃ₐ[F] E) (D : HDiv k E)
    (hD : ∀ W : HPlace k E, ∀ W' : HPlace k E, W'.1 = W.1.comap (σ : E →+* E) → D W' = D W)
    (x : E) (hx : x ∈ LSp D) : σ x ∈ LSp D := by
  have hle : LSp D ≤ (LSp D).comap ((σ : E →ₐ[F] E).restrictScalars k).toLinearMap := by
    unfold LSp
    rw [Submodule.span_le]
    intro f hf
    exact Submodule.subset_span (inL_algEquiv_of_invariant_divisor σ D hD f hf)
  exact hle hx

theorem aut_pow_mem_riemannRochSpace_of_invariant (σ : E ≃ₐ[F] E) (D : HDiv k E)
    (hD : ∀ W : HPlace k E, ∀ W' : HPlace k E, W'.1 = W.1.comap (σ : E →+* E) → D W' = D W) :
    ∀ (j : ℕ) (x : E), x ∈ LSp D → (σ ^ j) x ∈ LSp D := by
  intro j
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih =>
    intro x hx
    rw [pow_succ', AlgEquiv.mul_apply]
    exact aut_mem_riemannRochSpace_of_invariant σ D hD _ (ih x hx)

theorem aut_pow_apply_eigenvector (σ : E ≃ₐ[F] E) (ze : k) (y : E) (hy : σ y = algebraMap k E ze * y) :
    ∀ j : ℕ, (σ ^ j) y = algebraMap k E (ze ^ j) * y := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, algEquiv_apply_algebraMap_const, hy, pow_succ, map_mul]
    ring

theorem algEquiv_pow_apply_algebraMap_mul_pow (σ : E ≃ₐ[F] E) (ze : k) (y : E) (hy : σ y = algebraMap k E ze * y)
    (j i : ℕ) (a : F) :
    (σ ^ j) (algebraMap F E a * y ^ i) = ze ^ (j * i) • (algebraMap F E a * y ^ i) := by
  rw [map_mul, AlgEquiv.commutes, map_pow, aut_pow_apply_eigenvector σ ze y hy, Algebra.smul_def, mul_pow,
    ← map_pow, ← pow_mul]
  ring

end KummerAveraging₂

theorem sum_primitiveRoot_pow_mul_pow_eq_ite {k : Type} [Field k] {n : ℕ} (ze : k) (hze : IsPrimitiveRoot ze n)
    (i i0 : Fin n) :
    ∑ j ∈ Finset.range n, ze ^ ((n - (i0 : ℕ)) * j) * ze ^ (j * (i : ℕ)) =
      if i = i0 then (n : k) else 0 := by
  have hrw : ∀ j, ze ^ ((n - (i0 : ℕ)) * j) * ze ^ (j * (i : ℕ)) =
      (ze ^ (n - (i0 : ℕ) + i)) ^ j := by
    intro j
    rw [← pow_add, ← pow_mul]
    congr 1
    ring
  simp only [hrw]
  have hi := i.2
  have hi0 := i0.2
  split_ifs with h
  · subst h
    have : n - (i : ℕ) + i = n := by omega
    rw [this, hze.pow_eq_one]
    simp
  · have hne : (i : ℕ) ≠ i0 := fun e => h (Fin.ext e)
    have hw : ze ^ (n - (i0 : ℕ) + i) ≠ 1 := by
      rw [Ne, hze.pow_eq_one_iff_dvd]
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · have hc2 : n ≤ n * (c + 1) := Nat.le_mul_of_pos_right n (by omega)
        rw [mul_add] at hc
        omega
    rw [geom_sum_eq hw, ← pow_mul, mul_comm, pow_mul, hze.pow_eq_one]
    simp

theorem kummer_component_mem_riemannRochSpace {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
    [Algebra k E] [IsScalarTower k F E] {n : ℕ} (hn : (n : k) ≠ 0) (y : E) (ze : k)
    (σ : E ≃ₐ[F] E) (hze : IsPrimitiveRoot ze n) (hy : σ y = algebraMap k E ze * y)
    (D : HDiv k E)
    (hD : ∀ W : HPlace k E, ∀ W' : HPlace k E, W'.1 = W.1.comap (σ : E →+* E) → D W' = D W)
    (g : Fin n → F) (hg : (∑ i, algebraMap F E (g i) * y ^ (i : ℕ)) ∈ LSp D) (i0 : Fin n) :
    algebraMap F E (g i0) * y ^ (i0 : ℕ) ∈ LSp D := by
  have hS : ∑ j ∈ Finset.range n, ze ^ ((n - (i0 : ℕ)) * j) •
      (σ ^ j) (∑ i, algebraMap F E (g i) * y ^ (i : ℕ)) ∈ LSp D :=
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (aut_pow_mem_riemannRochSpace_of_invariant σ D hD j _ hg))
  have hcalc : ∑ j ∈ Finset.range n, ze ^ ((n - (i0 : ℕ)) * j) •
      (σ ^ j) (∑ i, algebraMap F E (g i) * y ^ (i : ℕ)) =
        (n : k) • (algebraMap F E (g i0) * y ^ (i0 : ℕ)) := by
    simp only [map_sum, algEquiv_pow_apply_algebraMap_mul_pow σ ze y hy, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_primitiveRoot_pow_mul_pow_eq_ite ze hze, ite_smul, zero_smul]
    simp
  rw [hcalc] at hS
  exact (Submodule.smul_mem_iff _ hn).1 hS

theorem kummerAveraging_holds : KummerAveraging := by
  intro k F _ _ _ _ _ n f hn C ze ta hze hy D' hD' g hg i
  exact kummer_component_mem_riemannRochSpace hn C.y ze ta hze hy D' hD' g hg i

end G
end PadicSections
