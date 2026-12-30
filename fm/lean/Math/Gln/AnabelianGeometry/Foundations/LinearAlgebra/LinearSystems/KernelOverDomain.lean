import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearSystems.Solvability

namespace PadicSections.G.LocalCurveModels.Q

theorem exists_solutionSet_eq_systemKernel {R : Type} [CommRing R] [IsDomain R] {IA IN IN' IA' IC : Type} [Fintype IA] [Fintype IN]
    [Fintype IN'] [Fintype IA'] (Em : Set (IA → R)) (E' : Set (IN' → R)) (μ : IA → IN' → IC → R)
    (μ' : IN → IA' → IC → R) (s₀ : IN → R) :
    ∃ (C : Set (IA → R)) (D1 D2 : R), D1 ≠ 0 ∧ D2 ≠ 0 ∧ ∀ (K : Type) [Field K] (φ : R →+* K), φ D1 ≠ 0 → φ D2 ≠ 0 →
      KernelTransporter φ Em E' μ μ' (fun i => φ (s₀ i)) = SystemKernel₂ φ C := by
  obtain ⟨m, k', D1, hD1, _, hk'span⟩ := exists_span_eq_systemKernel E'
  let ℓ : IC → IA' → R := fun c b => ∑ i, μ' i b c * s₀ i
  obtain ⟨r, cs, β, D2, hD2, hsolv⟩ := solvable_iff_finite_relations ℓ
  let zr : Fin m → IC → IA → R := fun j c a => ∑ b, μ a b c * k' j b
  let row : Fin m × IC → IA → R := fun jc a => D2 * zr jc.1 jc.2 a - ∑ i, β jc.2 i * zr jc.1 (cs i) a
  refine ⟨Em ∪ Set.range row, D1, D2, hD1, hD2, ?_⟩
  intro K _ φ h1 h2
  have hspan := hk'span K φ h1
  have hR : ∀ (x' : IA' → K) c, ∑ a, ∑ b, φ (μ' a b c) * φ (s₀ a) * x' b = ∑ b, φ (ℓ c b) * x' b := by
    intro x' c
    simp only [ℓ, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hL : ∀ (x : IA → K) (γ : Fin m → K) c,
      ∑ a, ∑ b, φ (μ a b c) * x a * (∑ j, γ j • (fun i => φ (k' j i) : IN' → K)) b =
        ∑ j, γ j * ∑ a, φ (zr j c a) * x a := by
    intro x γ c
    simp only [zr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hrow : ∀ (x : IA → K) j c, ∑ a, φ (row (j, c) a) * x a =
      φ D2 * (∑ a, φ (zr j c a) * x a) - ∑ i, φ (β c i) * ∑ a, φ (zr j (cs i) a) * x a := by
    intro x j c
    simp only [row, map_sub, map_mul, map_sum, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun a _ => by ring)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => by ring))
  have hkv : ∀ j, (fun i => φ (k' j i)) ∈ SystemKernel₂ φ E' := by
    intro j
    rw [← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  ext x
  constructor
  · rintro ⟨hxm, hxs⟩ e he
    rcases he with he | ⟨⟨j, c⟩, rfl⟩
    · exact hxm e he
    · obtain ⟨x', hx'⟩ := hxs _ (hkv j)
      have hsol : ∃ y : IA' → K, ∀ c, ∑ b, φ (ℓ c b) * y b = ∑ a, φ (zr j c a) * x a := by
        refine ⟨x', fun c => ?_⟩
        have h3 := hx' c
        have h4 := hL x (fun j' => if j' = j then 1 else 0) c
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul,
          one_mul, zero_mul] at h4
        rw [← hR, ← h3, h4]
      have h5 := (hsolv K φ h2 _).mp hsol c
      rw [hrow, h5, sub_self]
  · intro hx
    refine ⟨fun e he => hx e (Or.inl he), fun s' hs' => ?_⟩
    rw [← hspan] at hs'
    obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hs'
    have hsol : ∀ j, ∃ y : IA' → K, ∀ c, ∑ b, φ (ℓ c b) * y b = ∑ a, φ (zr j c a) * x a := by
      intro j
      refine (hsolv K φ h2 _).mpr (fun c => ?_)
      have h3 := hx (row (j, c)) (Or.inr ⟨(j, c), rfl⟩)
      rw [hrow] at h3
      exact sub_eq_zero.mp h3
    choose y hy using hsol
    refine ⟨∑ j, γ j • y j, fun c => ?_⟩
    rw [← hγ, hL, hR]
    have hyc : ∀ j, ∑ a, φ (zr j c a) * x a = ∑ b, φ (ℓ c b) * y j b := fun j => (hy j c).symm
    simp only [hyc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun j _ => by ring))

end PadicSections.G.LocalCurveModels.Q
