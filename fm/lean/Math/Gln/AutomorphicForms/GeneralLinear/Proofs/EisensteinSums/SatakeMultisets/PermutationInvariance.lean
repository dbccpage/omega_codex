import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakePermutationInvariance
open GeneralLinearForms.EisensteinSums

def Good {X P : Type} (φ : X → P → ℂ) (w : P → ℂ) : Prop :=
  ∃ D : (X →₀ ℂ) →ₗ[ℂ] (X →₀ ℂ), (∀ a, Finsupp.linearCombination ℂ φ (D a) = w * Finsupp.linearCombination ℂ φ a) ∧
    ∀ x, ∃ s : Finset X, ∀ a b : X →₀ ℂ, (∀ y ∈ s, a y = b y) → D a x = D b x

variable {X P : Type} {φ : X → P → ℂ}

theorem good_one : Good φ 1 :=
  ⟨LinearMap.id, fun a => by simp, fun x => ⟨{x}, fun a b h => by simpa using h x (by simp)⟩⟩

theorem good_sub {u w : P → ℂ} (hu : Good φ u) (hw : Good φ w) : Good φ (u - w) := by
  obtain ⟨D, hD, lD⟩ := hu
  obtain ⟨E, hE, lE⟩ := hw
  refine ⟨D - E, fun a => by simp [hD, hE, sub_mul], fun x => ?_⟩
  obtain ⟨s, hs⟩ := lD x
  obtain ⟨t, ht⟩ := lE x
  refine ⟨s ∪ t, fun a b h => ?_⟩
  simp only [LinearMap.sub_apply, Finsupp.sub_apply]
  rw [hs a b fun y hy => h y (Finset.mem_union_left _ hy), ht a b fun y hy => h y (Finset.mem_union_right _ hy)]

theorem good_mul {u w : P → ℂ} (hu : Good φ u) (hw : Good φ w) : Good φ (u * w) := by
  obtain ⟨D, hD, lD⟩ := hu
  obtain ⟨E, hE, lE⟩ := hw
  refine ⟨D ∘ₗ E, fun a => by simp [hD, hE, mul_assoc], fun x => ?_⟩
  obtain ⟨s, hs⟩ := lD x
  choose t ht using lE
  refine ⟨s.biUnion t, fun a b h => ?_⟩
  simp only [LinearMap.comp_apply]
  exact hs _ _ fun y hy => ht y a b fun z hz => h z (Finset.mem_biUnion.2 ⟨y, hy, hz⟩)

theorem good_perm (u : P → ℂ) (T : Equiv.Perm X) (h : ∀ x, φ (T x) = u * φ x) : Good φ u := by
  refine ⟨Finsupp.lmapDomain ℂ ℂ T, fun a => ?_, fun x => ⟨{T.symm x}, fun a b hab => ?_⟩⟩
  · rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, Function.comp]
    exact Finset.sum_congr rfl fun x _ => by rw [h, mul_smul_comm]
  · simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply]
    exact hab _ (by simp)

theorem main : St_co := by
  intro X P I _ φ ξ T hA
  have hg : ∀ g, Good φ (ξ g) := fun g => good_perm _ (T g) (hA.2 g)
  have : Good φ (DifferenceProduct ξ) := by
    unfold DifferenceProduct
    refine Finset.prod_induction _ (Good φ) (fun _ _ => good_mul) good_one fun g _ => ?_
    exact Finset.prod_induction _ (Good φ) (fun _ _ => good_mul) good_one fun h _ => good_sub (hg g) (hg h)
  exact this

end GeneralLinearForms.Proofs₂.SatakePermutationInvariance
