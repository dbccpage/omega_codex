import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.LinearCombination

noncomputable section

namespace PadicSections.G.ThetaVarieties

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

theorem linearIndependent_of_mem_closure (F₀ : Subfield F) (hK0 : ∀ c : K, algebraMap K F c ∈ F₀)
    (hli0 : ∀ (ι : Type) (b : ι → F), (∀ i, b i ∈ F₀) → LinearIndependent K b →
      LinearIndependent Ω b)
    (L : IntermediateField K Ω) (hL : ∀ c ∈ L, IsIntegral K c) (ι : Type) (b : ι → F)
    (hbE : ∀ i, b i ∈ Subfield.closure ((F₀ : Set F) ∪ algebraMap Ω F '' (L : Set Ω)))
    (hbL : LinearIndependent L b) : LinearIndependent Ω b := by
  classical
  let iK0 : Algebra K F₀ := ((algebraMap K F).codRestrict F₀ hK0).toAlgebra
  let bF := Module.Basis.ofVectorSpace K F₀
  let vg : _ → F := fun i => (bF i : F)
  have hsm : ∀ (r : K) (y : F₀), ((r • y : F₀) : F) = algebraMap K F r * (y : F) := by
    intro r y; rw [Algebra.smul_def]; rfl
  have hv : LinearIndependent K vg := by
    let g : F₀ →ₗ[K] F :=
      { toFun := fun x => (x : F)
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by
          show ((c • x : F₀) : F) = c • (x : F)
          rw [hsm, Algebra.smul_def] }
    exact bF.linearIndependent.map' g (by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
  have hvΩ := hli0 _ vg (fun i => (bF i).2) hv
  let P : F → Prop := fun x => ∃ d : _ →₀ Ω, (∀ k, d k ∈ L) ∧ Finsupp.linearCombination Ω vg d = x
  have P0 : P 0 := ⟨0, fun _ => L.zero_mem, map_zero _⟩
  have Padd : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩
    exact ⟨d + d', fun k => L.add_mem (hd k) (hd' k), map_add _ _ _⟩
  have Psm : ∀ (c : Ω) x, c ∈ L → P x → P (algebraMap Ω F c * x) := by
    rintro c x hc ⟨d, hd, rfl⟩
    refine ⟨c • d, fun k => L.mul_mem hc (hd k), ?_⟩
    rw [map_smul, Algebra.smul_def]
  have hforallMemBase : ∀ f ∈ F₀, P f := by
    intro f hf
    refine ⟨(bF.repr ⟨f, hf⟩).mapRange (algebraMap K Ω) (map_zero _),
      fun k => L.algebraMap_mem _, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index
      (h := fun i a => a • vg i) (fun _ => zero_smul _ _)]
    have e := bF.linearCombination_repr ⟨f, hf⟩
    rw [Finsupp.linearCombination_apply] at e
    have e' := congr_arg F₀.subtype e
    rw [map_finsuppSum] at e'
    simp only [Subfield.subtype_apply, hsm] at e'
    conv_rhs => rw [← e']
    refine Finsupp.sum_congr fun k _ => ?_
    rw [algebraMap_smul, Algebra.smul_def]
  have PE : ∀ e ∈ Subfield.closure ((F₀ : Set F) ∪ algebraMap Ω F '' (L : Set Ω)), P e := by
    intro e he
    obtain ⟨n, f, c, hf, hc, rfl⟩ := exists_sum_algebraMap_mul_coeff_mem F₀ hK0 L hL he
    exact Finset.sum_induction _ P Padd P0 (fun i _ => Psm _ _ (hc i) (hforallMemBase _ (hf i)))
  rw [linearIndependent_iff']
  intro s g hg i0 hi0
  let β := Module.Basis.ofVectorSpace L Ω
  let r : ι → _ →₀ L := fun i => β.repr (g i)
  let J := s.biUnion fun i => (r i).support
  have hgi : ∀ i ∈ s, g i = ∑ j ∈ J, (r i j : Ω) * β j := by
    intro i hi
    have e := β.linearCombination_repr (g i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at e
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (r i).support) hi)
      (fun j _ hj => by simp [Finsupp.notMem_support_iff.1 hj])]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]; rfl
  let X : _ → F := fun j => ∑ i ∈ s, algebraMap Ω F (r i j : Ω) * b i
  have hXE : ∀ j, P (X j) := fun j => PE _ (Subfield.sum_mem _ fun i _ =>
    Subfield.mul_mem _ (Subfield.subset_closure (Or.inr ⟨_, (r i j).2, rfl⟩)) (hbE i))
  choose d hdL hdX using hXE
  have hsum : ∑ j ∈ J, algebraMap Ω F (β j) * X j = 0 := by
    rw [← hg]
    simp only [X, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hgi i hi, Algebra.smul_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  have hD : Finsupp.linearCombination Ω vg (∑ j ∈ J, β j • d j) = 0 := by
    rw [map_sum]
    simp only [map_smul, hdX, Algebra.smul_def]
    exact hsum
  have hD0 := (linearIndependent_iff.1 hvΩ) _ hD
  have hdz : ∀ j ∈ J, ∀ k, d j k = 0 := by
    intro j hj k
    have hk := congr_arg (fun D : _ →₀ Ω => D k) hD0
    simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at hk
    have := (linearIndependent_iff'.1 β.linearIndependent) J (fun j => ⟨d j k, hdL j k⟩)
      (by
        rw [← hk]
        refine Finset.sum_congr rfl fun j _ => ?_
        show (d j k : Ω) * β j = β j * d j k
        ring) j hj
    exact congr_arg Subtype.val this
  have hX0 : ∀ j ∈ J, X j = 0 := by
    intro j hj
    rw [← hdX j, show d j = 0 from Finsupp.ext (hdz j hj), map_zero]
  have hr0 : ∀ j ∈ J, ∀ i ∈ s, r i j = 0 := by
    intro j hj
    exact (linearIndependent_iff'.1 hbL) s (fun i => r i j) (by
      rw [← hX0 j hj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]; rfl)
  rw [hgi i0 hi0]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hr0 j hj i0 hi0]
  simp

end PadicSections.G.ThetaVarieties
