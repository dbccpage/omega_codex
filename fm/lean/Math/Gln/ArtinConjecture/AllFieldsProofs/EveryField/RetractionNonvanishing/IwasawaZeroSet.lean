import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RetractionZeroLocus.ClosedHSum
open IsLocalRing Filter Topology

section
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]

theorem mem_of_forall_mem_sup_pow (I : Ideal Λ) {a : Λ} (h : ∀ n : ℕ, a ∈ I ⊔ maximalIdeal Λ ^ n) : a ∈ I := by
  by_cases hI : I = ⊤
  · rw [hI]; trivial
  have : Nontrivial (Λ ⧸ I) := by
    first | exact Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (Λ ⧸ I) := by
    first | infer_instance | exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  set J : Ideal (Λ ⧸ I) := (maximalIdeal Λ).map (Ideal.Quotient.mk I)
  have hJ : J ≠ ⊤ := by
    intro e
    have h1 : (1 : Λ ⧸ I) ∈ J := by rw [e]; trivial
    obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hx1
    apply hI
    have hu : IsUnit (x - 1) := by
      have := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits x ((IsLocalRing.mem_maximalIdeal x).1 hx)
      rw [show x - 1 = -(1 - x) by ring]; exact this.neg
    exact Ideal.eq_top_of_isUnit_mem _ hx1 hu
  have hb := Ideal.iInf_pow_eq_bot_of_isLocalRing J hJ
  have : Ideal.Quotient.mk I a ∈ ⨅ n, J ^ n := by
    refine Submodule.mem_iInf _ |>.2 fun n => ?_
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (h n)
    rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow] at this
  rw [hb, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

theorem isClosed_mem_ideal {Y : Type} [TopologicalSpace Y] (ν : Y → Λ)
    (loc : ∀ (n : ℕ) (y : Y), ∀ᶠ y' in 𝓝 y, ν y' - ν y ∈ maximalIdeal Λ ^ n) (I : Ideal Λ) :
    IsClosed {y | ν y ∈ I} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨n, hn⟩ : ∃ n, ν y ∉ I ⊔ maximalIdeal Λ ^ n := by
    by_contra! h'; exact hy (mem_of_forall_mem_sup_pow I h')
  filter_upwards [loc n y] with y' hy' hm
  apply hn
  have : ν y = ν y' - (ν y' - ν y) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left hm) (Ideal.mem_sup_right hy')

omit [IsNoetherianRing Λ] in
theorem loc_sum {Y ι : Type} [TopologicalSpace Y] (s : Finset ι) (w : ι → Λ) (μ : ι → Y → Λ)
    (loc : ∀ i (n : ℕ) (y : Y), ∀ᶠ y' in 𝓝 y, μ i y' - μ i y ∈ maximalIdeal Λ ^ n) :
    ∀ (n : ℕ) (y : Y), ∀ᶠ y' in 𝓝 y, (∑ i ∈ s, w i * μ i y') - ∑ i ∈ s, w i * μ i y ∈ maximalIdeal Λ ^ n := by
  intro n y
  filter_upwards [(Filter.eventually_all_finset s).2 fun i _ => loc i n y] with y' hy'
  rw [← Finset.sum_sub_distrib]
  exact Ideal.sum_mem _ fun i hi => by rw [← mul_sub]; exact Ideal.mul_mem_left _ _ (hy' i hi)

variable {A : Type} [Field A] (f : Λ →+* A)

theorem isClosed_sum_frac {Y ι : Type} [TopologicalSpace Y] (s : Finset ι) (c : ι → A)
    (hc : ∀ i, c i ∈ Subfield.closure (f.range : Set A)) (μ : ι → Y → Λ)
    (loc : ∀ i (n : ℕ) (y : Y), ∀ᶠ y' in 𝓝 y, μ i y' - μ i y ∈ maximalIdeal Λ ^ n) :
    IsClosed {y | ∑ i ∈ s, c i * f (μ i y) = 0} := by
  have frac : ∀ i, ∃ x z : Λ, f z ≠ 0 ∧ c i = f x / f z := by
    intro i
    obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.1 (hc i)
    rw [Subring.closure_eq f.range] at ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := hb
    by_cases hz : f z = 0
    · exact ⟨0, 1, by simp, by rw [← e, hz]; simp⟩
    · exact ⟨x, z, hz, e.symm⟩
  choose x z hz hcz using frac
  set w : ι → Λ := fun i => x i * ∏ j ∈ s.erase i, z j
  have hZ : (∏ j ∈ s, f (z j)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hz j
  have key : ∀ y, (∏ j ∈ s, f (z j)) * ∑ i ∈ s, c i * f (μ i y) = f (∑ i ∈ s, w i * μ i y) := by
    intro y
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_prod_erase s (fun j => f (z j)) hi, hcz i]
    simp only [w, map_mul, map_prod]
    field_simp [hz i]
    try ring
  have : {y | ∑ i ∈ s, c i * f (μ i y) = 0} = {y | ∑ i ∈ s, w i * μ i y ∈ RingHom.ker f} := by
    ext y
    simp only [Set.mem_ofPred_eq, RingHom.mem_ker, ← key y, mul_eq_zero, hZ, false_or]
  rw [this]
  exact isClosed_mem_ideal _ (loc_sum s w μ loc) _

theorem isClosed_sum {Y ι : Type} [TopologicalSpace Y] (s : Finset ι) (a : ι → A) (μ : ι → Y → Λ)
    (loc : ∀ i (n : ℕ) (y : Y), ∀ᶠ y' in 𝓝 y, μ i y' - μ i y ∈ maximalIdeal Λ ^ n) :
    IsClosed {y | ∑ i ∈ s, a i * f (μ i y) = 0} := by
  set K : Subfield A := Subfield.closure (f.range : Set A)
  set W : Submodule K A := Submodule.span K (a '' (s : Set ι))
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K ((s.finite_toSet).image a)
  let b := Module.finBasis K W
  have memW : ∀ i ∈ s, a i ∈ W := fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  let r : ι → Fin (Module.finrank K W) → K := fun i l => if hi : i ∈ s then b.repr ⟨a i, memW i hi⟩ l else 0
  have ha : ∀ i ∈ s, a i = ∑ l, (r i l : A) * (b l : A) := by
    intro i hi
    have := congrArg (Subtype.val) (b.sum_repr ⟨a i, memW i hi⟩)
    rw [Submodule.coe_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    simp only [r, dif_pos hi, Submodule.coe_smul]
    rfl
  have fK : ∀ v : Λ, f v ∈ K := fun v => Subfield.subset_closure ⟨v, rfl⟩
  set k : Fin (Module.finrank K W) → Y → A := fun l y => ∑ i ∈ s, (r i l : A) * f (μ i y)
  have kK : ∀ l y, k l y ∈ K := fun l y => K.sum_mem fun i _ => K.mul_mem (r i l).2 (fK _)
  have expand : ∀ y, ∑ i ∈ s, a i * f (μ i y) = ∑ l, k l y * (b l : A) := by
    intro y
    simp only [k, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ha i hi, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have li : LinearIndependent K fun l => (b l : A) := b.linearIndependent.map' W.subtype (Submodule.ker_subtype _)
  have : {y | ∑ i ∈ s, a i * f (μ i y) = 0} = ⋂ l, {y | k l y = 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, expand y]
    constructor
    · intro h l
      have := Fintype.linearIndependent_iff.1 li (fun l => ⟨k l y, kK l y⟩) (by
        rw [← h]; refine Finset.sum_congr rfl fun l _ => ?_; rfl) l
      simpa using congrArg Subtype.val this
    · intro h; simp [h]
  rw [this]
  exact isClosed_iInter fun l => isClosed_sum_frac f s (fun i => (r i l : A)) (fun i => (r i l).2) μ loc

end
end ArtinAllFieldsProofs.RetractionZeroLocus.ClosedHSum
