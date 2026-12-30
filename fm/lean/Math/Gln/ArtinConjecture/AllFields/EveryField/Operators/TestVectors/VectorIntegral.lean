import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestOperatorDefs
noncomputable section
open scoped Classical
open Function Set Topology
namespace ArtinAllFields.EF.Op.TestVectors₂
open ArtinAllFields.Cx Lc
open Kron (IsDist)
variable {Y Z 𝒟 𝒟' V W ι : Type} [AddCommGroup 𝒟] [AddCommGroup 𝒟'] [AddCommGroup V] [AddCommGroup W] {O U : Set Y}
  {μ μ' : Set Y → 𝒟} {f g : Y → 𝒟 →+ W} {F : Y → V}

theorem vint_image_of_surjective {e : Z → Y} (he : Surjective e) (μ : Set Y → 𝒟) (f : Y → 𝒟 →+ W) : (vectorValuedIntegral₂ (fun U => μ (e '' U)) fun z => f (e z)) = vectorValuedIntegral₂ μ f :=
  finsum_congr fun w => congrArg (fun U => w (μ U)) (he.image_preimage (f ⁻¹' {w}))

theorem vint_eq_sum_fiber_of_mem (h0 : μ ∅ = 0) {s : Finset (𝒟 →+ W)} (hs : ∀ y, f y ∈ s) : vectorValuedIntegral₂ μ f = ∑ w ∈ s, w (μ (f ⁻¹' {w})) :=
  finsum_eq_sum_of_support_subset _ <| support_subset_iff'.2 fun w hw => by
    rw [preimage_singleton_eq_empty.2 (by rintro ⟨y, rfl⟩; exact hw (hs y)), h0, map_zero]

theorem vint_ite_zero (h0 : μ ∅ = 0) (U : Set Y) (w : 𝒟 →+ W) : (vectorValuedIntegral₂ μ fun y => if y ∈ U then w else 0) = w (μ U) := by
  rw [vint_eq_sum_fiber_of_mem h0 (s := {0, w}) fun y => by split_ifs <;> simp, Finset.sum_insert_zero (by simp), Finset.sum_singleton]
  by_cases hw : 0 = w
  · simp [← hw]
  · congr 2; ext y; simp [hw]

theorem vint_const_zero (h0 : μ ∅ = 0) : (vectorValuedIntegral₂ μ fun _ => (0 : 𝒟 →+ W)) = 0 := by simpa using vint_ite_zero h0 ∅ (0 : 𝒟 →+ W)

variable [TopologicalSpace Y]

theorem isSch_apply_of_locally_constant (h : IsSch O F) (φ : Y → V → W) (h0 : ∀ y, φ y 0 = 0) (s : ∀ y ∈ O, ∀ᶠ z in 𝓝 y, φ z = φ y) : IsSch O fun y => φ y (F y) := by
  refine h.of_le ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_) (by simp +contextual [h0])
  by_cases n : F y = 0
  · filter_upwards [h.1.eventually_eq y] with z e; simp [e, n, h0]
  · filter_upwards [h.1.eventually_eq y, s y (h.3 n)] with z e k; rw [e, k]

theorem vint_comp_eq_sum_fiber (d : IsDist O μ) (h : IsSch O F) (φ : V → 𝒟 →+ W) (h0 : φ 0 = 0) :
    (vectorValuedIntegral₂ μ fun y => φ (F y)) = ∑ v ∈ h.finite.toFinset, φ v (μ (F ⁻¹' {v})) := by
  rw [vint_eq_sum_fiber_of_mem d.empty (s := h.finite.toFinset.image φ) (by simp)]
  refine Finset.sum_image' _ fun v _ => ?_
  rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2], ← map_sum]
  by_cases hv : φ v = 0
  · simp [hv]
  rw [← d.biUnion (fun u hu => h.fibre fun e => hv (by rw [← (Finset.mem_filter.1 hu).2, e, h0])) (pairwiseDisjoint_fiber _ _)]
  congr 2; ext y; simp

theorem vint_eq_sum_fiber_of_isSch (d : IsDist O μ) (h : IsSch O f) : vectorValuedIntegral₂ μ f = ∑ v ∈ h.finite.toFinset, v (μ (f ⁻¹' {v})) := vint_comp_eq_sum_fiber d h id rfl

theorem vectorValuedIntegral_congr₂ (h : IsSch O f) (e : ∀ U, Kron.IsTest O U → μ U = μ' U) : vectorValuedIntegral₂ μ f = vectorValuedIntegral₂ μ' f := finsum_congr fun w => by
  by_cases hw : w = 0
  · simp [hw]
  · rw [e _ (h.fibre hw)]

theorem vint_eq_zero_of_measure_zero (h : IsSch O f) (e : ∀ U, Kron.IsTest O U → μ U = 0) : vectorValuedIntegral₂ μ f = 0 := (vectorValuedIntegral_congr₂ (μ' := 0) h e).trans (by simp [vectorValuedIntegral₂])

theorem vint_add_right (d : IsDist O μ) (h : IsSch O f) (k : IsSch O g) : (vectorValuedIntegral₂ μ fun y => f y + g y) = vectorValuedIntegral₂ μ f + vectorValuedIntegral₂ μ g := by
  rw [vint_comp_eq_sum_fiber d (h.pair k) (fun x => x.1 + x.2) (add_zero 0), show vectorValuedIntegral₂ μ f = _ from vint_comp_eq_sum_fiber d (h.pair k) Prod.fst rfl,
    show vectorValuedIntegral₂ μ g = _ from vint_comp_eq_sum_fiber d (h.pair k) Prod.snd rfl]
  simp [Finset.sum_add_distrib]

theorem vint_finset_sum (d : IsDist O μ) {s : Finset ι} {f : ι → Y → 𝒟 →+ W} (h : ∀ i ∈ s, IsSch O (f i)) :
    (vectorValuedIntegral₂ μ fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, vectorValuedIntegral₂ μ (f i) := by
  induction s using Finset.induction with
  | empty => exact vint_const_zero d.empty
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi, vint_add_right d h.1 (.sum h.2), ih h.2]

theorem vint_addMonoidHom_comp (d : IsDist O μ) (h : IsSch O f) (L : W →+ V) : (vectorValuedIntegral₂ μ fun y => L.comp (f y)) = L (vectorValuedIntegral₂ μ f) := by
  rw [vint_comp_eq_sum_fiber d h L.comp (by simp), vint_eq_sum_fiber_of_isSch d h]; simp

theorem vint_comp_eq_vint_map_measure {μ : Set Y → 𝒟'} (d : IsDist O μ) (h : IsSch O f) (L : 𝒟' →+ 𝒟) : (vectorValuedIntegral₂ μ fun y => (f y).comp L) = vectorValuedIntegral₂ (fun U => L (μ U)) f := by
  rw [vint_comp_eq_sum_fiber d h (·.comp L) rfl, vint_eq_sum_fiber_of_isSch (d.map L) h]; rfl

theorem vint_measure_sub (d : IsDist O μ) (d' : IsDist O μ') (h : IsSch O f) : vectorValuedIntegral₂ (fun U => μ U - μ' U) f = vectorValuedIntegral₂ μ f - vectorValuedIntegral₂ μ' f := by
  simp [vint_eq_sum_fiber_of_isSch d h, vint_eq_sum_fiber_of_isSch d' h, vint_eq_sum_fiber_of_isSch (d.sub d') h]

theorem vint_cob_comm {c : List ι → Set Y → 𝒟} (d : ∀ t, IsDist O (c t)) (h : IsSch O f) (s : List ι) :
    vectorValuedIntegral₂ (fun U => Ch.cob (c · U) s) f = Ch.cob (fun t => vectorValuedIntegral₂ (c t) f) s := by
  induction s generalizing c with
  | nil => simp [ArtinSoluble.Z.K.cob, vectorValuedIntegral₂]
  | cons a s ih =>
    simp only [ArtinSoluble.Z.K.cob]
    rw [vint_measure_sub (d s) (IsDist.cob fun t _ => d (a :: t)) h, ih fun t => d (a :: t)]

theorem map_integ_eq_vint {A : Type} [CommRing A] [Module A V] {μ : Set Y → A} (d : IsDist O μ) (h : IsSch O F) (L : V →+ W) :
    L (integ μ F) = vectorValuedIntegral₂ μ fun y => L.comp ((smulAddHom A V).flip (F y)) := by
  rw [vint_comp_eq_sum_fiber d h (fun v => L.comp ((smulAddHom A V).flip v)) (by simp), h.integ_eq d.empty]; simp

end ArtinAllFields.EF.Op.TestVectors₂
