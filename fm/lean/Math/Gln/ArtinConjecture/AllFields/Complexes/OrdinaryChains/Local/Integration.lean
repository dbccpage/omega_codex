import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
noncomputable section
open scoped Classical
open Function Set
namespace ArtinAllFields.Cx.Lc
open Kron (IsTest IsDist)
variable {Y Z R R' V W ι : Type} [CommRing R] [CommRing R'] [AddCommGroup V] [AddCommGroup W] [Module R W] {O O' U : Set Y}
  {μ μ' : Set Y → R} {f g : Y → W} {F : Y → V}

theorem integ_image {e : Z → Y} (he : Surjective e) (μ : Set Y → R) (f : Y → W) : (integ (fun U => μ (e '' U)) fun z => f (e z)) = integ μ f :=
  finsum_congr fun w => congrArg (μ · • w) (he.image_preimage (f ⁻¹' {w}))

variable [TopologicalSpace Y]

structure IsSch (O : Set Y) (f : Y → W) : Prop where
  smooth : IsLocallyConstant f
  compact : HasCompactSupport f
  sub : support f ⊆ O := by exact subset_univ _

namespace IsSch

theorem zero : IsSch O fun _ => (0 : W) := ⟨.const _, .zero, by simp⟩
theorem mono (h : IsSch O f) (le : O ⊆ O') : IsSch O' f := ⟨h.1, h.2, h.3.trans le⟩

theorem comp (h : IsSch O F) (φ : V → W) (h0 : φ 0 = 0) : IsSch O fun y => φ (F y) :=
  ⟨h.1.comp φ, h.2.comp_left h0, (support_comp_subset h0 F).trans h.3⟩

theorem pair (h : IsSch O F) (k : IsSch O f) : IsSch O fun y => (F y, f y) :=
  ⟨h.1.prodMk k.1, h.2.comp₂_left k.2 rfl, (support_prodMk F f).le.trans (union_subset h.3 k.3)⟩

theorem add (h : IsSch O f) (k : IsSch O g) : IsSch O fun y => f y + g y := (h.pair k).comp (fun x => x.1 + x.2) (add_zero 0)
theorem neg (h : IsSch O f) : IsSch O fun y => -f y := h.comp _ neg_zero
theorem minus (h : IsSch O f) (k : IsSch O g) : IsSch O fun y => f y - g y := (h.pair k).comp (fun x => x.1 - x.2) (sub_zero 0)
theorem const_smul (h : IsSch O f) (r : R) : IsSch O fun y => r • f y := h.comp _ (smul_zero r)

theorem of_le (h : IsSch O F) (s : IsLocallyConstant f) (le : ∀ y, F y = 0 → f y = 0) : IsSch O f :=
  ⟨s, h.2.mono fun y => mt (le y), fun y k => h.3 (mt (le y) k)⟩

theorem smul (h : IsSch O f) {r : Y → R} (s : IsLocallyConstant r) : IsSch O fun y => r y • f y := h.of_le (s.comp₂ h.1 _) (by simp +contextual)

theorem sum {s : Finset ι} {f : ι → Y → W} (h : ∀ i ∈ s, IsSch O (f i)) : IsSch O fun y => ∑ i ∈ s, f i y := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f (IsSch O) (fun _ _ => add) zero h

theorem precomp [TopologicalSpace Z] (h : IsSch O f) {e : Z → Y} (he : Topology.IsClosedEmbedding e) : IsSch (e ⁻¹' O) fun z => f (e z) :=
  ⟨h.1.comp_continuous he.continuous, h.2.comp_isClosedEmbedding he, fun _ k => h.3 k⟩

theorem finite (h : IsSch O f) : (range f).Finite :=
  let _ : TopologicalSpace W := ⊥
  have := discreteTopology_bot W
  (h.2.isCompact_range h.1.continuous).finite_of_discrete

theorem isTest (h : IsSch O f) {s : Set W} (h0 : 0 ∉ s) : IsTest O (f ⁻¹' s) :=
  have le : f ⁻¹' s ⊆ support f := fun _ k e => h0 (e ▸ k)
  ⟨IsCompact.of_isClosed_subset h.2 ⟨h.1 sᶜ⟩ (le.trans subset_closure), h.1 s, le.trans h.3⟩

theorem fibre (h : IsSch O f) {w : W} (h0 : w ≠ 0) : IsTest O (f ⁻¹' {w}) := h.isTest h0.symm

theorem ite [T2Space Y] (t : IsTest O U) (w : W) : IsSch O fun y => if y ∈ U then w else 0 :=
  ⟨((LocallyConstant.const Y w).indicator t.isClopen).2, .intro t.1 fun _ h => if_neg h, fun y h => t.3 (by_contra fun k => h (if_neg k))⟩

theorem induction (h : IsSch O f) {P : (Y → W) → Prop} (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (ite : ∀ U x, IsTest O U → P fun y => if y ∈ U then f x else 0) : P f := by
  have : f = ∑ w ∈ h.finite.toFinset, (f ⁻¹' {w}).indicator fun _ => w := by ext y; simp [indicator_apply]
  rw [this]
  refine Finset.sum_induction _ P add zero fun w hw => ?_
  obtain ⟨x, rfl⟩ := h.finite.mem_toFinset.1 hw
  by_cases h0 : f x = 0
  · rwa [h0, indicator_zero]
  · exact ite _ x (h.fibre h0)

end IsSch

theorem integ_eq_sum (h0 : μ ∅ = 0) {s : Finset W} (hs : ∀ y, f y ∈ s) : integ μ f = ∑ w ∈ s, μ (f ⁻¹' {w}) • w :=
  finsum_eq_sum_of_support_subset _ <| support_subset_iff'.2 fun w hw => by
    rw [preimage_singleton_eq_empty.2 (by rintro ⟨y, rfl⟩; exact hw (hs y)), h0, zero_smul]

theorem IsSch.integ_eq (h : IsSch O f) (h0 : μ ∅ = 0) : integ μ f = ∑ w ∈ h.finite.toFinset, μ (f ⁻¹' {w}) • w := integ_eq_sum h0 (by simp)

theorem integ_comp (d : IsDist O μ) (h : IsSch O F) (φ : V → W) (h0 : φ 0 = 0) :
    (integ μ fun y => φ (F y)) = ∑ v ∈ h.finite.toFinset, μ (F ⁻¹' {v}) • φ v := by
  rw [integ_eq_sum d.empty (s := h.finite.toFinset.image φ) (by simp)]
  refine Finset.sum_image' _ fun v _ => ?_
  rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2], ← Finset.sum_smul]
  by_cases hv : φ v = 0
  · simp [hv]
  rw [← d.biUnion (fun u hu => h.fibre fun e => hv (by rw [← (Finset.mem_filter.1 hu).2, e, h0])) (pairwiseDisjoint_fiber _ _)]
  congr 2; ext y; simp

theorem integ_congr (h : IsSch O f) (e : ∀ U, IsTest O U → U ⊆ support f → μ U = μ' U) : integ μ f = integ μ' f :=
  finsum_congr fun w => by
    by_cases hw : w = 0
    · simp [hw]
    · rw [e _ (h.fibre hw) fun y k => ne_of_eq_of_ne k hw]

theorem integ_eq_zero (h : IsSch O f) (e : ∀ U, IsTest O U → U ⊆ support f → μ U = 0) : integ μ f = 0 :=
  (integ_congr (μ' := 0) h e).trans (by simp [integ])

theorem integ_ite (h0 : μ ∅ = 0) (U : Set Y) (w : W) : (integ μ fun y => if y ∈ U then w else 0) = μ U • w := by
  rw [integ_eq_sum h0 (s := {0, w}) fun y => by split_ifs <;> simp, Finset.sum_insert_zero (by simp), Finset.sum_singleton]
  by_cases hw : 0 = w
  · simp [← hw]
  · congr 2; ext y; simp [hw]

theorem integ_zero (h0 : μ ∅ = 0) : (integ μ fun _ => (0 : W)) = 0 := by simpa using integ_ite h0 ∅ (0 : W)

theorem integ_add (d : IsDist O μ) (h : IsSch O f) (k : IsSch O g) : (integ μ fun y => f y + g y) = integ μ f + integ μ g := by
  rw [integ_comp d (h.pair k) (fun x => x.1 + x.2) (add_zero 0), show integ μ f = _ from integ_comp d (h.pair k) Prod.fst rfl,
    show integ μ g = _ from integ_comp d (h.pair k) Prod.snd rfl]
  simp [Finset.sum_add_distrib]

theorem integ_mapₛₗ [Module R' V] {φ : R →+* R'} (d : IsDist O μ) (h : IsSch O f) (L : W →ₛₗ[φ] V) :
    (integ (fun U => φ (μ U)) fun y => L (f y)) = L (integ μ f) := by
  rw [integ_comp (μ := fun U => φ (μ U)) (d.map φ.toAddMonoidHom) h L L.map_zero, h.integ_eq d.empty]; simp

theorem integ_map [Module R V] (d : IsDist O μ) (h : IsSch O f) (L : W →ₗ[R] V) : (integ μ fun y => L (f y)) = L (integ μ f) := integ_mapₛₗ d h L
theorem integ_smul (d : IsDist O μ) (h : IsSch O f) (r : R) : (integ μ fun y => r • f y) = r • integ μ f := integ_map d h (r • .id)
theorem integ_neg (d : IsDist O μ) (h : IsSch O f) : (integ μ fun y => -f y) = -integ μ f := integ_map d h (-.id)

theorem integ_sub (d : IsDist O μ) (h : IsSch O f) (k : IsSch O g) : (integ μ fun y => f y - g y) = integ μ f - integ μ g := by
  simp only [sub_eq_add_neg, integ_add d h k.neg, integ_neg d k]

theorem integ_sum (d : IsDist O μ) {s : Finset ι} {f : ι → Y → W} (h : ∀ i ∈ s, IsSch O (f i)) :
    (integ μ fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, integ μ (f i) := by
  induction s using Finset.induction with
  | empty => exact integ_zero d.empty
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi, integ_add d h.1 (.sum h.2), ih h.2]

theorem integ_mem (h0 : μ ∅ = 0) (h : IsSch O f) {M : Submodule R W} (m : ∀ y, f y ∈ M) : integ μ f ∈ M := by
  rw [h.integ_eq h0]
  exact sum_mem fun w hw => by obtain ⟨y, rfl⟩ := h.finite.mem_toFinset.1 hw; exact M.smul_mem _ (m y)

theorem IsSch.exists_linear (h : IsSch O f) : ∃ L : (Set Y → R) →ₗ[R] W, ∀ μ, μ ∅ = 0 → integ μ f = L μ :=
  ⟨∑ w ∈ h.finite.toFinset, (LinearMap.proj (R := R) (φ := fun _ => R) (f ⁻¹' {w})).smulRight w, fun μ h0 => by simp [h.integ_eq h0]⟩

theorem integ_add_left (h0 : μ ∅ = 0) (h0' : μ' ∅ = 0) (h : IsSch O f) : integ (fun U => μ U + μ' U) f = integ μ f + integ μ' f := by
  simp [h.integ_eq, h0, h0', add_smul, Finset.sum_add_distrib]

theorem integ_sub_left (h0 : μ ∅ = 0) (h0' : μ' ∅ = 0) (h : IsSch O f) : integ (fun U => μ U - μ' U) f = integ μ f - integ μ' f := by
  simp [h.integ_eq, h0, h0', sub_smul]

theorem integ_mul_left (h0 : μ ∅ = 0) (h : IsSch O f) (r : R) : integ (fun U => r * μ U) f = r • integ μ f := by
  simp [h.integ_eq, h0, mul_smul, Finset.smul_sum]

theorem integ_cob {c : List ι → Set Y → R} {s : List ι} (d : ∀ t ⊆ s, IsDist O (c t)) (h : IsSch O' f) :
    integ (fun U => ArtinSoluble.Z.K.cob (c · U) s) f = ArtinSoluble.Z.K.cob (fun t => integ (c t) f) s := by
  induction s generalizing c with
  | nil => simp [ArtinSoluble.Z.K.cob, integ]
  | cons a s ih =>
    have d' : ∀ t ⊆ s, IsDist O (c (a :: t)) := fun t k => d _ (List.cons_subset_cons a k)
    simp only [ArtinSoluble.Z.K.cob]
    rw [integ_sub_left (d s (by simp)).empty (IsDist.cob d').empty h, ih d']

variable [T2Space Y] {𝒮 : Submodule R (Z → W)} {h : Z × Y → W}

theorem mem_schwartzTensor : h ∈ schwartzTensor Y 𝒮 ↔ (IsSch univ fun y z => h (z, y)) ∧ ∀ y, (fun z => h (z, y)) ∈ 𝒮 := by
  refine ⟨fun m => ?_, fun ⟨s, m⟩ => ?_⟩
  · induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨f, hf, U, t, rfl⟩ := m
      have e (y) : (fun z => if y ∈ U then f z else 0) = if y ∈ U then f else 0 := by split_ifs <;> rfl
      simp only [e]
      exact ⟨by rw [funext e]; exact .ite t f, fun y => by split_ifs <;> simp [hf]⟩
    | zero => exact ⟨.zero, fun _ => 𝒮.zero_mem⟩
    | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun y => 𝒮.add_mem (a.2 y) (b.2 y)⟩
    | smul r _ _ a => exact ⟨a.1.const_smul r, fun y => 𝒮.smul_mem r (a.2 y)⟩
  · exact s.induction (P := fun F => (fun z : Z × Y => F z.2 z.1) ∈ schwartzTensor Y 𝒮) (zero_mem _) (fun _ _ => add_mem)
      fun U x t => Submodule.subset_span ⟨_, m x, U, t, by simp [ite_apply]⟩

theorem isSch_section_of_mem_tests (m : h ∈ schwartzTensor Y 𝒮) (z : Z) : IsSch univ fun y => h (z, y) := (mem_schwartzTensor.1 m).1.comp (· z) rfl

theorem integ_section_mem_of_mem_tests (d : IsDist O μ) (m : h ∈ schwartzTensor Y 𝒮) (sub : ∀ z, h z ≠ 0 → z.2 ∈ O) : (fun z => integ μ fun y => h (z, y)) ∈ 𝒮 := by
  obtain ⟨s, m⟩ := mem_schwartzTensor.1 m
  convert integ_mem d.empty s m using 1
  exact funext fun z => integ_map d ⟨s.1, s.2, fun y k => let ⟨z, k⟩ := ne_iff.1 k; sub _ k⟩ (.proj z)

end ArtinAllFields.Cx.Lc
