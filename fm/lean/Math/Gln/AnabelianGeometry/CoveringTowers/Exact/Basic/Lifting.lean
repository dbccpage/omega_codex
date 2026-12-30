import Gln.AnabelianGeometry.CoveringTowers.Algebra.Grade
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Lifting

open Function Iwasawa Matrix

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] (K : Crowell p T)

theorem coe_koszul (i k : Fin K.rank) :
    (K.koszul i k).1 = K.param k • Pi.single i 1 - K.param i • Pi.single k 1 := by
  ext j
  simp [Crowell.koszul, Pi.single_apply]

theorem mkQ_mem_smul_top {J : Ideal (Iwasawa p T)} {c : Fin K.rank → Fin K.rank → Iwasawa p T}
    (hc : Koszul.IsAlternating₂ c) (hJ : ∀ i j, c i j ∈ J) {z : K.cycles}
    (hz : ∀ j, z.1 j = ∑ i, K.param i * c i j) : K.mkQ z ∈ J • (⊤ : Submodule (Iwasawa p T) K.module) := by
  obtain ⟨U, hU, h⟩ : ∃ U : Fin K.rank → Fin K.rank → Iwasawa p T, (∀ i k, U i k ∈ J) ∧
      ∀ i j, c i j = U j i - U i j := by
    refine ⟨fun i k => if i < k then c k i else 0, fun i k => ite_mem.2 ⟨fun _ => hJ k i, by simp⟩,
      fun i j => ?_⟩
    obtain h | rfl | h := lt_trichotomy i j
    · simpa [h, h.not_gt] using hc.swap i j
    · simpa using hc.diag i
    · simp [h, h.not_gt]
  obtain rfl : z = ∑ i, ∑ k, U i k • K.koszul i k := Subtype.ext <| funext fun j => by
    simp [hz, h, coe_koszul, Pi.single_apply, mul_sub, sub_mul, mul_comm]
  simp only [map_sum, map_smul]
  exact sum_mem fun i _ => sum_mem fun k _ => Submodule.smul_mem_smul (hU i k) trivial

theorem mem_of_p_smul_mem {v : K.module}
    (h : p • v ∈ augmentationIdeal p T • (⊤ : Submodule (Iwasawa p T) K.module)) :
    v ∈ augmentationIdeal p T • (⊤ : Submodule (Iwasawa p T) K.module) := by
  obtain ⟨z, rfl⟩ := K.mkQ_surjective v
  rw [← K.span_param, mem_span_range_smul_top, K.mkQ_surjective.comp_left.exists] at h
  obtain ⟨w, hw⟩ := h
  obtain ⟨t, ht⟩ := (K.mkQ_eq_mkQ_iff (p • z) (∑ i, K.param i • w i)).1 (by simpa using hw)
  obtain ⟨A, hA, hdiag, hdet, hr⟩ := K.exists_alternating
  obtain ⟨b, hb, hz⟩ := Koszul.chain_one K.isRegularFamily_param (a := z.1)
    ((dotProduct_comm K.param z.1).trans (K.mem_cycles.1 z.2))
  have key (i j) : p * augmentation p T (b i j) = augmentation p T t * augmentation p T (A j i) := by
    have h₀ := K.augmentation_eq_of_dotProduct_eq (w := 0) ((K.mem_cycles.1 (w i).2).trans (by simp)) j
    have := K.augmentation_eq_of_dotProduct_eq (v := p • (b · j)) (w := (fun i => (w i).1 j) + t • A j) (by
      rw [smul_dotProduct, add_dotProduct, smul_dotProduct]
      simpa [hz, ← hr, mulVec, dotProduct, mul_comm] using congrFun ht j) i
    simpa [h₀] using this
  obtain ⟨u, hu⟩ : ∃ u, augmentation p T t = p * augmentation p T u := by
    let j : Fin K.rank := ⟨0, K.rank_pos⟩
    refine ⟨∑ i, b i j * A⁻¹ i j, ?_⟩
    have := congrArg (fun B => augmentation p T t * augmentation p T (B j j)) (A.mul_nonsing_inv hdet)
    simpa [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, key] using this.symm
  obtain ⟨r, hr'⟩ : ∃ r : K.cycles, r.1 = K.relation := ⟨⟨_, K.sum_relation⟩, rfl⟩
  rw [(K.mkQ_eq_mkQ_iff z (z - u • r)).2 ⟨u, by simp [hr']⟩]
  refine mkQ_mem_smul_top K (c := fun i j => b i j - u * A j i) ⟨by simp [hb.diag, hdiag], fun i j => ?_⟩
    (fun i j => ?_) fun j => ?_
  · have : A j i = -A i j := congrFun₂ hA i j
    linear_combination hb.swap i j - u * this
  · rw [mem_augmentationIdeal, map_sub, map_mul]
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne p)) ?_
    linear_combination key i j + augmentation p T (A j i) * hu
  · show z.1 j - u * r.1 j = _
    rw [hz, hr', ← hr, mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring

theorem p_notMem_augmentationIdeal : (p : Iwasawa p T) ∉ augmentationIdeal p T := by
  simp [mem_augmentationIdeal, NeZero.ne p]

theorem isRegularFamily_quotient : IsRegularFamily (Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)})
    (Ideal.Quotient.mk (Ideal.span {(p : Iwasawa p T)}) ∘ K.param) := by
  have hp (s) : (p : Iwasawa p T) ∉ Ideal.span (K.param '' s) := fun h =>
    p_notMem_augmentationIdeal (K.span_param.le (Ideal.span_mono (Set.image_subset_range _ _) h))
  have := K.isRegularFamily_param.option (z := (p : Iwasawa p T)) fun s r h =>
    ((K.isBasis.isPrime_span_image K.span_param s).mem_or_mem h).resolve_left (hp s)
  have h := this.of_surjective {none} (Ideal.span {(p : Iwasawa p T)}).mkQ
    (Submodule.mkQ_surjective _) (by simp) (Option.some_injective _) (by simp)
  exact (isRegularFamily_algebraMap_iff (S := Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)}) (x := K.param)).2 h

section Reduction

variable {R : Type} [CommRing R] {π : Iwasawa p T →+* R} (hπ : Surjective π)
  (hker : ∀ a, π a = 0 ↔ (p : Iwasawa p T) ∣ a)

include hπ hker

theorem exists_cycle {u : Fin K.rank → R} (h : u ⬝ᵥ π ∘ K.param = 0) : ∃ z : K.cycles, π ∘ z.1 = u := by
  obtain ⟨u, rfl⟩ := hπ.comp_left u
  obtain ⟨c, hc⟩ := (hker _).1 ((π.map_dotProduct u K.param).trans h)
  have : c ∈ Ideal.span (Set.range K.param) := by
    rw [K.span_param]
    exact (Ideal.IsPrime.mem_or_mem inferInstance
      (hc ▸ sum_mem fun i _ => Ideal.mul_mem_left _ _ (K.param_mem i))).resolve_left p_notMem_augmentationIdeal
  obtain ⟨w, hw : w ⬝ᵥ K.param = c⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
  refine ⟨⟨u - (p : Iwasawa p T) • w, K.mem_cycles.2 (by simp [hc, hw])⟩, funext fun i => ?_⟩
  show π (u i - p * w i) = π (u i)
  rw [map_sub, (hker _).2 (dvd_mul_right _ _), sub_zero]

theorem exists_mkQ_eq_p_smul_iff (z : K.cycles) :
    (∃ w : K.module, K.mkQ z = p • w) ↔ ∃ a : R, π ∘ z.1 = a • π ∘ K.relation := by
  simp only [K.mkQ_surjective.exists, hπ.exists, ← map_nsmul, K.mkQ_eq_mkQ_iff]
  have hp : (p : R) = 0 := (map_natCast π p).symm.trans ((hker _).2 dvd_rfl)
  refine ⟨fun ⟨w, a, h⟩ => ⟨a, funext fun i => by simp [h, hp]⟩, fun ⟨a, h⟩ => ?_⟩
  choose w hw using fun i => (hker (z.1 i - a * K.relation i)).1 (by simpa [sub_eq_zero] using congrFun h i)
  have hz : z.1 = p • w + a • K.relation := funext fun i => by simp [← hw]
  refine ⟨⟨w, K.mem_cycles.2 (nsmul_right_injective (NeZero.ne p) ?_)⟩, a, hz⟩
  have := K.mem_cycles.1 z.2
  simpa only [hz, add_dotProduct, smul_dotProduct, K.relation_dotProduct, smul_zero, add_zero] using this

variable [IsDomain R] (hd : HasDepthGE R (Ideal.span (Set.range (π ∘ K.param))) 4)

include hd in
theorem exists_matrix (g : Fin K.rank → Fin K.rank → K.cycles) (hg : ∀ i k m, ∃ w : K.module,
    K.mkQ (K.param i • g k m - K.param k • g i m + K.param m • g i k) = p • w) :
    ∃ (β : Iwasawa p T) (D : Fin K.rank → K.cycles), ∀ i k, ∃ w : K.module,
      K.mkQ (g i k - (β • K.koszul i k + (K.param k • D i - K.param i • D k))) = p • w := by
  simp only [exists_mkQ_eq_p_smul_iff K hπ hker] at hg ⊢
  have hr : π ∘ K.relation ≠ 0 := fun h =>
    K.isBasis.notMem_span_insert_image K.span_relation (Set.notMem_empty ⟨0, K.rank_pos⟩)
      (Ideal.mem_of_dvd _ ((hker _).1 (congrFun h _)) (Ideal.subset_span (.inl rfl)))
  have hc {u} (h : u ⬝ᵥ K.param = 0) : π ∘ u ⬝ᵥ π ∘ K.param = 0 := by rw [← π.map_dotProduct, h, map_zero]
  choose a ha using hg
  set y := π ∘ K.param
  replace ha (i k m) : y i • π ∘ (g k m).1 - y k • π ∘ (g i m).1 + y m • π ∘ (g i k).1 =
      a i k m • π ∘ K.relation := ha i k m ▸ funext (by simp [y])
  obtain ⟨b, hb⟩ := Koszul.cochain_three hd (a := a) fun i k m n => smul_left_injective _ hr (by
    simp only [smul_eq_mul]
    linear_combination (norm := module) y k • ha i m n - y i • ha k m n - y m • ha i k n + y n • ha i k m)
  simp only [hb, smul_eq_mul] at ha
  obtain ⟨D, hD⟩ := Koszul.cochain_two ((hd.of_le (by norm_num)).of_flat (Fin K.rank → R))
    (a := fun i k => b i k • π ∘ K.relation - π ∘ (g i k).1) fun i k m => by
      linear_combination (norm := module) -ha i k m
  obtain ⟨β, hβ⟩ := Koszul.cochain_one (hd.of_le (by norm_num)) (a := (D · ⬝ᵥ y)) fun i k => by
    simpa [hc K.relation_dotProduct, hc (K.mem_cycles.1 (g i k).2), sub_eq_zero] using
      congrArg (· ⬝ᵥ y) (hD i k).symm
  choose Z hZ using fun i => exists_cycle K hπ hker (u := D i - β • Pi.single i 1)
    (show _ ⬝ᵥ y = 0 by simp [hβ, mul_comm])
  obtain ⟨β, rfl⟩ := hπ β
  refine ⟨β, Z, fun i k => ⟨b i k, ?_⟩⟩
  trans π ∘ (g i k).1 - (π β • (y k • Pi.single i 1 - y i • Pi.single k 1) +
    (y k • π ∘ (Z i).1 - y i • π ∘ (Z k).1))
  · exact funext fun j => by simp [y, coe_koszul, Pi.single_apply, apply_ite π]
  · rw [hZ, hZ]
    linear_combination (norm := module) -hD i k

end Reduction

theorem exists_end {N : Type} [AddCommGroup N] [Module (Iwasawa p T) N] {q : K.module →ₗ[Iwasawa p T] N}
    (hq : Surjective q) (hker : ∀ v, q v = 0 ↔ ∃ w : K.module, v = p • w) (φ : K.module →ₗ[Iwasawa p T] N) :
    ∃ f : Module.End (Iwasawa p T) K.module, ∀ v, q (f v) = φ v := by
  have := K.isFree
  choose g hg using fun i k => (hq.comp K.mkQ_surjective) (φ (K.mkQ (K.koszul i k)))
  simp only [Function.comp_apply] at hg
  obtain ⟨β, D, hD⟩ := exists_matrix K Ideal.Quotient.mk_surjective (Ideal.Quotient.eq_zero_iff_dvd _)
    ((isRegularFamily_quotient K).hasDepthGE (by simpa using K.four_le)) g fun i k m =>
      (hker _).1 (by simpa [hg] using congrArg (φ ∘ₗ K.mkQ) (K.koszul_cocycle i k m))
  let F (m : Fin K.rank → K.module) := β • K.mkQ + Fintype.linearCombination (Iwasawa p T) m ∘ₗ K.cycles.subtype
  have hF (m : Fin K.rank → K.module) (h : ∀ i, q (m i) = q (K.mkQ (D i))) : φ ∘ₗ K.mkQ = q ∘ₗ F m :=
    LinearMap.ext_on_range K.span_koszul fun ⟨i, k⟩ => by
      simpa [F, h, hg, coe_koszul, sub_eq_zero] using (hker _).2 (hD i k)
  let r : K.cycles := ⟨_, K.sum_relation⟩
  have hr : K.mkQ r = 0 := (K.mkQ_eq_zero_iff r).2 ⟨1, (one_smul _ _).symm⟩
  have hFr (m) : F m r = ∑ i, K.relation i • m i := by
    simp only [F, LinearMap.add_apply, LinearMap.smul_apply, hr, smul_zero, zero_add]; rfl
  obtain ⟨w, hw⟩ := (hker (F (K.mkQ <| D ·) r)).1
    ((LinearMap.congr_fun (hF _ fun _ => rfl) r).symm.trans (by simp [hr]))
  rw [hFr] at hw
  have hm := mem_of_p_smul_mem K (v := w)
  simp only [← K.span_relation, mem_span_range_smul_top] at hm
  obtain ⟨m, rfl⟩ := hm ⟨_, hw.symm⟩
  refine ⟨K.boundaries.liftQ (F fun i => K.mkQ (D i) - p • m i)
    ((Submodule.span_singleton_le_iff_mem r _).2 ?_),
    K.mkQ_surjective.forall.2 (LinearMap.congr_fun (hF _ fun i => ?_).symm)⟩
  · simp only [LinearMap.mem_ker, hFr, smul_sub, Finset.sum_sub_distrib, hw, Finset.smul_sum,
      smul_comm p (K.relation _), sub_self]
  · rw [map_sub, (hker _).2 ⟨m i, rfl⟩, sub_zero]

end MainClauses.AnabelianReciprocity.Tower.Exact.Lifting
