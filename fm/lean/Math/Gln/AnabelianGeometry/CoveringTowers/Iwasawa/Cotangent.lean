import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.FreeModule
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.PowerSeries

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open IsFree MvPowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T']

namespace Iwasawa

theorem map_mem_augmentationIdeal_pow (f : T →ₜ* T') {a : Iwasawa p T} {n : ℕ}
    (h : a ∈ augmentationIdeal p T ^ n) : map p f a ∈ augmentationIdeal p T' ^ n :=
  Ideal.le_comap_pow (map p f) n (Ideal.pow_right_mono (I := augmentationIdeal p T)
    (fun b hb => (augmentation_map f b).trans hb) n h)

theorem augmentation_eq_one_of_mem_pow {u : Iwasawa p T} {n : ℕ} (hn : n ≠ 0)
    (h : u - 1 ∈ augmentationIdeal p T ^ n) : augmentation p T u = 1 := by
  simpa [sub_eq_zero] using mem_augmentationIdeal.1 (Ideal.pow_le_self hn h)

variable [IsFree p T] [IsFree p T']

variable (p T) in
def cotangent : Iwasawa p T →ₗ[ℤ_[p]] PadicModule p T :=
  (isBasis p T).moduleBasis.equivFun.symm.toLinearMap ∘ₗ
    LinearMap.pi (fun i => MvPowerSeries.coeff (.single i 1)) ∘ₗ
      (isBasis p T).powerSeriesEquiv.symm.toLinearMap

private theorem repr_cotangent (a : Iwasawa p T) (i : Fin (rank p T)) :
    (isBasis p T).moduleBasis.repr (cotangent p T a) i =
      MvPowerSeries.coeff (.single i 1) ((isBasis p T).powerSeriesEquiv.symm a) :=
  congrFun ((isBasis p T).moduleBasis.equivFun.apply_symm_apply _) i

@[fun_prop]
theorem continuous_cotangent : Continuous (cotangent p T) :=
  (isBasis p T).moduleBasis.equivFun.symm.toLinearMap.continuous_on_pi.comp <|
    continuous_pi fun _ => (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] _).comp
      (isBasis p T).continuous_powerSeriesEquiv_symm

@[simp]
theorem cotangent_one : cotangent p T 1 = 0 :=
  (isBasis p T).moduleBasis.ext_elem fun i => by simp [repr_cotangent, MvPowerSeries.coeff_one]

@[simp]
theorem cotangent_algebraMap (c : ℤ_[p]) : cotangent p T (algebraMap _ _ c) = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem mem_sq_iff_cotangent {a : Iwasawa p T} :
    a ∈ augmentationIdeal p T ^ 2 ↔ augmentation p T a = 0 ∧ cotangent p T a = 0 := by
  rw [(isBasis p T).mem_augmentationIdeal_pow_iff, (isBasis p T).moduleBasis.ext_elem_iff,
    ← (isBasis p T).constantCoeff_powerSeriesEquiv_symm]
  simp only [repr_cotangent, map_zero, Finsupp.zero_apply]
  refine ⟨fun h => ⟨h 0 (by simp), fun i => h _ (by simp)⟩, fun h d hd => ?_⟩
  obtain hd | hd : d.degree = 0 ∨ d.degree = 1 := by omega
  · exact (Finsupp.degree_eq_zero_iff d).1 hd ▸ h.1
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).1 hd
    exact h.2 i

theorem cotangent_mul (a b : Iwasawa p T) : cotangent p T (a * b) =
    augmentation p T b • cotangent p T a + augmentation p T a • cotangent p T b := by
  have h := Ideal.mul_mem_mul (sub_augmentation_mem a) (sub_augmentation_mem b)
  rw [← sq, mem_sq_iff_cotangent] at h
  have h := h.2
  simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, map_sub, map_smul, cotangent_one] at h
  linear_combination (norm := module) h

@[simp]
theorem cotangent_of (t : T) : cotangent p T (of p t) = PadicModule.of p t := by
  have := isTopologicalGroup p T
  refine (isBasis p T).induction_on (P := fun t => cotangent p T (of p t) = PadicModule.of p t) t
    (isClosed_eq (continuous_cotangent.comp continuous_of) (Homeomorph.continuous _)) (by simp)
    (fun i => (isBasis p T).moduleBasis.ext_elem fun j => ?_) fun s t hs ht => ?_
  · simp [repr_cotangent, (isBasis p T).powerSeriesEquiv_symm_of, MvPowerSeries.coeff_one,
      MvPowerSeries.coeff_index_single_X]
  · simp [cotangent_mul, hs, ht]

def barycentre (a : Iwasawa p T) : T := (PadicModule.of p).symm (cotangent p T a)

@[simp]
theorem of_barycentre (a : Iwasawa p T) : PadicModule.of p (barycentre a) = cotangent p T a := rfl

@[fun_prop]
theorem continuous_barycentre : Continuous (barycentre : Iwasawa p T → T) := continuous_cotangent

@[simp] theorem barycentre_of (t : T) : barycentre (of p t) = t := cotangent_of t

@[simp] theorem barycentre_zero : barycentre (0 : Iwasawa p T) = 1 := (cotangent p T).map_zero

@[simp] theorem barycentre_one : barycentre (1 : Iwasawa p T) = 1 := cotangent_one

@[simp]
theorem barycentre_add (a b : Iwasawa p T) : barycentre (a + b) = barycentre a * barycentre b :=
  (cotangent p T).map_add a b

@[simp]
theorem barycentre_sub (a b : Iwasawa p T) : barycentre (a - b) = barycentre a / barycentre b :=
  (cotangent p T).map_sub a b

theorem barycentre_mul (a b : Iwasawa p T) : barycentre (a * b) =
    powerMap (augmentation p T b) (barycentre a) * powerMap (augmentation p T a) (barycentre b) :=
  cotangent_mul a b

theorem barycentre_mul_of_augmentation {u v : Iwasawa p T} (hu : augmentation p T u = 1)
    (hv : augmentation p T v = 1) : barycentre (u * v) = barycentre u * barycentre v := by
  simp [barycentre_mul, hu, hv]

theorem mem_sq_iff {a : Iwasawa p T} :
    a ∈ augmentationIdeal p T ^ 2 ↔ augmentation p T a = 0 ∧ barycentre a = 1 := mem_sq_iff_cotangent

theorem sub_one_mem_sq_iff {u : Iwasawa p T} :
    u - 1 ∈ augmentationIdeal p T ^ 2 ↔ augmentation p T u = 1 ∧ barycentre u = 1 := by
  simp [mem_sq_iff, sub_eq_zero]

theorem sub_of_barycentre_mem_sq (a : Iwasawa p T) :
    a - algebraMap _ _ (augmentation p T a) - (of p (barycentre a) - 1) ∈ augmentationIdeal p T ^ 2 := by
  simp [mem_sq_iff_cotangent]

@[simp]
theorem barycentre_map (f : T →ₜ* T') (a : Iwasawa p T) : barycentre (map p f a) = f (barycentre a) := by
  have h := (mem_sq_iff_cotangent.1 (map_mem_augmentationIdeal_pow f (sub_of_barycentre_mem_sq a))).2
  apply (PadicModule.of p).injective
  simpa [sub_eq_zero] using h

end Iwasawa

end MainClauses.AnabelianReciprocity.Tower
