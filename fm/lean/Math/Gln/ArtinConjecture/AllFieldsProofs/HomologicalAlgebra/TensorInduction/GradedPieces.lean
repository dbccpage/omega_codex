import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.Statement
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.SignedAction

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.TensorInducedFreeResolution

open Finsupp

variable {Y : Type} {G : Type} [Group G] {k : ℕ} {C : Cx Y}

abbrev TuplesOfTotalDegree (C : Cx Y) (k n : ℕ) : Type := {f : Fin k → Y // totalDegree₂ C f = n}

noncomputable def inc (n : ℕ) : (TuplesOfTotalDegree C k n →₀ ℤ) →ₗ[ℤ] TM Y k :=
  onB fun x => single x.1 1

noncomputable def prj (n : ℕ) : TM Y k →ₗ[ℤ] (TuplesOfTotalDegree C k n →₀ ℤ) :=
  onB fun f => if h : totalDegree₂ C f = n then single ⟨f, h⟩ 1 else 0

theorem prj_inc (n : ℕ) (x : TuplesOfTotalDegree C k n →₀ ℤ) : prj n (inc n x) = x := by
  have h : (prj (C := C) (k := k) n) ∘ₗ inc n = LinearMap.id := finsupp_linearMap_ext_single_one fun a => by
    simp [prj, inc, extendOnBasis_single, a.2]
  exact LinearMap.congr_fun h x

theorem inc_prj {n : ℕ} {m : TM Y k} (h : ∀ f ∈ m.support, totalDegree₂ C f = n) :
    inc n (prj (C := C) n m) = m := by
  conv_lhs => rw [← Finsupp.sum_single m]
  conv_rhs => rw [← Finsupp.sum_single m]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have e : single f (m f) = m f • single f (1 : ℤ) := by simp
  rw [e, map_smul, map_smul, prj, extendOnBasis_single, dif_pos (h f hf), inc, extendOnBasis_single]

theorem prj_eq_zero {n : ℕ} {m : TM Y k} (h : ∀ f ∈ m.support, totalDegree₂ C f ≠ n) :
    prj (C := C) n m = 0 := by
  rw [← Finsupp.sum_single m]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun f hf => ?_
  have e : single f (m f) = m f • single f (1 : ℤ) := by simp
  rw [e, map_smul, prj, extendOnBasis_single, dif_neg (h f hf), smul_zero]

theorem tensorDegree_add_one_of_mem_support_differential {f g : Fin k → Y} (hg : g ∈ (dk C k (single f 1)).support) :
    totalDegree₂ C g + 1 = totalDegree₂ C f := by
  classical
  rw [dk, extendOnBasis_single] at hg
  obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hg)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (mapDomain_support (Finsupp.support_smul hq))
  have := C.d_deg _ _ hz
  unfold totalDegree₂
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ (fun r => C.deg (f r)) (Finset.mem_univ q)]
  have e : ∑ r ∈ Finset.univ.erase q, C.deg (Function.update f q z r) =
      ∑ r ∈ Finset.univ.erase q, C.deg (f r) :=
    Finset.sum_congr rfl fun r hr => by simp [Finset.ne_of_mem_erase hr]
  rw [e, Function.update_self]
  omega

theorem projection_tensor_differential (n : ℕ) (m : TM Y k) :
    inc n (prj (C := C) n (dk C k m)) = dk C k (inc (n + 1) (prj (C := C) (n + 1) m)) := by
  have h : inc n ∘ₗ prj (C := C) n ∘ₗ dk C k = dk C k ∘ₗ inc (n + 1) ∘ₗ prj (C := C) (n + 1) := by
    refine finsupp_linearMap_ext_single_one fun f => ?_
    simp only [LinearMap.comp_apply]
    by_cases hf : totalDegree₂ C f = n + 1
    · rw [inc_prj fun g hg => by have := tensorDegree_add_one_of_mem_support_differential hg; omega]
      simp [prj, inc, extendOnBasis_single, hf]
    · rw [prj_eq_zero fun g hg => by have := tensorDegree_add_one_of_mem_support_differential hg; omega]
      simp [prj, extendOnBasis_single, hf]
  exact LinearMap.congr_fun h m

theorem augmentation_inc_eq_zero_of_ne_zero (n : ℕ) (hn : n ≠ 0) (x : TuplesOfTotalDegree C k n →₀ ℤ) : ek C k (inc n x) = 0 := by
  have h : ek C k ∘ₗ inc (C := C) n = 0 := finsupp_linearMap_ext_single_one fun a => by
    simp only [LinearMap.comp_apply, inc, extendOnBasis_single, ek, LinearMap.zero_apply]
    have : ∃ q, C.deg (a.1 q) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hn (by rw [← a.2]; exact Finset.sum_eq_zero fun q _ => hc q)
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (C.e_deg _ hq)
  exact LinearMap.congr_fun h x

theorem augmentation_inc_prj (m : TM Y k) : ek C k (inc 0 (prj (C := C) 0 m)) = ek C k m := by
  have h : ek C k ∘ₗ inc 0 ∘ₗ prj (C := C) 0 = ek C k := finsupp_linearMap_ext_single_one fun f => by
    simp only [LinearMap.comp_apply]
    by_cases hf : totalDegree₂ C f = 0
    · simp [prj, inc, extendOnBasis_single, hf]
    · have h1 := augmentation_inc_eq_zero_of_ne_zero (C := C) (totalDegree₂ C f) hf (single ⟨f, rfl⟩ 1)
      rw [inc, extendOnBasis_single] at h1
      simp [prj, extendOnBasis_single, hf, h1]
  exact LinearMap.congr_fun h m

noncomputable def dT (C : Cx Y) (k n : ℕ) : (TuplesOfTotalDegree C k (n + 1) →₀ ℤ) →ₗ[ℤ] (TuplesOfTotalDegree C k n →₀ ℤ) :=
  prj n ∘ₗ dk C k ∘ₗ inc (n + 1)

theorem inc_degreeDifferential (n : ℕ) (x : TuplesOfTotalDegree C k (n + 1) →₀ ℤ) :
    inc n (dT C k n x) = dk C k (inc (n + 1) x) := by
  simp only [dT, LinearMap.comp_apply, projection_tensor_differential, prj_inc]

theorem differential_inc_zero (x : TuplesOfTotalDegree C k 0 →₀ ℤ) : dk C k (inc 0 x) = 0 := by
  have h : dk C k ∘ₗ inc (C := C) 0 = 0 := finsupp_linearMap_ext_single_one fun a => by
    simp only [LinearMap.comp_apply, inc, extendOnBasis_single, LinearMap.zero_apply]
    rw [← Finsupp.support_eq_empty]
    refine Finset.eq_empty_of_forall_notMem fun g hg => ?_
    have := tensorDegree_add_one_of_mem_support_differential hg
    have := a.2
    omega
  exact LinearMap.congr_fun h x

theorem exists_pre {n : ℕ} (x : TuplesOfTotalDegree C k n →₀ ℤ) (h1 : dk C k (inc n x) = 0)
    (h2 : ek C k (inc n x) = 0) : x ∈ LinearMap.range (dT C k n) := by
  refine ⟨prj (n + 1) (hk C k (inc n x)), ?_⟩
  have e := tensorPowHomotopy_contraction C k (inc n x)
  rw [h1, h2, map_zero, add_zero, zero_smul, add_zero] at e
  rw [← prj_inc n (dT C k n _), inc_degreeDifferential, ← projection_tensor_differential, e, prj_inc, prj_inc]

theorem exact_zero :
    LinearMap.range (dT C k 0) = LinearMap.ker (ek C k ∘ₗ inc (C := C) 0) := by
  refine le_antisymm ?_ fun x hx => exists_pre x (differential_inc_zero x) hx
  rintro _ ⟨x, rfl⟩
  simp [inc_degreeDifferential, tensorPowAug_tensorPowD]

theorem exact_succ (n : ℕ) :
    LinearMap.range (dT C k (n + 1)) = LinearMap.ker (dT C k n) := by
  refine le_antisymm ?_ fun x hx => exists_pre x ?_ (augmentation_inc_eq_zero_of_ne_zero _ (Nat.succ_ne_zero n) x)
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← prj_inc n (dT C k n _), inc_degreeDifferential, inc_degreeDifferential, tensorPowD_tensorPowD, map_zero]
  · rw [← inc_degreeDifferential, LinearMap.mem_ker.1 hx, map_zero]

variable (T : Mono C G k)

theorem inc_prj_rep (n : ℕ) (g : G) (x : TuplesOfTotalDegree C k n →₀ ℤ) :
    inc n (prj (C := C) n (rep T g (inc n x))) = rep T g (inc n x) := by
  have h : inc n ∘ₗ prj (C := C) n ∘ₗ rep T g ∘ₗ inc n = rep T g ∘ₗ inc n := finsupp_linearMap_ext_single_one fun a => by
    simp only [LinearMap.comp_apply]
    rw [inc, extendOnBasis_single, rep_single, map_smul, map_smul]
    simp [prj, extendOnBasis_single, tensorDegree_twist, a.2]
  exact LinearMap.congr_fun h x

noncomputable def totalDegreeRep (n : ℕ) : Representation ℤ G (TuplesOfTotalDegree C k n →₀ ℤ) where
  toFun g := prj n ∘ₗ rep T g ∘ₗ inc n
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp [prj_inc]
  map_mul' g g' := by
    refine LinearMap.ext fun x => ?_
    simp [inc_prj_rep, Module.End.mul_apply]

def totalDegreePerm (n : ℕ) : G →* Equiv.Perm (TuplesOfTotalDegree C k n) where
  toFun g :=
    { toFun := fun x => ⟨tw T g x.1, by rw [tensorDegree_twist, x.2]⟩
      invFun := fun x => ⟨tw T g⁻¹ x.1, by rw [tensorDegree_twist, x.2]⟩
      left_inv := fun x => Subtype.ext (by simp [← tw_mul, tw_one])
      right_inv := fun x => Subtype.ext (by simp [← tw_mul, tw_one]) }
  map_one' := Equiv.ext fun x => Subtype.ext (tw_one T x.1)
  map_mul' g g' := Equiv.ext fun x => Subtype.ext (tw_mul T g g' x.1)

theorem signed_of_mono {D : ℕ} (hD : ∀ f : Fin k → Y, totalDegree₂ C f ≤ D)
    (hs : ∀ f : Fin k → Y, {g : G | tw T g f = f}.Finite) :
    ArtinAllFieldsProofs.Dim.HasSignedResolution G D (fun H => Finite H) := by
  refine ⟨fun n => TuplesOfTotalDegree C k n, totalDegreeRep T, totalDegreePerm T, ?_, ?_, ?_, dT C k, ek C k ∘ₗ inc 0, ?_, ?_, ?_,
    exact_zero, exact_succ⟩
  · intro n g x
    have e : totalDegreeRep T n g (single x 1) =
        koszulSign₄ (T.p g) (C.deg ∘ x.1) • single (totalDegreePerm T n g x) 1 := by
      change prj n (rep T g (inc n (single x 1))) = _
      rw [inc, extendOnBasis_single, rep_single, map_smul, prj, extendOnBasis_single,
        dif_pos (by rw [tensorDegree_twist, x.2])]
      rfl
    rcases koszulSign_eq_one_or_neg_one (T.p g) (C.deg ∘ x.1) with h | h <;> rw [e, h]
    · left
      simp
    · right
      simp
  · intro n x
    refine ((hs x.1).subset ?_).to_subtype
    intro g hg
    exact congrArg Subtype.val hg
  · intro n hn
    exact ⟨fun x => absurd (hD x.1) (by rw [x.2]; omega)⟩
  · intro n g
    refine LinearMap.ext fun x => ?_
    change dT C k n (prj (n + 1) (rep T g (inc (n + 1) x))) =
      prj n (rep T g (inc n (dT C k n x)))
    rw [← prj_inc n (dT C k n (prj _ _)), inc_degreeDifferential, inc_prj_rep, inc_degreeDifferential, tensorPowerDifferential_comm_rep]
  · intro g x
    change ek C k (inc 0 (prj 0 (rep T g (inc 0 x)))) = ek C k (inc 0 x)
    rw [augmentation_inc_prj, augmentation_signedAction]
  · intro z
    exact ⟨z • prj 0 (uk C k), by simp [augmentation_inc_prj, tensorPowAug_unit]⟩

end ArtinAllFieldsLemmas.TensorInducedFreeResolution
