import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
section

open Function Finsupp
namespace PerfectRingCohomology
namespace CechAcyclicModels
noncomputable section
variable {ι : Type} [LinearOrder ι]
set_option linter.unusedSectionVars false
abbrev Tuple₂ (ι : Type) (n : ℕ) := Fin (n + 1) → ι
abbrev C (ι : Type) (n : ℕ) := Tuple₂ ι n →₀ ℤ
abbrev im {n : ℕ} (s : Tuple₂ ι n) : Finset ι := Finset.univ.image s
theorem ext1 {n : ℕ} {M : Type*} [AddCommGroup M] {f g : C ι n →ₗ[ℤ] M}
    (h : ∀ s, f (single s 1) = g (single s 1)) : f = g :=
  Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s)
theorem eqOn_supp {n : ℕ} {M : Type*} [AddCommGroup M] (f g : C ι n →ₗ[ℤ] M) (S : Set (Tuple₂ ι n))
    (h : ∀ s ∈ S, f (single s 1) = g (single s 1)) : ∀ a ∈ supported ℤ ℤ S, f a = g a := by
  intro a ha
  rw [supported_eq_span_single] at ha
  exact LinearMap.eqOn_span' (by rintro _ ⟨s, hs, rfl⟩; exact h s hs) ha
theorem map_supp {n m : ℕ} (f : C ι n →ₗ[ℤ] C ι m) (S : Set (Tuple₂ ι n)) (T : Set (Tuple₂ ι m))
    (h : ∀ s ∈ S, f (single s 1) ∈ supported ℤ ℤ T) : ∀ a ∈ supported ℤ ℤ S, f a ∈ supported ℤ ℤ T := by
  intro a ha
  rw [supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact h s hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
theorem single_supp {n : ℕ} {s : Tuple₂ ι n} {T : Set (Tuple₂ ι n)} (h : s ∈ T) :
    (single s 1 : C ι n) ∈ supported ℤ ℤ T :=
  single_mem_supported ℤ 1 h
def bd (n : ℕ) : C ι (n + 1) →ₗ[ℤ] C ι n :=
  linearCombination ℤ fun s => ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • single (s ∘ j.succAbove) (1 : ℤ)
theorem bd_single (n : ℕ) (s : Tuple₂ ι (n + 1)) :
    bd n (single s 1) = ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • single (s ∘ j.succAbove) (1 : ℤ) := by
  simp [bd]
theorem bd_bd (n : ℕ) (a : C ι (n + 2)) : bd n (bd (n + 1) a) = 0 := by
  have : bd n ∘ₗ bd (n + 1) = (0 : C ι (n + 2) →ₗ[ℤ] C ι n) := ext1 fun s => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, bd_single, map_sum, map_zsmul]
    exact alt_sq (fun j i => single ((s ∘ j.succAbove) ∘ i.succAbove) (1 : ℤ)) fun i j e => by
      congr 1; funext k; exact congrArg s (sA_sA e k)
  exact LinearMap.congr_fun this a
theorem bd_supp (n : ℕ) (s : Tuple₂ ι (n + 1)) (Q : ∀ n, Tuple₂ ι n → Prop)
    (hQ : ∀ n s (j : Fin (n + 2)), Q (n + 1) s → Q n (s ∘ j.succAbove)) (hs : Q (n + 1) s) :
    bd n (single s 1) ∈ supported ℤ ℤ {t | Q n t ∧ im t ≤ im s} := by
  rw [bd_single]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (single_supp ⟨hQ n s j hs, img_face s j⟩)
def eps : C ι 0 →ₗ[ℤ] ℤ := linearCombination ℤ fun _ => 1
theorem eps_bd (a : C ι 1) : eps (bd 0 a) = 0 := by
  have : eps ∘ₗ bd 0 = (0 : C ι 1 →ₗ[ℤ] ℤ) := ext1 fun s => by
    simp [bd_single, eps, Fin.sum_univ_two]
  exact LinearMap.congr_fun this a
def K (v : ι) (n : ℕ) : C ι n →ₗ[ℤ] C ι (n + 1) :=
  linearCombination ℤ fun s => single (Fin.cons v s : Tuple₂ ι (n + 1)) 1
theorem K_single (v : ι) (n : ℕ) (s : Tuple₂ ι n) : K v n (single s 1) = single (Fin.cons v s : Tuple₂ ι (n + 1)) 1 := by
  simp [K]
theorem cons_face (v : ι) {n : ℕ} (s : Tuple₂ ι (n + 1)) (k : Fin (n + 2)) :
    (Fin.cons v s : Tuple₂ ι (n + 2)) ∘ k.succ.succAbove = Fin.cons v (s ∘ k.succAbove) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_succAbove_succ]
theorem bd_cons (v : ι) {n : ℕ} (s : Tuple₂ ι (n + 1)) :
    bd (n + 1) (single (Fin.cons v s : Tuple₂ ι (n + 2)) 1) = single s 1 - K v n (bd n (single s 1)) := by
  rw [bd_single, Fin.sum_univ_succ, bd_single, map_sum]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, map_zsmul, K_single, cons_face]
  have : (Fin.cons v s : Tuple₂ ι (n + 2)) ∘ (0 : Fin (n + 3)).succAbove = s := by
    funext i; simp [Fin.succAbove_zero]
  rw [this, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_neg_one, neg_smul]
theorem K_id (v : ι) (n : ℕ) (a : C ι (n + 1)) : bd (n + 1) (K v (n + 1) a) + K v n (bd n a) = a := by
  have : bd (n + 1) ∘ₗ K v (n + 1) + K v n ∘ₗ bd n = LinearMap.id := ext1 fun s => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, K_single, bd_cons]
    abel
  exact LinearMap.congr_fun this a
theorem boundary_cone_zero (v : ι) (a : C ι 0) : bd 0 (K v 0 a) = a - eps a • single (fun _ => v) 1 := by
  have : bd 0 ∘ₗ K v 0 = LinearMap.id - (LinearMap.smulRight eps (single (fun _ => v) 1) : C ι 0 →ₗ[ℤ] C ι 0) :=
    ext1 fun s => by
      simp only [LinearMap.comp_apply, K_single, bd_single, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.smulRight_apply, eps, linearCombination_single, smul_eq_mul, mul_one]
      rw [Fin.sum_univ_succ, Fin.sum_univ_one]
      have h0 : (Fin.cons v s : Tuple₂ ι 1) ∘ (0 : Fin 2).succAbove = s := by
        funext i; simp [Fin.succAbove_zero]
      have h1 : (Fin.cons v s : Tuple₂ ι 1) ∘ (1 : Fin 2).succAbove = fun _ => v := by
        funext i; fin_cases i; rfl
      have h2 : (Fin.succ (0 : Fin 1)) = (1 : Fin 2) := rfl
      rw [h2, h0, h1]; simp [sub_eq_add_neg]
  exact LinearMap.congr_fun this a
end
end CechAcyclicModels
end PerfectRingCohomology
end
section

open Function Finsupp
namespace PerfectRingCohomology
namespace CechAcyclicModels
noncomputable section
variable {ι : Type} [LinearOrder ι]
set_option linter.unusedSectionVars false
theorem bd_supp' (n : ℕ) (s : Tuple₂ ι (n + 1)) : bd n (single s 1) ∈ supported ℤ ℤ {t | im t ≤ im s} :=
  supported_mono (fun _ h => h.2) (bd_supp n s (fun _ _ => True) (fun _ _ _ _ => trivial) trivial)
def mn {n : ℕ} (s : Tuple₂ ι n) : ι := Finset.univ.inf' Finset.univ_nonempty s
theorem tupleMin_mem {n : ℕ} (s : Tuple₂ ι n) : mn s ∈ im s := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
  rw [mn, h]; exact Finset.mem_image_of_mem s (Finset.mem_univ i)
theorem tupleMin_le {n : ℕ} (s : Tuple₂ ι n) {x : ι} (hx : x ∈ im s) : mn s ≤ x := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact Finset.inf'_le _ (Finset.mem_univ i)
theorem mn_eq_of_strictMono {n : ℕ} {t : Tuple₂ ι n} (ht : StrictMono t) : mn t = t 0 :=
  le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.le_inf' _ _ fun i _ => ht.monotone (Fin.zero_le _))
theorem strict0 (t : Tuple₂ ι 0) : StrictMono t := fun a b h => by
  have := a.isLt; have := b.isLt; rw [Fin.lt_def] at h; omega
theorem im_cons {n : ℕ} {v : ι} {t : Tuple₂ ι n} {S : Finset ι} (hv : v ∈ S) (ht : im t ≤ S) :
    im (Fin.cons v t : Tuple₂ ι (n + 1)) ≤ S := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  cases i using Fin.cases with
  | zero => simpa using hv
  | succ i => simpa using ht (Finset.mem_image_of_mem t (Finset.mem_univ i))
theorem strict_cons {n : ℕ} {v : ι} {t : Tuple₂ ι n} (h : v < t 0) (ht : StrictMono t) :
    StrictMono (Fin.cons v t : Tuple₂ ι (n + 1)) :=
  strictMono_vecCons.2 ⟨h, ht⟩
def OrderedConeMap (v : ι) (n : ℕ) : C ι n →ₗ[ℤ] C ι (n + 1) :=
  linearCombination ℤ fun s => if v < s 0 then single (Fin.cons v s : Tuple₂ ι (n + 1)) 1 else 0
theorem KO_single_of_lt {v : ι} {n : ℕ} {s : Tuple₂ ι n} (h : v < s 0) : OrderedConeMap v n (single s 1) = K v n (single s 1) := by
  simp [OrderedConeMap, K, h]
theorem KO_single_of_not_lt {v : ι} {n : ℕ} {s : Tuple₂ ι n} (h : ¬ v < s 0) : OrderedConeMap v n (single s 1) = 0 := by
  simp [OrderedConeMap, h]
theorem KO_bd_single {n : ℕ} {t : Tuple₂ ι (n + 1)} (ht : StrictMono t) :
    OrderedConeMap (t 0) n (bd n (single t 1)) = single t 1 := by
  rw [bd_single, map_sum, Fin.sum_univ_succ]
  simp only [map_zsmul]
  have h0 : t 0 < (t ∘ (0 : Fin (n + 2)).succAbove) 0 := by
    simp only [comp_apply, Fin.succAbove_zero]; exact ht (Fin.succ_pos 0)
  rw [KO_single_of_lt h0, K_single, Finset.sum_eq_zero fun k _ => by
    rw [KO_single_of_not_lt (by simp), smul_zero]]
  simp only [Fin.val_zero, pow_zero, one_smul, add_zero]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [Fin.succAbove_zero]
theorem bd_KO_add_KO_bd {v : ι} {n : ℕ} (b : C ι (n + 1)) (hb : b ∈ supported ℤ ℤ {t | StrictMono t ∧ v ≤ t 0}) :
    bd (n + 1) (OrderedConeMap v (n + 1) b) + OrderedConeMap v n (bd n b) = b := by
  refine eqOn_supp (bd (n + 1) ∘ₗ OrderedConeMap v (n + 1) + OrderedConeMap v n ∘ₗ bd n) LinearMap.id _ (fun t ht => ?_) b hb
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rcases ht.2.lt_or_eq with h | h
  · rw [KO_single_of_lt h]
    conv_rhs => rw [← K_id v n (single t 1)]
    congr 1
    rw [bd_single, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_zsmul, KO_single_of_lt (s := t ∘ j.succAbove) (h.trans_le (ht.1.monotone (Fin.zero_le _)))]
  · subst h; rw [KO_single_of_not_lt (lt_irrefl _), map_zero, zero_add, KO_bd_single ht.1]
theorem bd_KO_degree_zero {v : ι} (b : C ι 0) (hb : b ∈ supported ℤ ℤ {t | v ≤ t 0}) :
    bd 0 (OrderedConeMap v 0 b) = b - eps b • single (fun _ => v) 1 := by
  refine eqOn_supp (bd 0 ∘ₗ OrderedConeMap v 0)
    (LinearMap.id - LinearMap.smulRight eps (single (fun _ => v) 1 : C ι 0)) _ (fun t ht => ?_) b hb
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply]
  rcases (show v ≤ t 0 from ht).lt_or_eq with h | h
  · rw [KO_single_of_lt h, boundary_cone_zero]
  · rw [KO_single_of_not_lt (by rw [h]; exact lt_irrefl _), map_zero]
    have : t = fun _ => v := funext fun i => by rw [show i = 0 from Fin.ext (by have := i.isLt; simp), h]
    subst this; simp [eps]
theorem supp_mono {n : ℕ} {a : C ι n} {S T : Set (Tuple₂ ι n)} (ha : a ∈ supported ℤ ℤ S)
    (h : ∀ u ∈ S, u ∈ T) : a ∈ supported ℤ ℤ T := supported_mono h ha
def cc : ∀ n, C ι n →ₗ[ℤ] C ι n
  | 0 => LinearMap.id
  | n + 1 => linearCombination ℤ fun s => OrderedConeMap (mn s) n (cc n (bd n (single s 1)))
theorem cc_zero (a : C ι 0) : cc 0 a = a := rfl
theorem cc_succ (n : ℕ) (s : Tuple₂ ι (n + 1)) :
    cc (n + 1) (single s 1) = OrderedConeMap (mn s) n (cc n (bd n (single s 1))) := by
  rw [cc, linearCombination_single, one_smul]
theorem cc_supp : ∀ n (s : Tuple₂ ι n), cc n (single s 1) ∈ supported ℤ ℤ {t | StrictMono t ∧ im t ≤ im s}
  | 0, s => single_supp ⟨strict0 s, le_rfl⟩
  | n + 1, s => by
    rw [cc_succ]
    have hb := map_supp (cc n) {t | im t ≤ im s} {t | StrictMono t ∧ im t ≤ im s}
      (fun t ht => supp_mono (cc_supp n t) fun _ hu => ⟨hu.1, hu.2.trans ht⟩) _ (bd_supp' n s)
    refine map_supp (OrderedConeMap (mn s) n) _ _ (fun t ht => ?_) _ hb
    by_cases h : mn s < t 0
    · rw [KO_single_of_lt h, K_single]
      exact single_supp ⟨strict_cons h ht.1, im_cons (tupleMin_mem s) ht.2⟩
    · rw [KO_single_of_not_lt h]; exact zero_mem _
theorem supported_le_supported_tupleMin {n m : ℕ} (s : Tuple₂ ι n) :
    supported ℤ ℤ {t : Tuple₂ ι m | StrictMono t ∧ im t ≤ im s} ≤ supported ℤ ℤ {t | StrictMono t ∧ mn s ≤ t 0} :=
  supported_mono fun t ht => ⟨ht.1, tupleMin_le s (ht.2 (Finset.mem_image_of_mem t (Finset.mem_univ 0)))⟩
theorem cc_bd_supp (n : ℕ) (s : Tuple₂ ι (n + 1)) :
    cc n (bd n (single s 1)) ∈ supported ℤ ℤ {t | StrictMono t ∧ im t ≤ im s} :=
  map_supp (cc n) {t | im t ≤ im s} {t | StrictMono t ∧ im t ≤ im s}
    (fun t ht => supp_mono (cc_supp n t) fun u hu => ⟨hu.1, hu.2.trans ht⟩) _ (bd_supp' n s)
theorem cc_chain : ∀ n (a : C ι (n + 1)), bd n (cc (n + 1) a) = cc n (bd n a) := by
  intro n
  induction n with
  | zero =>
    refine LinearMap.congr_fun (ext1 (f := (bd 0 ∘ₗ cc 1 : C ι 1 →ₗ[ℤ] C ι 0)) (g := cc 0 ∘ₗ bd 0) fun s => ?_)
    simp only [LinearMap.comp_apply, cc_succ]
    rw [bd_KO_degree_zero _ (supp_mono (supported_le_supported_tupleMin (m := 0) s (cc_bd_supp 0 s)) fun t ht => ht.2), cc_zero, eps_bd,
      zero_smul, sub_zero]
  | succ m ih =>
    refine LinearMap.congr_fun (ext1 (f := (bd (m + 1) ∘ₗ cc (m + 2) : C ι (m + 2) →ₗ[ℤ] C ι (m + 1))) (g := cc (m + 1) ∘ₗ bd (m + 1))
      fun s => ?_)
    simp only [LinearMap.comp_apply, cc_succ (m + 1)]
    have h := bd_KO_add_KO_bd (v := mn s) _ (supported_le_supported_tupleMin s (cc_bd_supp (m + 1) s))
    rw [ih, bd_bd, map_zero, map_zero, add_zero] at h
    exact h
theorem cc_id : ∀ n (t : Tuple₂ ι n), StrictMono t → cc n (single t 1) = single t 1
  | 0, _, _ => rfl
  | n + 1, t, ht => by
    rw [cc_succ, mn_eq_of_strictMono ht]
    rw [eqOn_supp (cc n) LinearMap.id {u | StrictMono u} (fun u hu => cc_id n u hu) _
      (supported_mono (fun _ h => h.1) (bd_supp n t (fun _ u => StrictMono u)
        (fun _ _ j h => h.comp (Fin.strictMono_succAbove j)) ht))]
    exact KO_bd_single ht
def hh : ∀ n, C ι n →ₗ[ℤ] C ι (n + 1)
  | 0 => 0
  | n + 1 => linearCombination ℤ fun s =>
      K (s 0) (n + 1) (single s 1 - cc (n + 1) (single s 1) - hh n (bd n (single s 1)))
theorem chainHomotopy_succ_single (n : ℕ) (s : Tuple₂ ι (n + 1)) : hh (n + 1) (single s 1) =
    K (s 0) (n + 1) (single s 1 - cc (n + 1) (single s 1) - hh n (bd n (single s 1))) := by
  rw [hh, linearCombination_single, one_smul]
theorem hh_mem_supported : ∀ n (s : Tuple₂ ι n), hh n (single s 1) ∈ supported ℤ ℤ {t | im t ≤ im s}
  | 0, _ => by simp [hh]
  | n + 1, s => by
    rw [chainHomotopy_succ_single]
    have hb : single s 1 - cc (n + 1) (single s 1) - hh n (bd n (single s 1)) ∈
        supported ℤ ℤ {t | im t ≤ im s} := by
      refine sub_mem (sub_mem (single_supp (le_refl (im s))) (supported_mono (fun _ h => h.2) (cc_supp _ s))) ?_
      exact map_supp (hh n) {t | im t ≤ im s} {t | im t ≤ im s}
        (fun t ht => supp_mono (hh_mem_supported n t) fun u hu => (le_trans (show im u ≤ im t from hu) (show im t ≤ im s from ht) : im u ≤ im s)) _ (bd_supp' n s)
    refine map_supp (K (s 0) (n + 1)) _ _ (fun t ht => ?_) _ hb
    rw [K_single]
    exact single_supp (im_cons (Finset.mem_image_of_mem s (Finset.mem_univ 0)) ht)
theorem bd_hh_add_hh_bd : ∀ n (a : C ι (n + 1)), bd (n + 1) (hh (n + 1) a) + hh n (bd n a) = a - cc (n + 1) a := by
  intro n
  induction n with
  | zero =>
    refine LinearMap.congr_fun (ext1 (f := (bd 1 ∘ₗ hh 1 + hh 0 ∘ₗ bd 0 : C ι 1 →ₗ[ℤ] C ι 1)) (g := LinearMap.id - cc 1)
      fun s => ?_)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, chainHomotopy_succ_single]
    have h := K_id (s 0) 0 (single s 1 - cc 1 (single s 1) - hh 0 (bd 0 (single s 1)))
    simp only [hh, LinearMap.zero_apply, map_sub, sub_zero, cc_chain, cc_zero, sub_self, map_zero,
      add_zero] at h ⊢
    exact h
  | succ m ih =>
    refine LinearMap.congr_fun (ext1 (f := (bd (m + 2) ∘ₗ hh (m + 2) + hh (m + 1) ∘ₗ bd (m + 1) : C ι (m + 2) →ₗ[ℤ] C ι (m + 2)))
      (g := LinearMap.id - cc (m + 2)) fun s => ?_)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [chainHomotopy_succ_single (m + 1)]
    have h := K_id (s 0) (m + 1) (single s 1 - cc (m + 2) (single s 1) - hh (m + 1) (bd (m + 1) (single s 1)))
    have h2 := ih (bd (m + 1) (single s 1))
    rw [bd_bd, map_zero, add_zero] at h2
    have hb : bd (m + 1) (single s 1 - cc (m + 2) (single s 1) - hh (m + 1) (bd (m + 1) (single s 1))) = 0 := by
      rw [map_sub, map_sub, h2, cc_chain]; abel
    rw [hb, map_zero, add_zero] at h
    exact (congrArg (· + hh (m + 1) (bd (m + 1) (single s 1))) h).trans (by abel)
end
end CechAcyclicModels
end PerfectRingCohomology
end
section

open CategoryTheory Function Finsupp
universe u
namespace PerfectRingCohomology
namespace CechAcyclicModels
noncomputable section
variable {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] (G : Finset ι ⥤ ModuleCat.{u} R)
set_option linter.unusedSectionVars false
theorem Gmm {S T U : Finset ι} (a : S ⟶ T) (b : T ⟶ U) (c : S ⟶ U) (y : G.obj S) :
    G.map b (G.map a y) = G.map c y := by
  rw [← ConcreteCategory.comp_apply, ← G.map_comp, Subsingleton.elim (a ≫ b) c]
theorem Gid {S : Finset ι} (a : S ⟶ S) (y : G.obj S) : G.map a y = y := by
  rw [Subsingleton.elim a (𝟙 S), G.map_id]; rfl
variable (Q : ∀ n, Tuple₂ ι n → Prop)
open Classical in
def ρ {n : ℕ} (x : cechCochains G Q n) (S : Finset ι) (t : Tuple₂ ι n) : G.obj S :=
  if h : Q n t ∧ im t ≤ S then G.map (homOfLE h.2) (x ⟨t, h.1⟩) else 0
def ev {n : ℕ} (x : cechCochains G Q n) (S : Finset ι) : C ι n →ₗ[ℤ] G.obj S :=
  linearCombination ℤ (ρ G Q x S)
theorem ev_single {n : ℕ} (x : cechCochains G Q n) (S : Finset ι) (t : Tuple₂ ι n) :
    ev G Q x S (single t 1) = ρ G Q x S t := by
  simp [ev]
def dual (Q' : ∀ n, Tuple₂ ι n → Prop) {n m : ℕ} (F : C ι n →ₗ[ℤ] C ι m) (x : cechCochains G Q' m) : cechCochains G Q n :=
  fun s => ev G Q' x (im s.1) (F (single s.1 1))
variable (Q' Q'' : ∀ n, Tuple₂ ι n → Prop)
theorem dual_sub {n m : ℕ} (F F' : C ι n →ₗ[ℤ] C ι m) (x : cechCochains G Q' m) :
    dual G Q Q' (F - F') x = dual G Q Q' F x - dual G Q Q' F' x := by
  funext s; simp [dual]
theorem dual_add {n m : ℕ} (F F' : C ι n →ₗ[ℤ] C ι m) (x : cechCochains G Q' m) :
    dual G Q Q' (F + F') x = dual G Q Q' F x + dual G Q Q' F' x := by
  funext s; simp [dual]
theorem dual_zero {n m : ℕ} (F : C ι n →ₗ[ℤ] C ι m) : dual G Q Q' F 0 = 0 := by
  have : ∀ S, ρ G Q' (0 : cechCochains G Q' m) S = 0 := fun S => by
    funext t; unfold ρ; split_ifs <;> simp
  funext s; simp [dual, ev, this]
theorem ev_map {n : ℕ} (x : cechCochains G Q n) {S T : Finset ι} (e : S ≤ T) (b : C ι n)
    (hb : b ∈ supported ℤ ℤ {u | im u ≤ S}) : G.map (homOfLE e) (ev G Q x S b) = ev G Q x T b := by
  refine eqOn_supp ((G.map (homOfLE e)).hom.toAddMonoidHom.toIntLinearMap ∘ₗ ev G Q x S) (ev G Q x T) _
    (fun u hu => ?_) b hb
  change G.map (homOfLE e) (ev G Q x S (single u 1)) = ev G Q x T (single u 1)
  have hu' : im u ≤ S := hu
  rw [ev_single, ev_single, ρ, ρ]
  by_cases hq : Q n u
  · rw [dif_pos ⟨hq, hu'⟩, dif_pos ⟨hq, le_trans hu' e⟩, Gmm]
  · rw [dif_neg (fun h => hq h.1), dif_neg (fun h => hq h.1), map_zero]
theorem dual_comp {n m k : ℕ} (F' : C ι n →ₗ[ℤ] C ι m) (F : C ι m →ₗ[ℤ] C ι k)
    (hF' : ∀ s, Q n s → F' (single s 1) ∈ supported ℤ ℤ {t | Q' m t ∧ im t ≤ im s})
    (hF : ∀ t, Q' m t → F (single t 1) ∈ supported ℤ ℤ {u | im u ≤ im t}) (x : cechCochains G Q'' k) :
    dual G Q Q' F' (dual G Q' Q'' F x) = dual G Q Q'' (F ∘ₗ F') x := by
  funext s
  simp only [dual, LinearMap.comp_apply]
  refine eqOn_supp (ev G Q' (dual G Q' Q'' F x) (im s.1)) (ev G Q'' x (im s.1) ∘ₗ F) _
    (fun t ht => ?_) _ (hF' s.1 s.2)
  have ht' : Q' m t ∧ im t ≤ im s.1 := ht
  rw [ev_single, LinearMap.comp_apply, ρ, dif_pos ht']
  exact ev_map G Q'' x ht'.2 _ (hF t ht'.1)
theorem dual_bd (hQ : ∀ n s (j : Fin (n + 2)), Q (n + 1) s → Q n (s ∘ j.succAbove)) (n : ℕ)
    (x : cechCochains G Q n) : (cech G Q hQ).d n x = dual G Q Q (bd n) x := by
  funext s
  change (Cx.alt (cechCochains G Q) (cechFace G Q hQ) (cechFace_cechFace G Q hQ)).d n x s = _
  rw [Cx.alt_d]
  simp only [dual, bd_single, map_sum, map_zsmul, ev_single, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ρ, dif_pos ⟨hQ n s.1 j s.2, img_face s.1 j⟩]; rfl
theorem dual_single {n : ℕ} (F : C ι n →ₗ[ℤ] C ι n) (s : {s // Q n s}) (hF : F (single s.1 1) = single s.1 1)
    (hQ : Q' n s.1) (x : cechCochains G Q' n) : dual G Q Q' F x s = x ⟨s.1, hQ⟩ := by
  rw [dual, hF, ev_single, ρ, dif_pos ⟨hQ, le_rfl⟩, Gid]
end
end CechAcyclicModels
end PerfectRingCohomology
end
section

open CategoryTheory Function Finsupp
universe u
namespace PerfectRingCohomology
namespace CechAcyclicModels
noncomputable section
variable {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] (G : Finset ι ⥤ ModuleCat.{u} R)
set_option linter.unusedSectionVars false
abbrev AllTuples : ∀ n, Tuple₂ ι n → Prop := fun _ _ => True
abbrev StrictMonoTuples₂ : ∀ n, Tuple₂ ι n → Prop := fun _ s => StrictMono s
def cs (n : ℕ) (y : (orderedCech G).X n) : (unorderedCech G).X n := dual G AllTuples StrictMonoTuples₂ (cc n) y
def hs (n : ℕ) (z : (unorderedCech G).X (n + 1)) : (unorderedCech G).X n := dual G AllTuples AllTuples (hh n) z
theorem dU (n : ℕ) (x : (unorderedCech G).X n) : (unorderedCech G).d n x = dual G AllTuples AllTuples (bd n) x :=
  dual_bd G AllTuples _ n x
theorem dO (n : ℕ) (x : (orderedCech G).X n) : (orderedCech G).d n x = dual G StrictMonoTuples₂ StrictMonoTuples₂ (bd n) x :=
  dual_bd G StrictMonoTuples₂ _ n x
theorem bdU (n : ℕ) (s : Tuple₂ ι (n + 1)) (_ : AllTuples (n + 1) s) :
    bd n (single s 1) ∈ supported ℤ ℤ {t | AllTuples n t ∧ im t ≤ im s} :=
  bd_supp n s AllTuples (fun _ _ _ _ => trivial) trivial
theorem P_eq (n : ℕ) (z : (unorderedCech G).X n) : (cechOrderedProjection G).f n z = dual G StrictMonoTuples₂ AllTuples LinearMap.id z := by
  funext s; exact (dual_single G StrictMonoTuples₂ AllTuples _ s rfl trivial z).symm
theorem cs_P (n : ℕ) (z : (unorderedCech G).X n) : cs G n ((cechOrderedProjection G).f n z) = dual G AllTuples AllTuples (cc n) z :=
  (congrArg (dual G AllTuples StrictMonoTuples₂ (cc n)) (P_eq G n z)).trans
    (dual_comp G AllTuples StrictMonoTuples₂ AllTuples (cc n) LinearMap.id (fun s _ => cc_supp n s)
      (fun t _ => single_supp (le_refl (im t))) z)
theorem cs_chain (n : ℕ) (y : (orderedCech G).X n) : cs G (n + 1) ((orderedCech G).d n y) = (unorderedCech G).d n (cs G n y) :=
  (congrArg (cs G (n + 1)) (dO G n y)).trans
    ((dual_comp G AllTuples StrictMonoTuples₂ StrictMonoTuples₂ (cc (n + 1)) (bd n) (fun s _ => cc_supp (n + 1) s) (fun t _ => bd_supp' n t) y).trans
      ((congrArg (fun F => dual G AllTuples StrictMonoTuples₂ F y) (LinearMap.ext (cc_chain n))).trans
        ((dual_comp G AllTuples AllTuples StrictMonoTuples₂ (bd n) (cc n) (bdU n)
          (fun t _ => supp_mono (cc_supp n t) fun _ h => h.2) y).symm.trans (dU G n _).symm)))
theorem P_cs (n : ℕ) (y : (orderedCech G).X n) : (cechOrderedProjection G).f n (cs G n y) = y := by
  funext s
  change dual G AllTuples StrictMonoTuples₂ (cc n) y ⟨s.1, trivial⟩ = y s
  exact dual_single G AllTuples StrictMonoTuples₂ (cc n) ⟨s.1, trivial⟩ (cc_id n s.1 s.2) s.2 y
theorem cech_cochain_homotopy (n : ℕ) (z : cechCochains G AllTuples (n + 1)) : z - dual G AllTuples AllTuples (cc (n + 1)) z =
    dual G AllTuples AllTuples (bd n) (dual G AllTuples AllTuples (hh n) z) + dual G AllTuples AllTuples (hh (n + 1)) (dual G AllTuples AllTuples (bd (n + 1)) z) := by
  have e3 : hh n ∘ₗ bd n + bd (n + 1) ∘ₗ hh (n + 1) = (LinearMap.id - cc (n + 1) : C ι (n + 1) →ₗ[ℤ] C ι (n + 1)) :=
    LinearMap.ext fun a => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
      rw [← bd_hh_add_hh_bd n a]; exact add_comm _ _
  have hz : dual G AllTuples AllTuples LinearMap.id z = z := funext fun s => dual_single G AllTuples AllTuples _ s rfl trivial z
  rw [dual_comp G AllTuples AllTuples AllTuples (bd n) (hh n) (bdU n) (fun t _ => hh_mem_supported n t),
    dual_comp G AllTuples AllTuples AllTuples (hh (n + 1)) (bd (n + 1))
      (fun s _ => supp_mono (hh_mem_supported (n + 1) s) fun _ h => ⟨trivial, h⟩) (fun t _ => bd_supp' (n + 1) t),
    ← dual_add, e3, dual_sub, hz]
theorem cech_section_comp_degree_zero (z : (unorderedCech G).X 0) : cs G 0 ((cechOrderedProjection G).f 0 z) = z :=
  (cs_P G 0 z).trans (funext fun s => dual_single G AllTuples AllTuples (cc 0) s rfl trivial z)
end
end CechAcyclicModels
open CechAcyclicModels in
theorem cechUnorderedEqOrdered_holds : T.CechUnorderedEqOrdered := by
  intro R _ ι _ G n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := (unorderedCech G).cl_surj n x
    rw [Cx.Hom.H_cl, Cx.cl_eq_zero] at hx
    rw [Cx.cl_eq_zero]
    cases n with
    | zero =>
      have h0 : (cechOrderedProjection G).f 0 z.1 = 0 := (Submodule.mem_bot R).1 hx
      show z.1 ∈ (⊥ : Submodule R _)
      rw [Submodule.mem_bot, ← cech_section_comp_degree_zero G z.1, h0]
      exact dual_zero G _ _ _
    | succ m =>
      obtain ⟨w, hw⟩ : ∃ w, (orderedCech G).d m w = (cechOrderedProjection G).f (m + 1) z.1 := hx
      refine ⟨cs G m w + hs G m z.1, ?_⟩
      have hz : dual G AllTuples AllTuples (bd (m + 1)) z.1 = 0 := (dU G (m + 1) z.1).symm.trans z.2
      have H := cech_cochain_homotopy G m z.1
      rw [hz, dual_zero, add_zero] at H
      have ea : (unorderedCech G).d m (cs G m w) = dual G AllTuples AllTuples (cc (m + 1)) z.1 :=
        (cs_chain G m w).symm.trans ((congrArg (cs G (m + 1)) hw).trans (cs_P G (m + 1) z.1))
      have eb : (unorderedCech G).d m (hs G m z.1) = dual G AllTuples AllTuples (bd m) (dual G AllTuples AllTuples (hh m) z.1) := dU G m _
      have H' : dual G AllTuples AllTuples (cc (m + 1)) z.1 + dual G AllTuples AllTuples (bd m) (dual G AllTuples AllTuples (hh m) z.1) = z.1 := by
        rw [← H]; exact add_sub_cancel _ _
      exact ((unorderedCech G).d m).map_add _ _ |>.trans ((congrArg₂ (· + ·) ea eb).trans H')
  · intro y
    obtain ⟨y, rfl⟩ := (orderedCech G).cl_surj n y
    have hc : (unorderedCech G).d n (cs G n y.1) = 0 := by
      rw [← cs_chain]
      exact (congrArg (cs G (n + 1)) y.2).trans (dual_zero G _ _ _)
    refine ⟨(unorderedCech G).cl n ⟨cs G n y.1, hc⟩, ?_⟩
    rw [Cx.Hom.H_cl]
    congr 1
    exact Subtype.ext (P_cs G n y.1)
end PerfectRingCohomology
end
