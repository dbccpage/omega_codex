import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.EpsilonFromTrace
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open LocalCorrespondence (WD)
open Matrix

section cls
variable {x : LocalCorrespondence.LF}

def IrreducibleTraces (x : LocalCorrespondence.LF) : Set (x.W → ℂ) := {c | ∃ (n : ℕ) (u : WD x n), u.Irr ∧ u.N = 0 ∧ u.tr = c}

abbrev VirtualWeilClass (x : LocalCorrespondence.LF) := (x.W → ℂ) →₀ ℤ

def irreducibleTraceDim {c : x.W → ℂ} (h : c ∈ IrreducibleTraces x) : ℕ := Classical.choose h
def rep {c : x.W → ℂ} (h : c ∈ IrreducibleTraces x) : WD x (irreducibleTraceDim h) := Classical.choose (Classical.choose_spec h)
theorem rep_spec {c : x.W → ℂ} (h : c ∈ IrreducibleTraces x) : (rep h).Irr ∧ (rep h).N = 0 ∧ (rep h).tr = c :=
  Classical.choose_spec (Classical.choose_spec h)

theorem hom_tr_right (ha : ArtinGalois.EL.WDa) {n m m' : ℕ} (V : WD x n) (U : WD x m) (U' : WD x m') (h : U.tr = U'.tr) :
    ArtinGalois.EL.hom V U = ArtinGalois.EL.hom V U' := by
  rw [((ha x).2.2.1 n m V U).1, ((ha x).2.2.1 n m' V U').1]
  have := (ha x).2.2.2.1 1 1 n (fun _ => m) (fun _ => m') (fun _ => U) (fun _ => U') V (by simp [h])
  simpa using this

theorem hom_tr_left (ha : ArtinGalois.EL.WDa) {n n' m : ℕ} (V : WD x n) (V' : WD x n') (U : WD x m) (h : V.tr = V'.tr) :
    ArtinGalois.EL.hom V U = ArtinGalois.EL.hom V' U := by
  have := (ha x).2.2.2.1 1 1 m (fun _ => n) (fun _ => n') (fun _ => V) (fun _ => V') U (by simp [h])
  simpa using this

theorem hom_dec (ha : ArtinGalois.EL.WDa) {n m k : ℕ} (V : WD x n) {d : Fin k → ℕ} (U : ∀ i, WD x (d i))
    (hU : ∀ i, (U i).Irr) (hV : V.tr = ∑ i, (U i).tr) (u : WD x m) (hu : u.Irr) :
    ArtinGalois.EL.hom V u = ∑ i, if (U i).tr = u.tr then 1 else 0 := by
  have := (ha x).2.2.2.1 1 k m (fun _ => n) d (fun _ => V) U u (by simp [hV])
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [((ha x).2.2.1 _ _ (U i) u).2 (hU i) hu]

def classMultiplicity (V : Σ n, WD x n) (c : x.W → ℂ) : ℤ := if h : c ∈ IrreducibleTraces x then (ArtinGalois.EL.hom V.2 (rep h) : ℤ) else 0

theorem classMultiplicity_finite_support (ha : ArtinGalois.EL.WDa) (V : Σ n, WD x n) : (Function.support (classMultiplicity V)).Finite := by
  obtain ⟨k, d, U, hU, hV⟩ := (ha x).2.1 V.1 V.2
  refine (Set.finite_range fun i => (U i).tr).subset fun c hc => ?_
  simp only [Function.mem_support, classMultiplicity] at hc
  split_ifs at hc with h
  · obtain ⟨hi, -, ht⟩ := rep_spec h
    rw [hom_dec ha V.2 U (fun i => (hU i).1) hV _ hi, ht] at hc
    by_contra hne
    apply hc
    rw [Finset.sum_eq_zero]; · simp
    intro i _
    rw [if_neg]; exact fun e => hne ⟨i, e⟩
  · exact absurd rfl hc

def cls (ha : ArtinGalois.EL.WDa) {n : ℕ} (V : WD x n) : VirtualWeilClass x := Finsupp.ofSupportFinite _ (classMultiplicity_finite_support ha ⟨n, V⟩)

theorem cls_apply (ha : ArtinGalois.EL.WDa) {n : ℕ} (V : WD x n) (c : x.W → ℂ) : cls ha V c = classMultiplicity ⟨n, V⟩ c := rfl

theorem cls_irr (ha : ArtinGalois.EL.WDa) {n m : ℕ} (V : WD x n) (u : WD x m) (hu : u.Irr) (hN : u.N = 0) :
    cls ha V u.tr = ArtinGalois.EL.hom V u := by
  have h : u.tr ∈ IrreducibleTraces x := ⟨m, u, hu, hN, rfl⟩
  rw [cls_apply, classMultiplicity, dif_pos h]
  simp only
  rw [hom_tr_right ha V (rep h) u (rep_spec h).2.2]

theorem cls_out (ha : ArtinGalois.EL.WDa) {n : ℕ} (V : WD x n) (c : x.W → ℂ) (h : c ∉ IrreducibleTraces x) : cls ha V c = 0 := by
  rw [cls_apply, classMultiplicity, dif_neg h]

theorem cls_eq_sum (ha : ArtinGalois.EL.WDa) {n k : ℕ} (V : WD x n) {d : Fin k → ℕ} (U : ∀ i, WD x (d i))
    (hU : ∀ i, (U i).Irr ∧ (U i).N = 0) (hV : V.tr = ∑ i, (U i).tr) :
    cls ha V = ∑ i, Finsupp.single (U i).tr 1 := by
  ext c
  rw [Finsupp.finsetSum_apply]
  by_cases h : c ∈ IrreducibleTraces x
  · obtain ⟨hi, hN, ht⟩ := rep_spec h
    rw [← ht, cls_irr ha V _ hi hN, hom_dec ha V U (fun i => (hU i).1) hV _ hi]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.single_apply]
  · rw [cls_out ha V c h, eq_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact h ⟨_, U i, (hU i).1, (hU i).2, rfl⟩

def trC (f : VirtualWeilClass x) : x.W → ℂ := f.sum fun c a => (a : ℂ) • c

theorem classTrace_add (f g : VirtualWeilClass x) : trC (f + g) = trC f + trC g := by
  unfold trC; rw [Finsupp.sum_add_index'] <;> intros <;> simp [add_smul]

theorem classTrace_single (c : x.W → ℂ) (a : ℤ) : trC (Finsupp.single c a) = (a : ℂ) • c := by
  unfold trC; rw [Finsupp.sum_single_index]; simp

theorem classTrace_sum {k : ℕ} (f : Fin k → VirtualWeilClass x) : trC (∑ i, f i) = ∑ i, trC (f i) := by
  induction k with
  | zero => simp [trC]
  | succ k ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, classTrace_add, ih]

theorem classTrace_class (ha : ArtinGalois.EL.WDa) {n : ℕ} (V : WD x n) : trC (cls ha V) = V.tr := by
  obtain ⟨k, d, U, hU, hV⟩ := (ha x).2.1 n V
  rw [cls_eq_sum ha V U hU hV, classTrace_sum, hV]
  simp [classTrace_single]

theorem cls_sums (ha : ArtinGalois.EL.WDa) {k l : ℕ} {d : Fin k → ℕ} {d' : Fin l → ℕ} (V : ∀ i, WD x (d i))
    (V' : ∀ j, WD x (d' j)) (h : ∑ i, (V i).tr = ∑ j, (V' j).tr) : ∑ i, cls ha (V i) = ∑ j, cls ha (V' j) := by
  ext c
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  by_cases hc : c ∈ IrreducibleTraces x
  · obtain ⟨hi, hN, ht⟩ := rep_spec hc
    rw [← ht]
    simp only [cls_irr ha _ _ hi hN]
    exact_mod_cast (ha x).2.2.2.1 k l _ d d' V V' (rep hc) h
  · simp [cls_out ha _ c hc]

theorem cls_of_tr (ha : ArtinGalois.EL.WDa) {n m : ℕ} (V : WD x n) (V' : WD x m) (h : V.tr = V'.tr) : cls ha V = cls ha V' := by
  have := cls_sums ha (k := 1) (l := 1) (fun _ => V) (fun _ => V') (by simp [h])
  simpa using this

def ip (f g : VirtualWeilClass x) : ℤ := f.sum fun c a => a * g c

theorem classInner_add_left (f f' g : VirtualWeilClass x) : ip (f + f') g = ip f g + ip f' g := by
  unfold ip; rw [Finsupp.sum_add_index'] <;> intros <;> ring

theorem class_ip_single_left (c : x.W → ℂ) (a : ℤ) (g : VirtualWeilClass x) : ip (Finsupp.single c a) g = a * g c := by
  unfold ip; rw [Finsupp.sum_single_index]; ring

theorem classInner_zero_left (g : VirtualWeilClass x) : ip 0 g = 0 := by simp [ip]

theorem classInner_comm (f g : VirtualWeilClass x) : ip f g = ip g f := by
  unfold ip
  rw [Finsupp.sum_of_support_subset f (Finset.subset_union_left (s₂ := g.support)) _ (by intros; ring),
    Finsupp.sum_of_support_subset g (Finset.subset_union_right (s₁ := f.support)) _ (by intros; ring),
    Finset.union_comm]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem classInner_add_right (f g g' : VirtualWeilClass x) : ip f (g + g') = ip f g + ip f g' := by
  rw [classInner_comm, classInner_add_left, classInner_comm g, classInner_comm g']

theorem class_ip_neg_left (f g : VirtualWeilClass x) : ip (-f) g = - ip f g := by
  have := classInner_add_left f (-f) g
  rw [add_neg_cancel, classInner_zero_left] at this; linarith

theorem classInner_neg_right (f g : VirtualWeilClass x) : ip f (-g) = - ip f g := by rw [classInner_comm, class_ip_neg_left, classInner_comm]

theorem classInner_sub_left (f f' g : VirtualWeilClass x) : ip (f - f') g = ip f g - ip f' g := by
  rw [sub_eq_add_neg, classInner_add_left, class_ip_neg_left]; ring

theorem classInner_sub_right (f g g' : VirtualWeilClass x) : ip f (g - g') = ip f g - ip f g' := by
  rw [sub_eq_add_neg, classInner_add_right, classInner_neg_right]; ring

theorem classInner_sum_left {k : ℕ} (f : Fin k → VirtualWeilClass x) (g : VirtualWeilClass x) : ip (∑ i, f i) g = ∑ i, ip (f i) g := by
  induction k with
  | zero => simp [classInner_zero_left]
  | succ k ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, classInner_add_left, ih]

theorem classInner_self_nonneg (f : VirtualWeilClass x) : 0 ≤ ip f f := by
  unfold ip; exact Finset.sum_nonneg fun c _ => mul_self_nonneg _

theorem eq_zero_of_classInner_self_eq_zero {f : VirtualWeilClass x} (h : ip f f = 0) : f = 0 := by
  unfold ip Finsupp.sum at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_self_nonneg _)] at h
  ext c
  by_cases hc : c ∈ f.support
  · exact mul_self_eq_zero.1 (h c hc)
  · simpa using hc

theorem hom_eq_classInner (ha : ArtinGalois.EL.WDa) {n m : ℕ} (V : WD x n) (U : WD x m) :
    (ArtinGalois.EL.hom V U : ℤ) = ip (cls ha V) (cls ha U) := by
  obtain ⟨k, d, W, hW, hV⟩ := (ha x).2.1 n V
  rw [cls_eq_sum ha V W hW hV, classInner_sum_left]
  simp only [class_ip_single_left, one_mul]
  have := (ha x).2.2.2.1 1 k m (fun _ => n) d (fun _ => V) W U (by simp [hV])
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  rw [this]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cls_irr ha U (W i) (hW i).1 (hW i).2, ((ha x).2.2.1 _ _ (W i) U).1]

end cls
end ArtinGaloisProofs.WeilDeligneLocalComparison
