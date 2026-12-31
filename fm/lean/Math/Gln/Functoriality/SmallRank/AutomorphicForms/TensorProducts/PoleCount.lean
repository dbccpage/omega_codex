import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open AutomorphicTensorProduct.TowerSupportLifts (SegmentPoleCount)
def clebschGordanLengths (a b : ℕ) : Multiset ℕ := (Finset.range (min a b + 1)).val.map fun i => a + b - 2 * i
theorem sum_map_clebschGordanLengths (a b : ℕ) (f : ℕ → ℕ) : ((clebschGordanLengths a b).map f).sum = ∑ i ∈ Finset.range (min a b + 1), f (a + b - 2 * i) := by
  simp [clebschGordanLengths, Finset.sum, Multiset.map_map]
theorem count_clebschGordanLengths (a b l : ℕ) : (clebschGordanLengths a b).count l = if ∃ i ≤ min a b, l + 2 * i = a + b then 1 else 0 := by
  have nd : (clebschGordanLengths a b).Nodup := Multiset.Nodup.map_on (fun i hi j hj e => by
    have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hj; omega) (Finset.range _).nodup
  rw [Multiset.count_eq_of_nodup nd]
  refine if_congr ?_ rfl rfl
  simp only [clebschGordanLengths, Multiset.mem_map, Finset.mem_val, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, hi, e⟩; exact ⟨i, by omega, by omega⟩
theorem count_triple_clebschGordanLengths (a b c l : ℕ) : ((clebschGordanLengths a b).bind (clebschGordanLengths c)).count l =
    if (a + b + c + l) % 2 = 0 ∧ l ≤ a + b + c ∧ c ≤ a + b + l then
      min (min a b) (min ((a + b + c - l) / 2) ((a + b + l - c) / 2)) + 1 - (a + b - c - l) / 2 else 0 := by
  rw [Multiset.count_bind, sum_map_clebschGordanLengths]
  simp only [count_clebschGordanLengths]
  rw [← Finset.card_filter]
  split_ifs with h
  · have : (Finset.range (min a b + 1)).filter (fun i => ∃ i' ≤ min c (a + b - 2 * i), l + 2 * i' = c + (a + b - 2 * i)) =
        Finset.Icc ((a + b - c - l) / 2) (min (min a b) (min ((a + b + c - l) / 2) ((a + b + l - c) / 2))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, i', h2, h3⟩; omega
      · intro h1
        exact ⟨by omega, (c + (a + b - 2 * i) - l) / 2, by omega, by omega⟩
    rw [this, Nat.card_Icc]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i hi ⟨i', h2, h3⟩
    have := Finset.mem_range.1 hi
    omega
theorem triple_count_symm (a b c l h : ℕ) (e : a + b + c + l = 2 * h) :
    (if l ≤ h ∧ c ≤ h then min (min a b) (min (h - l) (h - c)) + 1 - (h - c - l) else 0) =
    (if l ≤ h ∧ a ≤ h then min (min b c) (min (h - l) (h - a)) + 1 - (h - a - l) else 0) := by
  rcases le_total a b with p1 | p1 <;> rcases le_total b c with p2 | p2 <;> rcases le_total a c with p3 | p3 <;>
    rcases le_total l c with p4 | p4 <;> rcases le_total l a with p5 | p5 <;>
    simp only [min_eq_left, min_eq_right, p1, p2, p3, p4, p5, Nat.sub_le_sub_left] <;> split_ifs <;> omega
theorem clebschGordanLengths_assoc (a b c : ℕ) : (clebschGordanLengths a b).bind (clebschGordanLengths c) = (clebschGordanLengths b c).bind (clebschGordanLengths a) := by
  ext l
  rw [count_triple_clebschGordanLengths, count_triple_clebschGordanLengths]
  by_cases e : (a + b + c + l) % 2 = 0
  · obtain ⟨h, e'⟩ : ∃ h, a + b + c + l = 2 * h := ⟨(a + b + c + l) / 2, by omega⟩
    have := triple_count_symm a b c l h e'
    have q1 : (a + b + c - l) / 2 = h - l := by omega
    have q2 : (a + b + l - c) / 2 = h - c := by omega
    have q3 : (a + b - c - l) / 2 = h - c - l := by omega
    have q4 : (b + c + a - l) / 2 = h - l := by omega
    have q5 : (b + c + l - a) / 2 = h - a := by omega
    have q6 : (b + c - a - l) / 2 = h - a - l := by omega
    rw [q1, q2, q3, q4, q5, q6]
    have c1 : (l ≤ a + b + c ∧ c ≤ a + b + l) ↔ (l ≤ h ∧ c ≤ h) := by omega
    have c2 : (l ≤ b + c + a ∧ a ≤ b + c + l) ↔ (l ≤ h ∧ a ≤ h) := by omega
    have c3 : (b + c + a + l) % 2 = 0 := by omega
    simp only [e, c3, true_and, c1, c2]
    exact this
  · have c3 : ¬ (b + c + a + l) % 2 = 0 := by omega
    simp [e, c3]
theorem clebschGordanLengths_comm (a b : ℕ) : clebschGordanLengths a b = clebschGordanLengths b a := by simp [clebschGordanLengths, add_comm, min_comm]
theorem sum_ite_eq_sum_clebschGordanLengths (a b J : ℕ) (h : a + b < J) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range J, (if ∃ i ≤ min a b, j + 2 * i = a + b then f j else 0) = ((clebschGordanLengths a b).map f).sum := by
  rw [sum_map_clebschGordanLengths, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j => (a + b - j) / 2) (fun i => a + b - 2 * i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨h1, i, h2, h3⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_range.2 (by omega)
  · intro i hi
    have := Finset.mem_range.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), i, by omega, by omega⟩
  · intro j hj
    obtain ⟨h1, i, h2, h3⟩ := Finset.mem_filter.1 hj
    show a + b - 2 * ((a + b - j) / 2) = j
    omega
  · intro i hi
    have := Finset.mem_range.1 hi
    show (a + b - (a + b - 2 * i)) / 2 = i
    omega
  · intro j hj
    obtain ⟨h1, i, h2, h3⟩ := Finset.mem_filter.1 hj
    congr 1
    omega
theorem multiset_sum_finset_sum_comm {α β : Type*} (M : Multiset α) (s : Finset β) (f : α → β → ℕ) :
    (M.map fun a => ∑ b ∈ s, f a b).sum = ∑ b ∈ s, (M.map fun a => f a b).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih, Finset.sum_add_distrib]
theorem multiset_sum_map_sum_comm {α β : Type*} (M : Multiset α) (N : Multiset β) (f : α → β → ℕ) :
    (M.map fun a => (N.map fun b => f a b).sum).sum = (N.map fun b => (M.map fun a => f a b).sum).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih, Multiset.sum_map_add]
theorem count_eq_sum_map_ite {α : Type*} [DecidableEq α] (M : Multiset α) (b : α) : M.count b = (M.map fun a => if a = b then 1 else 0).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    by_cases e : a = b
    · subst e; simp [ih]; omega
    · simp [ih, Multiset.count_cons, e, Ne.symm e]
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open AutomorphicTensorProduct.TowerSupportLifts (SegmentPoleCount)
variable {x : Pt}
def pairPoleIndicator (χ : Chr x) (q t : Cl x × ℕ) (z : ℂ) (l : ℕ) : ℕ := if tw (nu x (z + (l : ℂ) / 2) * χ) q.1 = mirrorClass t.1 then 1 else 0
theorem character_inv_inv (c : Chr x) : c⁻¹⁻¹ = c := MonoidHom.ext fun u => by simp
theorem add_half_sub_eq_cast_half (a b i : ℕ) (h : 2 * i ≤ a + b) (z : ℂ) : z + ((a + b : ℂ) / 2 - i) = z + ((a + b - 2 * i : ℕ) : ℂ) / 2 := by
  rw [Nat.cast_sub h]; push_cast; ring
theorem FF_singleton_eq_pairPoleIndicator (χ : Chr x) (q t : Cl x × ℕ) (z : ℂ) (l : ℕ) : FF {t.1} {tw χ q.1} (z + (l : ℂ) / 2) = pairPoleIndicator χ q t z l := by
  rw [twistDualCount_comm, twistDualCount_singleton, pairPoleIndicator, tw_tw]
theorem poleCount_clebschGordan_left {p : Cl x × ℕ} {χ : Chr x} (hc : cc p.1 = χ) (q t : Cl x × ℕ) (z : ℂ) :
    ((cg1 p q).map fun r => SegmentPoleCount {t} {r} z).sum = (((clebschGordanLengths p.2 q.2).bind (clebschGordanLengths t.2)).map (pairPoleIndicator χ q t z)).sum := by
  have e : ((cg1 p q).map fun r => SegmentPoleCount {t} {r} z).sum = ∑ i ∈ Finset.range (min p.2 q.2 + 1),
      SegmentPoleCount {t} {(tw (cc p.1) q.1, p.2 + q.2 - 2 * i)} z := by simp [cg1, Finset.sum, Multiset.map_map]
  rw [e, Multiset.map_bind, Multiset.sum_bind, sum_map_clebschGordanLengths, hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_map_clebschGordanLengths]
  simp only [SegmentPoleCount, Multiset.map_singleton, Multiset.sum_singleton]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [add_half_sub_eq_cast_half _ _ _ (by omega), FF_singleton_eq_pairPoleIndicator]
theorem poleCount_clebschGordan_right {MA MZ Mt : Multiset (Cl x × ℕ)} {χ : Chr x} (kχ : Continuous χ) {p : Cl x × ℕ} (hp : p.1 = ch χ)
    (hE : ∀ χ : Chr x, Continuous χ → ∀ j, MA.count (ch χ, j) = clebschGordanMultiplicity MZ Mt χ j) (z : ℂ) :
    (MA.map fun a => ∑ i ∈ Finset.range (min p.2 a.2 + 1), FF {p.1} {a.1} (z + ((p.2 + a.2 : ℂ) / 2 - i))).sum =
      (MZ.map fun q => (Mt.map fun t => (((clebschGordanLengths q.2 t.2).bind (clebschGordanLengths p.2)).map (pairPoleIndicator χ q t z)).sum).sum).sum := by
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J, (∀ a ∈ MA, a.2 < J) ∧ ∀ q ∈ MZ, ∀ t ∈ Mt, q.2 + t.2 < J := by
    refine ⟨(MA.map Prod.snd).sum + (MZ.map Prod.snd).sum + (Mt.map Prod.snd).sum + 1, fun a m => ?_, fun q m t m' => ?_⟩
    · have : a.2 ≤ _ := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.snd m); omega
    · have : q.2 ≤ _ := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.snd m)
      have : t.2 ≤ _ := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.snd m'); omega
  let η : ℕ → ℕ → Chr x := fun j i => (nu x (z + ((p.2 + j : ℂ) / 2 - i)) * χ)⁻¹
  have kη : ∀ j i, Continuous (η j i) := fun j i => AutomorphicTensorProduct.TensorLocalData.cont_inv' (AutomorphicTensorProduct.TensorLocalData.cont_mul (nu_cont _) kχ)
  have s1 : ∀ a ∈ MA, (∑ i ∈ Finset.range (min p.2 a.2 + 1), FF {p.1} {a.1} (z + ((p.2 + a.2 : ℂ) / 2 - i))) =
      ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (min p.2 j + 1), if a = (ch (η j i), j) then 1 else 0 := fun a m => by
    refine Eq.trans ?_ (Finset.sum_eq_single a.2 ?_ ?_).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [twistDualCount_singleton, hp, twist_charClass]
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · refine Prod.ext ?_ rfl
        show a.1 = ch (nu x _ * χ)⁻¹
        rw [← classDual_character, e, mirrorClass_mirrorClass]
      · rw [e]; show _ = mirrorClass (ch (η a.2 i)); rw [classDual_character]; simp only [η, character_inv_inv]
    · intro j _ hj
      refine Finset.sum_eq_zero fun i _ => if_neg fun e => hj ?_
      rw [e]
    · intro h; exact absurd (Finset.mem_range.2 (hJ1 a m)) h
  have s2 : (MA.map fun a => ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (min p.2 j + 1), if a = (ch (η j i), j) then 1 else 0).sum =
      ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (min p.2 j + 1), clebschGordanMultiplicity MZ Mt (η j i) j := by
    rw [multiset_sum_finset_sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [multiset_sum_finset_sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hE _ (kη j i) j, count_eq_sum_map_ite]
  rw [Multiset.map_congr rfl s1, s2]
  simp only [clebschGordanMultiplicity]
  refine Eq.trans (b := (MZ.map fun q => (Mt.map fun t => ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (min p.2 j + 1),
    if tw (η j i)⁻¹ q.1 = mirrorClass t.1 ∧ ∃ i ≤ min q.2 t.2, j + 2 * i = q.2 + t.2 then 1 else 0).sum).sum) (by simp only [multiset_sum_finset_sum_comm]) ?_
  refine congrArg _ (Multiset.map_congr rfl fun q m => congrArg _ (Multiset.map_congr rfl fun t m' => ?_))
  rw [Multiset.map_bind, Multiset.sum_bind, ← sum_ite_eq_sum_clebschGordanLengths _ _ J (hJ2 q m t m')]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : ∃ i ≤ min q.2 t.2, j + 2 * i = q.2 + t.2
  · rw [if_pos hj, sum_map_clebschGordanLengths]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [pairPoleIndicator, ← add_half_sub_eq_cast_half _ _ _ (by omega)]
    simp only [η, character_inv_inv, hj, and_true]
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun i _ => if_neg fun e => hj e.2
theorem sum_PO_cgM_eq_PO {MX MZ Mt MA : Multiset (Cl x × ℕ)} (hX : ∀ p ∈ MX, dm p.1 = 1)
    (hE : ∀ χ : Chr x, Continuous χ → ∀ j, MA.count (ch χ, j) = clebschGordanMultiplicity MZ Mt χ j) (z : ℂ) :
    ((cgM MX MZ).map fun r => SegmentPoleCount Mt {r} z).sum = SegmentPoleCount MX MA z := by
  rw [cgM, Multiset.map_bind, Multiset.sum_bind, SegmentPoleCount]
  refine congrArg _ (Multiset.map_congr rfl fun p m => ?_)
  obtain ⟨χ, kχ, e⟩ := exists_charClass_of_dim_eq_one (hX p m)
  rw [poleCount_clebschGordan_right kχ e.symm hE z, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
  have e1 : ∀ r, SegmentPoleCount Mt {r} z = (Mt.map fun t => SegmentPoleCount {t} {r} z).sum := fun r => by simp [SegmentPoleCount]
  simp only [e1]
  rw [multiset_sum_map_sum_comm]
  refine congrArg _ (Multiset.map_congr rfl fun t _ => ?_)
  rw [poleCount_clebschGordan_left (by rw [← e, centralChar_charClass kχ])]
  rw [clebschGordanLengths_assoc]
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open AutomorphicTensorProduct.TowerSupportLifts (SegmentPoleCount)
section loc
variable {x : Pt} {ψ : AddChar x.K Circle} {a : Cl x} {M N : Multiset (Cl x × ℕ)} {p : Cl x × ℕ}
theorem segments_isUnlinkedSegmentProduct (G : GoodPsi x ψ) (h : 0 < dm a) (w : IsGenericClass ψ a) : IsUnlinkedSegmentProduct a (sg a) :=
  Classical.epsilon_spec (exists_isUnlinkedSegmentProduct G h w)
theorem exists_eq_twist_of_mem_string (h : a ∈ str p) : ∃ z : ℂ, a = tw (nu x z) p.1 := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h; exact ⟨_, rfl⟩
theorem str_ne (p : Cl x × ℕ) : ∃ a, a ∈ str p :=
  ⟨_, Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩
theorem cus_bind_str_of_cuspidalMultisegment (c : CuspidalMultisegment M) : AllCuspidal (M.bind str) := fun a m => by
  obtain ⟨p, hp, h⟩ := Multiset.mem_bind.1 m
  obtain ⟨z, rfl⟩ := exists_eq_twist_of_mem_string h
  exact (c p hp).tw (nu_cont z)
theorem unlinked_multisegment_ext (G : GoodPsi x ψ) (c : CuspidalMultisegment M) (u : IsUnlinked M) (c' : CuspidalMultisegment N) (u' : IsUnlinked N) (e : M.bind str = N.bind str) : M = N := by
  by_cases h0 : M.bind str = 0
  · have : ∀ {K : Multiset (Cl x × ℕ)}, K.bind str = 0 → K = 0 := fun {K} h => by
      refine Multiset.eq_zero_of_forall_notMem fun p m => ?_
      obtain ⟨a, ha⟩ := str_ne p
      have := Multiset.mem_bind.2 ⟨p, m, ha⟩
      simp [h] at this
    rw [this h0, this (e.symm.trans h0)]
  · obtain ⟨g, -, w, es⟩ := exists_gen G (cus_bind_str_of_cuspidalMultisegment c) h0
    exact ((isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, c', u', es.trans e⟩).uniq ((isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, c, u, es⟩)
theorem dm_eq_one_of_ps_bind_str (h : PS (M.bind str)) : ∀ p ∈ M, dm p.1 = 1 := fun p m => by
  obtain ⟨a, ha⟩ := str_ne p
  obtain ⟨z, e⟩ := exists_eq_twist_of_mem_string ha
  have := h a (Multiset.mem_bind.2 ⟨p, m, ha⟩)
  rwa [e, rank_class_twist (nu_cont z)] at this
theorem mem_cgM {r : Cl x × ℕ} : r ∈ cgM M N ↔ ∃ p ∈ M, ∃ q ∈ N, ∃ i ≤ min p.2 q.2, r = (tw (cc p.1) q.1, p.2 + q.2 - 2 * i) := by
  simp only [cgM, cg1, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val, Finset.mem_range]
  constructor
  · rintro ⟨p, hp, q, hq, i, hi, rfl⟩; exact ⟨p, hp, q, hq, i, by omega, rfl⟩
  · rintro ⟨p, hp, q, hq, i, hi, rfl⟩; exact ⟨p, hp, q, hq, i, by omega, rfl⟩
theorem cuspidalMultisegment_cgM (c : CuspidalMultisegment M) (c' : CuspidalMultisegment N) : CuspidalMultisegment (cgM M N) := fun r m => by
  obtain ⟨p, hp, q, hq, i, -, rfl⟩ := mem_cgM.1 m
  exact (c' q hq).tw (cc_cont (c p hp).pos)
theorem dm_pos_of_unlinked_singleton (h : IsUnlinkedSegmentProduct a {p}) : 0 < dm a := by
  obtain ⟨-, -, l, e, s⟩ := isUnlinkedSegmentProduct_iff_exists_list.1 h
  refine pos_of_sq ?_ s
  rintro e'
  rw [List.map_eq_nil_iff] at e'
  subst e'
  simp at e
theorem PO_bind_bind {I J : Type*} (D : Multiset I) (E : Multiset J) (F : I → Multiset (Cl x × ℕ)) (H : J → Multiset (Cl x × ℕ)) (z : ℂ) :
    SegmentPoleCount (D.bind F) (E.bind H) z = (D.map fun a => (E.map fun b => SegmentPoleCount (F a) (H b) z).sum).sum := by
  simp only [SegmentPoleCount, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rw [multiset_sum_map_sum_comm]
end loc
variable {k : Fld} [NumberField k]
theorem isUnlinkedSegmentProduct_sg_clv (I : In) (π : CF k) (v : AutomorphicTensorProduct.Pl k) : IsUnlinkedSegmentProduct (localComponentClass π.f v) (sg (localComponentClass π.f v)) :=
  segments_isUnlinkedSegmentProduct (TensorLocalData.standardAddChar_good v) (TensorLocalData.dim_localComponentClass_pos I π v) (TensorLocalData.generic_localClass' I π v)
theorem cuspidalMultisegment_isobaricSegments (I : In) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : CuspidalMultisegment (isobaricSegments A v) := fun p m => by
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨π, -, rfl⟩ := Multiset.mem_map.1 ha
  exact (isUnlinkedSegmentProduct_sg_clv I π v).cu p m
theorem isobaricSegments_bind_string (I : In) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : (isobaricSegments A v).bind str = isobaricSupport A v := by
  rw [isobaricSegments, Multiset.bind_assoc, isobaricLocalClasses, Multiset.bind_map, isobaricSupport]
  exact Multiset.bind_congr fun π _ => (isUnlinkedSegmentProduct_sg_clv I π v).supp.symm
theorem isobaricSegments_dim_eq_one (I : In) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (h : PS (isobaricSupport A v)) : ∀ p ∈ isobaricSegments A v, dm p.1 = 1 :=
  dm_eq_one_of_ps_bind_str (by rwa [isobaricSegments_bind_string I])
theorem isobaricSegments_singleton_eq (τ : CF k) (v : AutomorphicTensorProduct.Pl k) : isobaricSegments {τ} v = sg (localComponentClass τ.f v) := by simp [isobaricSegments, isobaricLocalClasses]
theorem local_LFactor_poles (I : In) : LocLp := by
  intro k _ A X Z τ v hps hE F hF
  have G := TensorLocalData.standardAddChar_good v
  have cC := cuspidalMultisegment_cgM (cuspidalMultisegment_isobaricSegments I X v) (cuspidalMultisegment_isobaricSegments I Z v)
  have gF : AllClassesGenericPosDim (ψv v) ((cgM (isobaricSegments X v) (isobaricSegments Z v)).map F) := Multiset.forall_mem_map_iff.2 fun r m =>
    ⟨dm_pos_of_unlinked_singleton (hF r (cC r m)), (hF r (cC r m)).gp G⟩
  have gτ : AllClassesGenericPosDim (ψv v) {localComponentClass τ.f v} := by
    simpa [AllClassesGenericPosDim] using And.intro (TensorLocalData.dim_localComponentClass_pos I τ v) (TensorLocalData.generic_localClass' I τ v)
  have gX := TensorLocalData.gn_locI_isobaric I X v
  have gA := TensorLocalData.gn_locI_isobaric I A v
  refine eq_of_rootMultiplicity_eq (x := ptV k v) (lPolynomialMultiset_eval_zero G gτ gF) (lPolynomialMultiset_eval_zero G gX gA) fun s => ?_
  rw [rootMultiplicity_lPolynomialMultiset G gτ gF, rootMultiplicity_lPolynomialMultiset G gX gA]
  have e1 := sum_PO_cgM_eq_PO (MA := isobaricSegments A v) (MZ := isobaricSegments Z v) (Mt := isobaricSegments {τ} v) (isobaricSegments_dim_eq_one I hps) hE s
  refine Eq.trans ?_ (e1.trans ?_)
  · simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_map, Function.comp_apply]
    refine congrArg _ (Multiset.map_congr rfl fun r m => ?_)
    rw [isobaricSegments_singleton_eq]
    exact AutomorphicTensorProduct.segmentPairLFactors_holds _ _ _ _ _ _ G (TensorLocalData.dim_localComponentClass_pos I τ v) (dm_pos_of_unlinked_singleton (hF r (cC r m))) (TensorLocalData.generic_localClass' I τ v) ((hF r (cC r m)).gp G) (isUnlinkedSegmentProduct_sg_clv I τ v) (hF r (cC r m)) s
  · rw [isobaricSegments, isobaricSegments, PO_bind_bind]
    refine congrArg _ (Multiset.map_congr rfl fun a m => congrArg _ (Multiset.map_congr rfl fun b m' => ?_))
    obtain ⟨π, -, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 m'
    exact (AutomorphicTensorProduct.segmentPairLFactors_holds _ _ _ _ _ _ G (TensorLocalData.dim_localComponentClass_pos I π v) (TensorLocalData.dim_localComponentClass_pos I ρ v) (TensorLocalData.generic_localClass' I π v) (TensorLocalData.generic_localClass' I ρ v) (isUnlinkedSegmentProduct_sg_clv I π v) (isUnlinkedSegmentProduct_sg_clv I ρ v) s).symm
end CMBaseChange
end
end
