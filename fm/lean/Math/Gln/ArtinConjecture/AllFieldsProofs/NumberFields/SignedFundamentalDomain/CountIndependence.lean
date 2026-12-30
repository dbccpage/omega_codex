import Gln.ArtinConjecture.AllFieldsProofs.NumberFields.SignedFundamentalDomain.ConeCocycle
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.FundamentalCycle
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical Topology
open Matrix Filter MeasureTheory Finset
namespace ArtinAllFieldsLemmas.SignedFundamentalDomain

variable {n : ℕ}

def ptR (L : Fin n → Vx n) (a : Fin n → ℝ) : Vx n := ∑ i, a i • L i

def pt (L : Fin n → Vx n) (z : Fin n → ℤ) : Vx n := ptR L fun i => (z i : ℝ)

def coordinateBound₂ (L : Fin n → Vx n) : ℝ := ∑ i, ∑ j, |L i j|

def ex (L : Fin n → Vx n) (s : ℝ) (z : Fin n → ℤ) : Vx n := fun j => Real.exp (s * pt L z j)

def vz (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Fin n → ℤ := fun i => if (π.symm i).val < k.val then 1 else 0

def ConeVertexMatrix (L : Fin n → Vx n) (s : ℝ) (z : Fin n → ℤ) (π : Equiv.Perm (Fin n)) : Mx n :=
  .of fun k => ex L s (z + vz π k)

def N (L : Fin n → Vx n) (s : ℝ) (x : Vx n) : ℤ :=
  ∑ᶠ z : Fin n → ℤ, ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) * cc x (ConeVertexMatrix L s z π)

theorem pt_add (L : Fin n → Vx n) (z w : Fin n → ℤ) : pt L (z + w) = pt L z + pt L w := by
  simp [pt, ptR, add_smul, Finset.sum_add_distrib]

theorem sum_realLatticePoint_eq_zero {L : Fin n → Vx n} (hs : ∀ i, ∑ j, L i j = 0) (a : Fin n → ℝ) : ∑ j, ptR L a j = 0 := by
  simp only [ptR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hs]

theorem abs_pt_vertex_le_bound (L : Fin n → Vx n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (j : Fin (n + 1)) :
    |pt L (vz π k) j| ≤ coordinateBound₂ L := by
  simp only [pt, ptR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => abs_nonneg (L i j)) (mem_univ j))
  rw [vz]; split_ifs <;> simp

theorem fin_pt {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (C : ℝ) :
    {z : Fin n → ℤ | ∀ j, |pt L z j| ≤ C}.Finite := by
  obtain ⟨K, hK, hlip⟩ := (Fintype.linearCombination ℝ L).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hL.fintypeLinearCombination_injective)
  obtain ⟨M, hM⟩ := exists_nat_ge ((K : ℝ) * max C 0)
  refine (Set.Finite.pi (t := fun _ => Set.Icc (-(M : ℤ)) M) fun _ => Set.finite_Icc _ _).subset
    fun z hz i _ => ?_
  have h1 : ‖(fun i => (z i : ℝ))‖ ≤ K * ‖pt L z‖ := by
    have := hlip.le_mul_dist (fun i => (z i : ℝ)) 0
    simpa [pt, ptR, Fintype.linearCombination_apply] using this
  have h2 : ‖pt L z‖ ≤ max C 0 :=
    (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun j => (hz j).trans (le_max_left _ _)
  have h3 : |(z i : ℝ)| ≤ M := ((norm_le_pi_norm (fun i => (z i : ℝ)) i).trans h1).trans
    ((mul_le_mul_of_nonneg_left h2 K.2).trans hM)
  rw [abs_le] at h3
  exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩

theorem near {m : ℕ} {y P : Vx n} {r : Fin m → Vx n} {t : Fin m → ℝ} {s R c C : ℝ} (hs : 0 < s)
    (hP : ∑ j, P j = 0) (hr : ∀ k j, |r k j| ≤ R) (ht : ∀ k, 0 ≤ t k)
    (hy : ∀ j, y j ∈ Set.Icc (Real.exp (c - C)) (Real.exp (c + C)))
    (e : ∀ j, y j = ∑ k, t k * Real.exp (s * (P j + r k j))) (j : Fin (n + 1)) :
    |P j| ≤ 2 * (C / s + R) := by
  set T := ∑ k, t k
  have lo : ∀ j, T * Real.exp (s * P j - s * R) ≤ y j := fun j => by
    rw [e j, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (ht k)
    nlinarith [(abs_le.1 (hr k j)).1]
  have hi : ∀ j, y j ≤ T * Real.exp (s * P j + s * R) := fun j => by
    rw [e j, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (ht k)
    nlinarith [(abs_le.1 (hr k j)).2]
  have hT : 0 < T := pos_of_mul_pos_left
    (lt_of_lt_of_le (Real.exp_pos _) ((hy 0).1.trans (hi 0))) (Real.exp_pos _).le
  set l := Real.log T - c
  have hE : ∀ j, |l + s * P j| ≤ C + s * R := fun j => by
    have a := Real.log_le_log (by positivity) ((lo j).trans (hy j).2)
    have b := Real.log_le_log (Real.exp_pos _) ((hy j).1.trans (hi j))
    rw [Real.log_mul hT.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at a b
    rw [abs_le]; simp only [l]; constructor <;> linarith
  have hl : |l| ≤ C + s * R := by
    have hsum : ∑ j, (l + s * P j) = ((n : ℝ) + 1) * l := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP]; simp
    have := (Finset.abs_sum_le_sum_abs (fun j => l + s * P j) univ).trans (Finset.sum_le_sum fun j _ => hE j)
    rw [hsum, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at this
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have h1 : s * |P j| ≤ 2 * (C + s * R) := by
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
    calc |s * P j| = |(l + s * P j) - l| := by ring_nf
      _ ≤ |l + s * P j| + |l| := abs_sub _ _
      _ ≤ _ := by linarith [hE j]
  rw [show 2 * (C / s + R) = 2 * (C + s * R) / s by field_simp, le_div_iff₀ hs]
  linarith

theorem cc_ne_zero {x : Vx n} {w : Mx n} (h : cc x w ≠ 0) : InCone x w := by
  by_contra hc; exact h (by simp [cc, hc])

theorem abs_pt_le_of_coneVertexMatrix {L : Fin n → Vx n} (hL0 : ∀ i, ∑ j, L i j = 0) {x : Vx n} {s c C : ℝ} (hs : 0 < s)
    (hy : ∀ j, x j ∈ Set.Icc (Real.exp (c - C)) (Real.exp (c + C)))
    {z : Fin n → ℤ} {π : Equiv.Perm (Fin n)} (h : cc x (ConeVertexMatrix L s z π) ≠ 0) (j : Fin (n + 1)) :
    |pt L z j| ≤ 2 * (C / s + coordinateBound₂ L) := by
  obtain ⟨t, ht, e⟩ := cc_ne_zero h
  refine near (r := fun k => pt L (vz π k)) hs (sum_realLatticePoint_eq_zero hL0 _) (fun k j => abs_pt_vertex_le_bound L π k j) (fun k => (ht k).le) hy ?_ j
  intro j
  rw [e]
  simp [ConeVertexMatrix, ex, pt_add]
  rfl

theorem abs_pt_le_of_coneVertexMatrix_face {L : Fin n → Vx n} (hL0 : ∀ i, ∑ j, L i j = 0) {x x' : Vx n} {s C : ℝ} (hs : 0 < s)
    (hy : ∀ j, x j ∈ Set.Icc (Real.exp (-C)) (Real.exp C))
    (hy' : ∀ j, x' j ∈ Set.Icc (Real.exp (-C)) (Real.exp C))
    {z : Fin n → ℤ} {π : Equiv.Perm (Fin n)} {i : Fin (n + 1)}
    (h : cc x (fc (-x') (ConeVertexMatrix L s z π) i) ≠ 0) (j : Fin (n + 1)) :
    |pt L z j| ≤ 2 * (C / s + coordinateBound₂ L) := by
  obtain ⟨t, ht, e⟩ := cc_ne_zero h
  have h1 : 0 < 1 + t 0 := by linarith [ht 0]
  refine near (y := fun j => (x j + t 0 * x' j) / (1 + t 0)) (c := 0)
    (r := fun k : Fin n => pt L (vz π (i.succAbove k))) (t := fun k => t k.succ / (1 + t 0))
    hs (sum_realLatticePoint_eq_zero hL0 _) (fun k j => abs_pt_vertex_le_bound L π _ j) (fun k => (div_pos (ht _) h1).le) ?_ ?_ j
  · intro j
    rw [zero_sub, zero_add, Set.mem_Icc, le_div_iff₀ h1, div_le_iff₀ h1]
    constructor <;> nlinarith [(hy j).1, (hy j).2, (hy' j).1, (hy' j).2, ht 0]
  · intro j
    have := congrFun e j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Fin.sum_univ_succ] at this
    simp [fc, ConeVertexMatrix, ex, pt_add] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp only [pt] at this ⊢
    linarith

def Gen (L : Fin n → Vx n) (s : ℝ) (x : Vx n) : Prop := ∀ z π, G1 x (ConeVertexMatrix L s z π) ∧ G2 x (ConeVertexMatrix L s z π)

def Pair (L : Fin n → Vx n) (s : ℝ) (x x' : Vx n) : Prop := ∀ z π i, G1 x (fc (-x') (ConeVertexMatrix L s z π) i)

theorem exists_box (x : Vx n) (hx : ∀ j, 0 < x j) :
    ∃ C : ℝ, ∀ j, x j ∈ Set.Ioo (Real.exp (-C)) (Real.exp C) := by
  refine ⟨(∑ j, |Real.log (x j)|) + 1, fun j => ?_⟩
  have := Finset.single_le_sum (fun j _ => abs_nonneg (Real.log (x j))) (mem_univ j)
  rw [Set.mem_Ioo, ← Real.lt_log_iff_exp_lt (hx j), ← Real.log_lt_iff_lt_exp (hx j)]
  constructor <;> linarith [(abs_le.1 (le_refl |Real.log (x j)|)).1, (abs_le.1 (le_refl |Real.log (x j)|)).2]

def gen' (i : Fin n) : Multiplicative (Fin n → ℤ) := Multiplicative.ofAdd (Pi.single i 1)

open ArtinAllFieldsProofs.Z.X in
theorem stdList_getD (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    (stdList gen' π).getD k 1 = Multiplicative.ofAdd (vz π k) := by
  simp only [stdList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt, Option.map_some,
    Option.getD_some]
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_prod, Finset.sum_apply, toAdd_ofAdd, apply_ite Multiplicative.toAdd, toAdd_one, gen']
  rw [Finset.sum_eq_single (π.symm i)]
  · simp [vz]; split_ifs <;> simp
  · intro j _ hj
    split_ifs <;> simp [Pi.single_apply]
    intro h; exact hj (by simp [h])
  · simp

open ArtinAllFieldsProofs.Z.X in
theorem erase_getD (π : Equiv.Perm (Fin n)) (i : Fin (n + 1)) (k : Fin n) :
    ((stdList gen' π).eraseIdx i).getD k 1 = Multiplicative.ofAdd (vz π (i.succAbove k)) := by
  rw [← stdList_getD]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  by_cases h : k.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (by simpa [Fin.lt_def] using h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h), if_neg (by simpa [Fin.lt_def] using h)]; rfl

open ArtinAllFieldsProofs.Z.X in
theorem faces_zero {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) {s : ℝ}
    (hs : 0 < s) {x x' : Vx n} (hx : ∀ j, 0 < x j) (hx' : ∀ j, 0 < x' j) :
    ∑ᶠ z : Fin n → ℤ, ∑ π : Equiv.Perm (Fin n),
      (Equiv.Perm.sign π : ℤ) * ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * cc x (fc (-x') (ConeVertexMatrix L s z π) i) = 0 := by
  let M : (Fin n → ℤ) → List (Multiplicative (Fin n → ℤ)) → Mx n := fun z l =>
    .of (Fin.cons (α := fun _ => Vx n) (-x') fun k : Fin n => ex L s (z + Multiplicative.toAdd (l.getD k 1)))
  let c : List (Multiplicative (Fin n → ℤ)) → ℤ := fun l =>
    if l.length = n then ∑ᶠ z, cc x (M z l) else 0
  obtain ⟨C, hC⟩ := exists_box x hx
  obtain ⟨C', hC'⟩ := exists_box x' hx'
  have hfin : ∀ π i, (Function.support fun z : Fin n → ℤ => cc x (fc (-x') (ConeVertexMatrix L s z π) i)).Finite := by
    intro π i
    refine (fin_pt hL (2 * (max C C' / s + coordinateBound₂ L))).subset fun z hz => ?_
    refine abs_pt_le_of_coneVertexMatrix_face hL0 hs (fun j => ?_) (fun j => ?_) hz
    · exact ⟨(Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _))).trans (hC j).1.le,
        (hC j).2.le.trans (Real.exp_le_exp.2 (le_max_left _ _))⟩
    · exact ⟨(Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))).trans (hC' j).1.le,
        (hC' j).2.le.trans (Real.exp_le_exp.2 (le_max_right _ _))⟩
  have hnil : c [] = 0 := by
    by_cases h : n = 0
    · have : ∀ z, cc x (M z []) = 0 := by
        intro z
        by_contra hc
        obtain ⟨t, ht, e⟩ := cc_ne_zero hc
        subst h
        have := congrFun e 0
        simp [M] at this
        nlinarith [hx 0, hx' 0, ht 0]
      simp [c, this]
    · simp [c, Ne.symm h]
  have hinv : ∀ γ ∈ Subgroup.closure (Set.range (gen' (n := n))), ∀ l, c (l.map (γ * ·)) = c l := by
    intro γ _ l
    simp only [c, List.length_map]
    split_ifs with hl
    swap
    · rfl
    rw [← finsum_comp_equiv (Equiv.addRight (Multiplicative.toAdd γ)) (f := fun z => cc x (M z l))]
    refine finsum_congr fun z => ?_
    congr 1
    simp only [M]
    congr 2
    funext k
    have hk : k.val < l.length := by rw [hl]; exact k.isLt
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk]
    simp [add_assoc]
  have key := ArtinAllFieldsProofs.Z.X.headCycle_holds (Multiplicative (Fin n → ℤ)) ℤ n gen' c hnil hinv
  simp only [ArtinAllFieldsLemmas.FundamentalCycle.cob_eq_sum, smul_eq_mul] at key
  rw [finsum_sum_comm]
  swap
  · intro π _
    refine (Set.finite_iUnion fun i => hfin π i).subset fun z hz => ?_
    rw [Set.mem_iUnion]
    by_contra hc
    push Not at hc
    exact hz (by simp [Function.notMem_support.1 (hc _)])
  refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) key
  rw [← mul_finsum]
  congr 1
  rw [finsum_sum_comm]
  swap
  · intro i _
    exact (hfin π i).subset fun z hz => by simpa using fun h => hz (by simp [h])
  have hlen : (stdList gen' π).length = n + 1 := by simp [stdList]
  rw [hlen, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_finsum]
  congr 1
  have hl : ((stdList gen' π).eraseIdx i).length = n := by
    rw [List.length_eraseIdx_of_lt (by rw [hlen]; exact i.isLt), hlen]; rfl
  simp only [c, hl, if_true]
  refine finsum_congr fun z => ?_
  congr 1
  simp only [M, erase_getD]
  ext k j
  cases k using Fin.cases <;> simp [fc, ConeVertexMatrix]

theorem N_support {L : Fin n → Vx n} (hL0 : ∀ i, ∑ j, L i j = 0) {x : Vx n} {s c C : ℝ} (hs : 0 < s)
    (hy : ∀ j, x j ∈ Set.Icc (Real.exp (c - C)) (Real.exp (c + C))) {B : ℝ} (hB : C / s + coordinateBound₂ L ≤ B) :
    (Function.support fun z : Fin n → ℤ => ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) * cc x (ConeVertexMatrix L s z π))
      ⊆ {z | ∀ j, |pt L z j| ≤ 2 * B} := by
  intro z hz j
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact (abs_pt_le_of_coneVertexMatrix hL0 hs hy (right_ne_zero_of_mul hπ) j).trans (by linarith)

theorem N_eq {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) {s : ℝ} (hs : 0 < s)
    {x x' : Vx n} (hx : ∀ j, 0 < x j) (hx' : ∀ j, 0 < x' j) (g : Gen L s x) (g' : Gen L s x') (gp : Pair L s x x') :
    N L s x = N L s x' := by
  have fin : ∀ y : Vx n, (∀ j, 0 < y j) → (Function.support fun z : Fin n → ℤ =>
      ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) * cc y (ConeVertexMatrix L s z π)).Finite := fun y hy => by
    obtain ⟨C, hC⟩ := exists_box y hy
    exact (fin_pt hL _).subset (N_support hL0 (c := 0) (C := C) hs
      (fun j => by rw [zero_sub, zero_add]; exact Set.Ioo_subset_Icc_self (hC j)) le_rfl)
  rw [← sub_eq_zero, N, N, ← finsum_sub_distrib (fin x hx) (fin x' hx')]
  refine Eq.trans (finsum_congr fun z => ?_) (faces_zero hL hL0 hs hx hx')
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← mul_sub]
  congr 1
  have hv : ∀ i, 0 < ∑ j, ConeVertexMatrix L s z π i j := fun i =>
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have := cocycle hv (g z π).1 (g' z π).1 (gp z π)
  linarith

end ArtinAllFieldsLemmas.SignedFundamentalDomain
