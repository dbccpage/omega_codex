import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

namespace PadicSections
namespace O

open Finset

section LRec

variable {P : Type*} (σ : Equiv.Perm P)

noncomputable def PermOrbitSum (i : ℕ) (x : P) : P →₀ ℤ :=
  ∑ j ∈ Finset.range i, Finsupp.single ((σ ^ j) x) 1

def FinsuppTotalDegree (E : P →₀ ℤ) : ℤ := E.sum (fun _ e => e)

theorem permOrbitSum_apply [DecidableEq P] (i : ℕ) (x y : P) :
    PermOrbitSum σ i x y = (((Finset.range i).filter (fun j => (σ ^ j) x = y)).card : ℤ) := by
  unfold PermOrbitSum
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, Finset.sum_boole]

theorem finsuppTotalDegree_add (E E' : P →₀ ℤ) :
    FinsuppTotalDegree (E + E') = FinsuppTotalDegree E + FinsuppTotalDegree E' := by
  unfold FinsuppTotalDegree
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem finsuppTotalDegree_nonneg (E : P →₀ ℤ) (h : ∀ x, 0 ≤ E x) : 0 ≤ FinsuppTotalDegree E := by
  unfold FinsuppTotalDegree Finsupp.sum
  exact Finset.sum_nonneg (fun x _ => h x)

theorem finsuppTotalDegree_D (i : ℕ) (x : P) : FinsuppTotalDegree (PermOrbitSum σ i x) = i := by
  unfold FinsuppTotalDegree PermOrbitSum
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp [Finsupp.sum_single_index]

theorem finsuppTotalDegree_eq_sum (E : P →₀ ℤ) (T : Finset P) (hT : E.support ⊆ T) :
    FinsuppTotalDegree E = ∑ x ∈ T, E x := by
  unfold FinsuppTotalDegree
  exact Finsupp.sum_of_support_subset E hT _ (fun _ _ => rfl)

theorem le_tot (E : P →₀ ℤ) (h : ∀ x, 0 ≤ E x) (y : P) : E y ≤ FinsuppTotalDegree E := by
  by_cases hy : y ∈ E.support
  · unfold FinsuppTotalDegree Finsupp.sum
    exact Finset.single_le_sum (f := fun z => E z) (fun z _ => h z) hy
  · rw [Finsupp.notMem_support_iff.mp hy]
    exact finsuppTotalDegree_nonneg E h

theorem apply_perm_pow_of_invariant (E : P →₀ ℤ) (hE : ∀ x, E (σ x) = E x) (j : ℕ) (z : P) :
    E ((σ ^ j) z) = E z := by
  induction j generalizing z with
  | zero => simp
  | succ j ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, hE]

theorem perm_pow_eq_iff_mod_minimalPeriod (x : P) (hd : 0 < Function.minimalPeriod σ x) (j j0 : ℕ) :
    (σ ^ j) x = (σ ^ j0) x ↔ j % Function.minimalPeriod σ x = j0 % Function.minimalPeriod σ x := by
  rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow,
    ← Function.iterate_mod_minimalPeriod_eq (n := j), ← Function.iterate_mod_minimalPeriod_eq (n := j0)]
  exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)

theorem permOrbitSum_mul_minimalPeriod_apply [DecidableEq P] (x : P) (hd : 0 < Function.minimalPeriod σ x) (r j0 : ℕ) :
    PermOrbitSum σ (r * Function.minimalPeriod σ x) x ((σ ^ j0) x) = r := by
  rw [permOrbitSum_apply]
  have h1 : (Finset.range (r * Function.minimalPeriod σ x)).filter (fun j => (σ ^ j) x = (σ ^ j0) x)
      = (Finset.range (r * Function.minimalPeriod σ x)).filter
          (fun j => j ≡ j0 [MOD Function.minimalPeriod σ x]) := by
    apply Finset.filter_congr
    intro j _
    rw [perm_pow_eq_iff_mod_minimalPeriod σ x hd]
    rfl
  rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd]
  simp [Nat.mul_div_cancel _ hd, Nat.mul_mod_left]

theorem permOrbitSum_apply_eq_zero [DecidableEq P] (i : ℕ) (x y : P) (h : ∀ j : ℕ, (σ ^ j) x ≠ y) : PermOrbitSum σ i x y = 0 := by
  rw [permOrbitSum_apply]
  simp [h]

def InvariantEffectiveOfDegree (m : ℕ) : Set (P →₀ ℤ) :=
  {E | (∀ x, 0 ≤ E x) ∧ (∀ x, E (σ x) = E x) ∧ FinsuppTotalDegree E = (m : ℤ)}

theorem mem_invariantEffectiveOfDegree (m : ℕ) (E : P →₀ ℤ) : E ∈ InvariantEffectiveOfDegree σ m ↔
    (∀ x, 0 ≤ E x) ∧ (∀ x, E (σ x) = E x) ∧ FinsuppTotalDegree E = (m : ℤ) := Iff.rfl

theorem permOrbitSum_mul_minimalPeriod_le [DecidableEq P] (E : P →₀ ℤ) (h0 : ∀ x, 0 ≤ E x) (hE : ∀ x, E (σ x) = E x)
    (x : P) (hd : 0 < Function.minimalPeriod σ x) (r : ℕ) (hr : (r : ℤ) ≤ E x) :
    PermOrbitSum σ (r * Function.minimalPeriod σ x) x ≤ E := by
  refine Finsupp.le_def.mpr (fun y => ?_)
  by_cases hy : ∃ j : ℕ, (σ ^ j) x = y
  · obtain ⟨j0, rfl⟩ := hy
    rw [permOrbitSum_mul_minimalPeriod_apply σ x hd, apply_perm_pow_of_invariant σ E hE]
    exact hr
  · push Not at hy
    rw [permOrbitSum_apply_eq_zero σ _ x y hy]
    exact h0 y

theorem minimalPeriod_pos_of_invariant (E : P →₀ ℤ) (hE : ∀ x, E (σ x) = E x) (x : P) (hx : E x ≠ 0) :
    0 < Function.minimalPeriod σ x := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  have hmem : ∀ j : ℕ, (σ ^ j) x ∈ E.support := fun j => by
    rw [Finsupp.mem_support_iff, apply_perm_pow_of_invariant σ E hE]; exact hx
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (⟨(σ ^ j) x, hmem j⟩ : E.support))
  have heq' : (σ ^ a) x = (σ ^ b) x := congrArg Subtype.val heq
  have key : ∀ a b : ℕ, a < b → (σ ^ a) x = (σ ^ b) x → x ∈ Function.periodicPts σ := by
    intro a b hlt h
    apply Function.mk_mem_periodicPts (n := b - a) (by omega)
    show (⇑σ)^[b - a] x = x
    rw [Equiv.Perm.iterate_eq_pow]
    have : σ ^ b = σ ^ a * σ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [this, Equiv.Perm.mul_apply] at h
    exact ((σ ^ a).injective h).symm
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact key a b h heq'
  · exact key b a h heq'.symm

theorem mul_minimalPeriod_le_totalDegree [DecidableEq P] (E : P →₀ ℤ) (h0 : ∀ x, 0 ≤ E x)
    (hE : ∀ x, E (σ x) = E x) (x : P) (hx : E x ≠ 0) :
    E x * (Function.minimalPeriod σ x : ℤ) ≤ FinsuppTotalDegree E := by
  have hd := minimalPeriod_pos_of_invariant σ E hE x hx
  have hle := permOrbitSum_mul_minimalPeriod_le σ E h0 hE x hd (E x).toNat (by rw [Int.toNat_of_nonneg (h0 x)])
  have h1 := finsuppTotalDegree_add (PermOrbitSum σ ((E x).toNat * Function.minimalPeriod σ x) x)
    (E - PermOrbitSum σ ((E x).toNat * Function.minimalPeriod σ x) x)
  have e : PermOrbitSum σ ((E x).toNat * Function.minimalPeriod σ x) x
      + (E - PermOrbitSum σ ((E x).toNat * Function.minimalPeriod σ x) x) = E := by abel
  rw [e, finsuppTotalDegree_D] at h1
  have h2 := finsuppTotalDegree_nonneg (E - PermOrbitSum σ ((E x).toNat * Function.minimalPeriod σ x) x)
    (fun y => by rw [Finsupp.sub_apply, sub_nonneg]; exact Finsupp.le_def.mp hle y)
  rw [h1]
  push_cast
  rw [Int.toNat_of_nonneg (h0 x)]
  linarith

theorem exists_pow_fixed_le_totalDegree [DecidableEq P] (E : P →₀ ℤ) (h0 : ∀ x, 0 ≤ E x)
    (hE : ∀ x, E (σ x) = E x) (y : P) (hy : E y ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ (i : ℤ) ≤ FinsuppTotalDegree E ∧ (σ ^ i) y = y := by
  have hd := minimalPeriod_pos_of_invariant σ E hE y hy
  refine ⟨Function.minimalPeriod σ y, hd, ?_, ?_⟩
  · have := mul_minimalPeriod_le_totalDegree σ E h0 hE y hy
    have h1 : 1 ≤ E y := by have := h0 y; omega
    have h2 : (0 : ℤ) ≤ (Function.minimalPeriod σ y : ℤ) := by positivity
    nlinarith
  · rw [← Equiv.Perm.iterate_eq_pow]; exact Function.iterate_minimalPeriod

theorem permOrbitSum_inv [DecidableEq P] (i : ℕ) (x : P) (hi : 0 < i) (hx : (σ ^ i) x = x)
    (y : P) : PermOrbitSum σ i x (σ y) = PermOrbitSum σ i x y := by
  have hper : x ∈ Function.periodicPts σ :=
    Function.mk_mem_periodicPts hi (by show (⇑σ)^[i] x = x; rw [Equiv.Perm.iterate_eq_pow]; exact hx)
  have hd := Function.minimalPeriod_pos_of_mem_periodicPts hper
  obtain ⟨c, hc⟩ : Function.minimalPeriod σ x ∣ i :=
    Function.IsPeriodicPt.minimalPeriod_dvd
      (by show (⇑σ)^[i] x = x; rw [Equiv.Perm.iterate_eq_pow]; exact hx)
  have hic : i = c * Function.minimalPeriod σ x := by rw [hc, mul_comm]
  by_cases hy : ∃ j : ℕ, (σ ^ j) x = y
  · obtain ⟨j0, rfl⟩ := hy
    have : σ ((σ ^ j0) x) = (σ ^ (j0 + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [this, hic, permOrbitSum_mul_minimalPeriod_apply σ x hd, permOrbitSum_mul_minimalPeriod_apply σ x hd]
  · push Not at hy
    have hy' : ∀ j : ℕ, (σ ^ j) x ≠ σ y := by
      intro j hj
      apply hy (j + i - 1)
      apply σ.injective
      rw [← hj, ← Equiv.Perm.mul_apply, ← pow_succ', show j + i - 1 + 1 = j + i by omega, pow_add,
        Equiv.Perm.mul_apply, hx]
    rw [permOrbitSum_apply_eq_zero σ i x _ hy', permOrbitSum_apply_eq_zero σ i x _ hy]

open scoped Classical in
theorem card_filter_orbitSum_le_eq_toNat [DecidableEq P] (E : P →₀ ℤ) (h0 : ∀ x, 0 ≤ E x)
    (hE : ∀ x, E (σ x) = E x) (n : ℕ) (hn : FinsuppTotalDegree E = n) (x : P) :
    ((Finset.Icc 1 n).filter (fun i => (σ ^ i) x = x ∧ PermOrbitSum σ i x ≤ E)).card
      = (E x).toNat := by
  by_cases hx : E x = 0
  · rw [hx, Int.toNat_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i hi ⟨_, hle⟩
    have h1 := Finsupp.le_def.mp hle x
    rw [hx, permOrbitSum_apply] at h1
    have : 0 < ((Finset.range i).filter (fun j => (σ ^ j) x = x)).card :=
      Finset.card_pos.mpr ⟨0, by simp only [Finset.mem_Icc] at hi; simp; omega⟩
    omega
  · have hd := minimalPeriod_pos_of_invariant σ E hE x hx
    have hb := mul_minimalPeriod_le_totalDegree σ E h0 hE x hx
    have hdn : (0 : ℤ) ≤ (Function.minimalPeriod σ x : ℤ) := by positivity
    have hfil : (Finset.Icc 1 n).filter (fun i => (σ ^ i) x = x ∧ PermOrbitSum σ i x ≤ E) =
        (Finset.Icc 1 (E x).toNat).image (fun r => r * Function.minimalPeriod σ x) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hi1, hin⟩, hfix, hle⟩
        obtain ⟨c, hc⟩ : Function.minimalPeriod σ x ∣ i := Function.IsPeriodicPt.minimalPeriod_dvd
          (by show (⇑σ)^[i] x = x; rw [Equiv.Perm.iterate_eq_pow]; exact hfix)
        have hic : i = c * Function.minimalPeriod σ x := by rw [hc, mul_comm]
        have h1 := Finsupp.le_def.mp hle x
        have h2 := permOrbitSum_mul_minimalPeriod_apply σ x hd c 0
        rw [pow_zero, Equiv.Perm.one_apply] at h2
        rw [hic, h2] at h1
        refine ⟨c, ⟨?_, ?_⟩, hic.symm⟩
        · rcases Nat.eq_zero_or_pos c with h | h
          · rw [h, zero_mul] at hic; omega
          · exact h
        · omega
      · rintro ⟨r, ⟨hr1, hre⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos (by omega) hd, ?_⟩, ?_, ?_⟩
        · have : (r : ℤ) * (Function.minimalPeriod σ x : ℤ) ≤ n := by
            have : (r : ℤ) ≤ E x := by omega
            nlinarith
          exact_mod_cast this
        · rw [← Equiv.Perm.iterate_eq_pow]
          exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (Dvd.intro_left r rfl)
        · exact permOrbitSum_mul_minimalPeriod_le σ E h0 hE x hd r (by omega)
    rw [hfil, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hd h)]
    simp

open scoped Classical in
theorem card_filter_permOrbitSum_le_eq [DecidableEq P] (E : P →₀ ℤ) (h0 : ∀ x, 0 ≤ E x)
    (hE : ∀ x, E (σ x) = E x) (n : ℕ) (hn : FinsuppTotalDegree E = n) (T : Finset P)
    (hT : E.support ⊆ T) :
    (((Finset.Icc 1 n) ×ˢ T).filter
      (fun p : ℕ × P => (σ ^ p.1) p.2 = p.2 ∧ PermOrbitSum σ p.1 p.2 ≤ E)).card = n := by
  rw [Finset.card_filter, Finset.sum_product_right]
  have : ∀ x ∈ T, (∑ i ∈ Finset.Icc 1 n,
      if (σ ^ i) x = x ∧ PermOrbitSum σ i x ≤ E then 1 else 0) = (E x).toNat := by
    intro x _
    rw [← Finset.card_filter]
    exact card_filter_orbitSum_le_eq_toNat σ E h0 hE n hn x
  rw [Finset.sum_congr rfl this]
  have h2 : ((∑ x ∈ T, (E x).toNat : ℕ) : ℤ) = n := by
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun x _ => Int.toNat_of_nonneg (h0 x)),
      ← finsuppTotalDegree_eq_sum E T hT, hn]
  exact_mod_cast h2

end LRec

universe u

theorem eulerProductRecursion_holds : EulerProductRecursion.{u} := by
  classical
  intro K P _ σ χ n0 hfix _ hmul n _ hnn0
  have hTf : ∀ m : ℕ, (⋃ i ∈ Set.Icc 1 m, {x : P | (σ ^ i) x = x}).Finite := fun m =>
    Set.Finite.biUnion (Set.finite_Icc 1 m)
      (fun i hi => hfix i (by simp only [Set.mem_Icc] at hi; omega))
  have memT : ∀ m x i, 0 < i → i ≤ m → (σ ^ i) x = x → x ∈ (hTf m).toFinset := by
    intro m x i h1 h2 h3
    rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂]
    exact ⟨i, by simp only [Set.mem_Icc]; omega, h3⟩
  have hsub : ∀ m, ∀ E ∈ InvariantEffectiveOfDegree σ m, E.support ⊆ (hTf m).toFinset := by
    intro m E hE y hy
    rw [mem_invariantEffectiveOfDegree] at hE
    obtain ⟨i, hi0, hiE, hfx⟩ := exists_pow_fixed_le_totalDegree σ E hE.1 hE.2.1 y (Finsupp.mem_support_iff.mp hy)
    rw [hE.2.2] at hiE
    exact memT m y i hi0 (by exact_mod_cast hiE) hfx
  have hSfin : ∀ m, (InvariantEffectiveOfDegree σ m).Finite := by
    intro m
    apply Set.Finite.of_finite_image (f := fun E : P →₀ ℤ => fun t : (hTf m).toFinset => E t)
    · apply Set.Finite.subset (Set.Finite.pi (t := fun _ : (hTf m).toFinset => Set.Icc (0 : ℤ) m)
        (fun _ => Set.finite_Icc _ _))
      rintro _ ⟨E, hE, rfl⟩
      rw [mem_invariantEffectiveOfDegree] at hE
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
      intro t
      exact ⟨hE.1 t, le_trans (le_tot E hE.1 t) (le_of_eq hE.2.2)⟩
    · intro E hE E' hE' heq
      ext y
      by_cases hy : y ∈ (hTf m).toFinset
      · exact congrFun heq ⟨y, hy⟩
      · rw [Finsupp.notMem_support_iff.mp (fun h => hy (hsub m E hE h)),
          Finsupp.notMem_support_iff.mp (fun h => hy (hsub m E' hE' h))]
  show (n : K) * ∑ᶠ E ∈ InvariantEffectiveOfDegree σ n, χ E = ∑ i ∈ Finset.Icc 1 n,
      (∑ᶠ x ∈ {x : P | (σ ^ i) x = x}, χ (PermOrbitSum σ i x)) *
        ∑ᶠ E ∈ InvariantEffectiveOfDegree σ (n - i), χ E
  have hR : ∀ i ∈ Finset.Icc 1 n,
      (∑ᶠ x ∈ {x : P | (σ ^ i) x = x}, χ (PermOrbitSum σ i x)) *
        ∑ᶠ E ∈ InvariantEffectiveOfDegree σ (n - i), χ E
      = (∑ x ∈ (hTf n).toFinset.filter (fun x => (σ ^ i) x = x), χ (PermOrbitSum σ i x)) *
        ∑ E ∈ (hSfin (n - i)).toFinset, χ E := by
    intro i hi
    have hset : {x : P | (σ ^ i) x = x} =
        ↑((hTf n).toFinset.filter (fun x => (σ ^ i) x = x)) := by
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      simp only [Finset.mem_Icc] at hi
      exact ⟨fun h => ⟨memT n x i (by omega) hi.2 h, h⟩, fun h => h.2⟩
    rw [hset, finsum_mem_coe_finset, finsum_mem_eq_finite_toFinset_sum _ (hSfin (n - i))]
  rw [Finset.sum_congr rfl hR, finsum_mem_eq_finite_toFinset_sum _ (hSfin n)]
  have hL : (n : K) * ∑ E ∈ (hSfin n).toFinset, χ E = ∑ E ∈ (hSfin n).toFinset,
      ∑ p ∈ ((Finset.Icc 1 n) ×ˢ (hTf n).toFinset).filter
        (fun p : ℕ × P => (σ ^ p.1) p.2 = p.2 ∧ PermOrbitSum σ p.1 p.2 ≤ E), χ E := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E hE
    rw [Set.Finite.mem_toFinset] at hE
    have hE' := (mem_invariantEffectiveOfDegree σ n E).mp hE
    rw [Finset.sum_const, card_filter_permOrbitSum_le_eq σ E hE'.1 hE'.2.1 n hE'.2.2 _ (hsub n E hE),
      nsmul_eq_mul]
  rw [hL, Finset.sum_comm'
    (t' := ((Finset.Icc 1 n) ×ˢ (hTf n).toFinset).filter (fun p : ℕ × P => (σ ^ p.1) p.2 = p.2))
    (s' := fun p => (hSfin n).toFinset.filter (fun E => PermOrbitSum σ p.1 p.2 ≤ E))
    (fun E p => by simp only [Finset.mem_filter]; tauto)]
  have hinner : ∀ p ∈ ((Finset.Icc 1 n) ×ˢ (hTf n).toFinset).filter
      (fun p : ℕ × P => (σ ^ p.1) p.2 = p.2),
      ∑ E ∈ (hSfin n).toFinset.filter (fun E => PermOrbitSum σ p.1 p.2 ≤ E), χ E =
      χ (PermOrbitSum σ p.1 p.2) * ∑ E ∈ (hSfin (n - p.1)).toFinset, χ E := by
    rintro ⟨i, x⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hi1, hin⟩, _⟩, hfx⟩ := hp
    dsimp only
    have hD0 : ∀ y, 0 ≤ PermOrbitSum σ i x y := fun y => by
      rw [permOrbitSum_apply]; positivity
    have hDinv : ∀ y, PermOrbitSum σ i x (σ y) = PermOrbitSum σ i x y :=
      permOrbitSum_inv σ i x hi1 hfx
    have hDtot : FinsuppTotalDegree (PermOrbitSum σ i x) = i := finsuppTotalDegree_D σ i x
    have hsubS : ∀ E ∈ (hSfin n).toFinset.filter (fun E => PermOrbitSum σ i x ≤ E),
        E - PermOrbitSum σ i x ∈ InvariantEffectiveOfDegree σ (n - i) := by
      intro E hE
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_invariantEffectiveOfDegree] at hE
      obtain ⟨⟨_, hEinv, hEtot⟩, hle⟩ := hE
      rw [mem_invariantEffectiveOfDegree]
      refine ⟨fun y => ?_, fun y => ?_, ?_⟩
      · rw [Finsupp.sub_apply, sub_nonneg]; exact Finsupp.le_def.mp hle y
      · rw [Finsupp.sub_apply, Finsupp.sub_apply, hEinv, hDinv]
      · have h1 := finsuppTotalDegree_add (PermOrbitSum σ i x) (E - PermOrbitSum σ i x)
        have e : PermOrbitSum σ i x + (E - PermOrbitSum σ i x) = E := by abel
        rw [e, hEtot, hDtot] at h1
        rw [Nat.cast_sub hin]
        linarith
    rw [Finset.mul_sum]
    apply Finset.sum_nbij' (fun E => E - PermOrbitSum σ i x) (fun E' => PermOrbitSum σ i x + E')
    · intro E hE
      rw [Set.Finite.mem_toFinset]
      exact hsubS E hE
    · intro E' hE'
      rw [Set.Finite.mem_toFinset, mem_invariantEffectiveOfDegree] at hE'
      obtain ⟨hE0, hEinv, hEtot⟩ := hE'
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_invariantEffectiveOfDegree]
      refine ⟨⟨fun y => ?_, fun y => ?_, ?_⟩, ?_⟩
      · rw [Finsupp.add_apply]; exact add_nonneg (hD0 y) (hE0 y)
      · rw [Finsupp.add_apply, Finsupp.add_apply, hEinv, hDinv]
      · rw [finsuppTotalDegree_add, hDtot, hEtot, Nat.cast_sub hin]; ring
      · exact Finsupp.le_def.mpr (fun y => by rw [Finsupp.add_apply]; linarith [hE0 y])
    · intro E _
      simp
    · intro E' _
      simp
    · intro E hE
      have hS := (mem_invariantEffectiveOfDegree σ _ _).mp (hsubS E hE)
      have e : PermOrbitSum σ i x + (E - PermOrbitSum σ i x) = E := by abel
      conv_lhs => rw [← e]
      apply hmul _ _ hD0 hS.1
      intro y hy
      rcases hy with hy | hy
      · have : ∃ j : ℕ, (σ ^ j) x = y := by
          by_contra hc
          push Not at hc
          exact hy (permOrbitSum_apply_eq_zero σ i x y hc)
        obtain ⟨j, rfl⟩ := this
        refine ⟨i, hi1, le_trans hin hnn0, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hfx]
      · obtain ⟨i', hi', hle', hfx'⟩ := exists_pow_fixed_le_totalDegree σ _ hS.1 hS.2.1 y hy
        rw [hS.2.2] at hle'
        have : i' ≤ n - i := by exact_mod_cast hle'
        exact ⟨i', hi', by omega, hfx'⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Finset.sum_filter]
