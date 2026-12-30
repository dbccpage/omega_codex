import Gln.Functoriality.TensorProducts.ArchimedeanData.RealPlace
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
open Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.RealLocalData
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory.GodementSections SymmetricPowerDeduction
open UnitaryWhittaker.GammaStripBound (sc HasDisjointPairBlocksAt)
variable {m : ℕ}

def blk (a k : Fin m → ℕ) (c : Fin m → ℂ) (i : Fin m) : RealBlock₂ :=
  if h1 : 0 < k i ∧ i.val + 1 < m then
    if h2 : (a ⟨i.val + 1, h1.2⟩ + a i + k i + 1) % 2 = 0 then RealBlock₂.bk ⟨k i, h1.1⟩ (a ⟨i.val + 1, h1.2⟩) (a i) (c i) h2
    else RealBlock₂.ch (a i) (c i)
  else RealBlock₂.ch (a i) (c i)

def bl (a k : Fin m → ℕ) (c : Fin m → ℂ) : List RealBlock₂ := ((List.finRange m).filter fun i => ¬ sc k i).map (blk a k c)

theorem blk_z {a k : Fin m → ℕ} {c : Fin m → ℂ} {i : Fin m} (h : k i = 0) : blk a k c i = RealBlock₂.ch (a i) (c i) := by
  rw [blk, dif_neg (by omega)]

theorem blk_p {a k : Fin m → ℕ} {c : Fin m → ℂ} {i j : Fin m} (hk : 0 < k i) (hj : j.val = i.val + 1)
    (hp : ∀ i j : Fin m, 0 < k i → j.val = i.val + 1 → (a i + a j + k i + 1) % 2 = 0) :
    ∃ h, blk a k c i = RealBlock₂.bk ⟨k i, hk⟩ (a j) (a i) (c i) h := by
  have h1 : 0 < k i ∧ i.val + 1 < m := ⟨hk, by omega⟩
  have ej : (⟨i.val + 1, h1.2⟩ : Fin m) = j := Fin.ext hj.symm
  have h2 : (a ⟨i.val + 1, h1.2⟩ + a i + k i + 1) % 2 = 0 := by rw [ej]; have := hp i j hk hj; omega
  refine ⟨by rw [← ej]; exact h2, ?_⟩
  rw [blk, dif_pos h1, dif_pos h2]
  subst ej
  rfl

theorem cen_blk (a k : Fin m → ℕ) (c : Fin m → ℂ) (i : Fin m) : (blk a k c i).cen = (c i).re := by
  unfold blk; split_ifs <;> rfl

theorem par_blk {a k : Fin m → ℕ} {c : Fin m → ℂ} (hL : HasDisjointPairBlocksAt k)
    (hp : ∀ i j : Fin m, 0 < k i → j.val = i.val + 1 → (a i + a j + k i + 1) % 2 = 0) (i : Fin m) :
    (blk a k c i).par = if h : 0 < k i then (.inr (⟨k i, h⟩, (c i).im), (c i).re) else (.inl (decide (Odd (a i)), (c i).im), (c i).re) := by
  by_cases hk : 0 < k i
  · obtain ⟨j, hj, -⟩ := hL i hk
    obtain ⟨h, e⟩ := blk_p (c := c) hk hj hp
    rw [e, dif_pos hk]; rfl
  · rw [blk_z (by omega), dif_neg hk]; rfl

theorem blockParameter_eq_map_realBlock {a k : Fin m → ℕ} {c : Fin m → ℂ} (hL : HasDisjointPairBlocksAt k)
    (hp : ∀ i j : Fin m, 0 < k i → j.val = i.val + 1 → (a i + a j + k i + 1) % 2 = 0) :
    CyclicBaseChange.C.blockRealParameter a k c = (((bl a k c).map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) := by
  rw [CyclicBaseChange.C.blockRealParameter, bl, List.map_map, Finset.filter_val, Fin.univ_def]
  show Multiset.map _ (Multiset.filter _ (List.finRange m : Multiset (Fin m))) = _
  rw [Multiset.filter_coe, Multiset.map_coe]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, par_blk hL hp]
  split_ifs <;> rfl

theorem sc_succ {k : Fin m → ℕ} (j : ℕ) (h : j + 1 < m) : sc k ⟨j + 1, h⟩ ↔ 0 < k ⟨j, by omega⟩ := by
  constructor
  · rintro ⟨i, hi, hk⟩
    have : i = ⟨j, by omega⟩ := Fin.ext (by simp at hi; omega)
    rwa [this] at hk
  · intro hk
    exact ⟨⟨j, by omega⟩, rfl, hk⟩

theorem sc_zero {k : Fin m → ℕ} (h : 0 < m) : ¬ sc k ⟨0, h⟩ := by
  rintro ⟨i, hi, -⟩
  simp at hi

theorem regroup {α : Type} {k : Fin m → ℕ} (hL : HasDisjointPairBlocksAt k) (g : Fin m → List α) (f : Fin m → α)
    (h0 : ∀ i, ¬ sc k i → k i = 0 → g i = [f i])
    (h1 : ∀ i j : Fin m, ¬ sc k i → 0 < k i → j.val = i.val + 1 → g i = [f i, f j])
    (h2 : ∀ i, sc k i → g i = []) (j : ℕ) (hj : j ≤ m) (hn : ∀ h : j < m, ¬ sc k ⟨j, h⟩) :
    ((List.finRange m).drop j).flatMap g = ((List.finRange m).drop j).map f := by
  by_cases hjm : j < m
  · have l0 : j < (List.finRange m).length := by simpa using hjm
    rw [List.drop_eq_getElem_cons l0]
    have e0 : (List.finRange m)[j]'l0 = ⟨j, hjm⟩ := Fin.ext (by simp)
    rw [e0, List.flatMap_cons, List.map_cons]
    by_cases hk : k ⟨j, hjm⟩ = 0
    · rw [h0 _ (hn hjm) hk, regroup hL g f h0 h1 h2 (j + 1) (by omega) fun h => by rw [sc_succ]; omega]
      rfl
    · obtain ⟨j', hj', hk'⟩ := hL ⟨j, hjm⟩ (by omega)
      have h4 : (j' : ℕ) = j + 1 := hj'
      have hjm' : j + 1 < m := by have h3 := j'.isLt; omega
      have l1 : j + 1 < (List.finRange m).length := by simpa using hjm'
      rw [List.drop_eq_getElem_cons l1]
      have e1 : (List.finRange m)[j + 1]'l1 = ⟨j + 1, hjm'⟩ := Fin.ext (by simp)
      have ej : j' = ⟨j + 1, hjm'⟩ := Fin.ext h4
      rw [e1, List.flatMap_cons, List.map_cons, h1 _ ⟨j + 1, hjm'⟩ (hn hjm) (by omega) rfl,
        h2 _ ((sc_succ j hjm').2 (by omega)), regroup hL g f h0 h1 h2 (j + 2) (by omega) fun h => by
          rw [sc_succ (k := k) (j + 1) h]; rw [ej] at hk'; simp [hk']]
      rfl
  · have hjm2 : j = m := by omega
    subst hjm2
    rw [List.drop_eq_nil_of_le (by simp)]
    rfl
termination_by m - j

theorem flatMap_map_filter_realBlock {α β : Type} (l : List β) (p : β → Bool) (F : β → RealBlock₂) (G : RealBlock₂ → List α) :
    ((l.filter p).map F).flatMap G = l.flatMap fun i => if p i then G (F i) else [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : p x
    · simp [h, ih]
    · simp [h, ih]

theorem flat {C : CF ℝ} (E : ℕ ≃+ C.I) {a k : Fin m → ℕ} (c : Fin m → ℂ) (hL : HasDisjointPairBlocksAt k)
    (hp : ∀ i j : Fin m, 0 < k i → j.val = i.val + 1 → (a i + a j + k i + 1) % 2 = 0) :
    (bl a k c).flatMap (lay E) = List.ofFn fun i => (E (wr a k c i).1, (wr a k c i).2) := by
  rw [bl, flatMap_map_filter_realBlock, List.ofFn_eq_map]
  have := regroup (α := PP C) hL (fun i => if decide (¬ sc k i) = true then lay E (blk a k c i) else [])
    (fun i => (E (wr a k c i).1, (wr a k c i).2)) ?_ ?_ ?_ 0 (Nat.zero_le _) fun h => sc_zero h
  · simpa using this
  · intro i hs hz
    rw [if_pos (decide_eq_true hs), blk_z hz, lay, RealBlock₂.blockCharacterList, List.map_singleton]
    have o : oth k i = i := by rw [oth, dif_neg (by omega), UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second hs]
    simp only [wr, o, ArchimedeanWhittakerTheory.R.off, UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second hs, hz]
    simp
  · intro i j hs hk hj
    obtain ⟨h, e⟩ := blk_p (c := c) hk hj hp
    rw [if_pos (decide_eq_true hs), e]
    simp only [lay, RealBlock₂.blockCharacterList]
    have hjm : i.val + 1 < m := by have := j.2; omega
    have oi : oth k i = j := by rw [oth, dif_pos ⟨hk, hjm⟩]; exact Fin.ext hj.symm
    obtain ⟨j', hj', hk'⟩ := hL i hk
    have ej : j' = j := Fin.ext (by omega)
    rw [ej] at hk'
    have sj : ArchimedeanWhittakerTheory.R.st k j = i := by
      have ex : ∃ j'' : Fin m, j''.val + 1 = j.val ∧ 0 < k j'' := ⟨i, hj.symm, hk⟩
      rw [ArchimedeanWhittakerTheory.R.st, dif_pos ex]
      have := ex.choose_spec.1
      exact Fin.ext (by omega)
    have oj : oth k j = i := by rw [oth, dif_neg (by omega), sj]
    have ne : ¬ (i = j) := fun q => by rw [q] at hj; omega
    simp only [wr, oi, oj, ArchimedeanWhittakerTheory.R.off, UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second hs, sj, if_neg ne, List.map_cons, List.map_nil, PNat.mk_coe]
    congr 3
    ring
  · intro i hs
    rw [if_neg (by simp [hs])]

theorem ok {C : CF ℝ} (E : ℕ ≃+ C.I) (hch : ∀ i u x, C.ch (E i) u x = chR i u x) (hg : ∀ i s, C.gam (E i) s = BaseChangeAndInduction.gR i 0 s)
    (a k : Fin m → ℕ) (c : Fin m → ℂ) (hA : Antitone fun i => (c (ArchimedeanWhittakerTheory.R.st k i)).re) (hs : ∀ i, |(c (ArchimedeanWhittakerTheory.R.st k i)).re| < 1 / 2) :
    (BSr E hch hg).IsLanglandsOrdered (bl a k c) := by
  refine ⟨?_, fun X hX => ?_⟩
  · show List.Pairwise (fun X Y : RealBlock₂ => Y.cen ≤ X.cen) (bl a k c)
    rw [bl, List.pairwise_map, List.pairwise_filter]
    refine (List.pairwise_lt_finRange m).imp fun {i j} hij hi hj => ?_
    rw [cen_blk, cen_blk]
    have := hA (le_of_lt hij)
    dsimp only at this
    simp only [decide_eq_true_eq] at hi hj
    rwa [UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second hi, UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second hj] at this
  · show |X.cen| < 1 / 2
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hX
    have hi' := (List.mem_filter.1 hi).2
    simp only [decide_eq_true_eq] at hi'
    rw [cen_blk]
    have := hs i
    rwa [UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second hi'] at this

theorem analyticOrderAt_invRealL_singleton (X : RealBlock₂) (B : List RealBlock₂) (s : ℂ) :
    analyticOrderAt (CyclicBaseChange.C.iLR {X.par} ((B.map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ))) s = ((B.map fun Y => po X Y s).sum : ℕ) := by
  induction B with
  | nil =>
    have : CyclicBaseChange.C.iLR {X.par} ((([] : List RealBlock₂).map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) = fun _ => 1 := by
      funext t; rw [CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_comm]; exact CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_zero _ t
    rw [this, (analyticAt_const).analyticOrderAt_eq_zero.2 one_ne_zero]
    simp
  | cons Y B ih =>
    have e : CyclicBaseChange.C.iLR {X.par} (((Y :: B).map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) =
        CyclicBaseChange.C.iLR {X.par} {Y.par} * CyclicBaseChange.C.iLR {X.par} ((B.map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) := by
      funext t
      rw [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_add_right]
      rfl
    rw [e, analyticOrderAt_mul ((CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_differentiable _ _).analyticAt s) ((CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_differentiable _ _).analyticAt s), ih,
      ← ENat.natCast_toNat ((analyticNonzero_invRealL {X.par} {Y.par}).2 s)]
    simp [po]

theorem analyticOrderAt_invRealL_blocks (A B : List RealBlock₂) (s : ℂ) :
    analyticOrderAt (CyclicBaseChange.C.iLR ((A.map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) ((B.map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ))) s =
      ((A.map fun X => (B.map fun Y => po X Y s).sum).sum : ℕ) := by
  induction A with
  | nil =>
    have : CyclicBaseChange.C.iLR ((([] : List RealBlock₂).map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) ((B.map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) = fun _ => 1 :=
      funext (CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_zero _)
    rw [this, (analyticAt_const).analyticOrderAt_eq_zero.2 one_ne_zero]
    simp
  | cons X A ih =>
    have e : CyclicBaseChange.C.iLR (((X :: A).map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) ((B.map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) =
        CyclicBaseChange.C.iLR {X.par} ((B.map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) *
          CyclicBaseChange.C.iLR ((A.map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) ((B.map RealBlock₂.par : List (RI × ℝ)) : Multiset (RI × ℝ)) := by
      funext t
      rw [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_add]
      rfl
    rw [e, analyticOrderAt_mul ((CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_differentiable _ _).analyticAt s) ((CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_differentiable _ _).analyticAt s), ih, analyticOrderAt_invRealL_singleton]
    simp
end FontaineMazurTheory.Z.RealLocalData

namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory.GodementSections in
theorem realLocalData_holds : RealBlockData := by
  obtain ⟨⟨C, E, hch, hg⟩, -⟩ := ArchimedeanWhittakerTheory.GodementSections.exC
  refine ⟨C, E, RealLocalData.LFr E hch hg, RealLocalData.BSr E hch hg, fun i u => funext (hch i u), fun {m} a k c => RealLocalData.bl a k c,
    fun m a k c hL hp => ⟨RealLocalData.flat E c hL hp, fun hA hs => RealLocalData.ok E hch hg a k c hA hs, fun m' a' k' c' hL' hp' s => ?_⟩⟩
  rw [RealLocalData.blockParameter_eq_map_realBlock hL hp, RealLocalData.blockParameter_eq_map_realBlock hL' hp', RealLocalData.analyticOrderAt_invRealL_blocks]
  rfl
end FontaineMazurTheory.Z
