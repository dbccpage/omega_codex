import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTheorem.TensorGammaFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConverseTheoremSupercuspidal
open BaseChangeAndInduction SymmetricPowerDeduction TotallyRealFunctoriality.Rx

section bk
variable {m : ℕ}
def nx (i : Fin m) : Fin m := if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else i
def chI (E K : Fin m → ℕ) (C : Fin m → ℂ) (i : Fin m) : List (ℕ × ℂ) :=
  if 0 < K i then [(E i, C i + (K i : ℂ) / 2), (E (nx i), C i - (K i : ℂ) / 2)] else [(E i, C i)]

def RealPlaceBlocks (K : Fin m → ℕ) : Prop := ∀ i, 0 < K i → ∃ j : Fin m, j.val = i.val + 1 ∧ K j = 0

theorem blockStart_eq_self_of_not_second₂ (K : Fin m → ℕ) {i : Fin m} (h : ¬ UnitaryWhittaker.GammaStripBound.sc K i) : ArchimedeanWhittakerTheory.R.st K i = i := by
  unfold ArchimedeanWhittakerTheory.R.st
  rw [dif_neg]
  rintro ⟨j, h1, h2⟩
  exact h ⟨j, h1, h2⟩

theorem blockOffset_eq_half_of_not_second (K : Fin m → ℕ) {i : Fin m} (h : ¬ UnitaryWhittaker.GammaStripBound.sc K i) : ArchimedeanWhittakerTheory.R.off K i = (K i : ℂ) / 2 := by
  unfold ArchimedeanWhittakerTheory.R.off; rw [blockStart_eq_self_of_not_second₂ K h, if_pos rfl]

theorem next_val_eq_succ {K : Fin m → ℕ} (hK : RealPlaceBlocks K) {i : Fin m} (hi : 0 < K i) : (nx i).val = i.val + 1 := by
  obtain ⟨j, hj, -⟩ := hK i hi
  unfold nx; rw [dif_pos (by omega)]

theorem second_next_of_pos {K : Fin m → ℕ} (hK : RealPlaceBlocks K) {i : Fin m} (hi : 0 < K i) : UnitaryWhittaker.GammaStripBound.sc K (nx i) :=
  ⟨i, (next_val_eq_succ hK hi).symm, hi⟩

theorem blockStart_next {K : Fin m → ℕ} (hK : RealPlaceBlocks K) {i : Fin m} (hi : 0 < K i) : ArchimedeanWhittakerTheory.R.st K (nx i) = i := by
  have e : ∃ j : Fin m, j.val + 1 = (nx i).val ∧ 0 < K j := ⟨i, (next_val_eq_succ hK hi).symm, hi⟩
  unfold ArchimedeanWhittakerTheory.R.st; rw [dif_pos e]
  apply Fin.ext
  have := e.choose_spec.1
  have h := next_val_eq_succ hK hi
  omega

theorem blockOffset_next {K : Fin m → ℕ} (hK : RealPlaceBlocks K) {i : Fin m} (hi : 0 < K i) : ArchimedeanWhittakerTheory.R.off K (nx i) = -(K i : ℂ) / 2 := by
  unfold ArchimedeanWhittakerTheory.R.off
  rw [blockStart_next hK hi, if_neg]
  intro e
  have := congrArg Fin.val e
  rw [next_val_eq_succ hK hi] at this; omega

theorem not_second_of_pos {K : Fin m → ℕ} (hK : RealPlaceBlocks K) {i : Fin m} (hi : 0 < K i) : ¬ UnitaryWhittaker.GammaStripBound.sc K i := by
  rintro ⟨j, h1, h2⟩
  obtain ⟨j', hj', hk⟩ := hK j h2
  have : j' = i := Fin.ext (by omega)
  rw [this] at hk; omega

theorem prod_blocks_eq_prod_characters {M : Type} [CommMonoid M] (E K : Fin m → ℕ) (C : Fin m → ℂ) (hK : RealPlaceBlocks K) (F : ℕ → ℂ → M) :
    ∏ i, F (E i) (C (ArchimedeanWhittakerTheory.R.st K i) + ArchimedeanWhittakerTheory.R.off K i) =
      ∏ i ∈ Finset.univ.filter (fun i => ¬ UnitaryWhittaker.GammaStripBound.sc K i), ((chI E K C i).map fun p => F p.1 p.2).prod := by
  set N := Finset.univ.filter (fun i : Fin m => ¬ UnitaryWhittaker.GammaStripBound.sc K i)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => UnitaryWhittaker.GammaStripBound.sc K i)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => UnitaryWhittaker.GammaStripBound.sc K i), F (E i) (C (ArchimedeanWhittakerTheory.R.st K i) + ArchimedeanWhittakerTheory.R.off K i) =
      ∏ i ∈ N.filter (fun i => 0 < K i), F (E (nx i)) (C i - (K i : ℂ) / 2) := by
    symm
    refine Finset.prod_nbij nx (fun i hi => ?_) (fun i hi j hj e => ?_) (fun j hj => ?_) (fun i hi => ?_)
    · simp only [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, second_next_of_pos hK hi.2⟩
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hj
      have a := next_val_eq_succ hK hi.2
      have b := next_val_eq_succ hK hj.2
      exact Fin.ext (by have := congrArg Fin.val e; omega)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj
      obtain ⟨i, hi1, hi2⟩ := hj
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.coe_filter, Set.mem_ofPred_eq, N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨not_second_of_pos hK hi2, hi2⟩
      · exact Fin.ext (by rw [next_val_eq_succ hK hi2]; omega)
    · simp only [Finset.mem_filter] at hi
      rw [blockStart_next hK hi.2, blockOffset_next hK hi.2]; congr 2; ring
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ UnitaryWhittaker.GammaStripBound.sc K i), F (E i) (C (ArchimedeanWhittakerTheory.R.st K i) + ArchimedeanWhittakerTheory.R.off K i) =
      ∏ i ∈ N, F (E i) (C i + (K i : ℂ) / 2) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : ¬ UnitaryWhittaker.GammaStripBound.sc K i := (Finset.mem_filter.1 hi).2
    rw [blockStart_eq_self_of_not_second₂ K hi', blockOffset_eq_half_of_not_second K hi']
  rw [h1, h2, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold chI
  by_cases hk : 0 < K i
  · simp [hk, mul_comm]
  · have : K i = 0 := by omega
    simp [this]
end bk

section rp
variable {m : ℕ}
def elt (E K : Fin m → ℕ) (C : Fin m → ℂ) (i : Fin m) : SymmetricPowerDeduction.RI × ℝ :=
  (if h : 0 < K i then Sum.inr (⟨K i, h⟩, (C i).im) else Sum.inl (decide (Odd (E i)), (C i).im), (C i).re)

theorem blockParameter_eq_map_filter (E K : Fin m → ℕ) (C : Fin m → ℂ) :
    CyclicBaseChange.C.blockRealParameter E K C = (Finset.univ.filter fun i => ¬ UnitaryWhittaker.GammaStripBound.sc K i).val.map (elt E K C) := rfl

theorem valid_blk (E K : Fin m → ℕ) (C : Fin m → ℂ) (hK : RealPlaceBlocks K)
    (hP : ∀ i j : Fin m, 0 < K i → j.val = i.val + 1 → (E i + E j + K i + 1) % 2 = 0) (i : Fin m) :
    Valid (elt E K C i) (chI E K C i) := by
  unfold elt chI
  by_cases hk : 0 < K i
  · right
    refine ⟨⟨K i, hk⟩, (C i).im, E i, E (nx i), by simp [hk], hP i (nx i) hk (next_val_eq_succ hK hk), ?_⟩
    simp only [hk, if_true]
    simp only [PNat.mk_coe]
    congr 2 <;> (congr 1; nth_rw 1 [← Complex.re_add_im (C i)]) <;> push_cast <;> ring
  · left
    refine ⟨decide (Odd (E i)), (C i).im, E i, by simp [hk], ?_, ?_⟩
    · rcases Nat.even_or_odd (E i) with h | h
      · have : ¬ Odd (E i) := Nat.not_odd_iff_even.2 h
        simp [this, Nat.even_iff.1 h]
      · simp [h, Nat.odd_iff.1 h]
    · simp only [hk, if_false]
      congr 2; exact (Complex.re_add_im (C i)).symm

theorem lprod_fprod {ι α M : Type} [CommMonoid M] (s : Finset ι) (l : List α) (f : ι → α → M) :
    ∏ j ∈ s, (l.map (f j)).prod = (l.map fun q => ∏ j ∈ s, f j q).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.prod_cons, Finset.prod_mul_distrib, ih]

theorem lprod_comm {α β M : Type} [CommMonoid M] (l₁ : List α) (l₂ : List β) (f : α → β → M) :
    (l₁.map fun p => (l₂.map fun q => f p q).prod).prod = (l₂.map fun q => (l₁.map fun p => f p q).prod).prod := by
  have := Multiset.prod_map_prod_map (l₁ : Multiset α) (l₂ : Multiset β) (f := f)
  simpa [Multiset.map_coe, Multiset.prod_coe] using this

theorem realGammaFactor_tensorRealParam (P Q : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) : realGammaFactor (tensorRealParam P Q) s =
    (P.map fun b => (Q.map fun a => realGammaFactor (tensorRealParam {b} {a}) s).prod).prod := by
  unfold tensorRealParam
  rw [realGammaFactor_bind]
  congr 1
  refine Multiset.map_congr rfl fun b _ => ?_
  rw [realGammaFactor_bind]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [← tensorRealParam, tensorRealParam_single]

theorem realId {n : ℕ} (E K : Fin m → ℕ) (C : Fin m → ℂ) (E' K' : Fin n → ℕ) (C' : Fin n → ℂ) (hK : RealPlaceBlocks K) (hK' : RealPlaceBlocks K')
    (hP : ∀ i j : Fin m, 0 < K i → j.val = i.val + 1 → (E i + E j + K i + 1) % 2 = 0)
    (hP' : ∀ i j : Fin n, 0 < K' i → j.val = i.val + 1 → (E' i + E' j + K' i + 1) % 2 = 0) :
    MeromorphicEq (fun s => realGammaFactor (tensorRealParam (CyclicBaseChange.C.blockRealParameter E' K' C') (CyclicBaseChange.C.blockRealParameter E K C)) s)
      (fun s => ∏ i, ∏ j, gR (E i + E' j) ((C (ArchimedeanWhittakerTheory.R.st K i) + ArchimedeanWhittakerTheory.R.off K i) + (C' (ArchimedeanWhittakerTheory.R.st K' j) + ArchimedeanWhittakerTheory.R.off K' j)) s) := by
  set N := Finset.univ.filter fun i : Fin m => ¬ UnitaryWhittaker.GammaStripBound.sc K i
  set N' := Finset.univ.filter fun j : Fin n => ¬ UnitaryWhittaker.GammaStripBound.sc K' j
  have L : ∀ s, realGammaFactor (tensorRealParam (CyclicBaseChange.C.blockRealParameter E' K' C') (CyclicBaseChange.C.blockRealParameter E K C)) s =
      ∏ j ∈ N', ∏ i ∈ N, realGammaFactor (tensorRealParam {elt E' K' C' j} {elt E K C i}) s := fun s => by
    rw [realGammaFactor_tensorRealParam, blockParameter_eq_map_filter, blockParameter_eq_map_filter, Multiset.map_map]
    simp only [Function.comp_def, Multiset.map_map]
    rfl
  refine (MeromorphicEq.of_eq L).trans ((MeromorphicEq.prod N' fun j _ => MeromorphicEq.prod N fun i _ =>
    pairId _ _ _ _ (valid_blk E' K' C' hK' hP' j) (valid_blk E K C hK hP i)).trans (MeromorphicEq.of_eq fun s => ?_))
  rw [prod_blocks_eq_prod_characters E K C hK (fun e μ => ∏ j, gR (e + E' j) (μ + (C' (ArchimedeanWhittakerTheory.R.st K' j) + ArchimedeanWhittakerTheory.R.off K' j)) s)]
  simp only [fun (q : ℕ × ℂ) => prod_blocks_eq_prod_characters E' K' C' hK' (fun e' μ' => gR (q.1 + e') (q.2 + μ') s)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun j _ => lprod_comm _ _ _, lprod_fprod]

end rp

section cx
def complexGammaFactor₂ (Q : ArchimedeanWeilGroup.ComplexParameter₄) (s : ℂ) : ℂ := CompletedLFunctionTheory.eC 1 Q s * CompletedLFunctionTheory.LC Q s / CompletedLFunctionTheory.LC (Q.map fun a => (-a.1, -a.2)) (1 - s)

theorem chC_one (k : ℤ) (u : ℂ) : AutomorphicRepresentationsGL.chC k u 1 = 1 := by simp [AutomorphicRepresentationsGL.chC]

theorem complexGammaFactor_eq_prod (Q : ArchimedeanWeilGroup.ComplexParameter₄) (s : ℂ) : complexGammaFactor₂ Q s = (Q.map fun a => gC a.1 a.2 s).prod := by
  unfold complexGammaFactor₂ CompletedLFunctionTheory.eC CompletedLFunctionTheory.LC
  rw [Multiset.map_map, ← Multiset.prod_map_mul, ← Multiset.prod_map_div]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_def, chC_one, mul_one, gC, RankinSelbergTheory.iC, Int.natAbs_neg]
  rw [show (1 : ℂ) - s + -a.2 = 1 - s - a.2 by ring]

theorem complexId {m n : ℕ} (l : Fin m → ℤ) (z : Fin m → ℂ) (l' : Fin n → ℤ) (z' : Fin n → ℂ) (s : ℂ) :
    complexGammaFactor₂ (AdmissibleField.In.tenC (CyclicBaseChange.C.prC l' z') (CyclicBaseChange.C.prC l z)) s = ∏ i, ∏ j, gC (l i + l' j) (z i + z' j) s := by
  rw [complexGammaFactor_eq_prod, Finset.prod_comm]
  simp only [AdmissibleField.In.tenC, CyclicBaseChange.C.prC, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def,
    Prod.fst_add, Prod.snd_add]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  rw [add_comm (l' j), add_comm (z' j)]
end cx

theorem archId {k : CharactersWithLocalConditions.Fld} [NumberField k] {n m : ℕ} (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (φ : TotallyRealAndCMFunctoriality.Fam k)
    (e : AutomorphicRepresentationsGL.RP k → Fin m → ℕ) (l : AutomorphicRepresentationsGL.CP k → Fin m → ℤ) (kk : AutomorphicRepresentationsGL.RP k → Fin m → ℕ) (c : ArchimedeanWhittakerTheory.Par k m)
    (e' : AutomorphicRepresentationsGL.RP k → Fin n → ℕ) (l' : AutomorphicRepresentationsGL.CP k → Fin n → ℤ) (k' : AutomorphicRepresentationsGL.RP k → Fin n → ℕ) (c' : ArchimedeanWhittakerTheory.Par k n)
    (hbk : ArchimedeanWhittakerTheory.R.IsDiscreteSeriesBlockData kk) (hpar : CyclicBaseChange.C.BlockParityCondition e kk) (hbk' : ArchimedeanWhittakerTheory.R.IsDiscreteSeriesBlockData k') (hpar' : CyclicBaseChange.C.BlockParityCondition e' k')
    (hre : ∀ w, φ.re w = CyclicBaseChange.C.blockRealParameter (e w) (kk w) (c.1 w)) (hco : ∀ w, φ.co w = CyclicBaseChange.C.prC (l w) (c.2 w))
    (hpR : ∀ w, ρ.parR w = CyclicBaseChange.C.blockRealParameter (e' w) (k' w) (c'.1 w)) (hpC : ∀ w, ρ.parC w = CyclicBaseChange.C.prC (l' w) (c'.2 w)) :
    BaseChangeAndInduction.MeromorphicEq (fun s => CompletedLFunctionTheory.eI 1 (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ) s * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ) s /
      CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ)) (1 - s)) (ArchimedeanWhittakerTheory.TateGammaProduct e l (ArchimedeanWhittakerTheory.R.bp kk c) e' l' (ArchimedeanWhittakerTheory.R.bp k' c')) := by
  set η := CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ with hη
  have split : ∀ s, CompletedLFunctionTheory.eI 1 η s * CompletedLFunctionTheory.LI η s / CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η) (1 - s) =
      (∏ w : AutomorphicRepresentationsGL.RP k, realGammaFactor (tensorRealParam (CyclicBaseChange.C.blockRealParameter (e' w) (k' w) (c'.1 w)) (CyclicBaseChange.C.blockRealParameter (e w) (kk w) (c.1 w))) s) *
      ∏ w : AutomorphicRepresentationsGL.CP k, complexGammaFactor₂ (AdmissibleField.In.tenC (CyclicBaseChange.C.prC (l' w) (c'.2 w)) (CyclicBaseChange.C.prC (l w) (c.2 w))) s := fun s => by
    simp only [CompletedLFunctionTheory.eI, CompletedLFunctionTheory.LI]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace k => w.IsReal)
      (fun w => CompletedLFunctionTheory.eW 1 η w s * CompletedLFunctionTheory.InfinitePlaceLFactor η w s / CompletedLFunctionTheory.InfinitePlaceLFactor (CompletedLFunctionTheory.dualF η) w (1 - s))]
    congr 1
    · refine Finset.prod_congr (by ext; simp) fun w _ => ?_
      have h := w.2
      simp only [CompletedLFunctionTheory.eW, CompletedLFunctionTheory.InfinitePlaceLFactor, h, dite_true, Units.val_one, map_one, Complex.one_re]
      refine (epsilon_mul_L_div_dual_eq_realGammaFactor (η.re ⟨w.1, h⟩) s).trans ?_
      show realGammaFactor (tensorRealParam (ρ.parR ⟨w.1, h⟩) (φ.re ⟨w.1, h⟩)) s = _
      rw [show (⟨w.1, h⟩ : AutomorphicRepresentationsGL.RP k) = w from rfl, hre, hpR]
    · refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex) _ _ fun w => ?_
      have h : ¬ (w.1).IsReal := w.2
      simp only [CompletedLFunctionTheory.eW, CompletedLFunctionTheory.InfinitePlaceLFactor, h, dite_false, Units.val_one, map_one]
      show complexGammaFactor₂ (AdmissibleField.In.tenC (ρ.parC _) (φ.co _)) s = _
      rw [hco, hpC]; rfl
  refine (BaseChangeAndInduction.MeromorphicEq.of_eq split).trans ?_
  unfold ArchimedeanWhittakerTheory.TateGammaProduct
  refine BaseChangeAndInduction.MeromorphicEq.mul (BaseChangeAndInduction.MeromorphicEq.prod _ fun w _ => ?_) (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun w _ => ?_)
  · exact realId (e w) (kk w) (c.1 w) (e' w) (k' w) (c'.1 w) (hbk w) (hbk' w) (hpar w) (hpar' w)
  · exact complexId (l w) (c.2 w) (l' w) (c'.2 w) s

end ArtinGaloisProofs.ConverseTheoremSupercuspidal
