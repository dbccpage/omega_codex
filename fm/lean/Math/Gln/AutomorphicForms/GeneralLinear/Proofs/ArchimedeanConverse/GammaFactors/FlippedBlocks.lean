import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteFunctionalEquation

open Complex MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.FlippedBlocks
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

def hL (s : ℂ) (w : CharacterEntry) : ℂ := exp ((s + w.2) ^ 2) * iL ℝ (w.1, s + w.2)
def hR (s : ℂ) (w : CharacterEntry) : ℂ := exp ((s + w.2) ^ 2) * iR ℝ (w.1, s + w.2)
def LeftShiftedFactorProduct (X : Multiset CharacterEntry) (s : ℂ) (x : CharacterEntry) : ℂ := (X.map fun y => hL s (x + y)).prod
def RightShiftedFactorProduct (X : Multiset CharacterEntry) (s : ℂ) (x : CharacterEntry) : ℂ := (X.map fun y => hR s (x + y)).prod

theorem EL_tensor_eq_prod (U X : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums U X) s = (U.map (LeftShiftedFactorProduct X s)).prod := by
  unfold GaussianGammaProductLeft ArchimedeanWhittaker.entrySums LeftShiftedFactorProduct hL
  rw [Multiset.map_map]
  show (((U.bind fun a => X.map (Prod.mk a))).map _).prod = _
  rw [Multiset.map_bind, Multiset.prod_bind]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [Multiset.map_map]; rfl
theorem ER_tensor_eq_prod (U X : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums U X) s = (U.map (RightShiftedFactorProduct X s)).prod := by
  unfold GaussianGammaProductRight ArchimedeanWhittaker.entrySums RightShiftedFactorProduct hR
  rw [Multiset.map_map]
  show (((U.bind fun a => X.map (Prod.mk a))).map _).prod = _
  rw [Multiset.map_bind, Multiset.prod_bind]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [Multiset.map_map]; rfl

theorem wt_mod (i : ℤ) : wt ℝ (i % 2) = wt ℝ i := by
  have hd : dd ℝ = 1 := by simp [dd]
  simp [wt, hd]
theorem wt_congr {i j : ℤ} (h : i % 2 = j % 2) : wt ℝ i = wt ℝ j := by rw [← wt_mod i, h, wt_mod]
theorem iL_eq_of_mod_two_eq {i j : ℤ} (h : i % 2 = j % 2) (u : ℂ) : iL ℝ (i, u) = iL ℝ (j, u) := by
  have hd : dd ℝ = 1 := by simp [dd]
  simp only [iL, hd, if_true, wt_congr h]
theorem iR_eq_of_mod_two_eq {i j : ℤ} (h : i % 2 = j % 2) (u : ℂ) : iR ℝ (i, u) = iR ℝ (j, u) := by
  unfold iR
  simp only
  rw [wt_congr h, iL_eq_of_mod_two_eq (i := -i) (j := -j) (by omega)]

def md2 (x : CharacterEntry) : CharacterEntry := (x.1 % 2, x.2)
theorem HL_md2 (X : Multiset CharacterEntry) (s : ℂ) (x : CharacterEntry) : LeftShiftedFactorProduct X s (md2 x) = LeftShiftedFactorProduct X s x := by
  unfold LeftShiftedFactorProduct hL md2
  congr 1
  refine Multiset.map_congr rfl fun y _ => ?_
  simp only [Prod.fst_add, Prod.snd_add]
  rw [iL_eq_of_mod_two_eq (i := x.1 % 2 + y.1) (j := x.1 + y.1) (by omega)]
theorem HR_md2 (X : Multiset CharacterEntry) (s : ℂ) (x : CharacterEntry) : RightShiftedFactorProduct X s (md2 x) = RightShiftedFactorProduct X s x := by
  unfold RightShiftedFactorProduct hR md2
  congr 1
  refine Multiset.map_congr rfl fun y _ => ?_
  simp only [Prod.fst_add, Prod.snd_add]
  rw [iR_eq_of_mod_two_eq (i := x.1 % 2 + y.1) (j := x.1 + y.1) (by omega)]
theorem prod_map_HL_eq_of_map_md2_eq {U V : Multiset CharacterEntry} (h : U.map md2 = V.map md2) (X : Multiset CharacterEntry) (s : ℂ) : (U.map (LeftShiftedFactorProduct X s)).prod = (V.map (LeftShiftedFactorProduct X s)).prod := by
  have e : ∀ W : Multiset CharacterEntry, W.map (LeftShiftedFactorProduct X s) = (W.map md2).map (LeftShiftedFactorProduct X s) := fun W => by
    rw [Multiset.map_map]; exact Multiset.map_congr rfl fun x _ => (HL_md2 X s x).symm
  rw [e U, e V, h]
theorem prod_map_HR_eq_of_map_md2_eq {U V : Multiset CharacterEntry} (h : U.map md2 = V.map md2) (X : Multiset CharacterEntry) (s : ℂ) : (U.map (RightShiftedFactorProduct X s)).prod = (V.map (RightShiftedFactorProduct X s)).prod := by
  have e : ∀ W : Multiset CharacterEntry, W.map (RightShiftedFactorProduct X s) = (W.map md2).map (RightShiftedFactorProduct X s) := fun W => by
    rw [Multiset.map_map]; exact Multiset.map_congr rfl fun x _ => (HR_md2 X s x).symm
  rw [e U, e V, h]

theorem shiftedFactorProduct_flip (hf : ArchimedeanWhittakerIntegrals.St_flip) (x x' : CharacterEntry) (h : IsLinkedBelow ℝ x x') (X : Multiset CharacterEntry) (s : ℂ) :
    LeftShiftedFactorProduct X s x * LeftShiftedFactorProduct X s x' * (RightShiftedFactorProduct X s (x + (1, 0)) * RightShiftedFactorProduct X s (x' + (1, 0))) = LeftShiftedFactorProduct X s (x + (1, 0)) * LeftShiftedFactorProduct X s (x' + (1, 0)) * (RightShiftedFactorProduct X s x * RightShiftedFactorProduct X s x') := by
  have hd : dd ℝ = 1 := by simp [dd]
  unfold LeftShiftedFactorProduct RightShiftedFactorProduct
  simp only [← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun y _ => ?_
  have := hf ℝ hd x x' y h s
  simp only [GaussianGammaProductLeft, GaussianGammaProductRight, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] at this
  have e1 : x + (1, 0) + y = x + y + (1, 0) := by abel
  have e2 : x' + (1, 0) + y = x' + y + (1, 0) := by abel
  unfold hL hR
  rw [e1, e2]
  exact this

def LeftBlockProduct (X : Multiset CharacterEntry) (s : ℂ) (U : Multiset CharacterEntry) : ℂ := (U.map (LeftShiftedFactorProduct X s)).prod
def RightBlockProduct (X : Multiset CharacterEntry) (s : ℂ) (U : Multiset CharacterEntry) : ℂ := (U.map (RightShiftedFactorProduct X s)).prod
theorem PL_add_eq_mul (X s) (U V : Multiset CharacterEntry) : LeftBlockProduct X s (U + V) = LeftBlockProduct X s U * LeftBlockProduct X s V := by simp [LeftBlockProduct]
theorem PR_add_eq_mul (X s) (U V : Multiset CharacterEntry) : RightBlockProduct X s (U + V) = RightBlockProduct X s U * RightBlockProduct X s V := by simp [RightBlockProduct]

def ph (x : ℤ × ℂ) : Multiset CharacterEntry := if x.1 < 0 then ((pr x : List CharacterEntry) : Multiset CharacterEntry).map (· + (1, 0)) else (pr x : List CharacterEntry)

theorem linked (l : ℕ) (hl : 0 < l) (z : ℂ) : IsLinkedBelow ℝ (((l : ℤ) + 1, z - (l : ℂ) / 2) : CharacterEntry) ((0 : ℤ), z + (l : ℂ) / 2) := by
  have hd : dd ℝ = 1 := by simp [dd]
  unfold IsLinkedBelow
  have e : ((((l : ℤ) + 1, z - (l : ℂ) / 2) : CharacterEntry) - ((0 : ℤ), z + (l : ℂ) / 2) + (0, 1)) = ((l : ℤ) + 1, 1 - (l : ℂ)) := by
    ext <;> simp; ring
  rw [e]
  simp only [iL, hd, if_true, inv_eq_zero]
  rw [Complex.Gammaℝ_eq_zero_iff]
  rcases Nat.even_or_odd' l with ⟨c, hc | hc⟩
  · have hw : wt ℝ ((l : ℤ) + 1) = 1 := by simp only [wt, hd, if_true]; rw [hc]; push_cast; have : ((2 : ℤ) * c + 1) % 2 = 1 := by omega
                                           rw [this]; rfl
    refine ⟨c - 1, ?_⟩
    have hc1 : 1 ≤ c := by omega
    rw [hw, hc, Nat.cast_sub hc1]; push_cast; ring
  · have hw : wt ℝ ((l : ℤ) + 1) = 0 := by simp only [wt, hd, if_true]; rw [hc]; push_cast; have : ((2 : ℤ) * c + 1 + 1) % 2 = 0 := by omega
                                           rw [this]; rfl
    refine ⟨c, ?_⟩
    rw [hw, hc]; push_cast; ring

theorem one_blk (hf : ArchimedeanWhittakerIntegrals.St_flip) (X : Multiset CharacterEntry) (s : ℂ) (x : ℤ × ℂ) : LeftBlockProduct X s (pr x : List CharacterEntry) * RightBlockProduct X s (ph x) = LeftBlockProduct X s (ph x) * RightBlockProduct X s (pr x : List CharacterEntry) := by
  unfold ph
  split_ifs with h
  · have hl : 0 < x.1.natAbs := Int.natAbs_pos.2 (by omega)
    have := shiftedFactorProduct_flip hf _ _ (linked x.1.natAbs hl x.2) X s
    simp only [LeftBlockProduct, RightBlockProduct, pr, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one]
    exact this
  · rfl

theorem all_blk (hf : ArchimedeanWhittakerIntegrals.St_flip) (X : Multiset CharacterEntry) (s : ℂ) (R : Multiset (ℤ × ℂ)) :
    LeftBlockProduct X s (R.bind fun x => (pr x : List CharacterEntry)) * RightBlockProduct X s (R.bind ph) = LeftBlockProduct X s (R.bind ph) * RightBlockProduct X s (R.bind fun x => (pr x : List CharacterEntry)) := by
  induction R using Multiset.induction_on with
  | empty => simp [LeftBlockProduct, RightBlockProduct]
  | cons x R ih =>
    simp only [Multiset.cons_bind, PL_add_eq_mul, PR_add_eq_mul]
    have := one_blk hf X s x
    linear_combination (LeftBlockProduct X s (R.bind fun x => (pr x : List CharacterEntry)) * RightBlockProduct X s (R.bind ph)) * this + (LeftBlockProduct X s (ph x) * RightBlockProduct X s (pr x : List CharacterEntry)) * ih

theorem two_inj {α : Type} {A B : Multiset α} (h : A + A = B + B) : A = B := by
  ext a
  have := congrArg (Multiset.count a) h
  simp only [Multiset.count_add] at this
  omega

theorem parity_pair_eq (l : ℤ) (a : ℂ) : ({((l + 1) % 2, a)} + {((l + 1 + 1) % 2, a)} : Multiset CharacterEntry) = {((0 : ℤ), a)} + {((1 : ℤ), a)} := by
  rcases Int.emod_two_eq_zero_or_one l with h | h
  · have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (l + 1 + 1) % 2 = 0 := by omega
    rw [h1, h2, add_comm]
  · have h1 : (l + 1) % 2 = 0 := by omega
    have h2 : (l + 1 + 1) % 2 = 1 := by omega
    rw [h1, h2]

def ch2 (x : ℤ × ℂ) : Multiset CharacterEntry := {((0 : ℤ), (x.1 : ℂ) / 2 + x.2), ((1 : ℤ), (x.1 : ℂ) / 2 + x.2)}
def sg (x : ℤ × ℂ) : ℤ × ℂ := (-x.1, x.2)

theorem map_md2_pr (x : ℤ × ℂ) : ((pr x : List CharacterEntry) : Multiset CharacterEntry).map md2 = {(((x.1.natAbs : ℤ) + 1) % 2, x.2 - (x.1.natAbs : ℂ) / 2)} + {((0 : ℤ), x.2 + (x.1.natAbs : ℂ) / 2)} := by
  simp [pr, md2, ← Multiset.cons_coe, ← Multiset.singleton_add]
theorem map_md2_map_add_one_zero (x : ℤ × ℂ) : (((pr x : List CharacterEntry) : Multiset CharacterEntry).map (· + (1, 0))).map md2 = {(((x.1.natAbs : ℤ) + 1 + 1) % 2, x.2 - (x.1.natAbs : ℂ) / 2)} + {((1 : ℤ), x.2 + (x.1.natAbs : ℂ) / 2)} := by
  simp [pr, md2, ← Multiset.cons_coe, ← Multiset.singleton_add]

theorem core (l : ℤ) (a b : ℂ) : (({((l + 1) % 2, a)} + {((0 : ℤ), b)}) + ({((l + 1 + 1) % 2, a)} + {((1 : ℤ), b)}) : Multiset CharacterEntry) = ({((0 : ℤ), a)} + {((1 : ℤ), a)}) + ({((0 : ℤ), b)} + {((1 : ℤ), b)}) := by
  rw [← parity_pair_eq l a]; abel

theorem pt (x : ℤ × ℂ) : (ph x).map md2 + (ph (sg x)).map md2 = ch2 x + ch2 (sg x) := by
  have hpr : pr (sg x) = pr x := by simp [pr, sg]
  have hc : ∀ y : ℤ × ℂ, ch2 y = {((0 : ℤ), (y.1 : ℂ) / 2 + y.2)} + {((1 : ℤ), (y.1 : ℂ) / 2 + y.2)} := fun y => by simp [ch2, ← Multiset.singleton_add]
  have hs1 : ((sg x).1 : ℂ) / 2 + (sg x).2 = x.2 - (x.1 : ℂ) / 2 := by simp [sg]; ring
  rcases lt_trichotomy x.1 0 with h | h | h
  · have h' : ¬ (sg x).1 < 0 := by simp [sg]; omega
    have ha : (x.1.natAbs : ℂ) = -(x.1 : ℂ) := by
      have : ((x.1.natAbs : ℤ) : ℂ) = ((-x.1 : ℤ) : ℂ) := by congr 1; omega
      simpa using this
    simp only [ph, h, h', if_true, if_false, hpr]
    rw [map_md2_pr, map_md2_map_add_one_zero, hc, hc, hs1, add_comm, core, ha]
    have e1 : x.2 - -(x.1 : ℂ) / 2 = (x.1 : ℂ) / 2 + x.2 := by ring
    have e2 : x.2 + -(x.1 : ℂ) / 2 = x.2 - (x.1 : ℂ) / 2 := by ring
    rw [e1, e2]
  · have hx : sg x = x := by ext <;> simp [sg, h]
    have h' : ¬ x.1 < 0 := by omega
    rw [hx]
    simp only [ph, h', if_false]
    rw [map_md2_pr, hc, h]
    have t : (((0 : ℤ).natAbs : ℤ) + 1) % 2 = 1 := by norm_num
    rw [t]
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero, add_zero, zero_add, Int.cast_zero]
    rw [add_comm ({((1 : ℤ), x.2)} : Multiset CharacterEntry) {((0 : ℤ), x.2)}]
  · have h' : (sg x).1 < 0 := by simp [sg]; omega
    have h'' : ¬ x.1 < 0 := by omega
    have ha : (x.1.natAbs : ℂ) = (x.1 : ℂ) := by
      have : ((x.1.natAbs : ℤ) : ℂ) = ((x.1 : ℤ) : ℂ) := by congr 1; omega
      simpa using this
    simp only [ph, h', h'', if_true, if_false, hpr]
    rw [map_md2_pr, map_md2_map_add_one_zero, hc, hc, hs1, core, ha, add_comm]
    have e2 : x.2 + (x.1 : ℂ) / 2 = (x.1 : ℂ) / 2 + x.2 := by ring
    rw [e2]

theorem main : ArchimedeanWhittakerIntegrals.St_flip → GammaQuotientOfSymmetricExponents := by
  intro hf R β X hS hβ s
  rw [EL_tensor_eq_prod, EL_tensor_eq_prod, ER_tensor_eq_prod, ER_tensor_eq_prod]
  have hb : ((bL R : List CharacterEntry) : Multiset CharacterEntry) = (R : Multiset (ℤ × ℂ)).bind fun x => (pr x : List CharacterEntry) := by
    unfold bL; rw [Multiset.coe_bind]
  have h2 : ((R : Multiset (ℤ × ℂ)).bind ph).map md2 = (β : Multiset CharacterEntry).map md2 := by
    have hβ' : (β : Multiset CharacterEntry).map md2 = (R : Multiset (ℤ × ℂ)).bind ch2 := by
      show (β : Multiset CharacterEntry).map (fun x => (x.1 % 2, x.2)) = _
      rw [hβ]; unfold pR; rw [Multiset.bind_map]; rfl
    rw [hβ', Multiset.map_bind]
    apply two_inj
    have s1 : (R : Multiset (ℤ × ℂ)).bind (fun x => (ph (sg x)).map md2) = (R : Multiset (ℤ × ℂ)).bind fun x => (ph x).map md2 := by
      conv_rhs => rw [← hS]
      rw [Multiset.bind_map]; rfl
    have s2 : (R : Multiset (ℤ × ℂ)).bind (fun x => ch2 (sg x)) = (R : Multiset (ℤ × ℂ)).bind ch2 := by
      conv_rhs => rw [← hS]
      rw [Multiset.bind_map]; rfl
    have hA : ((R : Multiset (ℤ × ℂ)).bind fun x => (ph x).map md2) + ((R : Multiset (ℤ × ℂ)).bind fun x => (ph x).map md2) = (R : Multiset (ℤ × ℂ)).bind fun x => (ph x).map md2 + (ph (sg x)).map md2 := by
      rw [Multiset.bind_add, s1]
    have hB : (R : Multiset (ℤ × ℂ)).bind ch2 + (R : Multiset (ℤ × ℂ)).bind ch2 = (R : Multiset (ℤ × ℂ)).bind fun x => ch2 x + ch2 (sg x) := by
      rw [Multiset.bind_add, s2]
    rw [hA, hB]
    exact Multiset.bind_congr fun x _ => pt x
  have := all_blk hf X s (R : Multiset (ℤ × ℂ))
  unfold LeftBlockProduct RightBlockProduct at this
  rw [hb, ← prod_map_HL_eq_of_map_md2_eq h2 X s, ← prod_map_HR_eq_of_map_md2_eq h2 X s]
  exact this

end GeneralLinearForms.Proofs₂.FlippedBlocks
