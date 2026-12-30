import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.PowerSeriesQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.PadicIntegerLimits

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Finset

noncomputable section

section Alg

variable {R : Type} [CommRing R] {h : ℕ}

theorem wordSeriesMul_assoc (x y z : List (Fin h) → R) :
    wordSeriesMul (wordSeriesMul x y) z = wordSeriesMul x (wordSeriesMul y z) := by
  funext w
  simp only [wordSeriesMul]
  set L := w.length with hL
  let f : ℕ → ℕ → R := fun i k => x (w.take i) * y ((w.drop i).take (k - i)) * z (w.drop k)
  have e1 : ∑ k ∈ range (L + 1), (∑ i ∈ range ((w.take k).length + 1),
      x ((w.take k).take i) * y ((w.take k).drop i)) * z (w.drop k) =
      ∑ k ∈ Ico 0 (L + 1), ∑ i ∈ Ico 0 (k + 1), f i k := by
    rw [← range_eq_Ico]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [List.length_take_of_le (by omega), ← range_eq_Ico, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [f, List.take_take, List.drop_take, Nat.min_eq_left (by omega : i ≤ k)]
  have e2 : ∑ i ∈ range (L + 1), x (w.take i) * ∑ j ∈ range ((w.drop i).length + 1),
      y ((w.drop i).take j) * z ((w.drop i).drop j) =
      ∑ i ∈ Ico 0 (L + 1), ∑ k ∈ Ico i (L + 1), f i k := by
    rw [← range_eq_Ico]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [sum_Ico_eq_sum_range, List.length_drop, mul_sum, show L + 1 - i = L - i + 1 by omega]
    refine sum_congr rfl fun j _ => ?_
    simp only [f, List.drop_drop, Nat.add_sub_cancel_left, mul_assoc]
  rw [e1, e2, sum_Ico_Ico_comm]

def wordSeriesTrunc (N : ℕ) (x : List (Fin h) → R) : List (Fin h) → R :=
  fun w => if w.length ≤ N then x w else 0

theorem wordSeriesTrunc_of_le {N : ℕ} (x : List (Fin h) → R) {w : List (Fin h)} (hw : w.length ≤ N) :
    wordSeriesTrunc N x w = x w := if_pos hw

theorem wordSeriesTrunc_mul_left (N : ℕ) (x y : List (Fin h) → R) :
    wordSeriesTrunc N (wordSeriesMul (wordSeriesTrunc N x) y) = wordSeriesTrunc N (wordSeriesMul x y) := by
  funext w
  unfold wordSeriesTrunc
  split_ifs with hw
  · simp only [wordSeriesMul]
    refine sum_congr rfl fun i _ => ?_
    rw [if_pos (by simp only [List.length_take]; omega)]
  · rfl

theorem wordSeriesTrunc_mul_right (N : ℕ) (x y : List (Fin h) → R) :
    wordSeriesTrunc N (wordSeriesMul x (wordSeriesTrunc N y)) = wordSeriesTrunc N (wordSeriesMul x y) := by
  funext w
  unfold wordSeriesTrunc
  split_ifs with hw
  · simp only [wordSeriesMul]
    refine sum_congr rfl fun i _ => ?_
    rw [if_pos (by simp only [List.length_drop]; omega)]
  · rfl

theorem map_wordSeriesMul {S : Type} [CommRing S] (f : R →+* S) (x y : List (Fin h) → R) :
    (fun w => f (wordSeriesMul x y w)) = wordSeriesMul (fun w => f (x w)) (fun w => f (y w)) := by
  funext w
  simp only [wordSeriesMul, map_sum, map_mul]

def wordSeriesUnit : List (Fin h) → R := fun w => if w = [] then 1 else 0

theorem wordSeriesUnit_mul (x : List (Fin h) → R) : wordSeriesMul wordSeriesUnit x = x := by
  funext w
  simp only [wordSeriesMul, wordSeriesUnit]
  rw [sum_eq_single 0]
  · simp
  · intro i hi h0
    rw [mem_range] at hi
    rw [if_neg, zero_mul]
    intro he
    have := congrArg List.length he
    simp only [List.length_take, List.length_nil] at this
    omega
  · intro h0; simp at h0

end Alg

section Grp

variable (p : ℕ) [Fact p.Prime]

def truncUnipotentSeries (h n N : ℕ) : Type :=
  {a : List (Fin h) → ZMod (p ^ n) // a [] = 1 ∧ ∀ w, N < w.length → a w = 0}

variable {p} {h n N : ℕ}

theorem truncUnipotentSeries_ext {a b : truncUnipotentSeries p h n N} (e : a.1 = b.1) : a = b := Subtype.ext e

instance : Mul (truncUnipotentSeries p h n N) where
  mul a b := ⟨wordSeriesTrunc N (wordSeriesMul a.1 b.1), by
    refine ⟨?_, fun w hw => if_neg (by omega)⟩
    simp [wordSeriesTrunc, wordSeriesMul, a.2.1, b.2.1], ⟩

instance : One (truncUnipotentSeries p h n N) where
  one := ⟨wordSeriesUnit, by simp [wordSeriesUnit], fun w hw => if_neg (by rintro rfl; simp at hw)⟩

theorem truncUnipotentSeries_mul_val (a b : truncUnipotentSeries p h n N) :
    (a * b).1 = wordSeriesTrunc N (wordSeriesMul a.1 b.1) := rfl

theorem wordSeriesUnit_val : (1 : truncUnipotentSeries p h n N).1 = wordSeriesUnit := rfl

theorem wordSeriesTrunc_val (a : truncUnipotentSeries p h n N) : wordSeriesTrunc N a.1 = a.1 := by
  funext w
  unfold wordSeriesTrunc
  split_ifs with hw
  · rfl
  · exact (a.2.2 w (by omega)).symm

theorem truncUnipotentSeries_assoc (a b c : truncUnipotentSeries p h n N) : a * b * c = a * (b * c) := by
  apply truncUnipotentSeries_ext
  rw [truncUnipotentSeries_mul_val, truncUnipotentSeries_mul_val, truncUnipotentSeries_mul_val, truncUnipotentSeries_mul_val, wordSeriesTrunc_mul_left,
    wordSeriesTrunc_mul_right, wordSeriesMul_assoc]

theorem truncUnipotentSeries_one_mul (a : truncUnipotentSeries p h n N) : 1 * a = a := by
  apply truncUnipotentSeries_ext
  rw [truncUnipotentSeries_mul_val, wordSeriesUnit_val, wordSeriesUnit_mul, wordSeriesTrunc_val]

theorem truncUnipotentSeries_mul_right_cancel {a x y : truncUnipotentSeries p h n N} (e : x * a = y * a) : x = y := by
  apply truncUnipotentSeries_ext
  have key : ∀ L, ∀ w : List (Fin h), w.length = L → x.1 w = y.1 w := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro w hwL
      by_cases hw : N < w.length
      · rw [x.2.2 w hw, y.2.2 w hw]
      have e1 := congrFun (congrArg Subtype.val e) w
      rw [truncUnipotentSeries_mul_val, truncUnipotentSeries_mul_val, wordSeriesTrunc_of_le _ (by omega),
        wordSeriesTrunc_of_le _ (by omega)] at e1
      simp only [wordSeriesMul] at e1
      rw [sum_range_succ, sum_range_succ, List.take_length, List.drop_length, a.2.1, mul_one,
        mul_one] at e1
      have e2 : ∑ i ∈ range w.length, x.1 (w.take i) * a.1 (w.drop i) =
          ∑ i ∈ range w.length, y.1 (w.take i) * a.1 (w.drop i) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [ih i (by omega) _ (by simp only [List.length_take]; omega)]
      rw [e2] at e1
      exact add_left_cancel e1
  funext w
  exact key _ w rfl

def truncUnipotentSeriesEquiv : truncUnipotentSeries p h n N ≃ (nonemptyWordLe h N → ZMod (p ^ n)) where
  toFun a w := a.1 w.1
  invFun c := ⟨fun w => if hw : 1 ≤ w.length ∧ w.length ≤ N then c ⟨w, hw⟩
      else if w = [] then 1 else 0, by simp, fun w hw => by
    show (if hw : 1 ≤ w.length ∧ w.length ≤ N then c ⟨w, hw⟩ else if w = [] then 1 else 0) = 0
    rw [dif_neg (by omega), if_neg]
    rintro rfl; simp at hw⟩
  left_inv a := by
    apply truncUnipotentSeries_ext
    funext w
    dsimp only
    split_ifs with h1 h2
    · rfl
    · rw [h2, a.2.1]
    · refine (a.2.2 w ?_).symm
      have : w.length ≠ 0 := fun h0 => h2 (List.eq_nil_of_length_eq_zero h0)
      omega
  right_inv c := by
    funext w
    exact dif_pos w.2

instance : Finite (truncUnipotentSeries p h n N) := Finite.of_equiv _ truncUnipotentSeriesEquiv.symm

theorem truncUnipotentSeries_card : Nat.card (truncUnipotentSeries p h n N) = p ^ (n * Nat.card (nonemptyWordLe h N)) := by
  rw [Nat.card_congr truncUnipotentSeriesEquiv, Nat.card_fun, Nat.card_zmod, pow_mul]

theorem truncUnipotentSeries_exists_left_inv (a : truncUnipotentSeries p h n N) : ∃ b : truncUnipotentSeries p h n N, b * a = 1 :=
  (Finite.injective_iff_surjective.mp (fun _ _ e => truncUnipotentSeries_mul_right_cancel e :
    Function.Injective fun x : truncUnipotentSeries p h n N => x * a)) 1

instance : Inv (truncUnipotentSeries p h n N) where
  inv a := (truncUnipotentSeries_exists_left_inv a).choose

instance truncUnipotentSeries_group : Group (truncUnipotentSeries p h n N) :=
  Group.ofLeftAxioms truncUnipotentSeries_assoc truncUnipotentSeries_one_mul fun a => (truncUnipotentSeries_exists_left_inv a).choose_spec

theorem truncUnipotentSeries_pgroup : IsPGroup p (truncUnipotentSeries p h n N) := IsPGroup.of_card truncUnipotentSeries_card

end Grp

section Lim

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def truncUnipotentSeriesReduce {n n' N N' : ℕ} (hn : n ≤ n') (hN : N ≤ N') :
    truncUnipotentSeries p h n' N' →* truncUnipotentSeries p h n N where
  toFun a := ⟨wordSeriesTrunc N fun w => ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) (a.1 w), by
    refine ⟨?_, fun w hw => if_neg (by omega)⟩
    rw [wordSeriesTrunc_of_le (w := []) _ (Nat.zero_le _), a.2.1, map_one]⟩
  map_one' := by
    apply truncUnipotentSeries_ext
    funext w
    show wordSeriesTrunc N (fun w => ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n))
      ((wordSeriesUnit : List (Fin h) → ZMod (p ^ n')) w)) w = wordSeriesUnit w
    unfold wordSeriesTrunc wordSeriesUnit
    dsimp only
    split_ifs <;> first | exact map_one _ | exact map_zero _ | simp_all
  map_mul' a b := by
    apply truncUnipotentSeries_ext
    show (wordSeriesTrunc N fun w => ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n))
      (wordSeriesTrunc N' (wordSeriesMul a.1 b.1) w)) = wordSeriesTrunc N (wordSeriesMul
        (wordSeriesTrunc N fun w => ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) (a.1 w))
        (wordSeriesTrunc N fun w => ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) (b.1 w)))
    rw [wordSeriesTrunc_mul_left, wordSeriesTrunc_mul_right, ← map_wordSeriesMul]
    funext w
    unfold wordSeriesTrunc
    dsimp only
    split_ifs <;> first | rfl | omega

def truncOnePlusX (n N : ℕ) (i : Fin h) : truncUnipotentSeries p h n N :=
  ⟨wordSeriesTrunc N (wordSeriesOnePlusX i), by simp [wordSeriesTrunc, wordSeriesOnePlusX], fun w hw => if_neg (by omega)⟩

theorem truncUnipotentSeriesReduce_val {n n' N N' : ℕ} (hn : n ≤ n') (hN : N ≤ N') (a : truncUnipotentSeries p h n' N') :
    (truncUnipotentSeriesReduce hn hN a).1 =
      wordSeriesTrunc N fun w => ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) (a.1 w) := rfl

theorem truncOnePlusX_val (n N : ℕ) (i : Fin h) :
    (truncOnePlusX (p := p) n N i).1 = wordSeriesTrunc N (wordSeriesOnePlusX i) := rfl

theorem truncUnipotentSeriesReduce_truncOnePlusX {n n' N N' : ℕ} (hn : n ≤ n') (hN : N ≤ N') (i : Fin h) :
    truncUnipotentSeriesReduce hn hN (truncOnePlusX (p := p) n' N' i) = truncOnePlusX n N i := by
  apply truncUnipotentSeries_ext
  funext w
  rw [truncUnipotentSeriesReduce_val, truncOnePlusX_val, truncOnePlusX_val]
  by_cases h1 : w.length ≤ N
  · simp only [wordSeriesTrunc, if_pos h1, if_pos (h1.trans hN), wordSeriesOnePlusX]
    split_ifs <;> simp only [map_one, map_zero]
  · simp only [wordSeriesTrunc, if_neg h1]

variable {F : Type} [Group F] [TopologicalSpace F] {W : Subgroup F} {d : ℕ} {b : Fin d → W}

theorem truncMagnusHom_ex (hb : IsFreeProPBasis p W d b) (n N : ℕ) :
    ∃ f : W →* truncUnipotentSeries p d n N, IsLocallyConstant f ∧ ∀ i, f (b i) = truncOnePlusX n N i :=
  (hb _ truncUnipotentSeries_pgroup _).exists

def truncMagnusHom (hb : IsFreeProPBasis p W d b) (n N : ℕ) : W →* truncUnipotentSeries p d n N :=
  (truncMagnusHom_ex hb n N).choose

theorem truncMagnusHom_lc (hb : IsFreeProPBasis p W d b) (n N : ℕ) : IsLocallyConstant (truncMagnusHom hb n N) :=
  (truncMagnusHom_ex hb n N).choose_spec.1

theorem truncMagnusHom_gen (hb : IsFreeProPBasis p W d b) (n N : ℕ) (i : Fin d) :
    truncMagnusHom hb n N (b i) = truncOnePlusX n N i :=
  (truncMagnusHom_ex hb n N).choose_spec.2 i

theorem truncMagnusHom_red (hb : IsFreeProPBasis p W d b) {n n' N N' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (v : W) : truncUnipotentSeriesReduce hn hN (truncMagnusHom hb n' N' v) = truncMagnusHom hb n N v := by
  have e : (truncUnipotentSeriesReduce hn hN).comp (truncMagnusHom hb n' N') = truncMagnusHom hb n N := by
    refine (hb _ truncUnipotentSeries_pgroup fun i => truncOnePlusX n N i).unique ⟨?_, fun i => ?_⟩
      ⟨truncMagnusHom_lc hb n N, truncMagnusHom_gen hb n N⟩
    · rw [MonoidHom.coe_comp]; exact (truncMagnusHom_lc hb n' N').comp _
    · rw [MonoidHom.comp_apply, truncMagnusHom_gen, truncUnipotentSeriesReduce_truncOnePlusX]
  exact DFunLike.congr_fun e v

theorem truncMagnusHom_coeff_castHom (hb : IsFreeProPBasis p W d b) {n n' N N' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (v : W) {w : List (Fin d)} (hw : w.length ≤ N) :
    (truncMagnusHom hb n N v).1 w =
      ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) ((truncMagnusHom hb n' N' v).1 w) := by
  rw [← truncMagnusHom_red hb hn hN v, truncUnipotentSeriesReduce_val]
  exact wordSeriesTrunc_of_le _ hw

def magnusCoeffLimit (hb : IsFreeProPBasis p W d b) (v : W) (w : List (Fin d)) : ℤ_[p] :=
  (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.exists_padicInt_of_compatible p (fun n => (truncMagnusHom hb n w.length v).1 w) fun _ _ hk =>
    (truncMagnusHom_coeff_castHom hb hk le_rfl v le_rfl).symm).choose

theorem magnusCoeffLimit_spec (hb : IsFreeProPBasis p W d b) (n : ℕ) (v : W) (w : List (Fin d)) :
    PadicInt.toZModPow n (magnusCoeffLimit hb v w) = (truncMagnusHom hb n w.length v).1 w :=
  (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.exists_padicInt_of_compatible p (fun n => (truncMagnusHom hb n w.length v).1 w) fun _ _ hk =>
    (truncMagnusHom_coeff_castHom hb hk le_rfl v le_rfl).symm).choose_spec n

theorem magnusCoeffLimit_spec' (hb : IsFreeProPBasis p W d b) (n N : ℕ) (v : W) {w : List (Fin d)}
    (hw : w.length ≤ N) :
    PadicInt.toZModPow n (magnusCoeffLimit hb v w) = (truncMagnusHom hb n N v).1 w := by
  rw [magnusCoeffLimit_spec, truncMagnusHom_coeff_castHom hb le_rfl hw v le_rfl, ZMod.castHom_self]
  rfl

theorem magnusCoeffLimit_lc (hb : IsFreeProPBasis p W d b) (n : ℕ) (w : List (Fin d)) :
    IsLocallyConstant fun v => PadicInt.toZModPow n (magnusCoeffLimit hb v w) := by
  have e : (fun v => PadicInt.toZModPow n (magnusCoeffLimit hb v w)) =
      (fun a : truncUnipotentSeries p d n w.length => a.1 w) ∘ truncMagnusHom hb n w.length := by
    funext v; exact magnusCoeffLimit_spec hb n v w
  rw [e]
  exact (truncMagnusHom_lc hb n w.length).comp _

theorem magnusCoeffLimit_nil (hb : IsFreeProPBasis p W d b) (v : W) : magnusCoeffLimit hb v [] = 1 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [magnusCoeffLimit_spec, map_one]
  exact (truncMagnusHom hb n _ v).2.1

theorem magnusCoeffLimit_mul (hb : IsFreeProPBasis p W d b) (u v : W) :
    magnusCoeffLimit hb (u * v) = wordSeriesMul (magnusCoeffLimit hb u) (magnusCoeffLimit hb v) := by
  funext w
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [magnusCoeffLimit_spec, map_mul, truncUnipotentSeries_mul_val, wordSeriesTrunc_of_le _ le_rfl]
  simp only [wordSeriesMul, map_sum, map_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [magnusCoeffLimit_spec' hb n w.length u (by simp only [List.length_take]; omega),
    magnusCoeffLimit_spec' hb n w.length v (by simp only [List.length_drop]; omega)]

theorem magnusCoeffLimit_gen (hb : IsFreeProPBasis p W d b) (i : Fin d) :
    magnusCoeffLimit hb (b i) = wordSeriesOnePlusX i := by
  funext w
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [magnusCoeffLimit_spec, truncMagnusHom_gen]
  rw [truncOnePlusX_val, wordSeriesTrunc_of_le _ le_rfl]
  unfold wordSeriesOnePlusX
  split_ifs <;> simp

end Lim

variable (p : ℕ) [Fact p.Prime]

theorem existsMagnusSeries_holds : existsMagnusSeries p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e _ hH
  have hb := hH.2.2.2.1
  refine ⟨fun v => magnusCoeffLimit hb ⟨v, Subgroup.mem_top v⟩, fun w => ?_, fun v => magnusCoeffLimit_nil hb _,
    fun u v => magnusCoeffLimit_mul hb ⟨u, Subgroup.mem_top u⟩ ⟨v, Subgroup.mem_top v⟩,
    fun i => magnusCoeffLimit_gen hb i⟩
  exact AbsoluteGrothendieck.FreeProPHodgeTateWeights.cont_of_mod _ fun r =>
    (magnusCoeffLimit_lc hb r w).comp_continuous (continuous_id.subtype_mk fun v => Subgroup.mem_top v)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
