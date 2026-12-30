import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Fintype.Card
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FinitePlaceExponent
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.ArchimedeanSeparation
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.PoleAtOne
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModelStatement
import Gln.Functoriality.SmallRank.Statements.Ramanujan.InfinitePlaceBound
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArchimedeanExponents
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
import Gln.Functoriality.SmallRank.Statements.Ramanujan.OneTemperedInfinitePlace
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
section
namespace CyclicBaseChange.MultisetPairingHall
variable {α β : Type*}
open Classical in
theorem countP_le_countP_of_imp (P Q : β → Prop) (X : Multiset β) (h : ∀ x ∈ X, P x → Q x) : X.countP P ≤ X.countP Q := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have i := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.countP_cons, Multiset.countP_cons]
    split_ifs with c1 c2 c2
    · simpa using i
    · exact absurd (ha (by simpa using c1)) (by simpa using c2)
    · simp at c1 c2 ⊢
      omega
    · simpa using i
open Classical in
theorem countP_nsmul_eq_mul (P : α → Prop) (l : Multiset α) (n : ℕ) : (n • l).countP P = n * l.countP P := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Multiset.countP_add, ih, Nat.succ_mul]
open Classical in
theorem countP_map_eq_countP_comp (P : α → Prop) (f : β → α) (X : Multiset β) : (X.map f).countP P = X.countP (fun x => P (f x)) := by
  rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
open Classical in
theorem countP_eq_card_filter_univ (P : α → Prop) (l : Multiset α) : l.countP P = (Finset.univ.filter fun i : l => P i.1).card := by
  conv_lhs => rw [← Multiset.map_univ_coe l]
  rw [Multiset.countP_map]
  rfl
theorem hall (R : α → α → Prop) (l l' : Multiset α) (n : ℕ) (hn : 0 < n) (X : Multiset (α × α))
    (h1 : X.map Prod.fst = n • l) (h2 : X.map Prod.snd = n • l') (hR : ∀ p ∈ X, R p.1 p.2) :
    ∃ M : Multiset (α × α), M.map Prod.fst = l ∧ M.map Prod.snd = l' ∧ ∀ p ∈ M, R p.1 p.2 := by
  classical
  have cnt : ∀ P Q : α → Prop, (∀ x y, P x → R x y → Q y) → l.countP P ≤ l'.countP Q := by
    intro P Q h
    have a := countP_le_countP_of_imp (fun p : α × α => P p.1) (fun p => Q p.2) X fun p hp c => h _ _ c (hR p hp)
    rw [← countP_map_eq_countP_comp P Prod.fst, ← countP_map_eq_countP_comp Q Prod.snd, h1, h2, countP_nsmul_eq_mul, countP_nsmul_eq_mul] at a
    exact Nat.le_of_mul_le_mul_left a hn
  let t : l → Finset l' := fun i => Finset.univ.filter fun j => R i.1 j.1
  have H : ∀ s : Finset l, s.card ≤ (s.biUnion t).card := by
    intro s
    have c := cnt (fun x => ∃ i ∈ s, i.1 = x) (fun y => ∃ i ∈ s, R i.1 y) fun x y ⟨i, hi, e⟩ r => ⟨i, hi, e ▸ r⟩
    rw [countP_eq_card_filter_univ, countP_eq_card_filter_univ] at c
    have b1 : s.card ≤ (Finset.univ.filter fun i : l => ∃ j ∈ s, j.1 = i.1).card :=
      Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, rfl⟩
    have b2 : (Finset.univ.filter fun i : l' => ∃ j ∈ s, R j.1 i.1).card ≤ (s.biUnion t).card :=
      Finset.card_le_card fun i hi => by
        obtain ⟨j, hj, r⟩ := (Finset.mem_filter.1 hi).2
        exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨Finset.mem_univ _, r⟩⟩
    exact Nat.le_trans b1 (Nat.le_trans (by convert c) b2)
  obtain ⟨e, ei, he⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 H
  have cd : Multiset.card l = Multiset.card l' := by
    have c1 := congrArg Multiset.card h1
    have c2 := congrArg Multiset.card h2
    rw [Multiset.card_map, Multiset.card_nsmul] at c1 c2
    exact Nat.eq_of_mul_eq_mul_left hn (c1.symm.trans c2)
  have bij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨ei, by simpa using cd⟩
  refine ⟨Finset.univ.val.map fun i : l => (i.1, (e i).1), ?_, ?_, ?_⟩
  · rw [Multiset.map_map]
    exact Multiset.map_univ_coe l
  · rw [Multiset.map_map]
    have := Multiset.map_univ_coe l'
    conv_rhs => rw [← this, ← Multiset.map_univ_val_equiv (Equiv.ofBijective e bij), Multiset.map_map]
    rfl
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (Finset.mem_filter.1 (he i)).2
end CyclicBaseChange.MultisetPairingHall
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.InfiniteExponentBound
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq)
open CyclicBaseChange.FiniteExponentBound (u1 satake_singleton_eq_local₂ d_nonneg)
theorem exists_unitary_complexParameter_re_eq {k : Fld} [NumberField k] (σ : CF k) (w : CP k) {c : ℤ × ℂ} (m : c ∈ σ.f.parC w) :
    ∃ c' ∈ (U σ).f.parC w, c.2.re = c'.2.re + yy σ := by
  have e := CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalHarmonicAnalysis.locAll.2.1 (uu σ) (yy σ : ℂ) w
  rw [← f_eq σ] at e
  rw [e] at m
  obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 m
  exact ⟨c', hc', by simp⟩
theorem exists_weakTensor₂ (I : In) (t : AutomorphicTensorProduct.T1) {k : Fld} [NumberField k] [IsCMField k] (b : Base k) {π u : CF k}
    (uπ : π.f.Unitary) (uU : u.f.Unitary) : ∃ B, IsWeakTensorProduct₂ {π} {u} B := by
  obtain ⟨B, -, s2, -⟩ := t k {π} {u} b (u1 uπ) (u1 uU)
  refine ⟨B, ?_⟩
  have ev := (Function.Involutive.injective (AutomorphicTensorProduct.conjPlace_conjPlace₂ (k := k))).tendsto_cofinite.eventually
    (sph_ev I (({π} : Isob k) + {u}))
  filter_upwards [ev, sph_ev I {π}, sph_ev I {u}] with w a b d
  exact (s2 w a b d).2
theorem reach (I : In) (t : AutomorphicTensorProduct.T1) (h : Sh) (s : ComplexExponentsAdd) {k : Fld} [NumberField k] [IsCMField k] (b : Base k) (π : CF k)
    (w : CP k) (δ ν : ℝ) (uπ : π.f.Unitary) (d0 : 0 ≤ δ) (bd : ExponentBoundAE {π} δ) {a : ℤ × ℂ} (ma : a ∈ π.f.parC w)
    (ha : a.2.re = -ν) (hl : δ < ν) (j : ℕ) :
    ∃ (u : CF k) (y : ℝ), u.f.Unitary ∧ |y| ≤ j * δ ∧ ∃ c ∈ u.f.parC w, c.2.re + y ≤ -((j + 1) * ν) := by
  have hν : 0 < ν := d0.trans_lt hl
  induction j with
  | zero => exact ⟨π, 0, uπ, by simp, a, ma, by simp [ha]⟩
  | succ j ih =>
    obtain ⟨u, y, uU, hy, c, mc, hc⟩ := ih
    have c0 : c.2.re ≤ 0 := by
      by_contra n
      push Not at n
      have l := (abs_le.1 hy).1
      have : (j : ℝ) * δ ≤ j * ν := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _)
      linarith
    obtain ⟨B, W⟩ := exists_weakTensor₂ I t b uπ uU
    obtain ⟨σ, hσ, c', mc', hc'⟩ := s k b π u B w uπ uU W a ma c mc (by linarith) c0
    obtain ⟨c'', m'', e⟩ := exists_unitary_complexParameter_re_eq σ w mc'
    have hs := h k {π} {u} B δ (u1 uπ) (u1 uU) W d0 bd σ hσ
    refine ⟨U σ, y + yy σ, unitaryNormalisation_unitary σ, ?_, c'', m'', ?_⟩
    · have := abs_add_le y (yy σ)
      push_cast
      linarith
    · push_cast
      linarith
theorem neg_side (hm : RankinSelbergTheory.ArchimedeanComponentProperty) (I : In) (t : AutomorphicTensorProduct.T1) (h : Sh) (s : ComplexExponentsAdd) {k : Fld} [NumberField k] [IsCMField k] (b : Base k)
    (π : CF k) (w : CP k) (δ : ℝ) (uπ : π.f.Unitary) (bd : ExponentBoundAE {π} δ) {a : ℤ × ℂ} (ma : a ∈ π.f.parC w) : -a.2.re ≤ δ := by
  by_contra n
  push Not at n
  have d0 := d_nonneg I uπ bd
  have hp : 0 < -a.2.re - δ := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((1 / 2 - -a.2.re) / (-a.2.re - δ))
  rw [div_lt_iff₀ hp] at hj
  obtain ⟨u, y, uU, hy, c, mc, hc⟩ := reach I t h s b π w δ (-a.2.re) uπ d0 bd ma (by ring) n j
  have sm := (hm k _ u.f u.2 uU).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq u.f w _).2 rfl) c mc
  have l1 := (abs_lt.1 sm).1
  have l2 := (abs_le.1 hy).1
  nlinarith
theorem bd_dual (I : In) {k : Fld} [NumberField k] {π : CF k} {δ : ℝ} (uπ : π.f.Unitary) (bd : ExponentBoundAE {π} δ) :
    ExponentBoundAE {cf π.f.dual π.2} δ := by
  filter_upwards [bd, sph_ev I {π}] with v c s α mα
  have hv : (π.f.loc v).Sph := s _ (Multiset.mem_singleton_self _)
  have d := BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp π.f π.2 uπ v hv
  have cj := BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 uπ v hv
  rw [satake_singleton_eq_local₂] at mα
  have m' : α ∈ sat (π.f.dual.loc v) := mα
  rw [d.2, ← cj] at m'
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 m'
  rw [RCLike.norm_conj]
  exact c β (by rw [satake_singleton_eq_local₂]; exact hβ)
theorem topI (hm : RankinSelbergTheory.ArchimedeanComponentProperty) (I : In) (t : AutomorphicTensorProduct.T1) (h : Sh) (s : ComplexExponentsAdd) : InfinitePlaceExponentBound := by
  intro k _ _ b π δ uπ bd w a ma
  refine abs_le.2 ⟨?_, ?_⟩
  · have := neg_side hm I t h s b π w δ uπ bd ma
    linarith
  · have L := (LocalHarmonicAnalysis.locAll.2.1 k _ π.f).2 w
    have m : ((-a.1, -a.2) : ℤ × ℂ) ∈ (cf π.f.dual π.2).f.parC w := by
      show _ ∈ π.f.dual.parC w
      rw [L.2.1]
      exact Multiset.mem_map_of_mem _ ma
    have := neg_side hm I t h s b (cf π.f.dual π.2) w δ uπ.dual (bd_dual I uπ bd) m
    simpa using this
end CyclicBaseChange.InfiniteExponentBound
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.TemperedFromInfinitePlace
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf)
section ms
def K (M : Multiset (ℤ × ℂ)) (y : ℝ) : ℝ := (M.countP (fun x => x.2.re + y = -1 / 2) : ℝ) / 2
theorem K_zero {M : Multiset (ℤ × ℂ)} (h : ∀ x ∈ M, x.2.re = 0) : K M 0 = 0 := by
  have : M.countP (fun x => x.2.re + 0 = -1 / 2) = 0 := Multiset.countP_eq_zero.2 fun x m => by
    rw [h x m]; norm_num
  rw [K, this]; simp
theorem K_q' {M : Multiset (ℤ × ℂ)} (h : ∀ x ∈ M, x.2.re = 1 / 4 ∨ x.2.re = -1 / 4) : K M (1 / 4) = 0 := by
  have : M.countP (fun x => x.2.re + 1 / 4 = -1 / 2) = 0 := Multiset.countP_eq_zero.2 fun x m => by
    rcases h x m with a | a <;> rw [a] <;> norm_num
  rw [K, this]; simp
theorem K_q {M : Multiset (ℤ × ℂ)} (h : ∀ x ∈ M, x.2.re = 1 / 4 ∨ x.2.re = -1 / 4) :
    K M (-(1 / 4)) = (Multiset.card M : ℝ) / 4 - (M.map fun x => x.2.re).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [K]
  | cons a s ih =>
    have ih' := ih fun x m => h x (Multiset.mem_cons_of_mem m)
    rw [K] at ih' ⊢
    rcases h a (Multiset.mem_cons_self a s) with e | e
    · rw [Multiset.countP_cons_of_neg _ (by rw [e]; norm_num), ih', Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, e]
      push_cast; ring
    · rw [Multiset.countP_cons_of_pos _ (by rw [e]; norm_num), Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, e]
      push_cast
      rw [add_div, ih']; ring
theorem bind_le' {α β : Type*} (X : Multiset α) {f g : α → Multiset β} (h : ∀ x, f x ≤ g x) : X.bind f ≤ X.bind g := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.cons_bind, Multiset.cons_bind]; exact add_le_add (h a) ih
theorem bind_le {α β : Type*} {X' X : Multiset α} {f g : α → Multiset β} (l : X' ≤ X) (h : ∀ x, f x ≤ g x) :
    X'.bind f ≤ X.bind g := by
  obtain ⟨Z, rfl⟩ := Multiset.le_iff_exists_add.1 l
  rw [Multiset.add_bind]
  exact (bind_le' X' h).trans (Multiset.le_add_right _ _)
theorem cnt_pairs (X Y Q : Multiset (ℤ × ℂ)) (h : ∀ c : ℤ × ℂ, c.2.re = -1 / 2 → projectionDatum X Y c ≤ Q.count c) :
    X.countP (fun x => x.2.re + -(1 / 4) = -1 / 2) * Y.countP (fun x => x.2.re + -(1 / 4) = -1 / 2) ≤
      Q.countP (fun x => x.2.re = -1 / 2) := by
  let p : ℤ × ℂ → Prop := fun x => x.2.re + -(1 / 4) = -1 / 2
  let R : Multiset (ℤ × ℂ) := (X.filter p).bind fun x => (Y.filter p).map fun y => x + y
  have hR : R ≤ X.bind fun x => Y.map fun y => x + y :=
    bind_le (Multiset.filter_le _ _) fun x => Multiset.map_le_map (Multiset.filter_le _ _)
  have mR : ∀ c ∈ R, c.2.re = -1 / 2 := fun c m => by
    obtain ⟨x, mx, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m
    have a := (Multiset.mem_filter.1 mx).2
    have b := (Multiset.mem_filter.1 my).2
    simp only [p] at a b
    simp only [Prod.snd_add, Complex.add_re]
    linarith
  have le : R ≤ Q.filter fun x => x.2.re = -1 / 2 := by
    rw [Multiset.le_iff_count]
    intro c
    by_cases hc : c.2.re = -1 / 2
    · rw [Multiset.count_filter_of_pos (p := fun x : ℤ × ℂ => x.2.re = -1 / 2) hc]
      exact (Multiset.count_le_of_le c hR).trans (h c hc)
    · rw [Multiset.count_eq_zero_of_notMem fun m => hc (mR c m)]
      exact Nat.zero_le _
  have cR : Multiset.card R = X.countP p * Y.countP p := by
    simp only [R, Multiset.card_bind, Function.comp_def, Multiset.card_map, Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, Multiset.countP_eq_card_filter]
  have l2 := Multiset.card_le_card le
  rw [cR, ← Multiset.countP_eq_card_filter] at l2
  exact l2
end ms
variable {k : Fld} [NumberField k]
theorem par_shift (σ : CF k) (w : CP k) : σ.f.parC w = ((U σ).f.parC w).map fun x => (x.1, x.2 + (yy σ : ℂ)) := by
  conv_lhs => rw [f_eq σ]
  exact TotallyRealFunctoriality.complexParameter_twAbs _ _ w
def H (w : CP k) (σ : CF k) : ℝ := K (σ.f.parC w) 0
theorem H_eq (w : CP k) (σ : CF k) : H w σ = K ((U σ).f.parC w) (yy σ) := by
  rw [H, K, K, par_shift, Multiset.countP_map, Multiset.countP_eq_card_filter]
  simp
theorem sum_H (B : Isob k) (w : CP k) : (B.map (H w)).sum = ((TotallyRealFunctoriality.coI B w).countP (fun x => x.2.re = -1 / 2) : ℝ) / 2 := by
  induction B using Multiset.induction_on with
  | empty => simp [TotallyRealFunctoriality.coI]
  | cons a s ih =>
    have e : H w a = ((a.f.parC w).countP (fun x => x.2.re = -1 / 2) : ℝ) / 2 := by simp [H, K]
    rw [Multiset.map_cons, Multiset.sum_cons, ih, e]
    simp only [TotallyRealFunctoriality.coI, Multiset.cons_bind, Multiset.countP_add]
    push_cast
    ring
theorem sum_th {B : Isob k} (sy : B.map th = B) (w : CP k) : (B.map (H w)).sum = (B.map fun σ => H w (th σ)).sum := by
  conv_lhs => rw [← sy, Multiset.map_map]
  rfl
section
variable [IsCMField k]
theorem exists_sign_infiniteExponents_eq_map (φ : k →+* ℂ) : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
    ∀ σ : CF k, exI φ σ = (σ.f.parC (wOf φ)).map fun x => x.2.re + c * x.1 / 2 := by
  by_cases h : φ = (wOf φ).1.embedding
  · refine ⟨1, .inl rfl, fun σ => ?_⟩
    rw [exI, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ σ.f φ (wOf φ) rfl, if_pos h, pz, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  · refine ⟨-1, .inr rfl, fun σ => ?_⟩
    rw [exI, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ σ.f φ (wOf φ) rfl, if_neg h, BaseChangeAndInduction.Ar.pPart_negWeight, antiholomorphicExponents, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp [sub_eq_add_neg, neg_div]
theorem infiniteExponents_dual (φ : k →+* ℂ) (ρ : CF k) : exI φ (cf ρ.f.dual ρ.2) = (exI φ ρ).map fun e => -e := by
  obtain ⟨c, -, E⟩ := exists_sign_infiniteExponents_eq_map φ
  rw [E, E, show (cf ρ.f.dual ρ.2).f.parC (wOf φ) = (ρ.f.parC (wOf φ)).map fun a => (-a.1, -a.2) from
    ((LocalCoefficients.locInf k _ ρ.f).2 (wOf φ)).2.1, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp, Complex.neg_re]
  push_cast
  ring
theorem re_complexParameter_eq_add_half_int {φ : k →+* ℂ} {c : ℝ} (hc : c = 1 ∨ c = -1)
    (E : ∀ σ : CF k, exI φ σ = (σ.f.parC (wOf φ)).map fun x => x.2.re + c * x.1 / 2) (σ : CF k) (t : ℝ)
    (h : ∀ e ∈ exI φ σ, ∃ m : ℤ, e = t + m / 2) {x : ℤ × ℂ} (m : x ∈ σ.f.parC (wOf φ)) : ∃ j : ℤ, x.2.re = t + j / 2 := by
  obtain ⟨j, hj⟩ := h (x.2.re + c * x.1 / 2) (by
    rw [E]; exact Multiset.mem_map_of_mem (fun x : ℤ × ℂ => x.2.re + c * x.1 / 2) m)
  rcases hc with rfl | rfl
  · exact ⟨j - x.1, by push_cast; linarith⟩
  · exact ⟨j + x.1, by push_cast; linarith⟩
theorem pairI (hs : Sym) {φ : k →+* ℂ} (iv : Inv (exI (k := k) φ)) {σ : CF k} (hy : |yy σ| ≤ 1 / 4)
    (hU : ∀ x ∈ (U σ).f.parC (wOf φ), |x.2.re| ≤ 1 / 4)
    (h1 : ∀ e ∈ exI φ σ, ∃ m : ℤ, e = 0 + m / 2) (h2 : ∀ e ∈ exI φ (th σ), ∃ m : ℤ, e = 0 + m / 2) :
    H (wOf φ) σ + H (wOf φ) (th σ) ≤ (σ.rk : ℝ) / 4 ∧ (yy σ = 0 → H (wOf φ) σ + H (wOf φ) (th σ) = 0) := by
  obtain ⟨c, hc, E⟩ := exists_sign_infiniteExponents_eq_map φ
  obtain ⟨eU, eY⟩ := (hs k).1 σ
  have uU : (U σ).f.Unitary := unitaryNormalisation_unitary σ
  have e1 := H_eq (wOf φ) σ
  have e2 : H (wOf φ) (th σ) = K ((U σ).f.parC (wOf φ)) (-yy σ) := by rw [H_eq, eU, eY]
  have s1 : Multiset.card ((U σ).f.parC (wOf φ)) = σ.rk := CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
  have s2 : (((U σ).f.parC (wOf φ)).map fun x => x.2.re).sum = 0 := CMBaseChange.ArchimedeanSeparation.re_sum LocalCoefficients.locInf _ uU _
  have sm : ∀ x ∈ (U σ).f.parC (wOf φ), |x.2.re| < 1 / 2 := fun x m => lt_of_le_of_lt (hU x m) (by norm_num)
  have A : ∀ e ∈ exI φ (U σ), ∃ m : ℤ, e + yy σ = m / 2 := fun e me => by
    have : e + yy σ ∈ exI φ σ := by rw [iv.sh σ]; exact Multiset.mem_map_of_mem (· + yy σ) me
    obtain ⟨m, hm⟩ := h1 _ this
    exact ⟨m, by linarith⟩
  have B : ∀ e ∈ exI φ (U σ), ∃ m : ℤ, e - yy σ = m / 2 := fun e me => by
    have : e + yy (th σ) ∈ exI φ (th σ) := by
      rw [iv.sh (th σ), eU]; exact Multiset.mem_map_of_mem (· + yy (th σ)) me
    obtain ⟨m, hm⟩ := h2 _ this
    exact ⟨m, by rw [eY] at hm; linarith⟩
  obtain ⟨e0, m0⟩ := Multiset.exists_mem_of_ne_zero (iv.ne (U σ))
  obtain ⟨a, ha⟩ := A e0 m0
  obtain ⟨b, hb⟩ := B e0 m0
  have y4 : yy σ = ((a - b : ℤ) : ℝ) / 4 := by push_cast; linarith
  have r0 : (0 : ℝ) ≤ (σ.rk : ℝ) := Nat.cast_nonneg _
  rw [abs_le, y4] at hy
  have c1 : ((a - b : ℤ) : ℝ) < 2 := by linarith [hy.2]
  have c2 : (-2 : ℝ) < ((a - b : ℤ) : ℝ) := by linarith [hy.1]
  have c1' : a - b < 2 := by exact_mod_cast c1
  have c2' : -2 < a - b := by exact_mod_cast c2
  have cs : a - b = 0 ∨ a - b = 1 ∨ a - b = -1 := by omega
  rcases cs with cs | cs | cs
  · have y0 : yy σ = 0 := by rw [y4, cs]; simp
    have Z : ∀ x ∈ (U σ).f.parC (wOf φ), x.2.re = 0 := fun x m => ShiftZeroMember.z_of (re_complexParameter_eq_add_half_int hc E (U σ) 0 (fun e me => by
      obtain ⟨j, hj⟩ := A e me
      exact ⟨j, by rw [y0] at hj; linarith⟩) m) (sm x m)
    have f1 : H (wOf φ) σ = 0 := by rw [e1, y0]; exact K_zero Z
    have f2 : H (wOf φ) (th σ) = 0 := by rw [e2, y0, neg_zero]; exact K_zero Z
    exact ⟨by rw [f1, f2]; linarith, fun _ => by rw [f1, f2, add_zero]⟩
  · have y0 : yy σ = 1 / 4 := by rw [y4, cs]; norm_num
    have Q : ∀ x ∈ (U σ).f.parC (wOf φ), x.2.re = 1 / 4 ∨ x.2.re = -1 / 4 := fun x m => ShiftZeroMember.q_of (re_complexParameter_eq_add_half_int hc E (U σ) (1 / 4) (fun e me => by
      obtain ⟨j, hj⟩ := A e me
      exact ⟨j - 1, by rw [y0] at hj; push_cast; linarith⟩) m) (sm x m)
    have f1 : H (wOf φ) σ = 0 := by rw [e1, y0]; exact K_q' Q
    have f2 : H (wOf φ) (th σ) = (σ.rk : ℝ) / 4 := by rw [e2, y0, K_q Q, s1, s2, sub_zero]
    exact ⟨by rw [f1, f2, zero_add], fun e => by rw [y0] at e; norm_num at e⟩
  · have y0 : yy σ = -(1 / 4) := by rw [y4, cs]; norm_num
    have Q : ∀ x ∈ (U σ).f.parC (wOf φ), x.2.re = 1 / 4 ∨ x.2.re = -1 / 4 := fun x m => ShiftZeroMember.q_of (re_complexParameter_eq_add_half_int hc E (U σ) (1 / 4) (fun e me => by
      obtain ⟨j, hj⟩ := A e me
      exact ⟨j, by rw [y0] at hj; linarith⟩) m) (sm x m)
    have f1 : H (wOf φ) σ = (σ.rk : ℝ) / 4 := by rw [e1, y0, K_q Q, s1, s2, sub_zero]
    have f2 : H (wOf φ) (th σ) = 0 := by rw [e2, y0, neg_neg]; exact K_q' Q
    exact ⟨by rw [f1, f2, add_zero], fun e => by rw [y0] at e; norm_num at e⟩
end
end CyclicBaseChange.TemperedFromInfinitePlace
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.InfiniteExponentBound
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp QuadraticTowerSquare dbl)
open ComplexEmbedding (conjugate)
variable {F : Fld} [NumberField F]
theorem co_one {χ : Hecke F} (hq : ∀ a, χ.χ a ^ 2 = 1) (w : CP F) (y : ℂˣ) : χ.co w y = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (n := 2) two_pos
  have z0 : z ≠ 0 := fun e => y.ne_zero (by rw [← hz, e]; simp)
  have e : y = (Units.mk0 z z0) ^ 2 := Units.ext (by simpa using hz.symm)
  rw [e, map_pow]
  exact hq _
theorem complexParameter_twist_of_sq_eq_one [IsCMField F] {n : ℕ} (π : Cusp F (Fin n)) {χ : Hecke F} (hq : ∀ a, χ.χ a ^ 2 = 1) (w : CP F) :
    (π.tw χ).parC w = π.parC w := by
  rw [ArchimedeanWhittakerTheory.TemperednessPoleOrders.complexParameter_twist π χ w 0 0 fun y => by rw [co_one hq]; simp [chC]]
  simp
theorem mem_pC_of_mem_pC_dbl [IsCMField F] {χ : Hecke F} (hq : ∀ a, χ.χ a ^ 2 = 1) {B : Isob F} (w : CP F) {x : ℤ × ℂ} (m : x ∈ Ar.complexPlaceParameters (dbl χ B) w) :
    x ∈ Ar.complexPlaceParameters B w := by
  obtain ⟨ρ, hρ, m⟩ := Multiset.mem_bind.1 m
  rcases Multiset.mem_add.1 hρ with h | h
  · exact Multiset.mem_bind.2 ⟨ρ, h, m⟩
  · obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.1 h
    refine Multiset.mem_bind.2 ⟨τ, hτ, ?_⟩
    have e := complexParameter_twist_of_sq_eq_one τ.f hq w
    exact e ▸ m
theorem wt0 (b : ℤ × ℂ) (a1 : |(b.2 + (b.1 : ℂ) / 2).re| < 1 / 2) (a2 : |(b.2 - (b.1 : ℂ) / 2).re| < 1 / 2) : b.1 = 0 := by
  have e1 : (b.2 + (b.1 : ℂ) / 2).re = b.2.re + b.1 / 2 := by simp
  have e2 : (b.2 - (b.1 : ℂ) / 2).re = b.2.re - b.1 / 2 := by simp
  rw [e1] at a1
  rw [e2] at a2
  obtain ⟨p1, p2⟩ := abs_lt.1 a1
  obtain ⟨p3, p4⟩ := abs_lt.1 a2
  have h1 : (b.1 : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < b.1 := by linarith
  have h3 : b.1 < 1 := by exact_mod_cast h1
  have h4 : -1 < b.1 := by exact_mod_cast h2
  omega
theorem cm_bd (I : In) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField F] (Q : QuadraticTowerSquare F) (q1 : ∀ a, Q.χ₁.χ a ^ 2 = 1) (q2 : ∀ a, Q.χ₂.χ a ^ 2 = 1)
    (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A') (W : WBC Q.le {π} A') {δ : ℝ}
    (h : ∀ σ ∈ A', ∀ w', ∀ c ∈ σ.f.parC w', |c.2.re| ≤ δ) (w : CP F)
    (hs : ∀ a ∈ π.f.parC w, |(a.2 + (a.1 : ℂ) / 2).re| < 1 / 2 ∧ |(a.2 - (a.1 : ℂ) / 2).re| < 1 / 2) :
    ∀ a ∈ π.f.parC w, |(a.2 + (a.1 : ℂ) / 2).re| ≤ δ ∧ |(a.2 - (a.1 : ℂ) / 2).re| ≤ δ := by
  have u1 : AutomorphicTensorProduct.Unit {π} := TotallyRealFunctoriality.unit_one π.2 u
  have db : ∀ {χ : Hecke F} {B : Isob F}, UH χ → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit (dbl χ B) := fun q u τ hτ => by
    rcases Multiset.mem_add.1 hτ with m | m
    · exact u τ m
    · obtain ⟨ρ, m', rfl⟩ := Multiset.mem_map.1 m
      exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ q (u ρ m')
  have uX : AutomorphicTensorProduct.Unit (dbl Q.χ₁ (dbl Q.χ₂ {π})) := db (TotallyRealFunctoriality.TemperednessDescent.unitary_of_sq_eq_one q1) (db (TotallyRealFunctoriality.TemperednessDescent.unitary_of_sq_eq_one q2) u1)
  obtain ⟨hp, hq⟩ := Ar.pPart_qPart_eq_of_isWeakInduction₂ Q.le I.gammaComparisonOverExtensions₂ I.glob I.fe I.gj0 hm uA uX (TotallyRealFunctoriality.TemperednessDescent.weak_induction_square I.glob Q W) w
  have toπ : ∀ x ∈ Ar.complexPlaceParameters (dbl Q.χ₁ (dbl Q.χ₂ {π})) w, x ∈ π.f.parC w := fun x m => by
    have := mem_pC_of_mem_pC_dbl q2 w (mem_pC_of_mem_pC_dbl q1 w m)
    simpa [Ar.complexPlaceParameters] using this
  have ofπ : ∀ a ∈ π.f.parC w, a ∈ Ar.complexPlaceParameters (dbl Q.χ₁ (dbl Q.χ₂ {π})) w := fun a ha =>
    Multiset.mem_bind.2 ⟨π, Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inl (Multiset.mem_singleton_self _)))), ha⟩
  have hX : ∀ b ∈ Ar.ParameterSumOverPlace Q.le A' w, b.1 = 0 ∧ |b.2.re| ≤ δ := fun b hb => by
    have m1 : b.2 + (b.1 : ℂ) / 2 ∈ pz (Ar.ParameterSumOverPlace Q.le A' w) := Multiset.mem_map.2 ⟨b, hb, rfl⟩
    have m2 : b.2 - (b.1 : ℂ) / 2 ∈ antiholomorphicExponents (Ar.ParameterSumOverPlace Q.le A' w) := Multiset.mem_map.2 ⟨b, hb, rfl⟩
    rw [hp] at m1
    rw [hq] at m2
    obtain ⟨x, hx, e1⟩ := Multiset.mem_map.1 m1
    obtain ⟨y, hy, e2⟩ := Multiset.mem_map.1 m2
    have a1 := (hs x (toπ x hx)).1
    have a2 := (hs y (toπ y hy)).2
    rw [e1] at a1
    rw [e2] at a2
    refine ⟨wt0 b a1 a2, ?_⟩
    obtain ⟨w', -, m⟩ := Multiset.mem_sum.1 hb
    obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 m
    unfold Ar.compatibleEmbeddingParameter at m
    split_ifs at m
    · exact h σ hσ w' b m
    · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
      exact h σ hσ w' c hc
  intro a ha
  have m1 : a.2 + (a.1 : ℂ) / 2 ∈ pz (Ar.complexPlaceParameters (dbl Q.χ₁ (dbl Q.χ₂ {π})) w) := Multiset.mem_map.2 ⟨a, ofπ a ha, rfl⟩
  have m2 : a.2 - (a.1 : ℂ) / 2 ∈ antiholomorphicExponents (Ar.complexPlaceParameters (dbl Q.χ₁ (dbl Q.χ₂ {π})) w) := Multiset.mem_map.2 ⟨a, ofπ a ha, rfl⟩
  rw [← hp] at m1
  rw [← hq] at m2
  obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 m1
  obtain ⟨c, hc, e'⟩ := Multiset.mem_map.1 m2
  refine ⟨?_, ?_⟩
  · rw [← e, (hX b hb).1]
    simpa using (hX b hb).2
  · rw [← e', (hX c hc).1]
    simpa using (hX c hc).2
theorem re_bd (hi : TotallyRealFunctoriality.InfinitesimalCharInSquare) [IsTotallyReal F] (Q : QuadraticTowerSquare F) (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A')
    (W : WBC Q.le {π} A') {δ : ℝ} (h : ∀ σ ∈ A', ∀ w', ∀ c ∈ σ.f.parC w', |c.2.re| ≤ δ) (φ : F →+* ℂ)
    (hs : ∀ z ∈ π.f.inf φ, |z.re| < 1 / 2) : ∀ z ∈ π.f.inf φ, |z.re| ≤ δ := by
  obtain ⟨φ', e⟩ := InductionLocalClassLemmas.ext_emb Q.le φ
  have cφ : conjugate φ = φ := ComplexEmbedding.isReal_iff.1
    (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk φ)))
  have E1 := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W φ'
  have E2 := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W (conjugate φ')
  rw [Ar.conj_comp, e, cφ] at E2
  rw [e] at E1
  have i1 : isobaricInfinitesimalCharacter ({π} : Isob F) φ = π.f.inf φ := by simp [isobaricInfinitesimalCharacter]
  rw [i1, Ar.isobaricInfChar_eq_pPart] at E1 E2
  rw [Ar.isobaricEmbeddingParam_conjugate, Ar.pPart_negWeight] at E2
  have hE : ∀ b ∈ pE A' φ', b.1 = 0 ∧ |b.2.re| ≤ δ := fun b hb => by
    have m1 : b.2 + (b.1 : ℂ) / 2 ∈ pz (pE A' φ') := Multiset.mem_map.2 ⟨b, hb, rfl⟩
    have m2 : b.2 - (b.1 : ℂ) / 2 ∈ antiholomorphicExponents (pE A' φ') := Multiset.mem_map.2 ⟨b, hb, rfl⟩
    rw [E1] at m1
    rw [E2] at m2
    refine ⟨wt0 b (hs _ m1) (hs _ m2), ?_⟩
    obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 hb
    rw [Ar.embeddingParam_eq_ite₂ σ.f φ' (Ar.wOf φ') rfl] at m
    split_ifs at m
    · exact h σ hσ _ b m
    · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
      exact h σ hσ _ c hc
  intro z hz
  rw [← E1] at hz
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
  rw [(hE b hb).1]
  simpa using (hE b hb).2
theorem boundInf (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (m : Model) (tg : TGx) (b : BoundTowardsRamanujanAE) (ti : InfinitePlaceExponentBound) : BoundInf := by
  intro K _ _ hK f n2 τ l l' i1 i2 hl z hz
  obtain ⟨k, _, σ, pl, tr, -, -, hf⟩ := m K hK
  obtain ⟨π, M⟩ := hf f
  obtain ⟨c, tg', -⟩ := tg k tr
  have u : (ofUnitaryCusp π).f.Unitary := π.2.2
  have rk : (ofUnitaryCusp π).rk = f.n := M.rk
  have bd := b k c tg' (ofUnitaryCusp π) u (by rw [rk]; exact n2)
  rw [rk] at bd
  have e1 := M.inf τ l i1
  have e2 := M.inf _ l' i2
  have fr : {v | ¬ ((ofUnitaryCusp π).f.loc v).Sph}.Finite := by
    refine (Filter.eventually_cofinite.1 (AutomorphicTensorProduct.sph_ev H.hIn {ofUnitaryCusp π})).subset fun v hv c => hv ?_
    exact c _ (Multiset.mem_singleton_self _)
  obtain ⟨Q, A', -, pr, Lf⟩ := TotallyRealFunctoriality.TemperednessDescent.lift_ex H tr (ofUnitaryCusp π) u fr.toFinset fun v hv => fr.mem_toFinset.2 hv
  have hh : ∀ σ' ∈ A', ∀ w', ∀ c ∈ σ'.f.parC w', |c.2.re| ≤ 1 / 2 - 1 / (2 * (f.n / 2 : ℕ)) := fun σ' hσ w' c hc =>
    ti Q.k Q.base σ' _ (Lf.2.2.1 σ' hσ) (CyclicBaseChange.FiniteExponentBound.bd_up Q.le Lf.1 bd hσ) w' c hc
  rcases tr with r | cm
  · have := r
    have cφ : (conjugate τ).comp (σ : k →+* K) = τ.comp (σ : k →+* K) := ComplexEmbedding.isReal_iff.1
      (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk (τ.comp (σ : k →+* K)))))
    rw [cφ] at e2
    exact re_bd H.hi Q _ u Lf.2.2.1 Lf.1 hh (τ.comp (σ : k →+* K))
      (fun y hy => hl y (Multiset.mem_add.2 (.inl (e1 ▸ hy)))) z (e1 ▸ hz)
  · have := cm
    have q1 := fun a => (pr.1 a).1
    have q2 := fun a => (pr.1 a).2
    have hL : l = pz ((ofUnitaryCusp π).f.parameterAtEmbedding (τ.comp (σ : k →+* K))) := by
      rw [← Ar.infChar_eq_pPart_param]; exact e1.symm
    have hL' : l' = antiholomorphicExponents ((ofUnitaryCusp π).f.parameterAtEmbedding (τ.comp (σ : k →+* K))) := by
      rw [← Ar.pPart_negWeight, ← Ar.embeddingParam_conjugate₂, ← Ar.infChar_eq_pPart_param]; exact e2.symm
    have Ye := Ar.embeddingParam_eq_ite₂ (ofUnitaryCusp π).f (τ.comp (σ : k →+* K)) (Ar.wOf (τ.comp (σ : k →+* K))) rfl
    split_ifs at Ye
    · rw [Ye] at hL hL'
      subst hL hL'
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
      exact (cm_bd H.hIn H.hm Q q1 q2 _ u Lf.2.2.1 Lf.1 hh _ (fun a ha =>
        ⟨hl _ (Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨a, ha, rfl⟩))),
         hl _ (Multiset.mem_add.2 (.inr (Multiset.mem_map.2 ⟨a, ha, rfl⟩)))⟩) a ha).1
    · rw [Ye, Ar.pPart_negWeight] at hL
      rw [Ye, Ar.qPart_negWeight] at hL'
      subst hL hL'
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
      exact (cm_bd H.hIn H.hm Q q1 q2 _ u Lf.2.2.1 Lf.1 hh _ (fun a ha =>
        ⟨hl _ (Multiset.mem_add.2 (.inr (Multiset.mem_map.2 ⟨a, ha, rfl⟩))),
         hl _ (Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨a, ha, rfl⟩)))⟩) a ha).2
end CyclicBaseChange.InfiniteExponentBound
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.TemperedFromInfinitePlace
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp QuadraticTowerSquare dbl)
open TotallyRealFunctoriality.TemperednessDescent (Hy Lift lift_ex spl_ex tempered_of_exactBaseChange parR_snd_eq_zero_of_WBC parC_snd_re_eq_zero_of_WBC unitary_of_sq_eq_one weak_induction_square)
open ComplexEmbedding (conjugate)
open CyclicBaseChange.FiniteExponentBound (u1 satake_singleton_eq_local₂ y_cases)
section
variable {F : Fld} [NumberField F]
theorem sub_re (hi : TotallyRealFunctoriality.InfinitesimalCharInSquare) [IsTotallyReal F] (Q : QuadraticTowerSquare F) (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A')
    (W : WBC Q.le {π} A') (φ : F →+* ℂ) : ∃ φ' : Q.k →+* ℂ, ∀ σ ∈ A', ∀ a ∈ exI φ' σ, a ∈ exI φ π := by
  obtain ⟨φ', e⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb Q.le φ
  refine ⟨φ', fun σ hσ a ha => ?_⟩
  have E := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W φ'
  rw [e] at E
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
  have m : p ∈ isobaricInfinitesimalCharacter A' φ' := Multiset.mem_bind.2 ⟨σ, hσ, hp⟩
  rw [E] at m
  have m' : p ∈ π.f.inf φ := by simpa [isobaricInfinitesimalCharacter] using m
  exact Multiset.mem_map_of_mem _ m'
theorem sub_cm (I : In) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField F] (Q : QuadraticTowerSquare F) (q1 : ∀ a, Q.χ₁.χ a ^ 2 = 1) (q2 : ∀ a, Q.χ₂.χ a ^ 2 = 1)
    (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A') (W : WBC Q.le {π} A') (φ : F →+* ℂ) :
    ∃ φ' : Q.k →+* ℂ, ∀ σ ∈ A', ∀ a ∈ exI φ' σ, a ∈ exI φ π := by
  have u1 : AutomorphicTensorProduct.Unit {π} := TotallyRealFunctoriality.unit_one π.2 u
  have db : ∀ {χ : Hecke F} {B : Isob F}, UH χ → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit (dbl χ B) := fun q u τ hτ => by
    rcases Multiset.mem_add.1 hτ with m | m
    · exact u τ m
    · obtain ⟨ρ, m', rfl⟩ := Multiset.mem_map.1 m
      exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ q (u ρ m')
  have uX : AutomorphicTensorProduct.Unit (dbl Q.χ₁ (dbl Q.χ₂ {π})) := db (unitary_of_sq_eq_one q1) (db (unitary_of_sq_eq_one q2) u1)
  obtain ⟨hp, hq⟩ := Ar.pPart_qPart_eq_of_isWeakInduction₂ Q.le I.gammaComparisonOverExtensions₂ I.glob I.fe I.gj0 hm uA uX (weak_induction_square I.glob Q W) (Ar.wOf φ)
  have toπ : ∀ x ∈ Ar.complexPlaceParameters (dbl Q.χ₁ (dbl Q.χ₂ {π})) (Ar.wOf φ), x ∈ π.f.parC (Ar.wOf φ) := fun x m => by
    have := InfiniteExponentBound.mem_pC_of_mem_pC_dbl q2 _ (InfiniteExponentBound.mem_pC_of_mem_pC_dbl q1 _ m)
    simpa [Ar.complexPlaceParameters] using this
  obtain ⟨ψ, e⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb Q.le (Ar.wOf φ).1.embedding
  obtain ⟨e1, -, hE⟩ := Ar.isobaricEmbeddingParam_of_extends Q.le A' ψ (Ar.wOf φ) e
  have inX : ∀ σ ∈ A', ∀ b ∈ σ.f.parameterAtEmbedding ψ, b ∈ Ar.ParameterSumOverPlace Q.le A' (Ar.wOf φ) := fun σ hσ b hb => by
    have m : b ∈ Ar.oP Q.le A' (Ar.wOf ψ) := hE ▸ Multiset.mem_bind.2 ⟨σ, hσ, hb⟩
    exact Multiset.mem_sum.2 ⟨Ar.wOf ψ, Finset.mem_filter.2 ⟨Finset.mem_univ _, e1⟩, m⟩
  by_cases hφ : φ = (Ar.wOf φ).1.embedding
  · refine ⟨ψ, fun σ hσ a ha => ?_⟩
    obtain ⟨p, mp, rfl⟩ := Multiset.mem_map.1 ha
    rw [Ar.infChar_eq_pPart_param] at mp
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 mp
    have m1 : b.2 + (b.1 : ℂ) / 2 ∈ pz (Ar.ParameterSumOverPlace Q.le A' (Ar.wOf φ)) := Multiset.mem_map.2 ⟨b, inX σ hσ b hb, rfl⟩
    rw [hp] at m1
    obtain ⟨x, hx, e2⟩ := Multiset.mem_map.1 m1
    have m2 : b.2 + (b.1 : ℂ) / 2 ∈ π.f.inf φ := by
      rw [Ar.infChar_eq_pPart_param, Ar.embeddingParam_eq_ite₂ π.f φ (Ar.wOf φ) rfl, if_pos hφ]
      exact Multiset.mem_map.2 ⟨x, toπ x hx, e2⟩
    exact Multiset.mem_map_of_mem _ m2
  · refine ⟨conjugate ψ, fun σ hσ a ha => ?_⟩
    obtain ⟨p, mp, rfl⟩ := Multiset.mem_map.1 ha
    rw [Ar.infChar_eq_pPart_param, Ar.embeddingParam_conjugate₂, Ar.pPart_negWeight] at mp
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 mp
    have m1 : b.2 - (b.1 : ℂ) / 2 ∈ antiholomorphicExponents (Ar.ParameterSumOverPlace Q.le A' (Ar.wOf φ)) := Multiset.mem_map.2 ⟨b, inX σ hσ b hb, rfl⟩
    rw [hq] at m1
    obtain ⟨x, hx, e2⟩ := Multiset.mem_map.1 m1
    have m2 : b.2 - (b.1 : ℂ) / 2 ∈ π.f.inf φ := by
      rw [Ar.infChar_eq_pPart_param, Ar.embeddingParam_eq_ite₂ π.f φ (Ar.wOf φ) rfl, if_neg hφ, Ar.pPart_negWeight]
      exact Multiset.mem_map.2 ⟨x, toπ x hx, e2⟩
    exact Multiset.mem_map_of_mem _ m2
theorem core' (H : Hy) (π : UC F) (tr : IsTotallyRealOrCM₂ F)
    (D : ∀ (Q : QuadraticTowerSquare F) (A' : Isob Q.k), (∀ a, Q.χ₁.χ a ^ 2 = 1 ∧ Q.χ₂.χ a ^ 2 = 1) → Lift Q (ofUnitaryCusp π) A' →
      ∀ σ ∈ A', ∀ᶠ x in cofinite, TensorProductLocalParameters.TpS σ x) : TotallyRealAndCMFunctoriality.Tempered π := by
  have u : (ofUnitaryCusp π).f.Unitary := π.2.2
  have fr : {v | ¬ ((ofUnitaryCusp π).f.loc v).Sph}.Finite := by
    refine (Filter.eventually_cofinite.1 (AutomorphicTensorProduct.sph_ev H.hIn {ofUnitaryCusp π})).subset fun v hv c => hv ?_
    exact c _ (Multiset.mem_singleton_self _)
  have L : ∀ B : Finset (AutomorphicTensorProduct.Pl F), fr.toFinset ⊆ B → ∃ (Q : QuadraticTowerSquare F) (A' : Isob Q.k), Q.Spl B ∧ TotallyRealFunctoriality.Pair B Q.χ₁ Q.χ₂ ∧
      Lift Q (ofUnitaryCusp π) A' ∧ (∀ σ ∈ A', ∀ x, TensorProductLocalParameters.TpF σ x) ∧ ∀ σ ∈ A', ∀ φ, ∀ a ∈ σ.f.parameterAtEmbedding φ, a.2.re = 0 := fun B hB => by
    obtain ⟨Q, A', sp, pr, Lf⟩ := lift_ex H tr (ofUnitaryCusp π) u B fun v hv => hB (fr.mem_toFinset.2 hv)
    have d := D Q A' pr.1 Lf
    exact ⟨Q, A', sp, pr, Lf, fun σ hσ => H.hf Q.k Q.base σ (Lf.2.2.1 σ hσ) (d σ hσ),
      fun σ hσ => H.ht Q.k Q.base σ (Lf.2.2.1 σ hσ) (d σ hσ)⟩
  obtain ⟨Q, A', -, pr, Lf, -, ti⟩ := L _ (Finset.Subset.refl _)
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · obtain ⟨Q, A', sp, -, Lf, tf, -⟩ := L (fr.toFinset ∪ {v}) Finset.subset_union_left
    obtain ⟨x, e, he⟩ := spl_ex sp (Finset.mem_union_right _ (Finset.mem_singleton_self v))
    have t := tempered_of_exactBaseChange H.hIn.glob AutomorphicTensorProduct.segment_first_statement_holds he (ofUnitaryCusp π) Lf.2.1 fun σ hσ => tf σ hσ x
    exact ((H.hs H.S).2 F (ofUnitaryCusp π) v u).2.1.1 t
  · rcases tr with tr | tr
    · have := tr
      exact parR_snd_eq_zero_of_WBC H.hi H.hm Q (ofUnitaryCusp π) u Lf.2.2.1 Lf.1 ti w
    · exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))
  · rcases tr with tr | tr
    · exact absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)
    · have := tr
      exact parC_snd_re_eq_zero_of_WBC H.hIn H.hm Q (unitary_of_sq_eq_one fun a => (pr.1 a).1) (unitary_of_sq_eq_one fun a => (pr.1 a).2) (ofUnitaryCusp π) u Lf.2.2.1 Lf.1 ti w
end
theorem eventually_tempered_of_halfIntegral (I : In) (t : AutomorphicTensorProduct.T1) (hs : Sym) (h : Sh) (d : ExponentBelowHalfExists) (p : Pow) (i : InfiniteExponentInvariance) (n : NoTypeOneComplexPlace)
    {k : Fld} [NumberField k] [IsCMField k] (b : Base k) {π : CF k} (uπ : π.f.Unitary) (φ : k →+* ℂ)
    (hv : ∀ e ∈ exI φ π, ∃ m : ℤ, 2 * e = m) : ∀ᶠ x in cofinite, TensorProductLocalParameters.TpS π x := by
  have tg' : HasTensorProductsForInvolution (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := ⟨conjPlace_conjPlace₂, fun X Z uX uZ => t k X Z b uX uZ⟩
  obtain ⟨E, T⟩ := hs k
  have iv := i k φ
  have inj := tg'.1.injective
  have gc : ∀ᶠ w in cofinite, SphericalAtConjugatePair cv {π} w := (sph_ev I {π}).and (inj.tendsto_cofinite.eventually (sph_ev I {π}))
  obtain ⟨δ, d0, d1, top⟩ := d k cv tg' {π} (u1 uπ) (by simp)
  have bd : ExponentBoundAE {π} δ := gc.mono fun w g => (top w g).1
  have bb : ∀ w, SphericalAtConjugatePair cv {π} w → Bd {π} w 0 := by
    refine p k cv tg' (fun ρ => ρ.f.Unitary ∧ ∀ e ∈ exI φ ρ, ∃ m : ℤ, 2 * e = m) 0 π le_rfl (fun ρ h => h.1) ⟨uπ, hv⟩ ?_
    intro ρ B cρ W σ m
    have key : ∀ σ' ∈ B, ∀ e ∈ exI φ σ', ∃ M : ℤ, 2 * e = M := by
      intro σ' m' e he
      obtain ⟨a, ha, b, hb, j, rfl⟩ := iv.ten π ρ B uπ cρ.1 W σ' m' e he
      obtain ⟨A, hA⟩ := hv a ha
      obtain ⟨C, hC⟩ := cρ.2 b hb
      exact ⟨A + C + 2 * j, by push_cast; linarith⟩
    have mt : th σ ∈ B := by
      rw [← T {π} {ρ} B (u1 uπ) (u1 cρ.1) W]
      exact Multiset.mem_map_of_mem _ m
    have s1 := iv.sh σ
    have s2 := iv.sh (th σ)
    rw [(E σ).1, (E σ).2] at s2
    have k1 : ∀ e ∈ exI φ (U σ), ∃ M : ℤ, 2 * (e + yy σ) = M := fun e he =>
      key σ m _ (by rw [s1]; exact Multiset.mem_map_of_mem (· + yy σ) he)
    have k2 : ∀ e ∈ exI φ (U σ), ∃ M : ℤ, 2 * (e + -yy σ) = M := fun e he =>
      key (th σ) mt _ (by rw [s2]; exact Multiset.mem_map_of_mem (· + -yy σ) he)
    have hy : |yy σ| ≤ δ := h k {π} {ρ} B δ (u1 uπ) (u1 cρ.1) W d0 bd σ m
    obtain ⟨e₀, he₀⟩ := Multiset.exists_mem_of_ne_zero (iv.ne (U σ))
    obtain ⟨A, hA⟩ := k1 e₀ he₀
    obtain ⟨C, hC⟩ := k2 e₀ he₀
    have y4 : 4 * yy σ = ((A - C : ℤ) : ℝ) := by push_cast; linarith
    rcases y_cases (hy.trans_lt d1) y4 with y0 | y1 | y1
    · refine ⟨⟨unitaryNormalisation_unitary σ, fun e he => ?_⟩, by simp [y0]⟩
      obtain ⟨M, hM⟩ := k1 e he
      exact ⟨M, by rw [← hM, y0, add_zero]⟩
    · exfalso
      refine n k b (U σ) φ (unitaryNormalisation_unitary σ) fun e he => ?_
      obtain ⟨M, hM⟩ := k1 e he
      refine ⟨M - 1, ?_⟩
      rw [y1] at hM
      push_cast
      linarith
    · exfalso
      refine n k b (U σ) φ (unitaryNormalisation_unitary σ) fun e he => ?_
      obtain ⟨M, hM⟩ := k1 e he
      refine ⟨M, ?_⟩
      rw [y1] at hM
      linarith
  filter_upwards [gc] with w g
  refine ⟨g.1, fun α m => ?_⟩
  have b1 := bb w g
  rw [satake_singleton_eq_local₂] at m
  have hw : (π.f.loc w).Sph := g.1 _ (Multiset.mem_singleton_self _)
  have le1 : ∀ β ∈ sat (π.f.loc w), ‖β‖ ≤ 1 := fun β hβ => by
    have := b1 β (by rw [satake_singleton_eq_local₂]; exact hβ)
    simpa using this
  have mi : α⁻¹ ∈ (sat (π.f.loc w)).map (starRingEnd ℂ) := by
    rw [BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 uπ w hw]
    exact Multiset.mem_map_of_mem (·⁻¹) m
  obtain ⟨β, hβ, e⟩ := Multiset.mem_map.1 mi
  have n1 : ‖α‖⁻¹ ≤ 1 := by
    rw [← norm_inv, ← e, RCLike.norm_conj]
    exact le1 β hβ
  have ne : α ≠ 0 := CMBaseChange.sat_ne I π hw m
  exact le_antisymm (le1 α m) ((inv_le_one₀ (norm_pos_iff.2 ne)).1 n1)
end CyclicBaseChange.TemperedFromInfinitePlace
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.MultisetPairingHall
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp QuadraticTowerSquare dbl)
open ComplexEmbedding (conjugate)
open CyclicBaseChange.InfiniteExponentBound (complexParameter_twist_of_sq_eq_one)
variable {F : Fld} [NumberField F]
theorem pair (l l' : Multiset ℂ) (δ : ℝ) (X : Multiset (ℤ × ℂ)) (n : ℕ) (hn : 0 < n) (hp : pz X = n • l) (hq : antiholomorphicExponents X = n • l')
    (hb : ∀ b ∈ X, |b.2.re| ≤ δ) : ∃ M : Multiset (ℂ × ℂ), M.map Prod.fst = l ∧ M.map Prod.snd = l' ∧
      ∀ p ∈ M, (∃ m : ℤ, p.1 - p.2 = m) ∧ |(p.1 + p.2).re| / 2 ≤ δ := by
  refine hall (fun x y : ℂ => (∃ m : ℤ, x - y = m) ∧ |(x + y).re| / 2 ≤ δ) l l' n hn
    (X.map fun b => (b.2 + (b.1 : ℂ) / 2, b.2 - (b.1 : ℂ) / 2)) ?_ ?_ ?_
  · rw [Multiset.map_map, ← hp]; rfl
  · rw [Multiset.map_map, ← hq]; rfl
  · intro p hp'
    obtain ⟨b, hb', rfl⟩ := Multiset.mem_map.1 hp'
    refine ⟨⟨b.1, by ring⟩, ?_⟩
    have e : (b.2 + (b.1 : ℂ) / 2 + (b.2 - (b.1 : ℂ) / 2)).re = 2 * b.2.re := by
      have : b.2 + (b.1 : ℂ) / 2 + (b.2 - (b.1 : ℂ) / 2) = 2 * b.2 := by ring
      rw [this]; simp
    simp only [e, abs_mul, abs_two]
    have := hb b hb'
    linarith
theorem pC_dbl_eq_two_smul [IsCMField F] {χ : Hecke F} (hq : ∀ a, χ.χ a ^ 2 = 1) (B : Isob F) (w : CP F) :
    Ar.complexPlaceParameters (dbl χ B) w = 2 • Ar.complexPlaceParameters B w := by
  unfold Ar.complexPlaceParameters dbl AutomorphicTensorProduct.twI
  rw [Multiset.add_bind, Multiset.bind_map, two_nsmul]
  congr 1
  exact Multiset.bind_congr fun τ _ => complexParameter_twist_of_sq_eq_one τ.f hq w
theorem cm2 (I : In) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField F] (Q : QuadraticTowerSquare F) (q1 : ∀ a, Q.χ₁.χ a ^ 2 = 1) (q2 : ∀ a, Q.χ₂.χ a ^ 2 = 1)
    (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A') (W : WBC Q.le {π} A') {δ : ℝ}
    (h : ∀ σ ∈ A', ∀ w', ∀ c ∈ σ.f.parC w', |c.2.re| ≤ δ) (w : CP F) :
    ∃ X : Multiset (ℤ × ℂ), pz X = 4 • pz (π.f.parC w) ∧ antiholomorphicExponents X = 4 • antiholomorphicExponents (π.f.parC w) ∧ ∀ b ∈ X, |b.2.re| ≤ δ := by
  have u1 : AutomorphicTensorProduct.Unit {π} := TotallyRealFunctoriality.unit_one π.2 u
  have db : ∀ {χ : Hecke F} {B : Isob F}, UH χ → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit (dbl χ B) := fun q u τ hτ => by
    rcases Multiset.mem_add.1 hτ with m | m
    · exact u τ m
    · obtain ⟨ρ, m', rfl⟩ := Multiset.mem_map.1 m
      exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ q (u ρ m')
  have uX : AutomorphicTensorProduct.Unit (dbl Q.χ₁ (dbl Q.χ₂ {π})) := db (TotallyRealFunctoriality.TemperednessDescent.unitary_of_sq_eq_one q1) (db (TotallyRealFunctoriality.TemperednessDescent.unitary_of_sq_eq_one q2) u1)
  obtain ⟨hp, hq⟩ := Ar.pPart_qPart_eq_of_isWeakInduction₂ Q.le I.gammaComparisonOverExtensions₂ I.glob I.fe I.gj0 hm uA uX (TotallyRealFunctoriality.TemperednessDescent.weak_induction_square I.glob Q W) w
  have e : Ar.complexPlaceParameters (dbl Q.χ₁ (dbl Q.χ₂ {π})) w = 4 • π.f.parC w := by
    rw [pC_dbl_eq_two_smul q1, pC_dbl_eq_two_smul q2, smul_smul]
    simp [Ar.complexPlaceParameters]
  refine ⟨Ar.ParameterSumOverPlace Q.le A' w, ?_, ?_, fun b hb => ?_⟩
  · rw [hp, e, pz, pz, Multiset.map_nsmul]
  · rw [hq, e, antiholomorphicExponents, antiholomorphicExponents, Multiset.map_nsmul]
  · obtain ⟨w', -, m⟩ := Multiset.mem_sum.1 hb
    obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 m
    unfold Ar.compatibleEmbeddingParameter at m
    split_ifs at m
    · exact h σ hσ w' b m
    · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
      exact h σ hσ w' c hc
theorem re2 (hi : TotallyRealFunctoriality.InfinitesimalCharInSquare) [IsTotallyReal F] (Q : QuadraticTowerSquare F) (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A')
    (W : WBC Q.le {π} A') {δ : ℝ} (h : ∀ σ ∈ A', ∀ w', ∀ c ∈ σ.f.parC w', |c.2.re| ≤ δ) (φ : F →+* ℂ) :
    ∃ X : Multiset (ℤ × ℂ), pz X = π.f.inf φ ∧ antiholomorphicExponents X = π.f.inf φ ∧ ∀ b ∈ X, |b.2.re| ≤ δ := by
  obtain ⟨φ', e⟩ := InductionLocalClassLemmas.ext_emb Q.le φ
  have cφ : conjugate φ = φ := ComplexEmbedding.isReal_iff.1
    (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk φ)))
  have E1 := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W φ'
  have E2 := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W (conjugate φ')
  rw [Ar.conj_comp, e, cφ] at E2
  rw [e] at E1
  have i1 : isobaricInfinitesimalCharacter ({π} : Isob F) φ = π.f.inf φ := by simp [isobaricInfinitesimalCharacter]
  rw [i1, Ar.isobaricInfChar_eq_pPart] at E1 E2
  rw [Ar.isobaricEmbeddingParam_conjugate, Ar.pPart_negWeight] at E2
  refine ⟨pE A' φ', E1, E2, fun b hb => ?_⟩
  obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 hb
  rw [Ar.embeddingParam_eq_ite₂ σ.f φ' (Ar.wOf φ') rfl] at m
  split_ifs at m
  · exact h σ hσ _ b m
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
    exact h σ hσ _ c hc
theorem boundInf2 (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (m : Model) (tg : TGx) (b : BoundTowardsRamanujanAE) (ti : InfinitePlaceExponentBound) : InfinitePlaceBoundTowardRamanujan := by
  intro K _ _ hK f n2 τ l l' i1 i2
  obtain ⟨k, _, σ, pl, tr, -, -, hf⟩ := m K hK
  obtain ⟨π, M⟩ := hf f
  obtain ⟨c, tg', -⟩ := tg k tr
  have u : (ofUnitaryCusp π).f.Unitary := π.2.2
  have rk : (ofUnitaryCusp π).rk = f.n := M.rk
  have bd := b k c tg' (ofUnitaryCusp π) u (by rw [rk]; exact n2)
  rw [rk] at bd
  have e1 := M.inf τ l i1
  have e2 := M.inf _ l' i2
  have fr : {v | ¬ ((ofUnitaryCusp π).f.loc v).Sph}.Finite := by
    refine (Filter.eventually_cofinite.1 (AutomorphicTensorProduct.sph_ev H.hIn {ofUnitaryCusp π})).subset fun v hv c => hv ?_
    exact c _ (Multiset.mem_singleton_self _)
  obtain ⟨Q, A', -, pr, Lf⟩ := TotallyRealFunctoriality.TemperednessDescent.lift_ex H tr (ofUnitaryCusp π) u fr.toFinset fun v hv => fr.mem_toFinset.2 hv
  have hh : ∀ σ' ∈ A', ∀ w', ∀ c ∈ σ'.f.parC w', |c.2.re| ≤ 1 / 2 - 1 / (2 * (f.n / 2 : ℕ)) := fun σ' hσ w' c hc =>
    ti Q.k Q.base σ' _ (Lf.2.2.1 σ' hσ) (CyclicBaseChange.FiniteExponentBound.bd_up Q.le Lf.1 bd hσ) w' c hc
  rcases tr with r | cm
  · have := r
    have cφ : (conjugate τ).comp (σ : k →+* K) = τ.comp (σ : k →+* K) := ComplexEmbedding.isReal_iff.1
      (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk (τ.comp (σ : k →+* K)))))
    rw [cφ] at e2
    obtain ⟨X, a1, a2, a3⟩ := re2 H.hi Q _ u Lf.2.2.1 Lf.1 hh (τ.comp (σ : k →+* K))
    exact pair l l' _ X 1 one_pos (by rw [one_smul]; exact a1.trans e1) (by rw [one_smul]; exact a2.trans e2) a3
  · have := cm
    have q1 := fun a => (pr.1 a).1
    have q2 := fun a => (pr.1 a).2
    have hL : l = pz ((ofUnitaryCusp π).f.parameterAtEmbedding (τ.comp (σ : k →+* K))) := by
      rw [← Ar.infChar_eq_pPart_param]; exact e1.symm
    have hL' : l' = antiholomorphicExponents ((ofUnitaryCusp π).f.parameterAtEmbedding (τ.comp (σ : k →+* K))) := by
      rw [← Ar.pPart_negWeight, ← Ar.embeddingParam_conjugate₂, ← Ar.infChar_eq_pPart_param]; exact e2.symm
    have Ye := Ar.embeddingParam_eq_ite₂ (ofUnitaryCusp π).f (τ.comp (σ : k →+* K)) (Ar.wOf (τ.comp (σ : k →+* K))) rfl
    obtain ⟨X, a1, a2, a3⟩ := cm2 H.hIn H.hm Q q1 q2 _ u Lf.2.2.1 Lf.1 hh (Ar.wOf (τ.comp (σ : k →+* K)))
    split_ifs at Ye
    · rw [Ye] at hL hL'
      exact pair l l' _ X 4 (by norm_num) (by rw [hL]; exact a1) (by rw [hL']; exact a2) a3
    · rw [Ye, Ar.pPart_negWeight] at hL
      rw [Ye, Ar.qPart_negWeight] at hL'
      refine pair l l' _ (Ar.negateWeights₃ X) 4 (by norm_num) (by rw [hL, Ar.pPart_negWeight]; exact a2) (by rw [hL', Ar.qPart_negWeight]; exact a1) fun b hb => ?_
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
      exact a3 c hc
end CyclicBaseChange.MultisetPairingHall
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
theorem CyclicBaseChange.boundInf2 (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (m : CyclicBaseChange.Model) (tg : CyclicBaseChange.TGx) (b : CyclicBaseChange.BoundTowardsRamanujanAE) (ti : CyclicBaseChange.InfinitePlaceExponentBound) : CyclicBaseChange.InfinitePlaceBoundTowardRamanujan :=
  CyclicBaseChange.MultisetPairingHall.boundInf2 H m tg b ti
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange TemperedFromInfinitePlace
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary)
open BaseChangeAndInduction.Ar (wOf)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
set_option maxHeartbeats 1000000 in
theorem noTypeOneComplexPlace_of_inputs (I : AutomorphicTensorProduct.In) (t : AutomorphicTensorProduct.T1) (hs : Sym) (h : Sh) (d : ExponentBelowHalfExists) (c : Cls) (i : InfiniteExponentInvariance) (ti : InfinitePlaceExponentBound) (di : MultiplicityDominanceAtPlace) : NoTypeOneComplexPlace := by
  intro k _ _ b ρ φ uρ ty
  let ρ' : CF k := cf ρ.f.dual ρ.2
  have ud : ρ'.f.Unitary := uρ.dual
  have dS : ∀ {u : AutomorphicTensorProduct.Pl k}, SphI {ρ} u → SphI {ρ'} u := fun s =>
    isobaric_spherical_singleton_iff.2 (sat_dual I.glob I.exp ρ.2 uρ (isobaric_spherical_singleton_iff.1 s)).1
  have vρ : AutomorphicTensorProduct.Unit {ρ} := fun π e => Multiset.mem_singleton.1 e ▸ uρ
  have vρ' : AutomorphicTensorProduct.Unit {ρ'} := fun π e => Multiset.mem_singleton.1 e ▸ ud
  obtain ⟨B, rB, hsB, -⟩ := t k {ρ} {ρ'} b vρ vρ'
  have key : ∀ u, SphI {ρ} u → SphI {ρ} (cv u) → satI B u = tens (satI {ρ} u) (satI {ρ'} u) := fun u a c =>
    (hsB u (fun π m => (Multiset.mem_add.1 m).elim (c π) ((dS c) π)) a (dS a)).2
  have cvE : ∀ {P : AutomorphicTensorProduct.Pl k → Prop}, (∀ᶠ u in cofinite, P u) → ∀ᶠ u in cofinite, P (cv u) := fun h =>
    (Function.Involutive.injective conjPlace_conjPlace₂).tendsto_cofinite.eventually h
  have W : IsWeakTensorProduct₂ {ρ} {ρ'} B := by
    filter_upwards [sph_ev I {ρ}, cvE (sph_ev I {ρ})] with u a c
    exact key u a c
  have tg : HasTensorProductsForInvolution (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := ⟨conjPlace_conjPlace₂, fun X Z uX uZ => t k X Z b uX uZ⟩
  have iv := i k φ
  obtain ⟨cc, hc, E⟩ := exists_sign_infiniteExponents_eq_map φ
  have tyd : ∀ e ∈ exI φ ρ', ∃ m : ℤ, e = 1 / 4 + m / 2 := fun e me => by
    rw [show exI φ ρ' = _ from infiniteExponents_dual φ ρ] at me
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 me
    obtain ⟨j, rfl⟩ := ty a ha
    exact ⟨-j - 1, by push_cast; ring⟩
  have cong : ∀ {σ : CF k}, (∀ e ∈ exI φ σ, ∃ m : ℤ, e = 1 / 4 + m / 2) → Cong (1 / 2) (exI φ σ) := fun h a ma b mb => by
    obtain ⟨m1, rfl⟩ := h a ma
    obtain ⟨m2, rfl⟩ := h b mb
    exact ⟨m1 - m2, by push_cast; ring⟩
  have bd : ExponentBoundAE {ρ} (1 / 4) := (c k cv tg _ iv ρ uρ).2 (cong ty)
  have bd' : ExponentBoundAE {ρ'} (1 / 4) := (c k cv tg _ iv ρ' ud).2 (cong tyd)
  have sh := h k {ρ} {ρ'} B (1 / 4) vρ vρ' W (by norm_num) bd
  have hB : ∀ σ ∈ B, ∀ e ∈ exI φ σ, ∃ m : ℤ, e = 0 + m / 2 := fun σ m e me => by
    obtain ⟨a, ha, c, hc, j, rfl⟩ := iv.ten ρ ρ' B uρ ud W σ m e me
    obtain ⟨m1, rfl⟩ := ty a ha
    obtain ⟨m2, rfl⟩ := tyd c hc
    exact ⟨m1 + m2 + 1 + 2 * j, by push_cast; ring⟩
  have sy := (hs k).2 {ρ} {ρ'} B vρ vρ' W
  have thm : ∀ σ ∈ B, th σ ∈ B := fun σ m => by
    rw [← sy]; exact Multiset.mem_map_of_mem _ m
  have bdU : ∀ σ ∈ B, ExponentBoundAE {U σ} (1 / 4) := fun σ m => by
    refine (c k cv tg _ iv (U σ) (unitaryNormalisation_unitary σ)).2 fun a ma b mb => ?_
    have ea : a + yy σ ∈ exI φ σ := by rw [iv.sh σ]; exact Multiset.mem_map_of_mem (· + yy σ) ma
    have eb : b + yy σ ∈ exI φ σ := by rw [iv.sh σ]; exact Multiset.mem_map_of_mem (· + yy σ) mb
    obtain ⟨m1, h1⟩ := hB σ m _ ea
    obtain ⟨m2, h2⟩ := hB σ m _ eb
    exact ⟨m1 - m2, by push_cast; linarith⟩
  have tU : ∀ σ ∈ B, ∀ w, ∀ x ∈ (U σ).f.parC w, |x.2.re| ≤ 1 / 4 := fun σ m w =>
    ti k b (U σ) (1 / 4) (unitaryNormalisation_unitary σ) (bdU σ m) w
  have P : ∀ σ ∈ B, H (wOf φ) σ + H (wOf φ) (th σ) ≤ (σ.rk : ℝ) / 4 ∧ (yy σ = 0 → H (wOf φ) σ + H (wOf φ) (th σ) = 0) :=
    fun σ m => pairI hs iv (sh σ m) (tU σ m _) (hB σ m) (hB _ (thm σ m))
  obtain ⟨σ₀, m₀, y₀⟩ := ShiftZeroMember.pole_zero I ρ uρ W
  have lt : (B.map fun σ => H (wOf φ) σ + H (wOf φ) (th σ)).sum < (B.map fun σ => (σ.rk : ℝ) / 4).sum := by
    refine Multiset.sum_lt_sum (fun σ m => (P σ m).1) ⟨σ₀, m₀, ?_⟩
    rw [(P σ₀ m₀).2 y₀]
    have : (0 : ℝ) < (σ₀.rk : ℝ) := by exact_mod_cast σ₀.2
    linarith
  rw [Multiset.sum_map_add, ← sum_th sy, ShiftZeroMember.sum_rk, rB] at lt
  have rr : rank ({ρ} : Isob k) = ρ.rk := by simp [rank]
  have rr' : rank ({ρ'} : Isob k) = ρ.rk := by simp [rank, ρ']
  rw [rr, rr', sum_H] at lt
  have A1 : ∀ w, (∀ x ∈ ρ.f.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ'.f.parC w, |y.2.re| ≤ 1 / 4 := fun w =>
    ⟨ti k b ρ _ uρ bd w, ti k b ρ' _ ud bd' w⟩
  have A2 : ∀ σ ∈ B, |yy σ| ≤ 1 / 4 ∧ ∀ w, ∀ x ∈ (uu σ).parC w, |x.2.re| ≤ 1 / 4 := fun σ m => ⟨sh σ m, tU σ m⟩
  have cp := cnt_pairs (ρ.f.parC (wOf φ)) (ρ'.f.parC (wOf φ)) (TotallyRealFunctoriality.coI B (wOf φ)) fun c' hc' =>
    di k b ρ ρ' B (wOf φ) c' uρ ud W A1 A2 hc'
  have QX : ∀ x ∈ ρ.f.parC (wOf φ), x.2.re = 1 / 4 ∨ x.2.re = -1 / 4 := fun x m =>
    ShiftZeroMember.q_of (re_complexParameter_eq_add_half_int hc E ρ (1 / 4) ty m) (lt_of_le_of_lt ((A1 _).1 x m) (by norm_num))
  have QY : ∀ x ∈ ρ'.f.parC (wOf φ), x.2.re = 1 / 4 ∨ x.2.re = -1 / 4 := fun x m =>
    ShiftZeroMember.q_of (re_complexParameter_eq_add_half_int hc E ρ' (1 / 4) tyd m) (lt_of_le_of_lt ((A1 _).2 x m) (by norm_num))
  have kX := K_q QX
  have kY := K_q QY
  have cY : Multiset.card (ρ'.f.parC (wOf φ)) = ρ.rk := CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf ρ'.f (wOf φ)
  rw [CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf ρ.f (wOf φ), CMBaseChange.ArchimedeanSeparation.re_sum LocalCoefficients.locInf ρ.f uρ (wOf φ), sub_zero] at kX
  rw [cY, CMBaseChange.ArchimedeanSeparation.re_sum LocalCoefficients.locInf ρ'.f ud (wOf φ), sub_zero] at kY
  rw [K] at kX kY
  have cp' : (((ρ.f.parC (wOf φ)).countP (fun x => x.2.re + -(1 / 4) = -1 / 2) : ℝ)) *
      ((ρ'.f.parC (wOf φ)).countP (fun x => x.2.re + -(1 / 4) = -1 / 2) : ℝ) ≤
      ((TotallyRealFunctoriality.coI B (wOf φ)).countP (fun x => x.2.re = -1 / 2) : ℝ) := by exact_mod_cast cp
  have a1 : ((ρ.f.parC (wOf φ)).countP (fun x => x.2.re + -(1 / 4) = -1 / 2) : ℝ) = (ρ.rk : ℝ) / 2 := by linarith
  have a2 : ((ρ'.f.parC (wOf φ)).countP (fun x => x.2.re + -(1 / 4) = -1 / 2) : ℝ) = (ρ.rk : ℝ) / 2 := by linarith
  rw [a1, a2] at cp'
  push_cast at lt
  linarith
theorem oneI (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (I : AutomorphicTensorProduct.In) (t : AutomorphicTensorProduct.T1) (hs : Sym) (h : Sh) (d : ExponentBelowHalfExists) (p : Pow) (i : InfiniteExponentInvariance) (n : NoTypeOneComplexPlace) : TemperedOfHalfIntegralAtInfinity := by
  intro k _ tr π ⟨φ, hφ⟩
  refine core' H π tr fun Q A' q Lf σ hσ => ?_
  obtain ⟨φ', sub⟩ : ∃ φ' : Q.k →+* ℂ, ∀ σ ∈ A', ∀ a ∈ exI φ' σ, a ∈ exI φ (ofUnitaryCusp π) := by
    rcases tr with r | m
    · have := r
      exact sub_re H.hi Q (ofUnitaryCusp π) π.2.2 Lf.2.2.1 Lf.1 φ
    · have := m
      exact sub_cm H.hIn H.hm Q (fun a => (q a).1) (fun a => (q a).2) (ofUnitaryCusp π) π.2.2 Lf.2.2.1 Lf.1 φ
  exact eventually_tempered_of_halfIntegral I t hs h d p i n Q.base (Lf.2.2.1 σ hσ) φ' fun e he => hφ e (sub σ hσ e he)
theorem oneInf (m : Model) (o : TemperedOfHalfIntegralAtInfinity) : OneInf := by
  intro K _ _ hK f ⟨τ, l, il, hl⟩
  obtain ⟨k, _, σ, pl, tr, -, -, hf⟩ := m K hK
  obtain ⟨π, M⟩ := hf f
  refine M.tmp (o k tr π ⟨τ.comp (σ : k →+* K), fun e he => ?_⟩)
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 he
  exact hl z (M.inf τ l il ▸ hz)
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
theorem CyclicBaseChange.topI (I : AutomorphicTensorProduct.In) (t : AutomorphicTensorProduct.T1) (h : CyclicBaseChange.Sh) (s : CyclicBaseChange.ComplexExponentsAdd) : CyclicBaseChange.InfinitePlaceExponentBound := CyclicBaseChange.InfiniteExponentBound.topI RankinSelbergTheory.Main.ms I t h s
theorem CyclicBaseChange.boundInf (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (m : CyclicBaseChange.Model) (tg : CyclicBaseChange.TGx) (b : CyclicBaseChange.BoundTowardsRamanujanAE) (ti : CyclicBaseChange.InfinitePlaceExponentBound) : CyclicBaseChange.BoundInf :=
  CyclicBaseChange.InfiniteExponentBound.boundInf H m tg b ti
end
end
