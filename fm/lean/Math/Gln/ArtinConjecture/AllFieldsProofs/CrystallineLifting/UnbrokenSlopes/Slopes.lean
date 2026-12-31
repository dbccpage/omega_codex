import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.WeightZero
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.KroneckerPowers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
open scoped Matrix Polynomial
open Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusSlopeUnbroken
open ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

def nv : AbsoluteValue (PadicAlgCl p) ℝ where
  toFun := norm
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le

theorem normAbsoluteValue_isNonarchimedean : IsNonarchimedean (nv : AbsoluteValue (PadicAlgCl p) ℝ) :=
  fun x y => IsUltrametricDist.norm_add_le_max x y

theorem le_gauss_prod (R : Multiset (PadicAlgCl p)) {r : ℝ} (hr : 0 < r) :
    (R.map fun x => max r ‖x‖).prod ≤ ((R.map fun x => X - C x).prod).gaussNorm nv r := by
  induction R using Multiset.induction with
  | empty =>
    have h := ((1 : (PadicAlgCl p)[X]).le_gaussNorm nv hr.le 0)
    simpa [nv] using h
  | cons x R ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, gaussNorm_mul normAbsoluteValue_isNonarchimedean hr]
    have l0 := (X - C x).le_gaussNorm nv hr.le 0
    have l1 := (X - C x).le_gaussNorm nv hr.le 1
    have hx : max r ‖x‖ ≤ (X - C x).gaussNorm nv r :=
      max_le (by simpa [nv, coeff_X] using l1) (by simpa [nv] using l0)
    refine mul_le_mul hx ih (Multiset.prod_nonneg fun y hy => ?_) (gaussNorm_nonneg _ _ hr.le)
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    exact hr.le.trans (le_max_left _ _)

theorem norm_prod_le_max (t : Multiset (PadicAlgCl p)) {r : ℝ} (hr : 0 < r) :
    ‖t.prod‖ ≤ (t.map fun x => max r ‖x‖).prod := by
  induction t using Multiset.induction with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (le_max_right _ _) ih (norm_nonneg _) (hr.le.trans (le_max_left _ _))

theorem pow_le_max (u : Multiset (PadicAlgCl p)) {r : ℝ} (hr : 0 < r) :
    r ^ u.card ≤ (u.map fun x => max r ‖x‖).prod := by
  induction u using Multiset.induction with
  | empty => simp
  | cons x u ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
    exact mul_le_mul (le_max_left _ _) ih (pow_nonneg hr.le _) (hr.le.trans (le_max_left _ _))

theorem key {P : (PadicAlgCl p)[X]} (hm : P.Monic) {t : Multiset (PadicAlgCl p)} (ht : t ≤ P.roots) {r M : ℝ}
    (hr : 0 < r) (h : ∀ i, ‖P.coeff i‖ * r ^ i < M) : ‖t.prod‖ * r ^ (P.natDegree - t.card) < M := by
  obtain ⟨u, hu⟩ := le_iff_exists_add.1 ht
  have hc : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hP : (P.roots.map fun x => X - C x).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc
  have h1 := le_gauss_prod P.roots hr
  rw [hP, hu, Multiset.map_add, Multiset.prod_add] at h1
  have hd : P.natDegree - t.card = u.card := by
    rw [← hc, hu, Multiset.card_add]; omega
  obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm nv r
  calc ‖t.prod‖ * r ^ (P.natDegree - t.card)
      ≤ (t.map fun x => max r ‖x‖).prod * (u.map fun x => max r ‖x‖).prod := by
        rw [hd]
        exact mul_le_mul (norm_prod_le_max t hr) (pow_le_max u hr) (pow_nonneg hr.le _)
          ((norm_nonneg _).trans (norm_prod_le_max t hr))
    _ ≤ P.gaussNorm nv r := h1
    _ = ‖P.coeff i‖ * r ^ i := hi
    _ < M := h i

theorem exists_le_map {α β : Type*} (g : α → β) (s : Multiset β) :
    ∀ R : Multiset α, s ≤ R.map g → ∃ t ≤ R, t.map g = s := by
  induction s using Multiset.induction with
  | empty => exact fun R _ => ⟨0, Multiset.zero_le _, rfl⟩
  | cons b s ih =>
    intro R hs
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le hs (Multiset.mem_cons_self b s))
    obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at hs
    obtain ⟨t, ht, rfl⟩ := ih R' hs
    exact ⟨x ::ₘ t, (Multiset.cons_le_cons_iff x).2 ht, Multiset.map_cons _ _ _⟩

def WeightAddTwicePartialSum {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (i : ℕ) : ℤ := w + 2 * ∑ j : Fin N with j.val < i, h j

theorem slopePartialSum_succ {N : ℕ} (h : Fin N → ℤ) (w : ℕ) {i : ℕ} (hi : i < N) :
    WeightAddTwicePartialSum h w (i + 1) = WeightAddTwicePartialSum h w i + 2 * h ⟨i, hi⟩ := by
  have e : (Finset.univ.filter fun j : Fin N => j.val < i + 1) =
      insert (⟨i, hi⟩ : Fin N) (Finset.univ.filter fun j : Fin N => j.val < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [WeightAddTwicePartialSum, WeightAddTwicePartialSum, e, Finset.sum_insert (by simp)]
  ring

theorem dec {N : ℕ} {h : Fin N → ℤ} (hh : ∀ i j : Fin N, j.val = i.val + 1 → h j + 2 ≤ h i) :
    ∀ (i j : ℕ) (hi : i < N) (hj : j < N), i ≤ j → h ⟨j, hj⟩ + 2 * ((j : ℤ) - i) ≤ h ⟨i, hi⟩ := by
  intro i j hi hj hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have := ih (by omega)
    have := hh ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
    push_cast
    linarith

theorem expo {N : ℕ} {h : Fin N → ℤ} (w : ℕ) (hh : ∀ i j : Fin N, j.val = i.val + 1 → h j + 2 ≤ h i)
    {k : ℕ} (hk0 : 0 < k) (hk : k < N) :
    let c := 2 * h ⟨k, hk⟩ + 1
    (N : ℤ) * c < WeightAddTwicePartialSum h w k + ((N : ℤ) - k) * c ∧
      ∀ j, 0 < j → j ≤ N → j ≠ k → WeightAddTwicePartialSum h w j + ((N : ℤ) - j) * c < WeightAddTwicePartialSum h w k + ((N : ℤ) - k) * c := by
  intro c
  let E : ℕ → ℤ := fun j => WeightAddTwicePartialSum h w j + ((N : ℤ) - j) * c
  have st : ∀ j (hj : j < N), E (j + 1) = E j + (2 * h ⟨j, hj⟩ - c) := fun j hj => by
    simp only [E, slopePartialSum_succ h w hj]; push_cast; ring
  have up : ∀ j, ∀ i < j, j ≤ k → E i < E j := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi hjk
      have hjN : j < N := by omega
      have hd := dec hh j k hjN hk (by omega)
      have : E j < E (j + 1) := by
        rw [st j hjN]
        have : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
        simp only [c]; linarith
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact (ih i hlt (by omega)).trans this
      · exact this
  have down : ∀ j, k < j → j ≤ N → E j < E k := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => intro hN; rw [st k hk]; simp only [c]; linarith
    | succ j hkj ih =>
      intro hN
      have hjN : j < N := by omega
      have hd := dec hh k j hk hjN (Nat.le_of_lt hkj)
      have hkj' : (k : ℤ) + 1 ≤ j := by exact_mod_cast hkj
      have := ih hjN.le
      rw [st j hjN]; simp only [c]; linarith
  refine ⟨?_, fun j hj0 hjN hne => ?_⟩
  · have h0 := up k 0 hk0 le_rfl
    simp only [E, WeightAddTwicePartialSum] at h0 ⊢
    have hw : (0 : ℤ) ≤ w := Int.natCast_nonneg w
    simp at h0
    linarith
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact up k j hlt le_rfl
    · exact down j hgt hjN

variable (p) in
def poly {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (a : Fin N → PadicAlgCl p) : (PadicAlgCl p)[X] :=
  X ^ N - ∑ i : Fin N, C (a i * (p : PadicAlgCl p) ^ (-WeightAddTwicePartialSum h w (i.val + 1))) * X ^ (N - (i.val + 1))

theorem norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends, Padic.norm_p]

theorem poly_top {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (a : Fin N → PadicAlgCl p) {d : ℕ} (hd : N ≤ d) :
    (poly p h w a).coeff d = if d = N then 1 else 0 := by
  rw [poly, coeff_sub, coeff_X_pow, finsetSum_coeff, Finset.sum_eq_zero, sub_zero]
  intro i _
  rw [coeff_C_mul_X_pow, if_neg]
  omega

theorem poly_low {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (a : Fin N → PadicAlgCl p) (i : Fin N) :
    (poly p h w a).coeff (N - (i.val + 1)) = -(a i * (p : PadicAlgCl p) ^ (-WeightAddTwicePartialSum h w (i.val + 1))) := by
  have hi := i.isLt
  rw [poly, coeff_sub, coeff_X_pow, if_neg (by omega), zero_sub, finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, if_neg]
    have hj' : j.val ≠ i.val := fun e => hj (Fin.ext e)
    omega
  · intro hn; exact absurd (Finset.mem_univ i) hn

theorem slope {n : ℕ} {h : Fin (n + 1) → ℤ} (w : ℕ) (hh : ∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i)
    {a : Fin (n + 1) → PadicAlgCl p} (ha : ∀ i, ‖a i‖ ≤ 1) (ha1 : ∀ i : Fin (n + 1), i.val < n → ‖a i‖ < 1)
    (hm : (poly p h w a).Monic) {t : Multiset (PadicAlgCl p)} (ht : t ≤ (poly p h w a).roots)
    (h0 : 0 < t.card) (h1 : t.card < n + 1) : ‖t.prod‖ < (p : ℝ) ^ WeightAddTwicePartialSum h w t.card := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hdeg : (poly p h w a).natDegree = n + 1 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun d hd => ?_) (le_natDegree_of_ne_zero ?_)
    · rw [poly_top h w a (by omega), if_neg (by omega)]
    · rw [poly_top h w a le_rfl, if_pos rfl]; exact one_ne_zero
  obtain ⟨e0, e1⟩ := expo w hh h0 h1
  generalize 2 * h ⟨t.card, h1⟩ + 1 = c at e0 e1
  generalize hk : t.card = k at e0 e1 h0 h1 ⊢
  set r : ℝ := (p : ℝ) ^ c with hr
  have hrd : ∀ d : ℕ, r ^ d = (p : ℝ) ^ ((d : ℤ) * c) := fun d => by
    rw [hr, ← zpow_natCast, ← zpow_mul, mul_comm]
  have hkN : ((n + 1 - k : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - k := Nat.cast_sub h1.le
  have H := key hm ht (r := r) (M := (p : ℝ) ^ (WeightAddTwicePartialSum h w k + (((n + 1 : ℕ) : ℤ) - k) * c)) (zpow_pos hp c) ?_
  · rw [hdeg, hk, hrd, hkN, zpow_add₀ hp.ne'] at H
    exact lt_of_mul_lt_mul_right H (zpow_nonneg hp.le _)
  intro d
  rcases le_or_gt (n + 1) d with hd | hd
  · rw [poly_top h w a hd]
    split_ifs with he
    · subst he
      rw [norm_one, one_mul, hrd]
      exact zpow_lt_zpow_right₀ hp1 e0
    · rw [norm_zero, zero_mul]; exact zpow_pos hp _
  · obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), n + 1 - (i.val + 1) = d := ⟨⟨n - d, by omega⟩, by simp only; omega⟩
    have hi := i.isLt
    have hiN : ((n + 1 - (i.val + 1) : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ) :=
      Nat.cast_sub (by omega)
    rw [poly_low h w a i, norm_neg, norm_mul, norm_zpow, norm_p, inv_zpow', neg_neg, hrd, hiN, mul_assoc,
      ← zpow_add₀ hp.ne']
    by_cases hik : i.val + 1 = k
    · subst hik
      exact mul_lt_of_lt_one_left (zpow_pos hp _) (ha1 i (by omega))
    · exact (mul_le_of_le_one_left (zpow_nonneg hp.le _) (ha i)).trans_lt
        (zpow_lt_zpow_right₀ hp1 (e1 _ (Nat.succ_pos _) (by omega) hik))

theorem unbroken {n : ℕ} {h : Fin (n + 1) → ℤ} (w : ℕ) (hh : ∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i)
    (𝒦 : PField p) (hfin : FiniteDimensional ℚ_[p] 𝒦) {a : Fin (n + 1) → PadicAlgCl p} (ha : ∀ i, ‖a i‖ ≤ 1)
    (ha1 : ∀ i : Fin (n + 1), i.val < n → ‖a i‖ < 1) (V : PadicHodge.LRep p (n + 1))
    (A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p)) (hP : A₀.charpoly = poly p h w a)
    (hF : ∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup f → EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup V f (A₀ ^ (f / 2))) :
    ∃ f A, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup f ∧ EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup V f A ∧ ∀ s ≤ A.charpoly.roots, 0 < s.card →
      s.card < n + 1 → ‖s.prod‖ ^ 2 < (p : ℝ) ^ ((f : ℤ) * (w + 2 * ∑ i : Fin (n + 1) with i.val < s.card, h i)) := by
  have := hfin
  obtain ⟨f, hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_residueDegree_multiple 𝒦.fixingSubgroup_isOpen
  have hf2 : EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup (f * 2) := EichlerShimuraIwahori.RankOneSlopeNorm.residueFieldDegreeDivides_mul hf 2 two_pos
  refine ⟨f * 2, A₀ ^ (f * 2 / 2), hf2, hF _ hf2, ?_⟩
  rw [Nat.mul_div_cancel f two_pos, EichlerShimuraIwahori.HankelSeparabilityCriterion.charpoly_pow_eq_map_roots (EichlerShimuraIwahori.HankelSeparabilityCriterion.charpoly_eq_prod_roots₂ A₀) f, EichlerShimuraIwahori.HankelSeparabilityCriterion.pol,
    roots_multiset_prod_X_sub_C]
  intro s hs h0 h1
  obtain ⟨t, ht, rfl⟩ := exists_le_map _ s _ hs
  rw [Multiset.card_map] at h0 h1 ⊢
  rw [hP] at ht
  have H := slope w hh ha ha1 (hP ▸ A₀.charpoly_monic) ht h0 h1
  rw [Multiset.prod_map_pow, Multiset.map_id', norm_pow, ← pow_mul, mul_comm ((f * 2 : ℕ) : ℤ), zpow_mul,
    zpow_natCast]
  exact pow_lt_pow_left₀ H (norm_nonneg _) (Nat.mul_ne_zero hf.1.ne' two_ne_zero)

end ArtinAllFieldsProofs.FrobeniusSlopeUnbroken
