import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.ValueBounds

noncomputable section
namespace MumfordTateTateForms.LG

theorem nat_le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 < 2 ^ n := by positivity
    rw [pow_succ]; omega

theorem valuation_bounded_sum_univ {F J : Type} [Field F] [Fintype J] (γ : ScaledAbsoluteValue F) (f : J → F) (s : ℕ) (h : ∀ j, γ.Bd s (f j)) :
    γ.Bd (s + Fintype.card J) (∑ j, f j) :=
  γ.isSz.sum' Finset.univ f s _ (fun j _ => h j) (by rw [Finset.card_univ]; exact nat_le_two_pow_self _)

theorem hurwitzMul_zero_eq_mul {A : Type} [CommRing A] {g : ℕ} (f h : (Fin g →₀ ℕ) → A) : hm f h 0 = f 0 * h 0 := by
  simp [hm]

theorem shift_apply_zero_eq_single {A : Type} [CommRing A] {g : ℕ} (k : Fin g) (f : (Fin g →₀ ℕ) → A) :
    sh k f 0 = f (Finsupp.single k 1) := by
  simp [sh]

open Classical in
def boundedBelowIndex {F ι : Type} [Field F] [Nonempty ι] {g : ℕ} (γ : ScaledAbsoluteValue F) (c : ℕ) (T : ι → (Fin g →₀ ℕ) → F) : ι :=
  if h : ∃ i, T i 0 ≠ 0 ∧ γ.Bd c (T i 0)⁻¹ then h.choose else Classical.arbitrary ι

theorem boundedBelowIndex_spec {F ι : Type} [Field F] [Nonempty ι] {g : ℕ} (γ : ScaledAbsoluteValue F) (c : ℕ) (T : ι → (Fin g →₀ ℕ) → F)
    (h : ∃ i, T i 0 ≠ 0 ∧ γ.Bd c (T i 0)⁻¹) : T (boundedBelowIndex γ c T) 0 ≠ 0 ∧ γ.Bd c (T (boundedBelowIndex γ c T) 0)⁻¹ := by
  unfold boundedBelowIndex; rw [dif_pos h]; exact h.choose_spec

def chosenLogDerivative {F ι : Type} [Field F] [Nonempty ι] {g : ℕ} (γ : ScaledAbsoluteValue F) (c : ℕ) (k : Fin g) (T : ι → (Fin g →₀ ℕ) → F) : F :=
  T (boundedBelowIndex γ c T) (Finsupp.single k 1) / T (boundedBelowIndex γ c T) 0

def firstDerivativeRelation {ι F : Type} [Field F] (Y Y' E E' : ι → F) (p : ι × ι × ι × ι) : F :=
  (E p.1 * Y p.2.1 + Y p.1 * E p.2.1) * (Y' p.2.2.1 * Y' p.2.2.2) +
    Y p.1 * Y p.2.1 * (E' p.2.2.1 * Y' p.2.2.2 + Y' p.2.2.1 * E' p.2.2.2)

theorem addition_formula_firstDerivativeRelation {ι F : Type} [Fintype ι] [Field F] (a : ι × ι × ι × ι → F) (Y Y' D D' : ι → F) (u u' : F) :
    ∑ p, a p * ((D p.1 * Y p.2.1 + Y p.1 * D p.2.1) * (Y' p.2.2.1 * Y' p.2.2.2) +
      Y p.1 * Y p.2.1 * (D' p.2.2.1 * Y' p.2.2.2 + Y' p.2.2.1 * D' p.2.2.2)) =
    2 * (u + u') * ∑ p, a p * (Y p.1 * Y p.2.1 * (Y' p.2.2.1 * Y' p.2.2.2)) +
      ∑ p, a p * firstDerivativeRelation Y Y' (fun q => D q - u * Y q) (fun q => D' q - u' * Y' q) p := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold firstDerivativeRelation; ring

theorem bounded_firstDerivativeRelation {ι F : Type} [Field F] (γ : ScaledAbsoluteValue F) {c s : ℕ} (Y Y' E E' : ι → F) (hY : ∀ q, γ.Bd c (Y q))
    (hY' : ∀ q, γ.Bd c (Y' q)) (hE : ∀ q, γ.Bd s (E q)) (hE' : ∀ q, γ.Bd s (E' q)) (p : ι × ι × ι × ι) :
    γ.Bd (s + 3 * c + 2) (firstDerivativeRelation Y Y' E E' p) := by
  have H := γ.isSz
  unfold firstDerivativeRelation
  have a1 := H.add (H.mul (hE p.1) (hY p.2.1)) (H.mono (H.mul (hY p.1) (hE p.2.1)) (by omega : c + s ≤ s + c))
  have a2 := H.add (H.mul (hE' p.2.2.1) (hY' p.2.2.2)) (H.mono (H.mul (hY' p.2.2.1) (hE' p.2.2.2)) (by omega : c + s ≤ s + c))
  have b1 := H.mul a1 (H.mul (hY' p.2.2.1) (hY' p.2.2.2))
  have b2 := H.mono (H.mul (H.mul (hY p.1) (hY p.2.1)) a2) (by omega : c + c + (s + c + 1) ≤ s + c + 1 + (c + c))
  exact H.mono (H.add b1 b2) (by omega)

theorem bounded_sub_chosenLogDerivative_mul {ι : Type} [Fintype ι] [Nonempty ι] {g c : ℕ} {F : Type} [Field F] (γ : ScaledAbsoluteValue F) {n N : ℕ}
    {cf : TowerCoefficients ι g F} {Z : Tab n ι g F} (hcf : cf.All (γ.Bd c)) (hZ : Rel cf N Z) (hV : γ.Val c Z) (k : Fin g)
    (m : Fin n → ℤ) (p : ι) :
    γ.Bd (4 * c + Fintype.card (ι × ι)) (Z m p (Finsupp.single k 1) - chosenLogDerivative γ c k (Z m) * Z m p 0) := by
  have H := γ.isSz
  obtain ⟨hne, hinv⟩ := boundedBelowIndex_spec γ c (Z m) (hV m).2
  have hw := hZ.wr m k p (boundedBelowIndex γ c (Z m)) 0
  simp only [hurwitzMul_zero_eq_mul, shift_apply_zero_eq_single] at hw
  have key : Z m p (Finsupp.single k 1) - chosenLogDerivative γ c k (Z m) * Z m p 0 =
      (∑ q, cf.wr k p (boundedBelowIndex γ c (Z m)) q * (Z m q.1 0 * Z m q.2 0)) * (Z m (boundedBelowIndex γ c (Z m)) 0)⁻¹ := by
    rw [← hw, chosenLogDerivative, sub_mul, mul_inv_cancel_right₀ hne, div_eq_mul_inv]; ring
  rw [key]
  exact H.mono (H.mul (valuation_bounded_sum_univ γ _ _ fun q =>
    H.mul (hcf.2.2.2.2.1 k p _ q) (H.mul ((hV m).1 q.1) ((hV m).1 q.2))) hinv) (by omega)

theorem bounded_chosenLogDerivative_add_sub {ι : Type} [Fintype ι] [Nonempty ι] {g c : ℕ} {F : Type} [Field F] [CharZero F] (γ : ScaledAbsoluteValue F)
    {n N : ℕ} {cf : TowerCoefficients ι g F} {Z : Tab n ι g F} (hcf : cf.All (γ.Bd c)) (hZ : Rel cf N Z) (hV : γ.Val c Z)
    (h2 : γ.Bd c (2 : F)⁻¹) (k : Fin g) (m m' : Fin n → ℤ) :
    γ.Bd (11 * c + Fintype.card (ι × ι) + Fintype.card (ι × ι × ι × ι) + 2)
      (chosenLogDerivative γ c k (Z (m + m')) - chosenLogDerivative γ c k (Z m) - chosenLogDerivative γ c k (Z m')) := by
  have H := γ.isSz
  obtain ⟨hne1, hinv1⟩ := boundedBelowIndex_spec γ c (Z (m + m')) (hV _).2
  obtain ⟨hne2, hinv2⟩ := boundedBelowIndex_spec γ c (Z (m - m')) (hV _).2
  have hD1 : Z (m + m') (boundedBelowIndex γ c (Z (m + m'))) (Finsupp.single k 1) =
      chosenLogDerivative γ c k (Z (m + m')) * Z (m + m') (boundedBelowIndex γ c (Z (m + m'))) 0 := by
    unfold chosenLogDerivative; rw [div_mul_cancel₀ _ hne1]
  have e1 := fun q => bounded_sub_chosenLogDerivative_mul γ hcf hZ hV k m q
  have e2 := fun q => bounded_sub_chosenLogDerivative_mul γ hcf hZ hV k m' q
  generalize chosenLogDerivative γ c k (Z (m + m')) = U at hD1 ⊢
  generalize chosenLogDerivative γ c k (Z m) = u at e1 ⊢
  generalize chosenLogDerivative γ c k (Z m') = u' at e2 ⊢
  generalize boundedBelowIndex γ c (Z (m + m')) = i at hne1 hinv1 hD1
  generalize boundedBelowIndex γ c (Z (m - m')) = j at hne2 hinv2
  have h1 := hZ.add1 k m m' i j
  simp only [shift_apply_zero_eq_single] at h1
  have h0 := hZ.add m m' i j
  have alg := addition_formula_firstDerivativeRelation (cf.ad i j) (fun q => Z m q 0) (fun q => Z m' q 0) (fun q => Z m q (Finsupp.single k 1))
    (fun q => Z m' q (Finsupp.single k 1)) u u'
  beta_reduce at alg
  have hS : ∑ p, cf.ad i j p * firstDerivativeRelation (fun q => Z m q 0) (fun q => Z m' q 0)
      (fun q => Z m q (Finsupp.single k 1) - u * Z m q 0) (fun q => Z m' q (Finsupp.single k 1) - u' * Z m' q 0) p =
      2 * (U - u - u') * (Z (m + m') i 0 * Z (m - m') j 0) := by
    linear_combination -alg - h1 + 2 * (u + u') * h0 + 2 * Z (m - m') j 0 * hD1
  have h2' : (2 : F) ≠ 0 := by norm_num
  have hq : U - u - u' = 2 * (U - u - u') * (Z (m + m') i 0 * Z (m - m') j 0) *
      ((2 : F)⁻¹ * ((Z (m + m') i 0)⁻¹ * (Z (m - m') j 0)⁻¹)) := by
    rw [show 2 * (U - u - u') * (Z (m + m') i 0 * Z (m - m') j 0) *
        ((2 : F)⁻¹ * ((Z (m + m') i 0)⁻¹ * (Z (m - m') j 0)⁻¹)) =
        (U - u - u') * (2 * (2 : F)⁻¹) * (Z (m + m') i 0 * (Z (m + m') i 0)⁻¹) *
          (Z (m - m') j 0 * (Z (m - m') j 0)⁻¹) by ring,
      mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2, mul_inv_cancel₀ h2']
    ring
  rw [hq, ← hS]
  have hR := fun p => bounded_firstDerivativeRelation γ (fun q => Z m q 0) (fun q => Z m' q 0) _ _ (hV m).1 (hV m').1 e1 e2 p
  have hs := valuation_bounded_sum_univ γ _ _ (fun p => H.mul (hcf.2.2.2.1 i j p) (hR p))
  exact H.mono (H.mul hs (H.mul h2 (H.mul hinv1 hinv2))) (by omega)

theorem bounded_nsmul_sub_mul_binary {F : Type} [Field F] (γ : ScaledAbsoluteValue F) {n E : ℕ} (u : (Fin n → ℤ) → F)
    (hadd : ∀ m m', γ.Bd E (u (m + m') - u m - u m')) :
    ∀ j a : ℕ, a < 2 ^ j → ∀ m, γ.Bd (E + 3 * j) (u (a • m) - (a : F) * u m) := by
  have H := γ.isSz
  intro j
  induction j with
  | zero =>
    intro a ha m
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    have e : u ((0 : ℕ) • m) - ((0 : ℕ) : F) * u m = -(u (0 + 0) - u 0 - u 0) := by simp
    rw [e]; exact H.mono (H.neg (hadd 0 0)) (by omega)
  | succ j ih =>
    intro a ha m
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have two : γ.Bd 1 (2 : F) := by
      have := H.add H.one H.one; rwa [one_add_one_eq_two, zero_add] at this
    have hev : ∀ b, b < 2 ^ j → γ.Bd (E + 3 * j + 2) (u ((2 * b) • m) - ((2 * b : ℕ) : F) * u m) := by
      intro b hb
      have e : u ((2 * b) • m) - ((2 * b : ℕ) : F) * u m =
          (u (b • m + b • m) - u (b • m) - u (b • m)) + 2 * (u (b • m) - (b : F) * u m) := by
        rw [two_mul b, add_smul]; push_cast; ring
      rw [e]
      exact H.mono (H.add (H.mono (s' := E + 3 * j + 1) (hadd _ _) (by omega))
        (H.mono (s' := E + 3 * j + 1) (H.mul two (ih b hb m)) (by omega))) (by omega)
    obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' a
    · exact H.mono (hev b (by omega)) (by omega)
    · have e : u ((2 * b + 1) • m) - ((2 * b + 1 : ℕ) : F) * u m =
          (u ((2 * b) • m + m) - u ((2 * b) • m) - u m) + (u ((2 * b) • m) - ((2 * b : ℕ) : F) * u m) := by
        rw [add_smul, one_smul]; push_cast; ring
      rw [e]
      exact H.mono (H.add (H.mono (s' := E + 3 * j + 2) (hadd _ _) (by omega)) (hev b (by omega))) (by omega)

theorem exists_table_firstDeriv_bound (ι : Type) [Fintype ι] (g c : ℕ) : ∃ C : ℕ, ∀ (F : Type) [Field F] [CharZero F] (γ : ScaledAbsoluteValue F) (n N t : ℕ) (cf : TowerCoefficients ι g F)
    (Z : Tab n ι g F), N ≠ 0 → N ≤ 2 ^ t → 1 ≤ t → γ.Bd t (N : F)⁻¹ → γ.Bd c (2 : F)⁻¹ → cf.All (γ.Bd c) → Rel cf N Z → γ.Val c Z →
    ∀ m i k, γ.Bd (C * t) (Z m i (Finsupp.single k 1)) := by
  refine ⟨16 * c + 2 * Fintype.card (ι × ι) + Fintype.card (ι × ι × ι × ι) + 11, ?_⟩
  intro F _ _ γ n N t cf Z hN hNt ht hNi h2 hcf hZ hV m i k
  have H := γ.isSz
  haveI : Nonempty ι := ⟨(hV 0).2.choose⟩
  have hadd := bounded_chosenLogDerivative_add_sub γ hcf hZ hV h2 k
  have hb := bounded_nsmul_sub_mul_binary γ (fun x => chosenLogDerivative γ c k (Z x)) hadd (t + 1) N
    (by have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        omega) m
  have hsm : ((N : ℤ) • m) = N • m := by ext s; simp
  simp only [← hsm, hZ.top m] at hb
  have hu0 : γ.Bd (11 * c + Fintype.card (ι × ι) + Fintype.card (ι × ι × ι × ι) + 2) (chosenLogDerivative γ c k (Z 0)) := by
    have := H.neg (hadd 0 0); rwa [add_zero, sub_self, zero_sub, neg_neg] at this
  have hNu : γ.Bd (11 * c + Fintype.card (ι × ι) + Fintype.card (ι × ι × ι × ι) + 2 + 3 * (t + 1) + 1)
      ((N : F) * chosenLogDerivative γ c k (Z m)) := by
    have e : (N : F) * chosenLogDerivative γ c k (Z m) =
        chosenLogDerivative γ c k (Z 0) + -(chosenLogDerivative γ c k (Z 0) - (N : F) * chosenLogDerivative γ c k (Z m)) := by ring
    rw [e]; exact H.add (H.mono hu0 (by omega)) (H.neg hb)
  have hum := H.mul hNi hNu
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN)] at hum
  have hD : Z m i (Finsupp.single k 1) = chosenLogDerivative γ c k (Z m) * Z m i 0 +
      (Z m i (Finsupp.single k 1) - chosenLogDerivative γ c k (Z m) * Z m i 0) := by ring
  rw [hD]
  have hS1 := H.mono (H.mul hum ((hV m).1 i))
    (by omega : _ ≤ 4 * t + 16 * c + 2 * Fintype.card (ι × ι) + Fintype.card (ι × ι × ι × ι) + 6)
  have hK := Nat.le_mul_of_pos_right (16 * c + 2 * Fintype.card (ι × ι) + Fintype.card (ι × ι × ι × ι) + 7) ht
  exact H.mono (H.add hS1 (H.mono (bounded_sub_chosenLogDerivative_mul γ hcf hZ hV k m i) (by omega))) (by nlinarith [hK])

end MumfordTateTateForms.LG
