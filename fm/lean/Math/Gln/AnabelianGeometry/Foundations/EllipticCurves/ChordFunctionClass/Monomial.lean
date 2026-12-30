import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunction.UnitAndRootStatements
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section U8C1
variable {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr 0 S K)

def SingleDiscMonomial (n : ℤ) (s : S) : K := L.of fun _ i => if i = n then s else 0

theorem fin_zero_add_one_eq_zero₂ (j : Fin (0 + 1)) : j = 0 := Fin.fin_one_eq_zero j

theorem singleDisc_norm_coeff_le (x : K) (j : Fin (0 + 1)) (i : ℤ) : ‖L.co x j i‖ ≤ ‖x‖ :=
  (L.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j i

theorem singleDisc_ext {x y : K} (h : ∀ i, L.co x 0 i = L.co y 0 i) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 fun j i => by
    rw [fin_zero_add_one_eq_zero₂ j, map_sub, Pi.sub_apply, Pi.sub_apply, h, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

theorem coeff_discMonomial₂ (n : ℤ) (s : S) (j : Fin (0 + 1)) (i : ℤ) :
    L.co (SingleDiscMonomial L n s) j i = if i = n then s else 0 := by
  have hex : ∃ x, L.co x = fun (_ : Fin (0 + 1)) (i : ℤ) => if i = n then s else 0 :=
    (L.rg _).2 ⟨⟨‖s‖, fun _ i => by split_ifs <;> simp⟩, fun _ =>
      tendsto_const_nhds.congr' (Filter.eventually_atBot.2 ⟨n - 1, fun i hi => by
        show (0 : S) = if i = n then s else 0
        rw [if_neg (by omega)]⟩)⟩
  have := Classical.epsilon_spec hex
  exact congrFun (congrFun this j) i

theorem coeff_mul_of_coeff_eq_single₂ {a : K} {n : ℤ} {s : S} (ha : ∀ i, L.co a 0 i = if i = n then s else 0) (x : K) (i : ℤ) :
    L.co (a * x) 0 i = s * L.co x 0 (i - n) := by
  have h := L.mu a x 0 i
  have h2 : HasSum (fun i' => L.co a 0 i' * L.co x 0 (i - i')) (s * L.co x 0 (i - n)) := by
    have : (fun i' => L.co a 0 i' * L.co x 0 (i - i')) = fun i' => if i' = n then s * L.co x 0 (i - n) else 0 := by
      funext i'
      rw [ha]
      split_ifs with h' <;> simp [h']
    rw [this]
    exact hasSum_ite_eq n _
  exact h.unique h2

theorem const_coeff_mul_of_hasNoPolarPart {x y : K} (hx : HasNoPolarPart L x) (hy : HasNoPolarPart L y) :
    L.co (x * y) 0 0 = L.co x 0 0 * L.co y 0 0 := by
  have h := L.mu x y 0 0
  have h2 : HasSum (fun i => L.co x 0 i * L.co y 0 (0 - i)) (L.co x 0 0 * L.co y 0 (0 - 0)) :=
    hasSum_single 0 fun i hi => by
      rcases lt_or_gt_of_ne hi with h' | h'
      · rw [hx i h', zero_mul]
      · rw [hy (0 - i) (by omega), mul_zero]
  rw [sub_zero] at h2
  exact h.unique h2

theorem hasNoPolarPart_iff_polar_eq_zero {x : K} : HasNoPolarPart L x ↔ po (L.co x) = 0 := by
  constructor
  · intro h
    funext p
    simp only [po, Pi.zero_apply]
    rw [fin_zero_add_one_eq_zero₂ p.1]
    exact h _ (by omega)
  · intro h n hn
    have := congrFun h (0, (-n - 1).toNat)
    simp only [po, Pi.zero_apply] at this
    rwa [show -((((-n - 1).toNat : ℕ) : ℤ) + 1) = n by omega] at this

theorem singleDisc_coeff_const (s : S) (i : ℤ) : L.co (L.c s) 0 i = if i = 0 then s else 0 := L.cs s 0 i

theorem singleDisc_norm_const (s : S) : ‖L.c s‖ = ‖s‖ := by
  apply le_antisymm
  · exact (L.nr _ ‖s‖ (norm_nonneg _)).2 fun j i => by
      rw [L.cs]; split_ifs <;> simp
  · have := singleDisc_norm_coeff_le L (L.c s) 0 0
    rwa [L.cs, if_pos rfl] at this

end U8C1

section U8C2
variable {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr 0 S K)

theorem summable_coeff_mul_pow₂ (x : K) {z : S} (hz : ‖z‖ < 1) : Summable fun n : ℕ => L.co x 0 n * z ^ n := by
  have : CompleteSpace S := L.ul.2.1
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left ‖x‖) fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (singleDisc_norm_coeff_le L x 0 n) (pow_nonneg (norm_nonneg _) _)

theorem singleDisc_ev_add (x y : K) {z : S} (hz : ‖z‖ < 1) : L.ev (x + y) 0 z = L.ev x 0 z + L.ev y 0 z := by
  simp only [Lr.ev, map_add, Pi.add_apply, add_mul]
  exact (summable_coeff_mul_pow₂ L x hz).tsum_add (summable_coeff_mul_pow₂ L y hz)

theorem singleDisc_ev_sub (x y : K) {z : S} (hz : ‖z‖ < 1) : L.ev (x - y) 0 z = L.ev x 0 z - L.ev y 0 z := by
  simp only [Lr.ev, map_sub, Pi.sub_apply, sub_mul]
  exact (summable_coeff_mul_pow₂ L x hz).tsum_sub (summable_coeff_mul_pow₂ L y hz)

theorem ev_const_single_disc (s z : S) : L.ev (L.c s) 0 z = s := by
  simp only [Lr.ev, L.cs]
  rw [tsum_eq_single 0 fun n hn => by rw [if_neg (by exact_mod_cast hn), zero_mul]]
  simp

theorem ev_singleDiscMonomial (n : ℕ) (s z : S) : L.ev (SingleDiscMonomial L n s) 0 z = s * z ^ n := by
  simp only [Lr.ev, coeff_discMonomial₂]
  rw [tsum_eq_single n fun m hm => by rw [if_neg (by exact_mod_cast hm), zero_mul]]
  simp

theorem hasNoPolarPart_const (s : S) : HasNoPolarPart L (L.c s) := fun n hn => by
  rw [L.cs, if_neg (by omega)]

theorem hasNoPolarPart_monomial (n : ℕ) (s : S) : HasNoPolarPart L (SingleDiscMonomial L n s) := fun m hm => by
  rw [coeff_discMonomial₂, if_neg (by omega)]

theorem hasNoPolarPart_add {x y : K} (hx : HasNoPolarPart L x) (hy : HasNoPolarPart L y) : HasNoPolarPart L (x + y) :=
  fun n hn => by rw [map_add, Pi.add_apply, Pi.add_apply, hx n hn, hy n hn, add_zero]

theorem hasNoPolarPart_sub {x y : K} (hx : HasNoPolarPart L x) (hy : HasNoPolarPart L y) : HasNoPolarPart L (x - y) :=
  fun n hn => by rw [map_sub, Pi.sub_apply, Pi.sub_apply, hx n hn, hy n hn, sub_zero]

theorem hasNoPolarPart_mul (hL : L1) {x y : K} (hx : HasNoPolarPart L x) (hy : HasNoPolarPart L y) :
    HasNoPolarPart L (x * y) :=
  (hasNoPolarPart_iff_polar_eq_zero L).2 (((hL 0 S K L).2.2.1 x y 0 0 ((hasNoPolarPart_iff_polar_eq_zero L).1 hx) ((hasNoPolarPart_iff_polar_eq_zero L).1 hy) (by simp)).1)

theorem ev_mul_of_hasNoPolarPart (hL : L1) {x y : K} (hx : HasNoPolarPart L x) (hy : HasNoPolarPart L y) {z : S} (hz : ‖z‖ < 1) :
    L.ev (x * y) 0 z = L.ev x 0 z * L.ev y 0 z :=
  ((hL 0 S K L).2.2.1 x y 0 z ((hasNoPolarPart_iff_polar_eq_zero L).1 hx) ((hasNoPolarPart_iff_polar_eq_zero L).1 hy) hz).2

theorem discCoordinate_eq_monomial : DiscCoordinate₃ L = SingleDiscMonomial L 1 1 := rfl

theorem coeff_discCoordinate_mul (x : K) (i : ℤ) : L.co (DiscCoordinate₃ L * x) 0 i = L.co x 0 (i - 1) := by
  rw [discCoordinate_eq_monomial, coeff_mul_of_coeff_eq_single₂ L (fun i => coeff_discMonomial₂ L 1 1 0 i) x i, one_mul]

theorem norm_discCoordinate_mul (x : K) : ‖DiscCoordinate₃ L * x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (L.nr _ ‖x‖ (norm_nonneg _)).2 fun j i => by
      rw [fin_zero_add_one_eq_zero₂ j, coeff_discCoordinate_mul]; exact singleDisc_norm_coeff_le L x 0 _
  · exact (L.nr _ _ (norm_nonneg _)).2 fun j i => by
      have := singleDisc_norm_coeff_le L (DiscCoordinate₃ L * x) 0 (i + 1)
      rwa [coeff_discCoordinate_mul, add_sub_cancel_right, ← fin_zero_add_one_eq_zero₂ j] at this

theorem norm_ev_le_of_const_coeff_eq_zero {x : K} (hx0 : L.co x 0 0 = 0) (hx : ‖x‖ ≤ 1) {z : S} (hz : ‖z‖ < 1) :
    ‖L.ev x 0 z‖ ≤ ‖z‖ := by
  have : IsUltrametricDist S := L.ul.1
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [hx0]
  · rw [norm_mul, norm_pow]
    calc ‖L.co x 0 n‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ 1 := by
          apply mul_le_mul ((singleDisc_norm_coeff_le L x 0 n).trans hx)
            (pow_le_pow_of_le_one (norm_nonneg _) hz.le h) (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖z‖ := by ring
end U8C2

section U8C3
variable {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr 0 S K)

theorem singleDisc_ev_neg (x : K) (z : S) : L.ev (-x) 0 z = -L.ev x 0 z := by
  simp only [Lr.ev, map_neg, Pi.neg_apply, neg_mul, tsum_neg]

theorem coeff_const_mul_single_disc (s : S) (x : K) (i : ℤ) : L.co (L.c s * x) 0 i = s * L.co x 0 i := by
  rw [coeff_mul_of_coeff_eq_single₂ L (fun i => L.cs s 0 i) x i, sub_zero]

theorem singleDisc_coeff_one (i : ℤ) : L.co (1 : K) 0 i = if i = 0 then 1 else 0 := by
  rw [← map_one L.c, L.cs]

theorem discCoordinate_mul_monomial_neg_one : DiscCoordinate₃ L * SingleDiscMonomial L (-1) 1 = 1 := by
  apply singleDisc_ext L
  intro i
  rw [coeff_discCoordinate_mul, coeff_discMonomial₂, singleDisc_coeff_one]
  by_cases h : i = 0
  · simp [h]
  · rw [if_neg (by omega), if_neg h]

theorem pt_eq_one_sub_const_mul_monomial (w : S) : L.pt 0 w = 1 - L.c w * SingleDiscMonomial L (-1) 1 := by
  have h1 : (Pi.single 0 (Pi.single (-1) w) : LaurentCoefficientFamily 0 S) = fun _ i => if i = -1 then w else 0 := by
    funext j i
    rw [fin_zero_add_one_eq_zero₂ j]
    simp [Pi.single_apply]
  have h2 : L.c w * SingleDiscMonomial L (-1) 1 = SingleDiscMonomial L (-1) w := by
    apply singleDisc_ext L
    intro i
    rw [coeff_const_mul_single_disc, coeff_discMonomial₂, coeff_discMonomial₂]
    split_ifs <;> simp
  rw [h2]
  simp only [Lr.pt, h1]
  rfl

theorem singleDisc_norm_one_le (hL : L1) (L' : Lr 0 S K) : ‖(1 : K)‖ ≤ 1 := ((hL 0 S K L').1).2.2

theorem norm_discCoordinate_le_one (hL : L1) : ‖DiscCoordinate₃ L‖ ≤ 1 := by
  have := norm_discCoordinate_mul L 1
  rw [mul_one] at this
  rw [this]
  exact singleDisc_norm_one_le hL L
end U8C3

theorem norm_two_eq_one_of_residue_ne_zero {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (h2 : (2 : κ) ≠ 0) :
    ‖(2 : ℂ_[l])‖ = 1 := by
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  have hmem := b.ok.2.2.1
  have hd : b.r (1 + 1) ≠ 0 := by rw [map_add, map_one, one_add_one_eq_two]; exact h2
  obtain ⟨u, hu⟩ := isUnit_of_map_unit b.r _ (Ne.isUnit hd)
  have e1 : ‖b.j ((u : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u : b.O).2
  have e2 : ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u⁻¹ : b.Oˣ).1.2
  have e3 : ‖b.j ((u : b.O) : Ω)‖ * ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one, norm_one]
  have e4 : ‖b.j ((u : b.O) : Ω)‖ = 1 := by
    nlinarith [norm_nonneg (b.j ((u : b.O) : Ω)), norm_nonneg (b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)),
      mul_nonneg (norm_nonneg (b.j ((u : b.O) : Ω))) (sub_nonneg.2 e2)]
  rw [hu, show ((1 + 1 : b.O) : Ω) = 1 + 1 from rfl, map_add, map_one, one_add_one_eq_two] at e4
  exact e4

end PadicSections.G.LocalCurveModels
