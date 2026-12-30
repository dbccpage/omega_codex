import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.Ring
import Gln.ForMathlib.Compatibility.MemLp

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def truncatedCongr (N k : ℕ) (f g : NoncommPadicPowerSeries p ι) : Prop :=
  ∀ u : List ι, u.length ≤ N → (p : ℤ_[p]) ^ k ∣ f u - g u

theorem truncatedCongr_trans {N k : ℕ} {f g h : NoncommPadicPowerSeries p ι} (h1 : truncatedCongr N k f g)
    (h2 : truncatedCongr N k g h) : truncatedCongr N k f h := fun u hu => by
  have := dvd_add (h1 u hu) (h2 u hu)
  rwa [sub_add_sub_cancel] at this

theorem truncatedCongr_mono {N N' k k' : ℕ} {f g : NoncommPadicPowerSeries p ι} (h : truncatedCongr N' k' f g) (hN : N ≤ N')
    (hk : k ≤ k') : truncatedCongr N k f g := fun u hu =>
  (pow_dvd_pow _ hk).trans (h u (hu.trans hN))

theorem padicInt_eq_of_forall_pow_dvd_sub {x y : ℤ_[p]} (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x - y) : x = y := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have h1 : x - y ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact h n
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  exact h1

theorem truncatedCongr_mul {N k : ℕ} {f f' g g' : NoncommPadicPowerSeries p ι} (hf : truncatedCongr N k f f')
    (hg : truncatedCongr N k g g') : truncatedCongr N k (mul f g) (mul f' g') := by
  intro u hu
  simp only [mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have e : f (u.take i) * g (u.drop i) - f' (u.take i) * g' (u.drop i) =
      f (u.take i) * (g (u.drop i) - g' (u.drop i)) +
        (f (u.take i) - f' (u.take i)) * g' (u.drop i) := by ring
  rw [e]
  apply dvd_add
  · exact dvd_mul_of_dvd_right (hg _ (by simp only [List.length_drop]; omega)) _
  · exact dvd_mul_of_dvd_left (hf _ (by simp only [List.length_take]; omega)) _

def MagnusMonoid (p : ℕ) [Fact p.Prime] (ι : Type) : Type := NoncommPadicPowerSeries p ι

instance instMonoidMagnusMonoid : Monoid (MagnusMonoid p ι) where
  mul := fun f g => NoncommPadicPowerSeries.mul f g
  one := (NoncommPadicPowerSeries.one : NoncommPadicPowerSeries p ι)
  mul_assoc := tr_mul_assoc
  one_mul := tr_one_mul
  mul_one := tr_mul_one
  npow := fun n f => NoncommPadicPowerSeries.npow f n
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl

theorem magnusMonoid_mul_def (f g : MagnusMonoid p ι) : f * g = (mul f g : NoncommPadicPowerSeries p ι) := rfl
theorem magnusMonoid_one_def : (1 : MagnusMonoid p ι) = (one : NoncommPadicPowerSeries p ι) := rfl

theorem ncSeries_eq_inv_of_mul_eq_one {a b : NoncommPadicPowerSeries p ι} (h : mul a b = one) (hb : b [] = 1) : a = inv b := by
  calc a = mul a one := (tr_mul_one a).symm
    _ = mul a (mul b (inv b)) := by rw [tr_mul_inv hb]
    _ = mul (mul a b) (inv b) := (tr_mul_assoc _ _ _).symm
    _ = inv b := by rw [h, tr_one_mul]

theorem ncSeries_one_apply_nil : (one : NoncommPadicPowerSeries p ι) [] = 1 := by simp [one]

theorem ncSeries_inv_one : inv (one : NoncommPadicPowerSeries p ι) = one :=
  (ncSeries_eq_inv_of_mul_eq_one (tr_mul_one one) ncSeries_one_apply_nil).symm

variable [DecidableEq ι]

theorem ncSeries_gen_apply_nil (c : ι) : (gen c : NoncommPadicPowerSeries p ι) [] = 1 := by
  simp [gen, add, one, var]

def magnusGenUnit (c : ι) : (MagnusMonoid p ι)ˣ where
  val := (gen c : NoncommPadicPowerSeries p ι)
  inv := inv (gen c : NoncommPadicPowerSeries p ι)
  val_inv := tr_mul_inv (ncSeries_gen_apply_nil c)
  inv_val := tr_inv_mul (ncSeries_gen_apply_nil c)

def magnusHom : FreeGroup ι →* (MagnusMonoid p ι)ˣ := FreeGroup.lift magnusGenUnit

theorem prod_map_magnusGenUnit (L : List (ι × Bool)) :
    (((L.map fun x => bif x.2 then (magnusGenUnit (p := p) x.1) else (magnusGenUnit x.1)⁻¹).prod : (MagnusMonoid p ι)ˣ) :
      MagnusMonoid p ι) = prodL (L.map fun cb => if cb.2 then gen cb.1 else inv (gen cb.1)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons, prodL]
    rcases x with ⟨c, b⟩
    cases b <;> rfl

theorem magnus_eq (w : FreeGroup ι) :
    (magnus w : NoncommPadicPowerSeries p ι) = ((magnusHom w : (MagnusMonoid p ι)ˣ) : MagnusMonoid p ι) := by
  conv_rhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [magnusHom, FreeGroup.lift_mk, prod_map_magnusGenUnit]
  rfl

theorem magnus_map_mul (w v : FreeGroup ι) :
    (magnus (w * v) : NoncommPadicPowerSeries p ι) = mul (magnus w) (magnus v) := by
  rw [magnus_eq, magnus_eq, magnus_eq, map_mul, Units.val_mul]
  rfl

theorem magnus_map_one : (magnus (1 : FreeGroup ι) : NoncommPadicPowerSeries p ι) = one := by
  rw [magnus_eq, map_one]; rfl

theorem magnus_of (c : ι) : (magnus (FreeGroup.of c) : NoncommPadicPowerSeries p ι) = gen c := by
  rw [magnus_eq, magnusHom, FreeGroup.lift_apply_of]; rfl

theorem magnus_of_inv (c : ι) :
    (magnus (FreeGroup.of c)⁻¹ : NoncommPadicPowerSeries p ι) = inv (gen c) := by
  rw [magnus_eq, map_inv, magnusHom, FreeGroup.lift_apply_of]; rfl

theorem magnus_apply_nil (w : FreeGroup ι) : (magnus w : NoncommPadicPowerSeries p ι) [] = 1 := by
  induction w using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => rw [magnus_map_one]; exact ncSeries_one_apply_nil
  | of c => rw [magnus_of]; exact ncSeries_gen_apply_nil c
  | inv_of c _ => rw [magnus_of_inv]; exact tr_inv_const (ncSeries_gen_apply_nil c)
  | mul x y hx hy => rw [magnus_map_mul, tr_mul_const, hx, hy, one_mul]


theorem const_of_F {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) : g [] = 1 := by
  apply padicInt_eq_of_forall_pow_dvd_sub
  intro k
  obtain ⟨w, hw⟩ := hg 0 k
  have := hw [] (le_refl _)
  rwa [magnus_apply_nil] at this

theorem mem_freeProP_of_forall_truncatedCongr {g : NoncommPadicPowerSeries p ι} (h : ∀ N k : ℕ, ∃ g' ∈ F p ι, truncatedCongr N k g g') : g ∈ F p ι := by
  intro N k
  obtain ⟨g', hg', hc⟩ := h N k
  obtain ⟨w, hw⟩ := hg' N k
  exact ⟨w, truncatedCongr_trans hc hw⟩

theorem magnus_mem_freeProP_aux (w : FreeGroup ι) : (magnus w : NoncommPadicPowerSeries p ι) ∈ F p ι :=
  fun _ _ => ⟨w, fun u _ => by simp⟩

theorem mul_mem_freeProP_aux {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) (hh : h ∈ F p ι) : mul g h ∈ F p ι := by
  intro N k
  obtain ⟨w, hw⟩ := hg N k
  obtain ⟨v, hv⟩ := hh N k
  refine ⟨w * v, ?_⟩
  rw [magnus_map_mul]
  exact truncatedCongr_mul hw hv

theorem one_mem_freeProP_aux : (one : NoncommPadicPowerSeries p ι) ∈ F p ι := by
  rw [← magnus_map_one]; exact magnus_mem_freeProP_aux 1

theorem gen_mem_freeProP_aux (c : ι) : (gen c : NoncommPadicPowerSeries p ι) ∈ F p ι := by
  rw [← magnus_of]; exact magnus_mem_freeProP_aux _

theorem npow_mem {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) (n : ℕ) : npow g n ∈ F p ι := by
  induction n with
  | zero => exact one_mem_freeProP_aux
  | succ n ih => exact mul_mem_freeProP_aux ih hg

theorem padicIntPow_mem_freeProP_aux {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) (a : ℤ_[p]) : padicIntPow g a ∈ F p ι := by
  have h1 := const_of_F hg
  apply mem_freeProP_of_forall_truncatedCongr
  intro N k
  obtain ⟨K, hK⟩ := padicIntPow_coeffwise_continuous h1 k N
  refine ⟨npow g (PadicInt.appr a K), npow_mem hg _, ?_⟩
  rw [← padicIntPow_natCast h1]
  have := PadicInt.appr_spec K a
  rw [Ideal.mem_span_singleton] at this
  exact fun u hu => hK _ _ this u hu

theorem inv_eq_padicIntPow_neg_one {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) : inv g = padicIntPow g (-1) := by
  rw [padicIntPow_neg hg, padicIntPow_one hg]

theorem inv_mem_freeProP_aux {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) : inv g ∈ F p ι := by
  rw [inv_eq_padicIntPow_neg_one (const_of_F hg)]; exact padicIntPow_mem_freeProP_aux hg _

theorem mul_low_left {j : ℕ} {A : NoncommPadicPowerSeries p ι} (hA : ∀ v : List ι, v.length < j → A v = 0)
    (Y : NoncommPadicPowerSeries p ι) {w : List ι} (hw : w.length ≤ j) : mul A Y w = A w * Y [] := by
  simp only [mul]
  rw [Finset.sum_eq_single w.length]
  · simp
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [hA _ (by simp only [List.length_take]; omega), zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

theorem mul_low_right {j : ℕ} {A : NoncommPadicPowerSeries p ι} (hA : ∀ v : List ι, v.length < j → A v = 0)
    (X : NoncommPadicPowerSeries p ι) {w : List ι} (hw : w.length ≤ j) : mul X A w = X [] * A w := by
  simp only [mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [hA _ (by simp only [List.length_drop]; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

theorem mul_low2 {i j : ℕ} {A B : NoncommPadicPowerSeries p ι} (hA : ∀ v : List ι, v.length < i → A v = 0)
    (hB : ∀ v : List ι, v.length < j → B v = 0) {w : List ι} (hw : w.length < i + j) :
    mul A B w = 0 := by
  simp only [mul]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Finset.mem_range] at hb
  by_cases hbi : b < i
  · rw [hA _ (by simp only [List.length_take]; omega), zero_mul]
  · rw [hB _ (by simp only [List.length_drop]; omega), mul_zero]

theorem ncSeries_mul_apply_eq_take_mul_drop {i j : ℕ} {A B : NoncommPadicPowerSeries p ι} (hA : ∀ v : List ι, v.length < i → A v = 0)
    (hB : ∀ v : List ι, v.length < j → B v = 0) {w : List ι} (hw : w.length = i + j) :
    mul A B w = A (w.take i) * B (w.drop i) := by
  simp only [mul]
  rw [Finset.sum_eq_single i]
  · intro b hb hne
    rw [Finset.mem_range] at hb
    by_cases hbi : b < i
    · rw [hA _ (by simp only [List.length_take]; omega), zero_mul]
    · rw [hB _ (by simp only [List.length_drop]; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem mul_homog_ne {i j : ℕ} (f g : NoncommPadicPowerSeries p ι) {w : List ι} (hw : w.length ≠ i + j) :
    mul (homog i f) (homog j g) w = 0 := by
  simp only [mul]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Finset.mem_range] at hb
  simp only [homog, List.length_take, List.length_drop]
  split_ifs <;> first | (exfalso; omega) | simp

theorem homog_low (j : ℕ) (f : NoncommPadicPowerSeries p ι) : ∀ v : List ι, v.length < j → homog j f v = 0 := by
  intro v hv; simp only [homog]; rw [if_neg (by omega)]

theorem ncSeries_eq_one_add_aug {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) : g = add one (aug g) := by
  funext w
  by_cases hw : w = []
  · subst hw; simp [add, one, aug, hg]
  · simp [add, one, aug, hw]

theorem aug_low {j : ℕ} {g : NoncommPadicPowerSeries p ι} (hg : ∀ u : List ι, u ≠ [] → u.length < j → g u = 0) :
    ∀ v : List ι, v.length < j → aug g v = 0 := by
  intro v hv
  by_cases h : v = []
  · simp [aug, h]
  · simp only [aug, if_neg h]; exact hg v h hv

theorem homog_apply (j : ℕ) (f : NoncommPadicPowerSeries p ι) (w : List ι) :
    homog j f w = if w.length = j then f w else 0 := rfl

theorem ncSeries_one_add_mul_one_add (A B : NoncommPadicPowerSeries p ι) :
    mul (add one A) (add one B) = add (add one B) (add A (mul A B)) := by
  rw [tr_add_mul, tr_one_mul, tr_mul_add, tr_mul_one]

theorem ne_nil_of_length_eq_of_one_le {j : ℕ} (hj : 1 ≤ j) {w : List ι} (hw : w.length = j) : w ≠ [] := by
  rintro rfl; simp at hw; omega

theorem mul_mem_lowerCentral_aux {j : ℕ} {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) (hh : h ∈ gam p ι j) :
    mul g h ∈ gam p ι j := by
  refine ⟨mul_mem_freeProP_aux hg.1 hh.1, fun u hu hlt => ?_⟩
  have hA := aug_low hg.2
  have hB := aug_low hh.2
  rw [ncSeries_eq_one_add_aug (const_of_F hg.1), ncSeries_eq_one_add_aug (const_of_F hh.1), ncSeries_one_add_mul_one_add]
  simp only [add]
  rw [mul_low2 hA hB (by omega : u.length < j + j), hA u hlt, hB u hlt]
  simp [one, hu]

theorem inv_mem_lowerCentral_aux {j : ℕ} {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) : inv g ∈ gam p ι j := by
  refine ⟨inv_mem_freeProP_aux hg.1, fun u hu hlt => ?_⟩
  have h1 := const_of_F hg.1
  have hA := aug_low hg.2
  have e2 : mul (inv g) (add one (aug g)) = one := by
    rw [← ncSeries_eq_one_add_aug h1]; exact tr_inv_mul h1
  rw [tr_mul_add, tr_mul_one] at e2
  have e3 := congrFun e2 u
  simp only [add] at e3
  rw [mul_low_right hA _ hlt.le, hA u hlt, mul_zero, add_zero] at e3
  rw [e3]; simp [one, hu]

theorem conj_upto {j : ℕ} {b g : NoncommPadicPowerSeries p ι} (hb : b ∈ F p ι) (hg : g ∈ gam p ι j)
    {w : List ι} (hw : w.length ≤ j) : conj b g w = g w := by
  have hb1 := const_of_F hb
  have h1 := const_of_F hg.1
  have hA := aug_low hg.2
  have hD : ∀ v : List ι, v.length < j → mul (aug g) b v = 0 := fun v hv => by
    rw [mul_low_left hA b hv.le, hA v hv, zero_mul]
  have e : conj b g = add one (mul (inv b) (mul (aug g) b)) := by
    have e0 : conj b g = mul (inv b) (mul (add one (aug g)) b) := by
      rw [← ncSeries_eq_one_add_aug h1]; rfl
    rw [e0, tr_add_mul, tr_one_mul, tr_mul_add, tr_inv_mul hb1]
  rw [e]
  simp only [add]
  rw [mul_low_right hD _ hw, tr_inv_const hb1, one_mul, mul_low_left hA b hw, hb1,
    mul_one]
  conv_rhs => rw [ncSeries_eq_one_add_aug h1]
  rfl

theorem conj_mem_lowerCentral_aux {j : ℕ} {b g : NoncommPadicPowerSeries p ι} (hb : b ∈ F p ι) (hg : g ∈ gam p ι j) :
    conj b g ∈ gam p ι j :=
  ⟨mul_mem_freeProP_aux (inv_mem_freeProP_aux hb) (mul_mem_freeProP_aux hg.1 hb), fun u hu hlt => by
    rw [conj_upto hb hg hlt.le]; exact hg.2 u hu hlt⟩

theorem npow_low {j : ℕ} {A : NoncommPadicPowerSeries p ι} (hA : ∀ v : List ι, v.length < j → A v = 0)
    (n : ℕ) : ∀ v : List ι, v.length < j → npow A (n + 1) v = 0 := by
  intro v hv
  show mul (npow A n) A v = 0
  rw [mul_low_right hA _ hv.le, hA v hv, mul_zero]

theorem npow_two {j : ℕ} {A : NoncommPadicPowerSeries p ι} (hA : ∀ v : List ι, v.length < j → A v = 0)
    (hA0 : A [] = 0) (n : ℕ) {w : List ι} (hw : w.length ≤ j) : npow A (n + 2) w = 0 := by
  show mul (npow A (n + 1)) A w = 0
  rw [mul_low_left (npow_low hA n) A hw, hA0, mul_zero]

theorem padicIntPow_mem_lowerCentral_aux {j : ℕ} {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) (a : ℤ_[p]) :
    padicIntPow g a ∈ gam p ι j := by
  refine ⟨padicIntPow_mem_freeProP_aux hg.1 a, fun u hu hlt => ?_⟩
  have hA := aug_low hg.2
  simp only [padicIntPow]
  apply Finset.sum_eq_zero
  intro n _
  cases n with
  | zero => simp [npow, one, hu]
  | succ n => rw [npow_low hA n u hlt, mul_zero]

theorem homog_padicIntPow_aux {j : ℕ} (hj : 1 ≤ j) {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) (a : ℤ_[p]) :
    homog j (padicIntPow g a) = smul a (homog j g) := by
  funext w
  simp only [homog_apply, smul]
  split_ifs with hw
  · have hA := aug_low hg.2
    have hne := ne_nil_of_length_eq_of_one_le hj hw
    simp only [padicIntPow]
    rw [Finset.sum_eq_single 1]
    · rw [Ring.choose_one_right]
      show a * mul one (aug g) w = a * g w
      rw [tr_one_mul]; simp [aug, hne]
    · intro n _ hn
      rcases n with _ | _ | n
      · simp [npow, one, hne]
      · exact absurd rfl hn
      · rw [npow_two hA (by simp [aug]) n hw.le, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · simp

theorem homog_mul_eq_add_aux {j : ℕ} (hj : 1 ≤ j) {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j)
    (hh : h ∈ gam p ι j) : homog j (mul g h) = add (homog j g) (homog j h) := by
  have hA := aug_low hg.2
  have hB := aug_low hh.2
  funext w
  simp only [homog_apply, add]
  split_ifs with hw
  · have hne := ne_nil_of_length_eq_of_one_le hj hw
    rw [ncSeries_eq_one_add_aug (const_of_F hg.1), ncSeries_eq_one_add_aug (const_of_F hh.1), ncSeries_one_add_mul_one_add]
    simp only [add]
    rw [mul_low2 hA hB (by omega : w.length < j + j)]
    simp [one, aug, hne]
    try ring
  · simp

theorem homog_conj_eq_homog {j : ℕ} {b g : NoncommPadicPowerSeries p ι} (hb : b ∈ F p ι) (hg : g ∈ gam p ι j) :
    homog j (conj b g) = homog j g := by
  funext w
  simp only [homog_apply]
  split_ifs with hw
  · exact conj_upto hb hg hw.le
  · rfl

theorem mem_lowerCentral_succ_of_homog_eq_zero_aux {j : ℕ} {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j)
    (h0 : homog j g = fun _ => 0) : g ∈ gam p ι (j + 1) := by
  refine ⟨hg.1, fun u hu hlt => ?_⟩
  by_cases hlt' : u.length < j
  · exact hg.2 u hu hlt'
  · have := congrFun h0 u
    rw [homog_apply, if_pos (by omega)] at this
    exact this

theorem homog_eq_of {i : ℕ} (hi : 1 ≤ i) {g A : NoncommPadicPowerSeries p ι} (eg : g = add one A)
    {v : List ι} (hv : v.length = i) : homog i g v = A v := by
  rw [homog_apply, if_pos hv, eg]
  simp [add, one, ne_nil_of_length_eq_of_one_le hi hv]

theorem commutator_mem_lowerCentral_and_homog_aux {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι i)
    (hh : h ∈ gam p ι j) :
    mul (inv (mul h g)) (mul g h) ∈ gam p ι (i + j) ∧
      homog (i + j) (mul (inv (mul h g)) (mul g h)) = br (homog i g) (homog j h) := by
  have hg1 := const_of_F hg.1
  have hh1 := const_of_F hh.1
  have hF : mul (inv (mul h g)) (mul g h) ∈ F p ι :=
    mul_mem_freeProP_aux (inv_mem_freeProP_aux (mul_mem_freeProP_aux hh.1 hg.1)) (mul_mem_freeProP_aux hg.1 hh.1)
  have hP : (mul h g) [] = 1 := by rw [tr_mul_const, hg1, hh1, one_mul]
  obtain ⟨A, hA, eg⟩ : ∃ A : NoncommPadicPowerSeries p ι, (∀ v : List ι, v.length < i → A v = 0) ∧ g = add one A :=
    ⟨aug g, aug_low hg.2, ncSeries_eq_one_add_aug hg1⟩
  obtain ⟨B, hB, eh⟩ : ∃ B : NoncommPadicPowerSeries p ι, (∀ v : List ι, v.length < j → B v = 0) ∧ h = add one B :=
    ⟨aug h, aug_low hh.2, ncSeries_eq_one_add_aug hh1⟩
  obtain ⟨D, hDe⟩ : ∃ D : NoncommPadicPowerSeries p ι, D = add (mul A B) (neg (mul B A)) := ⟨_, rfl⟩
  have hJacquet_iwahoriAverage_of_dominant : ∀ v : List ι, v.length < i + j → D v = 0 := by
    intro v hv
    rw [hDe]; simp only [add, neg]
    rw [mul_low2 hA hB hv, mul_low2 hB hA (by omega)]; simp
  have eQ : mul g h = add (mul h g) D := by
    rw [eg, eh, ncSeries_one_add_mul_one_add, ncSeries_one_add_mul_one_add, hDe]
    funext w; simp only [add, neg]; ring
  have eC : mul (inv (mul h g)) (mul g h) = add one (mul (inv (mul h g)) D) := by
    rw [eQ, tr_mul_add, tr_inv_mul hP]
  have hval : ∀ w : List ι, w.length ≤ i + j →
      mul (inv (mul h g)) (mul g h) w = one w + D w := by
    intro w hw
    rw [eC]; simp only [add]
    rw [mul_low_right hJacquet_iwahoriAverage_of_dominant _ hw, tr_inv_const hP, one_mul]
  constructor
  · exact ⟨hF, fun u hu hlt => by rw [hval u hlt.le, hJacquet_iwahoriAverage_of_dominant u hlt]; simp [one, hu]⟩
  · funext w
    rw [homog_apply (i + j) (mul (inv (mul h g)) (mul g h)) w]
    simp only [br, add, neg]
    by_cases hw : w.length = i + j
    · rw [if_pos hw, hval w hw.le, hDe]
      simp only [add, neg]
      rw [ncSeries_mul_apply_eq_take_mul_drop hA hB hw, ncSeries_mul_apply_eq_take_mul_drop hB hA (by omega),
        ncSeries_mul_apply_eq_take_mul_drop (homog_low i g) (homog_low j h) hw,
        ncSeries_mul_apply_eq_take_mul_drop (homog_low j h) (homog_low i g) (by omega),
        homog_eq_of hi eg (by simp [List.length_take]; omega),
        homog_eq_of hj eh (by simp [List.length_drop]; omega),
        homog_eq_of hj eh (by simp [List.length_take]; omega),
        homog_eq_of hi eg (by simp [List.length_drop]; omega)]
      simp [one, ne_nil_of_length_eq_of_one_le (by omega : 1 ≤ i + j) hw]
    · rw [if_neg hw, mul_homog_ne _ _ hw, mul_homog_ne _ _ (by omega)]
      simp

end NoncommPadicPowerSeries

end

end TameKummerData
