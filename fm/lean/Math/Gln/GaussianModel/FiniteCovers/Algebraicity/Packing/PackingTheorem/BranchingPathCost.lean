import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.ExponentialIntegral
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Moments

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Real
variable {L ι : Type*} [Lattice L] [BoundedOrder L] [RankLattice L] {X Y Z : Flag L} {F : ι → Flag L} {r u u' θ b ℓ : ℝ}

theorem integrates_left (p : 0 < r) (a) : Integrates (fun s => if s ≤ a then exp (s / r) else 0) (r * exp (a / r)) := by
  refine Integrates.congr (f := (Iic a).indicator fun s => exp (r⁻¹ * s))
    ⟨(integrableOn_exp_mul_Iic (inv_pos.2 p) a).integrable_indicator measurableSet_Iic, rfl⟩ (by simp [indicator, inv_mul_eq_div]) ?_
  rw [integral_indicator measurableSet_Iic, integral_exp_mul_Iic (inv_pos.2 p)]; field_simp

theorem integrates_right (p : 0 < r) (a) : Integrates (fun s => if s ≤ a then 0 else exp (-s / r)) (r * exp (-a / r)) := by
  have n : -r⁻¹ < 0 := by simpa
  refine Integrates.congr (f := (Ioi a).indicator fun s => exp (-r⁻¹ * s))
    ⟨(integrableOn_exp_mul_Ioi n a).integrable_indicator measurableSet_Ioi, rfl⟩ (by simp [indicator, inv_mul_eq_div, neg_div, ← not_le]) ?_
  rw [integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi n]; field_simp

theorem moment_nonneg (p : 0 ≤ θ) (X Y : Flag L) : 0 ≤ moment θ X Y := mul_nonneg p (integral_nonneg fun _ => (exp_pos _).le)

theorem moment_shift (X Y : Flag L) (a b) : moment θ (X.shift a) (Y.shift b) = exp ((a - b) / θ) * moment θ X Y := by
  rw [moment, moment, shift, shift, integral_joint_comp _ _ _ _ _, mul_left_comm, ← integral_const_mul (exp _)]
  simp only [← exp_add]; congr! 4; ring

theorem moment_shift_left (X Y : Flag L) (a) : moment θ (X.shift a) Y = exp (a / θ) * moment θ X Y := by simpa using moment_shift X Y a 0
theorem moment_shift_right (X Y : Flag L) (a) : moment θ X (Y.shift a) = exp (-a / θ) * moment θ X Y := by simpa using moment_shift X Y 0 a

section
variable (p : 0 < θ) (x : Bdd X) (z : Bdd Z)
include p x z

theorem integrates_root : Integrates (fun s => exp (s / θ) * val (-θ⁻¹) X (Z s)) (moment θ Z X) := by
  refine (integrates_swap (P := joint X Z) (f := fun q => exp (-θ⁻¹ * q.1)) (k := fun q s => if s ≤ q.2 then exp (s / θ) else 0)
    (.ite (by measurability) (by fun_prop) (by fun_prop)) (by fun_prop) (fun _ _ => by positivity) (fun q => integrates_left p q.2)
    (x.joint z)).congr (fun s => ?_) ?_
  · rw [val_step, ← integral_const_mul, ← integral_indicator (by measurability)]
    simp [indicator, mul_comm]
  · rw [moment, integral_swap X Z, ← integral_const_mul]
    simp only [mul_left_comm _ θ, ← exp_add]; congr! 4; ring

theorem integrates_end : Integrates (fun s => exp (-s / θ) * (val θ⁻¹ X ⊤ - val θ⁻¹ X (Z s))) (moment θ X Z) := by
  refine (integrates_swap (P := joint X Z) (f := fun q => exp (θ⁻¹ * q.1)) (k := fun q s => if s ≤ q.2 then 0 else exp (-s / θ))
    (.ite (by measurability) (by fun_prop) (by fun_prop)) (by fun_prop) (fun _ _ => by positivity) (fun q => integrates_right p q.2)
    (x.joint z)).congr (fun s => ?_) ?_
  · rw [val_step, val_top, ← integral_fst X Z _, ← setIntegral_compl (by measurability) (x.joint z), ← integral_const_mul,
      ← integral_indicator (by measurability)]
    simp [indicator, mul_comm, -not_le]
  · rw [moment, ← integral_const_mul]
    simp only [mul_left_comm _ θ, ← exp_add]; ring_nf

theorem integrates_moment : Integrates (fun c => exp c * excess X Z (θ * c)) (moment θ X Z) := by
  have g : Integrates ((Ioi 0).indicator fun t => exp (-t) * t ^ (2 - 1 : ℝ)) 1 :=
    ⟨(GammaIntegral_convergent two_pos).integrable_indicator measurableSet_Ioi, by
      rw [integral_indicator measurableSet_Ioi, ← Gamma_eq_integral two_pos, Gamma_two]⟩
  have k (d) : Integrates (fun c => exp c * max (d - θ * c) 0) (θ * exp (d / θ)) := by
    obtain ⟨d, rfl⟩ : ∃ e, d = θ * e := ⟨d / θ, by field_simp⟩
    refine (Integrates.mul ⟨g.1.comp_sub_left d, (integral_sub_left_eq_self _ _ d).trans g.2⟩ (θ * exp d)).congr (fun c => ?_) (by simp [p.ne'])
    rcases le_or_gt d c with l | l
    · simp [l, p]
    · norm_num [l, l.le, p, exp_sub]; field_simp
  exact (integrates_swap (P := joint X Z) (f := fun _ => 1) (by fun_prop) (by fun_prop) (fun _ _ => by positivity) (fun q => k (q.1 - q.2))
    (x.joint z)).congr (by simp [integral_const_mul, excess]) (by simp [integral_const_mul, moment])

theorem moment_triangle (q : 0 < u) (y : Bdd Y) : moment (θ + u) X Z ≤ moment θ X Y + moment u Y Z :=
  (integrates_moment (add_pos p q) x z).le ((integrates_moment p x y).add (integrates_moment q y z)) fun c => by
    rw [← mul_add, add_mul]; gcongr; exact excess_triangle ..

theorem moment_mono (y : Bdd Y) (l : X ≤ Y) : moment θ X Z ≤ moment θ Y Z := (integrates_moment p x z).le (integrates_moment p y z) fun c =>
  mul_le_mul_of_nonneg_left ((integrates_excess ..).le (integrates_excess ..) fun _ => excess_mono₃ (l _) le_rfl) (exp_pos c).le

theorem moment_add [CompleteSpace L] (q : 0 < b) (y : Bdd Y) : moment (b * θ) (Y + b • X) (Y + b • Z) ≤ b * moment θ X Z :=
  (integrates_moment (mul_pos q p) (y.add (x.smul b)) (y.add (z.smul b))).le ((integrates_moment p x z).mul b) fun c => by
    have := excess_add_le Y (b • X) Y (b • Z) 0 (b * (θ * c))
    rw [excess_self _ le_rfl, excess_smul _ _ _ q.le, zero_add, ← mul_assoc] at this
    linear_combination exp c * this

end

def price (u : ℝ) (X : Flag L) (F : ι → Flag L) (K : Finset ι) (Z : Flag L) : ℝ := moment u Z X + ∑ x ∈ K, moment (1 - u) (F x) Z

theorem price_layerIntegral_shift (K c) : price u (X.shift c) (fun x => (F x).shift c) K (Z.shift c) = price u X F K Z := by simp [price, moment_shift]

def layer {T : Type*} [Top T] (u : ℝ) (α β : T → ℝ) (s : ℝ) (A : T) : ℝ := exp (s / u) * α A + exp (-s / (1 - u)) * (β ⊤ - β A)

variable (hu : u ∈ Ioo 0 1)
include hu

theorem price_exp_le_layerIntegral_zero [Fintype ι] [Nonempty ι] (one : rk (⊤ : L) = 1) (z : Bdd Z) :
    exp ((1 - u) * log (Fintype.card ι)) ≤ price u 0 (fun _ : ι => 0) .univ Z := by
  have u0 := hu.1
  have θ0 := sub_pos.2 hu.2
  rw [price, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nth_rw 2 [← exp_log (Nat.cast_pos.2 (Fintype.card_pos (α := ι)))]
  generalize log (Fintype.card ι) = ℓ
  rw [moment, moment, integral_swap Z 0]
  simp only [← integral_const_mul]
  rw [← integral_add (z.joint (Z := 0) (bdd_const 0)) (z.joint (Z := 0) (bdd_const 0))]
  refine le_of_eq_of_le (by simp [one]) (integral_mono (integrable_const (exp ((1 - u) * ℓ))) (z.joint (Z := 0) (bdd_const 0)) fun p => ?_)
  simp only [mul_left_comm (exp ℓ), ← exp_add]
  exact le_of_eq_of_le (by simp only [smul_eq_mul]; congr 1; field_simp; ring)
    (convexOn_exp.2 (mem_univ _) (mem_univ _) u0.le θ0.le (by ring))

variable (x : Bdd X) (f : ∀ i, Bdd (F i)) (z : Bdd Z)
include x f z

theorem price_integrates_layer (K) :
    Integrates (fun s => layer u (val (-u⁻¹) X) (fun A => ∑ i ∈ K, val (1 - u)⁻¹ (F i) A) s (Z s)) (price u X F K Z) :=
  ((integrates_root hu.1 x z).add (.sum K fun i => integrates_end (sub_pos.2 hu.2) (f i) z)).congr
    (fun _ => by rw [← Finset.mul_sum, Finset.sum_sub_distrib, layer]) rfl

theorem le_branchingPathValue_for_price {K μ} (h : ∀ s, μ ≤ val (-u⁻¹) X (Z s) + ∑ i ∈ K, (val (1 - u)⁻¹ (F i) ⊤ - val (1 - u)⁻¹ (F i) (Z s))) :
    μ ≤ price u X F K Z := by
  have θ0 := sub_pos.2 hu.2
  refine le_of_eq_of_le (by simp) ((((integrates_left hu.1 0).add (integrates_right θ0 0)).mul μ).le (price_integrates_layer hu x f z K) fun s => ?_)
  have a := val_nonneg (-u⁻¹) X (Z s)
  have b := Finset.sum_nonneg fun i (_ : i ∈ K) => sub_nonneg.2 ((f i).val_mono (1 - u)⁻¹ (le_top (a := Z s)))
  rw [layer, ← Finset.sum_sub_distrib, mul_comm]
  split_ifs with l
  · grw [add_zero, h s, mul_add]; gcongr _ + exp ?_ * _
    exact (div_nonpos_of_nonpos_of_nonneg l hu.1.le).trans (div_nonneg (by linarith) θ0.le)
  · grw [zero_add, h s, mul_add]; gcongr exp ?_ * _ + _
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) θ0.le).trans (div_nonneg (by linarith) hu.1.le)

variable [CompleteSpace L] [Fintype ι]

theorem price_layerIntegral_shift_le_exp_mul (hu' : u' ∈ Ioo u 1) {K : Finset ι} (few : K.card ≤ exp ℓ) :
    price u X F K ((flagInterpolation (u / u') X Z).shift (u * ((u' - u) * ℓ))) ≤ exp ((u' - u) * ℓ) * price u' X F .univ Z := by
  have u0 := hu.1
  have u1 := u0.trans hu'.1
  have d := sub_pos.2 hu'.1
  have θ := sub_pos.2 hu'.2
  have b0 := div_pos u0 u1
  have b1 := sub_pos.2 ((div_lt_one u1).2 hu'.1)
  have a := moment_add u1 z x b0 (x.smul (1 - u / u'))
  have b := moment_add u1 z x b1 (z.smul (u / u'))
  rw [← Flag.add_smul _ b1.le b0.le, sub_add_cancel, Flag.one_smul, div_mul_cancel₀ _ u1.ne', ← flagInterpolation] at a
  rw [← Flag.add_smul _ b0.le b1.le, add_sub_cancel, Flag.one_smul, add_comm, ← flagInterpolation, show (1 - u / u') * u' = u' - u by field_simp] at b
  have w : Bdd (flagInterpolation (u / u') X Z) := (x.smul _).add (z.smul _)
  have c := Finset.sum_le_sum fun i (_ : i ∈ K) =>
    moment_triangle θ (f i) (w.shift (u * ((u' - u) * ℓ))) d (z.shift (-((1 - u') * ((u' - u) * ℓ))))
  rw [moment_shift, sub_add_sub_cancel, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at c
  simp only [moment_shift_right _ Z, neg_neg, mul_div_cancel_left₀ _ θ.ne', ← Finset.mul_sum] at c
  have p := moment_nonneg d.le Z (flagInterpolation (u / u') X Z)
  grw [few, b, Finset.sum_le_univ_sum_of_nonneg (s := K) fun i => moment_nonneg θ.le (F i) Z] at c
  rw [← mul_assoc (exp ℓ), ← exp_add, show ℓ + (-((1 - u') * ((u' - u) * ℓ)) - u * ((u' - u) * ℓ)) / (u' - u) = (u' - u) * ℓ by
    field_simp; ring] at c
  rw [price, price, moment_shift_left, mul_div_cancel_left₀ _ u0.ne']
  linear_combination c + exp ((u' - u) * ℓ) * a

theorem price_layerIntegral_shift_le_exp_mul_moment [Nonempty ι] (le : ∀ i, F i ≤ Z) : price u X F .univ ((flagInterpolation u X Z).shift (u * ((1 - u) * log (Fintype.card ι)))) ≤
    exp ((1 - u) * log (Fintype.card ι)) * moment 1 Z X := by
  have u0 := hu.1
  have θ := sub_pos.2 hu.2
  have a := moment_add one_pos z x u0 (x.smul (1 - u))
  have b := moment_add one_pos z x θ (z.smul u)
  rw [← Flag.add_smul _ θ.le u0.le, sub_add_cancel, Flag.one_smul, mul_one, ← flagInterpolation] at a
  rw [← Flag.add_smul _ u0.le θ.le, add_sub_cancel, Flag.one_smul, add_comm, ← flagInterpolation, mul_one] at b
  have w : Bdd (flagInterpolation u X Z) := (x.smul _).add (z.smul _)
  have c := Finset.sum_le_card_nsmul .univ _ _ fun i _ => (moment_mono θ (f i) w z (le i)).trans b
  rw [nsmul_eq_mul, Finset.card_univ, ← exp_log (Nat.cast_pos.2 (Fintype.card_pos (α := ι)))] at c
  generalize log (Fintype.card ι) = ℓ at c ⊢
  simp only [price, moment_shift_left, moment_shift_right, ← Finset.mul_sum, mul_div_cancel_left₀ _ u0.ne']
  grw [a, c]
  rw [← mul_assoc _ (exp ℓ), ← exp_add, show -(u * ((1 - u) * ℓ)) / (1 - u) + ℓ = (1 - u) * ℓ by field_simp; ring]
  linarith

end FiniteCoverTheory.Pack
