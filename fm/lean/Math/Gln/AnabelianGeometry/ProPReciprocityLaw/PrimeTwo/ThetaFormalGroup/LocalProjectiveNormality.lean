import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.StoneVonNeumann
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.TropicalTheta

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Sections
open Matrix Family Reduction.Fock Tropical
open Family.Charts (integers)
open Forms.Siegel (e e_add)
open Forms.Siegel.Theta (e_eq_one_iff)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {k l n m : ℕ} {f h u v : RealCharacteristicFunction g}
  {a b c x : Fin (g + g) → ℚ}

variable (Ω k b) in
def thetaSpace : Submodule ℂ (RealCharacteristicFunction g) where
  carrier := {f | IsTheta Ω k b f}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' H K := ⟨add_mem H.1 K.1, fun n => by rw [map_add, H.2, K.2, smul_add]⟩
  smul_mem' c _ H := ⟨Submodule.smul_mem _ c H.1, fun n => by rw [LinearMap.map_smul, H.2, smul_comm]⟩

variable (ι Ω k b) in
def lattice : Submodule (integers ι) (RealCharacteristicFunction g) :=
  (thetaSpace Ω k b).restrictScalars _ ⊓ (integralFunctions ι g).toSubmodule

variable (ι x) in
def unitsAt : Submonoid (RealCharacteristicFunction g) where
  carrier := {f | ‖ι (f (toReal x))‖ = 1}
  one_mem' := by simp
  mul_mem' := by simp_all

theorem mem_unitsAt : f ∈ unitsAt ι x ↔ ‖ι (f (toReal x))‖ = 1 := .rfl

theorem weyl_mem_unitsAt {B} : weyl B (toReal a) f ∈ unitsAt ι x ↔ f ∈ unitsAt ι (x + a) := by
  rw [mem_unitsAt, norm_weyl, mem_unitsAt]

theorem mul_mem_lattice (hf : f ∈ lattice ι Ω k a) (hh : h ∈ lattice ι Ω l b) :
    f * h ∈ lattice ι Ω (k + l) (a + b) :=
  ⟨IsTheta.mul hf.1 hh.1, (integralFunctions ι g).mul_mem hf.2 hh.2⟩

theorem pow_mem_lattice (hf : f ∈ lattice ι Ω k a) (l : ℕ) : f ^ l ∈ lattice ι Ω (l * k) ((l : ℚ) • a) :=
  ⟨IsTheta.pow hf.1 l, (integralFunctions ι g).pow_mem hf.2 l⟩

theorem weyl_mem_lattice (hf : f ∈ lattice ι Ω k b) (a) :
    weyl (k • riemannForm ℚ g) (toReal a) f ∈ lattice ι Ω k (b + (k : ℚ) • a) :=
  ⟨IsTheta.translate hf.1 a, weyl_mem_integralFunctions hf.2 _ a⟩

theorem mem_lattice_of_eq (hf : f ∈ lattice ι Ω k a) (hk : k = l) (ha : a = b) : f ∈ lattice ι Ω l b :=
  hk ▸ ha ▸ hf

theorem mem_lattice_of_add (t : Fin (g + g) → ℤ) (hf : f ∈ lattice ι Ω k (a + Int.cast ∘ t)) :
    f ∈ lattice ι Ω k a :=
  ⟨⟨hf.1.1, fun n => by
    rw [hf.1.2, add_dotProduct, Rat.cast_add, e_add, riemannForm_intCast, Rat.cast_intCast,
      e_eq_one_iff.2 ⟨_, rfl⟩, mul_one]⟩, hf.2⟩

variable (ι Ω x u) in
def multiples : Submodule (integers ι) (RealCharacteristicFunction g) where
  carrier := {f | ∃ n : ℕ, ∃ P ∈ lattice ι Ω 16 0 ^ n, ∃ Q ∈ lattice ι Ω 16 0 ^ n,
    Q ∈ unitsAt ι x ∧ Q * f = P * u}
  zero_mem' := ⟨0, 0, zero_mem _, 1, Submodule.one_le.1 le_rfl, one_mem _, by simp⟩
  add_mem' := fun ⟨n, P, hP, Q, hQ, uQ, H⟩ ⟨n', P', hP', Q', hQ', uQ', H'⟩ =>
    ⟨n + n', P * Q' + Q * P', by
      rw [pow_add]; exact add_mem (Submodule.mul_mem_mul hP hQ') (Submodule.mul_mem_mul hQ hP'),
      Q * Q', by rw [pow_add]; exact Submodule.mul_mem_mul hQ hQ', mul_mem uQ uQ', by
      linear_combination Q' * H + Q * H'⟩
  smul_mem' := fun c _ ⟨n, P, hP, Q, hQ, uQ, H⟩ =>
    ⟨n, c • P, Submodule.smul_mem _ c hP, Q, hQ, uQ, by rw [mul_smul_comm, H, smul_mul_assoc]⟩

theorem multiples_trans (H : f ∈ multiples ι Ω u x) (K : u ∈ multiples ι Ω v x) : f ∈ multiples ι Ω v x := by
  obtain ⟨⟨n, P, hP, Q, hQ, uQ, H⟩, n', P', hP', Q', hQ', uQ', H'⟩ := And.intro H K
  refine ⟨n + n', P * P', ?_, Q * Q', ?_, mul_mem uQ uQ', by linear_combination Q' * H + P * H'⟩ <;>
    rw [pow_add] <;> apply Submodule.mul_mem_mul <;> assumption

theorem mul_mem_multiples (H : f ∈ multiples ι Ω u x) (v : RealCharacteristicFunction g) : f * v ∈ multiples ι Ω (u * v) x :=
  let ⟨n, P, hP, Q, hQ, uQ, H⟩ := H
  ⟨n, P, hP, Q, hQ, uQ, by linear_combination v * H⟩

theorem multiples_symm (H : v ∈ multiples ι Ω u x) (hu : u ∈ unitsAt ι x) (hv : v ∈ unitsAt ι x) :
    u ∈ multiples ι Ω v x :=
  let ⟨n, P, hP, Q, hQ, uQ, H⟩ := H
  ⟨n, Q, hQ, P, hP, by
    have := mul_mem uQ hv
    rw [H] at this
    simpa [mem_unitsAt, mem_unitsAt.1 hu] using this, H.symm⟩

theorem multiples_cancel (H : f * v ∈ multiples ι Ω (u * v) x) (dvd : v ∣ h) (hh : h ∈ lattice ι Ω 16 0 ^ l)
    (uh : h ∈ unitsAt ι x) : f ∈ multiples ι Ω u x := by
  obtain ⟨⟨n, P, hP, Q, hQ, uQ, H⟩, w, hw⟩ := And.intro H dvd
  refine ⟨n + l, P * h, ?_, Q * h, ?_, mul_mem uQ uh, by rw [hw]; linear_combination w * H⟩ <;>
    rw [pow_add] <;> apply Submodule.mul_mem_mul <;> assumption

variable (hΩ : IsPeriodMatrix Ω) (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω)
include hΩ good

theorem exists_normalised : ∃ Θ ∈ lattice ι Ω 1 0, Θ.Even ∧
    ∀ x, ∃ t : Fin (g + g) → ℤ, Θ ∈ unitsAt ι (x + (3⁻¹ : ℚ) • (Int.cast ∘ t)) := by
  have per := isPeriodic_thetaAbs (ι : ℂ →+* ℂ_[2]) Ω
  obtain ⟨t, ht⟩ := per.exists_eq_divisionMax 3 0
  generalize ((3 : ℕ)⁻¹ : ℚ) • (0 + Int.cast ∘ t : _ → ℚ) = z at ht
  have pos : 0 < ‖ι (theta Ω (toReal z))‖ :=
    (divisionMax_three_pos _ (mod_cast norm_natCast_of_odd (m := 3) (by decide)) hΩ 0).trans_eq ht.symm
  have le (y) : ‖ι (theta Ω (toReal y))‖ ≤ ‖ι (theta Ω (toReal z))‖ := (good 0 y).elim fun s hs =>
    hs.trans ((per.le_divisionMax_of_mul_eq 3 s (by simp)).trans ht.ge)
  refine ⟨(theta Ω (toReal z))⁻¹ • theta Ω, ⟨(thetaSpace Ω 1 0).smul_mem _ (isTheta_theta hΩ),
    mem_integralFunctions.2 fun y => ?_⟩, fun y => by simp [theta_neg], fun x => (good x z).imp fun s hs => ?_⟩
  · simpa [inv_mul_le_one₀ pos] using le y
  · rw [mem_unitsAt, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, (le _).antisymm hs, map_inv₀, norm_inv,
      inv_mul_cancel₀ pos.ne']

theorem exists_even_unit : ∃ u ∈ lattice ι Ω 2 0, u ∈ unitsAt ι 0 ∧ u.Even := by
  obtain ⟨Θ, hΘ, even, H⟩ := exists_normalised hΩ good
  obtain ⟨a, ha⟩ : ∃ a, Θ ∈ unitsAt ι a := (H 0).elim fun _ h => ⟨_, h⟩
  refine ⟨_, mem_lattice_of_eq (mul_mem_lattice (weyl_mem_lattice hΘ a) (weyl_mem_lattice hΘ (-a))) rfl
    (by simp), mul_mem (weyl_mem_unitsAt.2 (by simpa)) (weyl_mem_unitsAt.2 ?_), fun y => ?_⟩
  · simpa [mem_unitsAt, even _] using ha
  · simp only [Pi.mul_apply, weyl_apply, ← even (-y + _), phase, map_neg, mulVec_neg, dotProduct_neg,
      neg_dotProduct, neg_neg, neg_add]
    exact mul_comm _ _

variable (x) in
theorem exists_unit_two : ∃ b, ∃ u ∈ lattice ι Ω 2 b, u ∈ unitsAt ι x :=
  let ⟨_, h, unit, _⟩ := exists_even_unit hΩ good
  ⟨_, _, weyl_mem_lattice h (-x), weyl_mem_unitsAt.2 (by simpa)⟩

variable (x) in
theorem exists_unit (r : ℕ) (c) : ∃ u ∈ lattice ι Ω (3 + 2 * r) c, u ∈ unitsAt ι x := by
  obtain ⟨Θ, hΘ, -, H⟩ := exists_normalised hΩ good
  obtain ⟨b, v, hv, uv⟩ := exists_unit_two x hΩ good
  obtain ⟨t, ht⟩ := H (x + (3⁻¹ : ℚ) • (c - (r : ℚ) • b))
  rw [add_assoc] at ht
  exact ⟨_, mem_lattice_of_add t (mem_lattice_of_eq (mul_mem_lattice (pow_mem_lattice (weyl_mem_lattice hΘ
    ((3⁻¹ : ℚ) • (c - (r : ℚ) • b) + (3⁻¹ : ℚ) • (Int.cast ∘ t))) 3) (pow_mem_lattice hv r)) (by ring)
    (by module)), mul_mem (pow_mem (weyl_mem_unitsAt.2 ht) _) (pow_mem uv _)⟩

variable (x) in
theorem exists_unit_sixteen (c) : ∃ u ∈ lattice ι Ω 16 c, u ∈ unitsAt ι x :=
  let ⟨_, h, hu⟩ := exists_unit x hΩ good 0 c
  let ⟨_, k, hv⟩ := exists_unit x hΩ good 5 0
  ⟨_, mem_lattice_of_eq (mul_mem_lattice h k) rfl (add_zero c), mul_mem hu hv⟩

theorem exists_norm_le (hf : IsTheta Ω (2 * k) b f) (hm : Odd m) (le : 2 * k + 3 ≤ m ^ 2) (x) :
    ∃ t : Fin (g + g) → ℤ, ‖ι (f (toReal x))‖ ≤ ‖ι (f (toReal (((m : ℚ) ^ 2)⁻¹ • (Int.cast ∘ t))))‖ := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  obtain ⟨r, hr⟩ : ∃ r, 2 * k + (3 + 2 * r) = m ^ 2 := (hm.pow (n := 2)).elim fun s _ => ⟨s - k - 1, by omega⟩
  obtain ⟨u, hu, uu⟩ := exists_unit x hΩ good r (-b)
  obtain ⟨v, hv, uv⟩ := exists_unit 0 hΩ good (k + r) 0
  replace hv := mem_lattice_of_eq hv (l := m ^ 2) (by omega) rfl
  by_contra! H
  have pos := (norm_nonneg _).trans_lt (H 0)
  let R : Submodule (integers ι) (RealCharacteristicFunction g) :=
    { carrier := {f | ‖ι (f (toReal 0))‖ < 1}
      zero_mem' := by simp
      add_mem' h k := (congrArg _ (map_add ι _ _)).trans_lt
        ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k))
      smul_mem' c f h := show ‖ι (c * f _)‖ < 1 by
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt h }
  refine uv.not_lt (mem_of_translates_mem hΩ hm (F := (f (toReal x))⁻¹ • (f * u)) (v := x)
    ((thetaSpace Ω _ 0).smul_mem _ (hr ▸ add_neg_cancel b ▸ hf.mul hu.1)) ?_ hv.1 hv.2 R fun t =>
      (norm_weyl ι _ _ _ _).trans_lt ?_)
  · simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, map_mul, norm_mul, map_inv₀, norm_inv,
      mem_unitsAt.1 uu, mul_one, inv_mul_cancel₀ pos.ne']
  · simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, map_mul, norm_mul, map_inv₀, norm_inv, zero_add,
      inv_mul_lt_one₀ pos]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hu.2 _)).trans_lt (H t)

theorem mem_multiples_of_small (r : ℕ) (hk : 3 + 2 * r + k = 16) (hf : f ∈ lattice ι Ω k b)
    (hu : u ∈ lattice ι Ω k b) (uu : u ∈ unitsAt ι x) : f ∈ multiples ι Ω u x := by
  obtain ⟨v, hv, uv⟩ := exists_unit x hΩ good r (-b)
  refine ⟨1, v * f, ?_, v * u, ?_, mul_mem uv uu, mul_right_comm ..⟩ <;> rw [pow_one] <;>
    exact mem_lattice_of_eq (mul_mem_lattice hv ‹_›) hk (neg_add_cancel b)

theorem pow_mem_multiples (hf : f ∈ lattice ι Ω 1 a) (hv : v ∈ lattice ι Ω 2 b) (uv : v ∈ unitsAt ι x) (r : ℕ)
    (hu : u ∈ lattice ι Ω 3 ((3 + 2 * r : ℚ) • a - (r : ℚ) • b)) (uu : u ∈ unitsAt ι x) :
    f ^ (3 + 2 * r) ∈ multiples ι Ω (u * v ^ r) x := by
  induction r generalizing u with
  | zero =>
    simpa using mem_multiples_of_small hΩ good 5 rfl
      (mem_lattice_of_eq (pow_mem_lattice hf 3) rfl (by simp)) hu uu
  | succ r ih =>
    obtain ⟨w, hw, uw⟩ := exists_unit x hΩ good 0 ((3 + 2 * r : ℚ) • a - (r : ℚ) • b)
    rw [mul_add, ← add_assoc, pow_add f, pow_succ' v, ← mul_assoc]
    refine multiples_trans (mul_mem_multiples (ih hw uw) _) ?_
    rw [mul_right_comm w]
    refine mul_mem_multiples (mem_multiples_of_small (k := 5) hΩ good 4 rfl ?_ (mul_mem_lattice hu hv)
      (mul_mem uu uv)) _
    exact mem_lattice_of_eq (mul_mem_lattice hw (pow_mem_lattice hf 2)) rfl (by module)

theorem exists_lattice_le {r : ℕ} (hm : Odd m) (hr : 3 + 2 * r = m ^ 2) (x) :
    ∃ u ∈ unitsAt ι x, lattice ι Ω (m ^ 2) 0 ≤ multiples ι Ω u x := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  obtain ⟨Θ, hΘ, -, H⟩ := exists_normalised hΩ good
  obtain ⟨s, hs⟩ := H 0
  obtain ⟨b, v, hv, uv⟩ := exists_unit_two x hΩ good
  obtain ⟨u, hu, uu⟩ := exists_unit x hΩ good 0 (-((r : ℚ) • b))
  refine ⟨u * v ^ r, mul_mem uu (pow_mem uv r), fun G hG => mem_of_translates_mem hΩ hm
    (mem_lattice_of_eq (pow_mem_lattice hΘ (m ^ 2)) (mul_one _) (smul_zero _)).1 (pow_mem hs (m ^ 2))
    hG.1 hG.2 _ fun t => ?_⟩
  rw [weyl_pow, ← hr, ← one_smul ℕ (riemannForm ℚ g)]
  refine pow_mem_multiples hΩ good (weyl_mem_lattice hΘ _) hv uv r
    (mem_lattice_of_add (-t) (mem_lattice_of_eq hu rfl ?_)) uu
  rw [show (3 + 2 * r : ℚ) = m ^ 2 from mod_cast hr]
  ext
  simp [NeZero.ne]
  ring

theorem mem_multiples (hf : f ∈ lattice ι Ω (2 * k) c) (hu : u ∈ lattice ι Ω (2 * k) c)
    (uu : u ∈ unitsAt ι x) : f ∈ multiples ι Ω u x := by
  let r := 2 * k ^ 2 + 5 * k + 3
  obtain ⟨z, uz, H⟩ := exists_lattice_le (m := 2 * k + 3) (r := k + r) hΩ good ⟨k + 1, by ring⟩ (by ring) x
  obtain ⟨b, v, hv, uv⟩ := exists_unit_two x hΩ good
  obtain ⟨w, hw, uw⟩ := exists_unit x hΩ good 0 (-c - (r : ℚ) • b)
  obtain ⟨y, hy, uy⟩ := exists_unit x hΩ good 4 (c + (r : ℚ) • b - b)
  have pad {f} (hf : f ∈ lattice ι Ω (2 * k) c) : f * (w * v ^ r) ∈ multiples ι Ω z x :=
    H (mem_lattice_of_eq (mul_mem_lattice hf (mul_mem_lattice hw (pow_mem_lattice hv r))) (by ring) (by abel))
  exact multiples_cancel (multiples_trans (pad hf) (multiples_symm (pad hu) uz
    (mul_mem uu (mul_mem uw (pow_mem uv r))))) (h := (w * v * y) ^ (r + 1)) ⟨(w * y) ^ r * v * y, by ring⟩
    (Submodule.pow_mem_pow _ (mem_lattice_of_eq (mul_mem_lattice (mul_mem_lattice hw hv) hy) rfl (by abel)) _)
    (pow_mem (mul_mem (mul_mem uw uv) uy) _)

theorem exists_mul_mem_pow (hf : f ∈ lattice ι Ω (k * 16) 0) (x) :
    ∃ n : ℕ, ∃ Q ∈ lattice ι Ω 16 0 ^ n, Q ∈ unitsAt ι x ∧ Q * f ∈ lattice ι Ω 16 0 ^ (n + k) := by
  obtain ⟨u, hu, uu⟩ := exists_unit_sixteen x hΩ good 0
  obtain ⟨n, P, hP, Q, hQ, uQ, H⟩ := mem_multiples (k := 8 * k) hΩ good (mem_lattice_of_eq hf (by ring) rfl)
    (mem_lattice_of_eq (pow_mem_lattice hu k) (by ring) (smul_zero _)) (pow_mem uu k)
  exact ⟨n, Q, hQ, uQ, by rw [H, pow_add]; exact Submodule.mul_mem_mul hP (Submodule.pow_mem_pow _ hu k)⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Sections
