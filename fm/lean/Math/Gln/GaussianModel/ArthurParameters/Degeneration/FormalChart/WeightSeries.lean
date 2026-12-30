import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.JetRing
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.SectionWeights

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function Filter HahnSeries

section
variable {R S : Type} [CommRing R] [CommRing S] {x y : LaurentSeries R} {m n : ℤ}

def above (n : ℤ) : AddSubgroup (LaurentSeries R) where
  carrier := {x | ∀ j < n, x.coeff j = 0}
  zero_mem' _ _ := rfl
  add_mem' a b j h := by simp [a j h, b j h]
  neg_mem' a j h := by simp [a j h]

theorem above_mono (h : x ∈ above n) (l : m ≤ n) : x ∈ above m := fun j p => h j (p.trans_le l)

theorem single_above (n : ℤ) (r : R) : single n r ∈ above n := fun _ h => coeff_single_of_ne h.ne

theorem above_succ (h : x ∈ above n) (z : x.coeff n = 0) : x ∈ above (n + 1) := fun j l => (Int.le_of_lt_add_one l).eq_or_lt.elim (· ▸ z) (h j)

theorem coeff_mul_mem {σ : Type} [SetLike σ R] [AddSubmonoidClass σ R] {P : σ} (h : ∀ i j, i + j = n → x.coeff i * y.coeff j ∈ P) : (x * y).coeff n ∈ P := by
  rw [coeff_mul]
  exact sum_mem fun p m => h _ _ (by simp at m; exact m.2.2)

theorem above_mul (p : x ∈ above m) (q : y ∈ above n) : x * y ∈ above (m + n) := fun _ l => coeff_mul_mem (P := (⊥ : Ideal R)) fun i j e => by
  obtain h | h : i < m ∨ j < n := by omega
  exacts [by simp [p i h], by simp [q j h]]

theorem coeff_mul_above (p : x ∈ above m) (q : y ∈ above n) : (x * y).coeff (m + n) = x.coeff m * y.coeff n := by
  have := above_mul (above_succ (sub_mem p (single_above m (x.coeff m))) (by simp)) q (m + n) (by omega)
  simpa [sub_mul, sub_eq_zero, coeff_single_mul] using this

theorem above_pow (p : x ∈ above m) : ∀ j : ℕ, x ^ j ∈ above (j * m) ∧ (x ^ j).coeff (j * m) = x.coeff m ^ j
  | 0 => by simpa using single_above 0 (1 : R)
  | j + 1 => by simpa [add_mul, pow_succ, coeff_mul_above (above_pow p j).1 p, (above_pow p j).2] using above_mul (above_pow p j).1 p

def mapSeries (f : R →+* S) : LaurentSeries R →+* LaurentSeries S :=
  .mk' ⟨⟨fun x => x.map f, HahnSeries.map_one f.toMonoidWithZeroHom⟩, fun _ _ => HahnSeries.map_mul f.toNonUnitalRingHom⟩ fun _ _ => HahnSeries.map_add f.toAddMonoidHom

@[simp] theorem coeff_mapSeries (f : R →+* S) : (mapSeries f x).coeff n = f (x.coeff n) := rfl
end

namespace Cone
open Jet
variable {k : Type} [Field k] (T : Cone k)

abbrev Formal : Type := Germs T.core
abbrev formalDegree : T.B.G → Submodule k T.Formal := Germs.deg T.core

theorem exists_germ : ∃ ψ : T.Sec →ₐ[k] T.Formal, (∀ a, ψ (T.toSec a) = algebraMap _ _ a) ∧ ∀ {d u}, u ∈ T.sec d → ψ u ∈ T.formalDegree d.1 :=
  exists_sections T.θ (IsScalarTower.toAlgHom k T.B.A T.Formal) (.fst T.B.G ℤ) (fun h => algebraMap_mem (T.part_le _ h)) fun x hx =>
    ⟨_, (Pt.of x (unitForm_notMem hx)).off, fun b n h => ⟨1, T.forget.form b, (zero_add _).symm, mt (T.forget.mem_pt b.mem).2 h,
      by rw [Form.val_one, map_one, one_mul]; exact tr_algebraMap _⟩⟩

@[irreducible] def germ : T.Sec →ₐ[k] T.Formal := T.exists_germ.choose

variable {T} {γ δ : T.B.G} {d : T.B.G × ℤ} {u : T.Sec} {F G : T.Formal} {a : T.B.A} {n : ℕ} {w : ℤ}

@[simp] theorem germ_toSec (a : T.B.A) : T.germ (T.toSec a) = algebraMap _ _ a := by rw [germ]; exact T.exists_germ.choose_spec.1 a
theorem germ_mem (h : u ∈ T.sec (γ, w)) : T.germ u ∈ T.formalDegree γ := by rw [germ]; exact (T.exists_germ.choose_spec.2 h :)

set_option quotPrecheck false in
local notation "𝔦" => algebraMap T.Sec (FractionRing T.Sec)

variable (T) in
theorem exists_orbit : ∃ ψ : T.Formal →+* LaurentSeries (FractionRing T.Sec), (∀ {d u}, u ∈ T.sec d → ψ (T.germ u) = single (d.2 - T.low d.1) (𝔦 u)) ∧
    ∀ {n F}, tr T.core n F = 0 → ψ F ∈ above (T.unit * n) := by
  have le {d a} (h : a ∈ T.part d) (n : a ≠ 0) := low_le (toSec_mem h) (toSec_ne n)
  obtain ⟨φ, hφ⟩ := exists_scale T.part (PowerSeries.C.comp ((𝔦).comp T.toSec.toRingHom)) (fun d => PowerSeries.X ^ (d.2 - T.low d.1).toNat) (by simp)
    fun d e a ha b hb p q => by
      have := le ha p; have := le hb q
      rw [← _root_.pow_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add, map_add]; omega
  have unit (s : T.B.Form) (n : s.val ∉ T.origin.base.ideal) : IsUnit (φ s.val) := by
    obtain ⟨b, m, e⟩ : ∃ b, s.val - b ∈ T.origin.base.ideal ∧ (φ s.val).constantCoeff = 𝔦 (T.toSec b) := by
      refine deg_induction s.mem (fun j a h => ?_) fun _ _ ⟨a, p, e⟩ ⟨b, q, f⟩ => ⟨a + b, add_sub_add_comm _ _ a b ▸ add_mem p q, by simp [e, f]⟩
      by_cases z : a = 0; · exact ⟨0, by simp [z]⟩
      obtain e | l := (le h z).eq_or_lt
      · exact ⟨a, by simp [hφ h, show T.low s.deg = j from e]⟩
      · exact ⟨0, by simpa using mt (eq_low h) l.ne', by simp [hφ h, show T.low s.deg < j from l]⟩
    simpa [PowerSeries.isUnit_iff_constantCoeff, e] using toSec_ne (a := b) fun z => n (by simpa [z] using m)
  obtain ⟨ψ, base, jet⟩ := exists_arc (I := T.core) φ _ unit (.span {PowerSeries.X}) T.unit_pos <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun l => by
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hφ (T.π_part l)]
    exact (pow_dvd_pow _ (by simpa [low_unitForm] using T.unit_le_wt l)).mul_right _
  have key {d a} (h : a ∈ T.part d) : ofPowerSeries ℤ _ (φ a) = single (d.2 - T.low d.1) (𝔦 (T.toSec a)) := by
    by_cases z : a = 0; · simp [z]
    simp [hφ h, le h z]
  refine ⟨(ofPowerSeries ℤ _).comp ψ, fun {d u} h => ?_, fun {n F} z j l => ?_⟩
  · obtain ⟨e, s, hs, n, a, ha, q⟩ := T.origin.exists_den h
    have := congrArg (fun u => ofPowerSeries ℤ _ (ψ (T.germ u))) q
    simp only [map_mul, germ_toSec, base, key hs, key ha] at this
    refine mul_left_cancel₀ (single_ne_zero (by simpa using toSec_ne (ne_zero_of_notMem n))) (this.trans ?_)
    simp [← q, add_sub_add_comm]
  · have := jet n F z
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at this
    rw [RingHom.comp_apply, PowerSeries.coeff_coe, ite_eq_left_iff]
    exact fun _ => this _ (by rw [← Nat.cast_mul] at l; omega)

variable (T) in
@[irreducible] def orbit : T.Formal →+* LaurentSeries (FractionRing T.Sec) := T.exists_orbit.choose

theorem orbit_germ (h : u ∈ T.sec d) : T.orbit (T.germ u) = single (d.2 - T.low d.1) (𝔦 u) := by rw [orbit]; exact T.exists_orbit.choose_spec.1 h
theorem orbit_above (h : tr T.core n F = 0) : T.orbit F ∈ above (T.unit * n) := by rw [orbit]; exact T.exists_orbit.choose_spec.2 h

inductive Poly (T : Cone k) (γ : T.B.G) : ℤ → T.Sec → Prop
  | base {w : ℤ} {a : T.B.A} : a ∈ T.part (γ, w) → Poly T γ w (T.toSec a)
  | add {w : ℤ} {u v : T.Sec} : Poly T γ w u → Poly T γ w v → Poly T γ w (u + v)
  | mul {w : ℤ} {u : T.Sec} (l : T.ι) : Poly T γ (w - T.wt l) u → Poly T γ w (T.coord l * u)

theorem Poly.zero : T.Poly γ w 0 := map_zero T.toSec ▸ .base (zero_mem _)

theorem Poly.mem (h : T.Poly γ w u) : u ∈ T.sec (γ, w) := by
  induction h with
  | base h => exact toSec_mem h
  | add _ _ a b => exact add_mem a b
  | mul l _ a => exact mul_mem_deg_of_add_eq (coord_mem l) a (by simp)

theorem tr_coord (l : T.ι) : tr T.core 1 (T.germ (T.coord l)) = 0 :=
  ((T.isUnit_unitForm.map T.germ).map (tr T.core 1)).mul_right_eq_zero.1 <| by
    rw [← map_mul, ← map_mul, mul_coord, germ_toSec, tr_algebraMap]
    exact of_mem ((pow_one T.core).ge (Ideal.subset_span ⟨l, rfl⟩))

variable (T) in
theorem eventually_poly (γ : T.B.G) (n : ℕ) : ∀ᶠ w in atTop, ∀ u, T.Poly γ w u → tr T.core n (T.germ u) = 0 := by
  have (a) (h : a ∈ T.B.deg γ) : ∀ᶠ w in atTop, GradedAlgebra.proj T.part (γ, w) a = 0 :=
    deg_induction h (fun j a h => (eventually_gt_atTop j).mono fun w l => DirectSum.decompose_of_mem_ne _ h (by simp [l.ne]))
      fun _ _ a b => (a.and b).mono fun _ h => by rw [map_add, h.1, h.2, add_zero]
  obtain ⟨t, e⟩ := T.B.fg_deg γ
  induction n with
  | zero => exact .of_forall fun _ u _ => by simpa using congrArg (tr T.core 0 (T.germ u) * ·) (of_mem (I := T.core) (n := 0) (a := 1) (by simp))
  | succ n ih =>
    filter_upwards [(eventually_all_finset t).2 fun a h => this a (e ▸ Submodule.subset_span h),
      eventually_all.2 fun l => (tendsto_atTop_add_const_right _ (-T.wt l : ℤ) tendsto_id).eventually ih] with w p q u h
    induction h with
    | @base w a h =>
      have z := (e.ge.trans (Submodule.span_le (p := (GradedAlgebra.proj T.part (γ, w)).ker) |>.2 p)) (T.part_le _ h)
      simp [(DirectSum.decompose_of_mem_same _ h).symm.trans z]
    | add _ _ a b => simp [a p q, b p q]
    | mul l h => rw [mul_comm, map_mul]; exact tr_mul (q l _ h) (tr_coord l)

variable (T) in
def Large (γ : T.B.G) : Prop :=
  ∀ F ∈ T.formalDegree γ, ∀ n, ∃ c : ℤ →₀ T.Sec, (∀ w, T.Poly γ w (c w)) ∧ tr T.core n F = tr T.core n (T.germ (c.sum fun _ u => u))

theorem exists_large (γ : T.B.G) : ∃ δ, T.B.Generated δ ∧ T.Large (δ + γ) := by
  obtain ⟨h, hh⟩ := T.B.exists_ample
  let s (o : Option T.ι) : T.B.Form := ⟨T.unitForm.deg, o.elim T.unitForm.val T.π, by rcases o with _ | l; exacts [T.unitForm.mem, (T.part_le _ (T.π_part l) :)]⟩
  have free (x : T.B.Point) : ∃ o, (s o).val ∉ x.ideal := Option.exists.2 (imp_iff_not_or.1 (T.proper x))
  have gen : T.B.Generated T.unitForm.deg := fun x => (free x).elim fun o h => ⟨_, (s o).mem, h⟩
  obtain ⟨m, a, p, q⟩ := (hh.generated.and ((Power.good_pow (J := T.core) (b := 1) hh gen .zero (fun l => by simpa using T.part_le _ (T.π_part l)) rfl γ).and
    (Power.good_pow (s := fun o => (s o).val) (b := 1) hh gen .zero (fun o => by simpa using (s o).mem) rfl γ))).exists
  refine ⟨_, a, fun F hF n => ?_⟩
  have key (n : ℕ) : ∀ w, ∀ a ∈ T.part (n • T.unitForm.deg + (m • h + γ), w), ∃ u, T.Poly (m • h + γ) (w - n * T.θ.deg.2) u ∧ T.toSec T.unitForm.val ^ n * u = T.toSec a := by
    induction n with
    | zero => exact fun w a h => ⟨T.toSec a, .base (by simpa using h), by simp⟩
    | succ n ih =>
      intro w a ha
      have := Power.mem_of_near (q 1 (n + 1) 0 (by simp)) (mem_deg_of_eq (T.part_le _ ha) (by dsimp only; module)) fun x => (free x).elim fun o h =>
        ⟨_, h, by rw [pow_one]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨o, rfl⟩)⟩
      rw [pow_one] at this
      obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
      rw [← show GradedAlgebra.proj T.part _ a = a from DirectSum.decompose_of_mem_same _ ha, ← e, map_sum]
      refine Finset.sum_induction _ (fun a => ∃ u, T.Poly _ _ u ∧ _ * u = T.toSec a) (fun _ _ ⟨u, p, e⟩ ⟨v, q, f⟩ => ⟨_, p.add q, by simp [mul_add, e, f]⟩)
        ⟨0, .zero, by simp⟩ fun o _ => ?_
      have split {j b} (hb : b ∈ T.part (T.unitForm.deg, j)) : ∃ a ∈ T.part (n • T.unitForm.deg + (m • h + γ), w - j),
          GradedAlgebra.proj T.part ((n + 1) • T.unitForm.deg + (m • h + γ), w) (c o * b) = a * b := by
        rw [show ((n + 1) • T.unitForm.deg + (m • h + γ), w) = (n • T.unitForm.deg + (m • h + γ), w - j) + (T.unitForm.deg, j) by ext <;> dsimp <;> module]
        exact ⟨_, SetLike.coe_mem _, DirectSum.coe_decompose_mul_add_of_right_mem T.part hb⟩
      cases o with
      | none =>
        obtain ⟨a, ha, e⟩ := split (b := (s none).val) T.unitForm_mem
        obtain ⟨u, p, f⟩ := ih _ a ha
        exact ⟨u, by convert p using 1; push_cast; ring, by rw [e, map_mul, ← f]; dsimp [s]; ring⟩
      | some l =>
        obtain ⟨a, ha, e⟩ := split (b := (s (some l)).val) (T.π_part l)
        obtain ⟨u, p, f⟩ := ih _ a ha
        exact ⟨_, .mul (u := u) l (by convert p using 1; push_cast; ring), by rw [e, map_mul, ← f]; dsimp [s]; rw [← mul_coord]; ring⟩
  obtain ⟨b, hb, e⟩ := Jet.exists_form (n := n) (mul_mem_deg_of_add_eq (deg := T.formalDegree) (algebraMap_mem (T.B.pow_mem T.unitForm.mem n)) hF rfl)
    (by convert p n n 0 (by simp) using 1; module)
  obtain ⟨c, hc, f⟩ : ∃ c : ℤ →₀ T.Sec, (∀ w, T.Poly (m • h + γ) w (c w)) ∧ T.toSec T.unitForm.val ^ n * c.sum (fun _ u => u) = T.toSec b := by
    refine deg_induction hb (fun w a ha => ?_) fun _ _ ⟨u, p, e⟩ ⟨v, q, f⟩ => ⟨u + v, fun w => (p w).add (q w), by simp [Finsupp.sum_add_index', mul_add, e, f]⟩
    obtain ⟨u, p, e⟩ := key n w a ha
    exact ⟨.single (w - n * T.θ.deg.2) u, fun j => by rw [Finsupp.single_apply]; split_ifs with h; exacts [h ▸ p, .zero], by simpa⟩
  refine ⟨c, hc, (((T.isUnit_unitForm.pow n).map T.germ).map (tr T.core n)).mul_left_cancel ?_⟩
  rw [← map_mul, ← map_mul, ← map_mul, f]
  simpa using e

theorem Large.coeff (L : T.Large γ) (h : F ∈ T.formalDegree γ) (N : ℤ) (n : ℕ) : ∃ c : ℤ →₀ T.Sec, (∀ w, T.Poly γ w (c w)) ∧
    tr T.core n F = tr T.core n (T.germ (c.sum fun _ u => u)) ∧ ∀ w ≤ N, (T.orbit F).coeff (w - T.low γ) = 𝔦 (c w) := by
  obtain ⟨c, p, e⟩ := L F h (n + (N + 1 - T.low γ).toNat)
  refine ⟨c, p, tr_mono e le_self_add, fun w l => ?_⟩
  have := orbit_above ((map_sub ..).trans (sub_eq_zero.2 e)) (w - T.low γ)
    (lt_of_lt_of_le (by omega) (le_mul_of_one_le_left (by omega) (by exact_mod_cast T.unit_pos)))
  rw [map_sub, coeff_sub, sub_eq_zero] at this
  simp +contextual [this, Finsupp.sum, orbit_germ (p _).mem, coeff_single]

theorem coeff_orbit_mul (h : a ∈ T.part (δ, w)) (j : ℤ) :
    (T.orbit (algebraMap _ _ a * F)).coeff (w + j - T.low (δ + γ)) = 𝔦 (T.toSec a) * (T.orbit F).coeff (j - T.low γ) := by
  rw [map_mul, ← germ_toSec, orbit_germ (toSec_mem h), coeff_single_mul, map_add]; congr 2; ring

theorem Large.mul (L : T.Large (δ + γ)) (hF : F ∈ T.formalDegree γ) (h : a ∈ T.part (δ, w)) (j : ℤ) :
    ∃ u, T.Poly (δ + γ) (w + j) u ∧ 𝔦 u = 𝔦 (T.toSec a) * (T.orbit F).coeff (j - T.low γ) := by
  obtain ⟨c, p, -, e⟩ := L.coeff (mul_mem_deg_of_add_eq (deg := T.formalDegree) (algebraMap_mem (T.part_le _ h)) hF) (w + j) 0
  exact ⟨c (w + j), p _, by rw [← e _ le_rfl, coeff_orbit_mul h]⟩

theorem exists_coeff (h : F ∈ T.formalDegree γ) (j : ℤ) : ∃ u ∈ T.sec (γ, j), 𝔦 u = (T.orbit F).coeff (j - T.low γ) := by
  obtain ⟨δ, gen, L⟩ := exists_large γ
  obtain ⟨w, a, ha, n⟩ := exists_weight (gen T.B.generic)
  replace n := ne_zero_of_notMem n
  obtain ⟨u, p, e⟩ := L.mul h ha j
  obtain ⟨v, rfl⟩ : T.toSec a ∣ u := Sat.dvd_of_local (θ := T.θ) ha n fun x _ => by
    obtain ⟨w, b, hb, n⟩ := exists_weight (gen (T.point x))
    obtain ⟨v, -, f⟩ := L.mul h hb j
    exact ⟨⟨_, b, hb⟩, n, v, show T.toSec b * u = T.toSec a * v from IsFractionRing.injective T.Sec (FractionRing T.Sec) (by rw [map_mul, map_mul, e, f]; ring)⟩
  exact ⟨v, sec_of_mul (toSec_mem ha) (toSec_ne n) p.mem, by simpa [toSec_ne n] using e⟩

open Classical in
variable (T) in
@[irreducible] def expand (γ : T.B.G) (F : T.Formal) : LaurentSeries T.Sec :=
  (single (T.low γ) 1 * T.orbit F).map (⟨invFun (𝔦), by simpa using leftInverse_invFun (IsFractionRing.injective T.Sec (FractionRing T.Sec)) 0⟩ : ZeroHom _ T.Sec)

theorem expand_spec (h : F ∈ T.formalDegree γ) (j : ℤ) : (T.expand γ F).coeff j ∈ T.sec (γ, j) ∧ 𝔦 ((T.expand γ F).coeff j) = (T.orbit F).coeff (j - T.low γ) := by
  obtain ⟨u, m, e⟩ := exists_coeff h j
  simpa [expand, coeff_single_mul, ← e, leftInverse_invFun (IsFractionRing.injective T.Sec (FractionRing T.Sec)) u]

theorem map_expand (h : F ∈ T.formalDegree γ) : mapSeries (𝔦) (T.expand γ F) = single (T.low γ) 1 * T.orbit F := by
  ext j; simp [(expand_spec h j).2, coeff_single_mul]

theorem mapSeries_injective : Injective (mapSeries (𝔦)) := fun _ _ e => by ext j; simpa using congrArg (·.coeff j) e

theorem expand_add (p : F ∈ T.formalDegree γ) (q : G ∈ T.formalDegree γ) : T.expand γ (F + G) = T.expand γ F + T.expand γ G :=
  mapSeries_injective (by simp [map_expand p, map_expand q, map_expand (add_mem p q), mul_add])

theorem expand_sub (p : F ∈ T.formalDegree γ) (q : G ∈ T.formalDegree γ) : T.expand γ (F - G) = T.expand γ F - T.expand γ G := by
  rw [eq_sub_iff_add_eq, ← expand_add (sub_mem p q) q, sub_add_cancel]

theorem expand_mul (p : F ∈ T.formalDegree γ) (q : G ∈ T.formalDegree δ) : T.expand (γ + δ) (F * G) = T.expand γ F * T.expand δ G :=
  mapSeries_injective (by rw [map_mul, map_expand p, map_expand q, map_expand (SetLike.mul_mem_graded p q), mul_mul_mul_comm]; simp)

theorem expand_germ (h : u ∈ T.sec (γ, w)) : T.expand γ (T.germ u) = single w u :=
  mapSeries_injective (by rw [map_expand (germ_mem h), orbit_germ h]; ext; simp [coeff_single, apply_ite (𝔦)])

theorem expand_above (h : F ∈ T.formalDegree γ) (z : tr T.core n F = 0) : T.expand γ F ∈ above (T.low γ + T.unit * n) := fun j l => by
  simpa using (expand_spec h j).2.trans (orbit_above z _ (by omega))

variable (T) in
theorem exists_depth (γ : T.B.G) (n : ℕ) : ∃ N, ∀ F ∈ T.formalDegree γ, T.expand γ F ∈ above N → tr T.core n F = 0 := by
  obtain ⟨δ, gen, L⟩ := exists_large γ
  obtain ⟨W, hW⟩ := eventually_atTop.1 (T.eventually_poly (δ + γ) n)
  refine ⟨W - T.low δ, fun F h z => eq_of_local fun x _ => ?_⟩
  obtain ⟨w, a, ha, m⟩ := exists_weight (gen x)
  obtain ⟨c, p, e, q⟩ := L.coeff (mul_mem_deg_of_add_eq (deg := T.formalDegree) (algebraMap_mem (T.part_le _ ha)) h) W n
  refine ⟨⟨δ, a, T.part_le _ ha⟩, m, ?_⟩
  rw [mul_zero, ← tr_algebraMap, ← map_mul, e, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => (le_or_gt W j).elim (hW j · _ (p j)) fun l => ?_
  have : T.low δ ≤ w := low_le (toSec_mem ha) (toSec_ne (ne_zero_of_notMem m))
  have := coeff_orbit_mul (F := F) (γ := γ) ha (j - w)
  rw [← (expand_spec h _).2, z _ (by omega), add_sub_cancel, q j l.le] at this
  simp [show c j = 0 by simpa using this]

theorem exists_generators (h : F ∈ T.formalDegree γ) : ∃ Q : Finset ℤ, ∀ S : Submodule k T.Sec, (∀ l, ∀ u ∈ S, T.coord l * u ∈ S) →
    (∀ j ∈ Q, (T.expand γ F).coeff j ∈ S) → ∀ j, (T.expand γ F).coeff j ∈ S := by
  classical
  obtain ⟨δ, gen, L⟩ := exists_large γ
  obtain ⟨w, a, ha, n⟩ := exists_weight (gen T.B.generic)
  let P := Algebra.adjoin k (.range T.coord)
  have : IsNoetherianRing P := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  let M := Submodule.span P ((T.B.deg (δ + γ)).map T.toSec.toLinearMap : Set T.Sec)
  have mem {w u} (p : T.Poly (δ + γ) w u) : u ∈ M := by
    induction p with
    | base h => exact Submodule.subset_span ⟨_, T.part_le _ h, rfl⟩
    | add _ _ a b => exact add_mem a b
    | mul l _ a => exact M.smul_mem ⟨_, Algebra.subset_adjoin ⟨l, rfl⟩⟩ a
  have : (Submodule.span P (.range (T.expand γ F).coeff)).FG := by
    refine Submodule.fg_of_fg_map_injective (LinearMap.mulLeft P (T.toSec a)) (mul_right_injective₀ (toSec_ne (ne_zero_of_notMem n)))
      (Submodule.FG.of_le (T := M) ((T.B.fg_deg _).map _).span ((Submodule.map_span_le ..).2 (Set.forall_mem_range.2 fun j => ?_)))
    obtain ⟨u, p, e⟩ := L.mul h ha j
    rw [← (expand_spec h j).2, ← map_mul] at e
    exact mem (IsFractionRing.injective T.Sec _ e ▸ p)
  obtain ⟨t, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 this
  obtain ⟨Q, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ l)
  refine ⟨Q, fun S c hS j => ?_⟩
  have (p) (hp : p ∈ P) : ∀ u ∈ S, p * u ∈ S := by
    induction hp using Algebra.adjoin_induction with
    | mem _ h => exact h.elim fun l e => e ▸ c l
    | algebraMap r => exact fun u h => Algebra.smul_def r u ▸ S.smul_mem r h
    | add _ _ _ _ a b => exact fun u h => by rw [add_mul]; exact add_mem (a u h) (b u h)
    | mul _ _ _ _ a b => exact fun u h => by rw [mul_assoc]; exact a _ (b u h)
  exact (Submodule.span_le (p := (⟨S.toAddSubmonoid, fun p _ => this p p.2 _⟩ : Submodule P T.Sec))).2 (Finset.forall_mem_image.2 hS)
    (e.le (Submodule.subset_span ⟨j, rfl⟩))

end Cone
end ArthurParameters.Cut
