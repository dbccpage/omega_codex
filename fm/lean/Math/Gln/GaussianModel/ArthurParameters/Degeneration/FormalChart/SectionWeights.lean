import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.SectionRing
import Gln.GaussianModel.ArthurParameters.Degeneration.Cone.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

noncomputable section
namespace ArthurParameters.Cut.Cone
open RamanujanBound Variety Function
variable {k : Type} [Field k] (T : Cone k)

instance gradedPart : GradedAlgebra T.part := T.graded

def Sec : Type := Sat T.θ

instance : CommRing T.Sec := inferInstanceAs (CommRing (Sat T.θ))
instance : Algebra k T.Sec := inferInstanceAs (Algebra k (Sat T.θ))
instance : IsDomain T.Sec := inferInstanceAs (IsDomain (Sat T.θ))

def sec : T.B.G × ℤ → Submodule k T.Sec := Sat.deg T.θ

instance : GradedAlgebra T.sec := inferInstanceAs (GradedAlgebra (Sat.deg T.θ))

def toSec : T.B.A →ₐ[k] T.Sec := Sat.of T.θ

theorem toSec_injective : Injective T.toSec := Sat.of_injective T.θ

@[ext] structure Pt where
  up : T.stack.Point
  off : T.θ.val ∉ up.ideal

def unitForm : T.B.Form := ⟨T.θ.deg.1, T.θ.val, T.part_le _ T.θ.mem⟩

def wt (l : T.ι) : ℕ := (T.π_mem l).choose

theorem unitForm_mem : T.unitForm.val ∈ T.part (T.unitForm.deg, T.θ.deg.2) := T.θ.mem
theorem unit_le_wt (l : T.ι) : T.unit ≤ T.wt l := (T.π_mem l).choose_spec.1
theorem wt_pos (l : T.ι) : 0 < T.wt l := T.unit_pos.trans_le (T.unit_le_wt l)
theorem π_part (l : T.ι) : T.π l ∈ T.part (T.unitForm.deg, T.θ.deg.2 + T.wt l) := (T.π_mem l).choose_spec.2
theorem isUnit_unitForm : IsUnit (T.toSec T.unitForm.val) := Sat.isUnit_of T.θ_ne

def coord (l : T.ι) : T.Sec := T.isUnit_unitForm.unit⁻¹.val * T.toSec (T.π l)

theorem mul_coord (l : T.ι) : T.toSec T.unitForm.val * T.coord l = T.toSec (T.π l) := by simp [coord, ← mul_assoc]

variable {T} {d e : T.B.G × ℤ} {γ : T.B.G} {a : T.B.A} {u v : T.Sec}

theorem toSec_mem (h : a ∈ T.part d) : T.toSec a ∈ T.sec d := Sat.of_mem (θ := T.θ) h
theorem toSec_ne (h : a ≠ 0) : T.toSec a ≠ 0 := (map_ne_zero_iff _ T.toSec_injective).2 h
theorem sec_of_mul (hv : v ∈ T.sec e) (n : v ≠ 0) (h : v * u ∈ T.sec (e + d)) : u ∈ T.sec d := Sat.mem_of_mul (θ := T.θ) hv n h

theorem coord_mem (l : T.ι) : T.coord l ∈ T.sec (0, T.wt l) :=
  sec_of_mul (toSec_mem T.unitForm_mem) T.isUnit_unitForm.ne_zero (by simpa [mul_coord] using toSec_mem (T.π_part l))

theorem mem_core {y : T.B.Point} : y ∈ T.B.zeros T.core ↔ ∀ l, T.π l ∈ y.ideal := Ideal.span_le.trans Set.range_subset_iff

theorem unitForm_notMem {y : T.B.Point} (h : y ∈ T.B.zeros T.core) : T.unitForm.val ∉ y.ideal := fun m =>
  (T.proper y m).elim fun l n => n (mem_core.1 h l)

@[elab_as_elim] theorem deg_induction {P : T.B.A → Prop} (h : a ∈ T.B.deg γ) (mem : ∀ n, ∀ a ∈ T.part (γ, n), P a) (add : ∀ a b, P a → P b → P (a + b)) : P a := by
  rw [← T.B.O.proj_of_mem h]
  refine DirectSum.Decomposition.inductionOn T.part (motive := fun a => P (T.B.O.proj γ a)) (by simpa using mem 0 0 (zero_mem _)) ?_
    (fun _ _ p q => by simpa using add _ _ p q) a
  rintro ⟨δ, n⟩ b
  rw [T.B.O.proj_eq_ite (T.part_le _ b.2)]
  split_ifs with e
  exacts [mem n _ (e ▸ b.2), mem 0 0 (zero_mem _)]

theorem exists_weight {y : T.B.Point} (h : γ ∈ y.cone) : ∃ n, ∃ a ∈ T.part (γ, n), a ∉ y.ideal := by
  by_contra! c
  exact h.elim fun a p => p.2 (deg_induction p.1 c fun _ _ => add_mem)

namespace Pt
variable (y : T.Pt) {z : T.Pt}

def base : T.B.Point := T.point y.up

def ideal : Ideal T.Sec := Sat.ideal T.θ y.up

instance isPrime : y.ideal.IsPrime := Sat.isPrime y.off

theorem base_injective : Injective (base (T := T)) := fun _ _ e => Pt.ext (Point.ext (congrArg Point.ideal e :))

instance : PartialOrder T.Pt := .lift base base_injective

theorem base_off : T.unitForm.val ∉ y.base.ideal := y.off

@[simp] theorem toSec_mem : T.toSec a ∈ y.ideal ↔ a ∈ y.base.ideal := Sat.of_mem_ideal y.off

theorem exists_den (h : u ∈ T.sec d) : ∃ e, ∃ s ∈ T.part e, s ∉ y.base.ideal ∧ ∃ a ∈ T.part (e + d), T.toSec s * u = T.toSec a :=
  let ⟨s, hs, a, e⟩ := Sat.exists_den u y.off; ⟨s.deg, s.val, s.mem, hs, a, Sat.num_mem s.mem h e, e⟩

theorem mem_of_sum_mem {ι : Type} {e : ι → T.B.G × ℤ} (he : Injective e) {t : Finset ι} {f : ι → T.Sec} (hf : ∀ i ∈ t, f i ∈ T.sec (e i))
    (m : ∑ i ∈ t, f i ∈ y.ideal) {i : ι} (hi : i ∈ t) : f i ∈ y.ideal := Sat.mem_of_sum_mem y.off he hf m hi

abbrev Core : Prop := y.base ∈ T.B.zeros T.core

variable {y}

theorem mem_iff {s : T.B.A} (n : s ∉ y.base.ideal) (e : T.toSec s * u = T.toSec a) : u ∈ y.ideal ↔ a ∈ y.base.ideal := Sat.mem_ideal y.off n e

theorem ideal_mono (h : y ≤ z) : y.ideal ≤ z.ideal := Sat.ideal_mono (x := y.up) (y := z.up) h

theorem core_iff : y.Core ↔ ∀ l, T.coord l ∈ y.ideal := mem_core.trans (forall_congr' fun l => (mem_iff y.base_off (T.mul_coord l)).symm)

def of (x : T.B.Point) (h : T.unitForm.val ∉ x.ideal) : T.Pt := ⟨T.forget.pt x, mt (T.forget.mem_pt T.θ.mem).1 h⟩

variable {x : T.B.Point} {h : T.unitForm.val ∉ x.ideal}

theorem mem_of (ha : a ∈ T.part d) : a ∈ (of x h).base.ideal ↔ a ∈ x.ideal := T.forget.mem_pt ha

theorem le_of (l : y.base ≤ x) : y ≤ of x h := T.forget.le_pt (I := y.up.ideal) |>.2 (Ideal.map_le_iff_le_comap.2 l)

variable (T) in
def generic : T.Pt := of T.B.generic (by rw [generic_eq_bot]; exact T.θ_ne)

theorem mem_generic (h : u ∈ T.sec d) : u ∈ (generic T).ideal ↔ u = 0 := by
  obtain ⟨_, s, -, n, a, ha, e⟩ := (generic T).exists_den h
  rw [mem_iff n e, generic, mem_of ha, generic_eq_bot, Ideal.mem_bot, ← map_eq_zero_iff _ T.toSec_injective, ← e]
  simp [toSec_ne (ne_zero_of_notMem n)]

open HahnSeries in
theorem exists_limit (y : T.Pt) (ε : ℤ) (hε : ε ≠ 0) : ∃ x : T.B.Point, y.base ≤ x ∧ ∃ w : T.B.G →+ ℤ,
    (∀ d, ∀ a ∈ T.part d, a ∉ x.ideal → d.2 = w d.1) ∧ ∀ d, ∀ a ∈ T.part d, a ∉ y.base.ideal → ε * w d.1 ≤ ε * d.2 := by
  obtain ⟨φ, hφ⟩ := exists_scale T.part ((C (Γ := ℤ)).comp (Ideal.Quotient.mk y.base.ideal)) (fun d => single (ε * d.2) 1) (by simp) (by simp [mul_add])
  replace hφ {d a} (h : a ∈ T.part d) : φ a = single (ε * d.2) (Ideal.Quotient.mk _ a) := by simp [hφ h]
  have ord {d a} (h : a ∈ T.part d) (n : a ∉ y.base.ideal) : (φ a).orderTop = (ε * d.2 : ℤ) := hφ h ▸ orderTop_single (mt Ideal.Quotient.eq_zero_iff_mem.1 n)
  let v := (AddValuation.toValuation (addVal ℤ (T.B.A ⧸ y.base.ideal))).comap φ
  obtain ⟨x, c⟩ := exists_centre v (fun c => show 0 ≤ (φ _).orderTop by rw [hφ (SetLike.algebraMap_mem_graded T.part c)]; simpa using orderTop_single_le (a := (0 : ℤ))) fun h =>
    let ⟨s, i, n⟩ := y.up.exists_form; WithTop.coe_ne_top ((ord s.mem n).symm.trans (h i))
  have l : y.base ≤ x := c.le fun a h => (orderTop_eq_top (x := φ a)).2 <| le_of_forms (I := y.up.ideal) (J := RingHom.ker φ)
    (fun s m => (hφ s.mem).trans (single_eq_zero_iff.2 (Ideal.Quotient.eq_zero_iff_mem.2 m))) h
  choose! n b hb nb using fun γ (h : γ ∈ x.cone) => exists_weight h
  have key {γ m a} (h : γ ∈ x.cone) (ha : a ∈ T.part (γ, m)) (na : a ∉ y.base.ideal) : ε * n γ ≤ ε * m :=
    WithTop.coe_le_coe.1 ((ord (hb γ h) (mt (@l _) (nb γ h))).ge.trans (le_trans (c (T.part_le _ ha) (T.part_le (γ, n γ) (hb γ h)) (nb γ h)).1 (ord ha na).le))
  have eq {γ m a} (ha : a ∈ T.part (γ, m)) (na : a ∉ x.ideal) : m = n γ :=
    have h : γ ∈ x.cone := ⟨a, T.part_le _ ha, na⟩
    mul_left_cancel₀ hε <| le_antisymm (WithTop.coe_le_coe.1 ((ord ha (mt (@l _) na)).ge.trans
      (le_trans (c (T.part_le _ (hb γ h)) (T.part_le (γ, m) ha) na).1 (ord (hb γ h) (mt (@l _) (nb γ h))).le))) (key h ha (mt (@l _) na))
  have add {γ δ} (p : γ ∈ x.cone) (q : δ ∈ x.cone) : n γ + n δ = n (γ + δ) := eq (mul_mem_deg_of_add_eq (hb γ p) (hb δ q)) (x.isPrime.mul_notMem (nb γ p) (nb δ q))
  choose r hr hr' using x.exists_add_mem_cone
  have move {γ δ} (p : δ ∈ x.cone) (q : γ + δ ∈ x.cone) : n (γ + r γ) - n (r γ) = n (γ + δ) - n δ := by
    rw [sub_eq_sub_iff_add_eq_add, add (hr' γ) p, add q (hr γ), add_right_comm]
  refine ⟨x, l, .mk' (fun γ => n (γ + r γ) - n (r γ)) fun γ δ => ?_, fun d a ha na => ?_, fun d a ha na => ?_⟩
  · rw [move (add_mem (hr γ) (hr δ)) (add_add_add_comm γ _ δ _ ▸ add_mem (hr' γ) (hr' δ)), add_add_add_comm, ← add (hr' γ) (hr' δ), ← add (hr γ) (hr δ)]; ring
  · exact eq_sub_of_add_eq (eq (mul_mem_deg_of_add_eq ha (hb _ (hr d.1))) (x.isPrime.mul_notMem na (nb _ (hr _))))
  · have := key (m := d.2 + n (r d.1)) (hr' d.1) (mul_mem_deg_of_add_eq ha (hb _ (hr d.1))) (y.base.isPrime.mul_notMem na (mt (@l _) (nb _ (hr _))))
    change ε * (_ - _) ≤ _; linarith

theorem weight_le {ε : ℤ} {w : T.B.G →+ ℤ} (l : y ≤ z) (p : ∀ d, ∀ a ∈ T.part d, a ∉ z.base.ideal → d.2 = w d.1)
    (q : ∀ d, ∀ a ∈ T.part d, a ∉ y.base.ideal → ε * w d.1 ≤ ε * d.2) (h : u ∈ T.sec d) (n : u ∉ y.ideal) : ε * w d.1 ≤ ε * d.2 := by
  obtain ⟨e, s, hs, ns, a, ha, r⟩ := z.exists_den h
  simpa [p e s hs ns, mul_add] using q _ a ha (mt (mem_iff (mt (@l _) ns) r).2 n)

theorem exists_core (y : T.Pt) : ∃ z : T.Pt, y ≤ z ∧ z.Core ∧ ∃ w : T.B.G →+ ℤ,
    (∀ d, ∀ a ∈ T.part d, a ∉ z.base.ideal → d.2 = w d.1) ∧ ∀ d, ∀ u ∈ T.sec d, u ∉ y.ideal → w d.1 ≤ d.2 := by
  obtain ⟨x, l, w, p, q⟩ := y.exists_limit 1 one_ne_zero
  have c (i) : T.π i ∈ x.ideal := by_contra fun n => by
    have := p _ _ (T.π_part i) n; have := q _ _ T.unitForm_mem y.base_off; have := T.wt_pos i
    dsimp only at *; omega
  have o := unitForm_notMem (mem_core.2 c)
  have p' (d a) (h : a ∈ T.part d) (n : a ∉ (of x o).base.ideal) := p d a h (mt (mem_of h).2 n)
  exact ⟨of x o, le_of l, mem_core.2 fun i => (mem_of (T.π_part i)).2 (c i), w, p', fun d u h n => by simpa using weight_le (le_of l) p' q h n⟩

theorem Core.le (c : y.Core) {b : ℕ} {n : ℤ} (h : u ∈ T.sec (b • T.lam, n)) (m : u ∉ y.ideal) : n ≤ b * (T.spread * T.unit) := by
  obtain ⟨x, l, w, p, q⟩ := y.exists_limit (-1) (by simp)
  have o := unitForm_notMem (mem_zeros_of_le c l)
  have le : n ≤ b * w T.lam := by simpa using weight_le (le_of (h := o) l) (fun d a h n => p d a h (mt (mem_of h).2 n)) q h m
  obtain ⟨j, i, pos, a, η, hη, nη⟩ := T.free x
  obtain rfl : i = j * w T.lam := by simpa using p _ η hη nη
  exact le.trans (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (abs_le.1 a).2 (by omega)) (by omega))

end Pt

variable (T)

def origin : T.Pt := (Pt.generic T).exists_core.choose

theorem origin_core : T.origin.Core := (Pt.generic T).exists_core.choose_spec.2.1

def low : T.B.G →+ ℤ := (Pt.generic T).exists_core.choose_spec.2.2.choose

variable {T}

theorem eq_low (h : a ∈ T.part d) (n : a ∉ T.origin.base.ideal) : d.2 = T.low d.1 := (Pt.generic T).exists_core.choose_spec.2.2.choose_spec.1 d a h n

theorem low_le (h : u ∈ T.sec d) (n : u ≠ 0) : T.low d.1 ≤ d.2 :=
  (Pt.generic T).exists_core.choose_spec.2.2.choose_spec.2 d u h (mt (Pt.mem_generic h).1 n)

variable (T)

theorem low_unitForm : T.low T.unitForm.deg = T.θ.deg.2 := (eq_low T.unitForm_mem T.origin.base_off).symm

theorem le_low_lam : -(T.spread * T.unit : ℤ) ≤ T.low T.lam := by
  obtain ⟨j, i, pos, a, η, hη, nη⟩ := T.free T.origin.base
  obtain rfl : i = j * T.low T.lam := by simpa using eq_low hη nη
  exact le_of_mul_le_mul_left (a := (j : ℤ)) (by linarith [(abs_le.1 a).1]) (by omega)

end ArthurParameters.Cut.Cone
