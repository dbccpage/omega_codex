import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.ClassicalMarks
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.ReductionRules
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.InverseLimitModel
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.MarkingsLocalTerms

set_option backward.isDefEq.respectTransparency false
noncomputable section
open FiniteCoverTheory.Shtuka₂ Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Fibre Carrier Packing Model.Noise

def bits (x : ℝ) : ℕ := ⌈x / Real.log 2⌉₊

theorem bits_mono : Monotone bits := fun _ _ h => Nat.ceil_mono (by gcongr)

theorem log_bits (x : ℝ) : Real.log (2 ^ bits x : ℕ) ∈ Set.Icc (max x 0) (max x 0 + 1) := by
  have p : 0 < Real.log 2 := by positivity
  have e : bits x = ⌈max x 0 / Real.log 2⌉₊ := by rw [← max_div_div_right p.le, Nat.ceil_mono.map_max]; simp [bits]
  have a := (div_le_iff₀ p).1 (Nat.le_ceil (max x 0 / Real.log 2))
  have b := (lt_div_iff₀ p).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (by positivity : 0 ≤ max x 0 / Real.log 2)))
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, e]
  exact ⟨a, by linarith [Real.log_two_lt_d9]⟩

def side (N : ℕ) (x : ℝ) : ℕ := (2 ^ bits x).gcd N

theorem side_dvd (N x) : side N x ∣ N := Nat.gcd_dvd_right ..

theorem log_side {N x} (h : 2 ^ bits x ∣ N) : |Real.log (side N x) - max x 0| ≤ 1 := by
  rw [side, Nat.gcd_eq_left h, abs_le]
  constructor <;> linarith [(log_bits x).1, (log_bits x).2]

theorem isCell_boxCells {B J : Type} [AddCommGroup B] [Finite B] [Fintype J] {N : ℕ} [NeZero N] (e : B ≃+ (J → ZMod N))
    {d : J → ℕ} (h : ∀ j, d j ∣ N) : IsCell (boxCells e d) (Fintype.card J) := isCell_sides e.toAddMonoidHom e.surjective h

structure Modulus (I : Index) where
  val : I → ℕ
  [neZero : ∀ i, NeZero (val i)]
  tame : I.Tame fun i => Real.log (val i) / I.U i

attribute [instance] Modulus.neZero

variable {I : Index} {G : Type} {W : Ground G} {φ : Fibre I} {A : Carrier I} {B C : FinAb I}

namespace Modulus
variable (N : Modulus I)

def int : I.Z := .mk fun i => N.val i

theorem out_int : ∀ᶠ i in I.𝒰, N.int.out i = N.val i := Index.Z.out_mk (by simpa [Index.Short] using N.tame)
theorem int_ne_zero : N.int ≠ 0 := Index.Z.ne_zero_iff.2 (N.out_int.mono fun i e => by simp [e, NeZero.ne])

theorem is_size : I.IsTameRepresentative (fun i => Real.log (N.val i) / I.U i) N.int.size :=
  N.int.is_size.congr (N.out_int.mono fun i e => by simp [e])

end Modulus

namespace Carrier
variable (A) (N : Modulus I)

abbrev quot : FinAb I := ⟨⟨fun i => A.J i → ZMod (N.val i), by simpa [Nat.card_fun, mul_div_assoc] using A.tame.mul N.tame⟩⟩

def modAt (i : I) (N : ℕ) : A i →+ A.J i → ZMod N := .mk' (fun a j => A.coord i a j) fun _ _ => by ext; simp

def toQuot : A.To (A.quot N) := fun i => A.modAt i (N.val i)

theorem toQuot_apply (i a j) : A.toQuot N i a j = (A.coord i a j : ZMod (N.val i)) := rfl

theorem toQuot_surjective (i) : Function.Surjective (A.toQuot N i) :=
  fun x => ⟨(A.coord i).symm fun j => (x j).val, by simp [toQuot, modAt]⟩

theorem toQuot_eq_zero : ∀ᶠ i in I.𝒰, ∀ a, A.toQuot N i a = 0 ↔ ∃ b, a = N.int.out i • b := N.out_int.mono fun i e a => by
  rw [e]
  refine ⟨fun h => ?_, fun ⟨b, h⟩ => funext fun j => (A.toQuot_apply N i a j).trans (show _ = 0 by simp [h])⟩
  choose b hb using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd (A.coord i a j) _).1 (congrFun h j)
  exact ⟨(A.coord i).symm b, (A.coord i).injective (funext fun j => by simp [hb])⟩

theorem separates_toQuot {t} (le : t ≤ N.int.size) : A.Separates (A.toQuot N) t :=
  ⟨_, N.int_ne_zero, le, (A.toQuot_eq_zero N).mono fun _ h a => (h a).1⟩

end Carrier

namespace Fibre

theorem spans_boxCells {N : I → ℕ} [∀ i, NeZero (N i)] (e : ∀ i, B i ≃+ (A.J i → ZMod (N i))) {π : A.To B}
    (h : ∀ᶠ i in I.𝒰, ∀ a j, e i (π i a) j = A.coord i a j) {w : A.Widths} {τ t} (ht : I.IsTameRepresentative τ t) {d : ∀ i, A.J i → ℕ}
    (dvd : ∀ i j, d i j ∣ N i) (hd : ∀ᶠ i in I.𝒰, ∀ j, |Real.log (d i j) - max ((w.out i j + τ i) * I.U i) 0| ≤ 1) :
    ((φ.free.box w t).state π).Spans fun i => cellDiffs (boxCells (e i) (d i)) := by
  have one (i j) : (1 : ℝ) ≤ d i j := mod_cast Nat.pos_of_dvd_of_pos (dvd i j) (NeZero.pos _)
  refine (spans_box (v := fun i j => Real.log (d i j - 1 / 2) / I.U i) π
    ⟨_, (I.tame_const 2).div_U.add (ht.tiny_sub t.is_out).abs, hd.mono fun i hd j => ?_⟩).congr (h.mono fun i h => ?_)
  · have p := I.U_pos i
    have o := one i j
    have a : Real.log (d i j - 1 / 2) ≤ Real.log (d i j) := Real.log_le_log (by linarith) (by linarith)
    have b : Real.log (d i j / 2) ≤ Real.log (d i j - 1 / 2) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_div (by positivity) two_ne_zero] at b
    have c : |Real.log (d i j - 1 / 2) / I.U i - max (w.out i j + τ i) 0| ≤ 2 / I.U i := by
      rw [div_sub' p.ne', abs_div, abs_of_pos p, mul_comm, max_mul_of_nonneg _ _ p.le, zero_mul]
      obtain ⟨x, y⟩ := abs_le.1 (hd j)
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [Real.log_two_lt_d9], by linarith⟩) p.le
    refine (abs_sub_le _ (max (w.out i j + τ i) 0) _).trans (add_le_add ?_ ((abs_max_sub_max_le_abs ..).trans (by simp)))
    simpa using (abs_max_sub_max_le_abs _ _ 0).trans c
  · have k (j) (n : ℤ) : ((|n| : ℤ) : ℝ) ≤ Real.exp (Real.log (d i j - 1 / 2) / I.U i * I.U i) ↔ |n| < d i j := by
      rw [div_mul_cancel₀ _ (I.U_pos i).ne', Real.exp_log (by linarith [one i j])]
      refine ⟨fun h => Int.cast_lt (R := ℝ).1 (by rw [Int.cast_natCast]; linarith), fun h => ?_⟩
      linarith [show ((|n| : ℤ) : ℝ) + 1 ≤ d i j by exact_mod_cast h]
    ext x
    simp only [k, mem_cellDiffs_boxCells _ (dvd i)]
    exact ⟨fun ⟨a, m, r⟩ => ⟨_, m, r ▸ funext (h a)⟩, fun ⟨n, m, r⟩ =>
      ⟨(A.coord i).symm n, by simpa using m, (e i).injective (funext fun j => by simp [h, r])⟩⟩

theorem ev_mem_subgroup {H : ∀ i, AddSubgroup (B i)} {π : A.To B} {π' : A.To C}
    (h : ∀ᶠ i in I.𝒰, ∀ a, π i a ∈ H i ↔ π' i a = 0) (x : φ.free.E A) : φ.ev π x ∈ φ.subgroup H ↔ φ.ev π' x = 0 := by
  let Q : FinAb I := ⟨⟨fun i => B i ⧸ H i, B.tame.mono <| .of_forall fun i => by
    have := I.U_pos i
    refine abs_le_abs_of_nonneg (by positivity) ?_
    gcongr
    exacts [mod_cast Nat.card_pos, Nat.card_le_card_of_surjective _ QuotientAddGroup.mk_surjective]⟩⟩
  let g : B.Hom Q := fun i => QuotientAddGroup.mk' (H i)
  obtain ⟨t, m⟩ := BoxModel.exists_mem_box x
  have e : g.app (φ.ev π x) = φ.ev (B := Q) (fun i => (g i).comp (π i)) x := BoxModel.app_ev (M := φ.model) (by simp) x
  rw [show H = fun i => (g i).ker from funext fun i => (QuotientAddGroup.ker_mk' _).symm, State.subgroup_ker, State.mem_pull,
    and_iff_right ((isSelfPairedNoise_state _ π).le_one (mem_state.2 ⟨x, m, rfl⟩)), e, State.mem_bot]
  exact ⟨(BoxModel.ev_eq_zero · (h.mono fun i h a k => (h a).1 ((QuotientAddGroup.eq_zero_iff _).1 k))),
    (BoxModel.ev_eq_zero · (h.mono fun i h a k => (QuotientAddGroup.eq_zero_iff _).2 ((h a).2 k)))⟩

theorem map_box_le {f : A.Hom A} {n : I.Z} (t : I.K)
    (h : ∀ᶠ i in I.𝒰, ∀ k l, |Option.elim l 0 (A.coord i (f.out i (A.unit i k)))| ≤ |n.out i|) :
    (φ.free.box 0 t).map f ≤ φ.free.box 0 (t + n.size) := by
  obtain ⟨N, ne, k⟩ := exists_faithful ((φ.free.box 0 t).map f ⊔ φ.free.box 0 (t + n.size))
  rw [(k N ne dvd_rfl).le_iff le_sup_left le_sup_right, under_map, under_box_le_iff]
  have le : φ.model.finBox 0 (t + n.size) (A.red N) ≤ (φ.free.box 0 (t + n.size)).under (A.red N) := by
    rw [BoxModel.finBox_le_iff, ← under_box_le_iff]
  refine fun j => le.trans' ?_
  rw [BoxModel.val_zero, zero_add]
  refine BoxModel.ray_le_finBox' (π := A.red N) (a := fun i => f.out i (A.unit i (j i))) fun l => ?_
  have o := Index.Z.out_mk (n.short.mono (h.mono fun i h => h (j i) (l i)))
  exact ⟨_, Index.Z.size_le_size ((o.and h).mono fun i h => h.1 ▸ h.2 _ _), o⟩

end Fibre

theorem Model.Noise.neutral_pull {A' : Carrier I} {Y : (W.gen I).Noise A} {Z : (W.gen I).Noise A'} (h : Y.Neutral)
    (f : A.Hom A') (k : Z.Neutral) : (Y.pull f Z).Neutral := fun B π => by
  obtain ⟨N, ne, e⟩ := exists_faithful (Y.map f ⊔ Z)
  let ρ : A.To (B.prod (A'.mod N)) := fun i => (π i).prod ((A'.red N i).comp (f.out i))
  rw [← map_state (π := ρ) (g := .fst _ _) (π' := π) (.of_forall fun _ _ => rfl),
    (e N ne dvd_rfl).state_pull (π := ρ) (g := .snd _ _) (.of_forall fun _ _ => rfl)]
  exact ((h _ _).pull _ (k _ _)).map _

structure Cond (A : Type) [AddCommGroup A] where
  pole : A →+ A
  form : A →+ A
  modulus : ℤ

namespace Cond
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite B] (c : Cond A)

instance instInhabited : Inhabited (Cond A) := ⟨0, 0, 0⟩

def cong : AddSubgroup A := (zsmulAddGroupHom c.modulus).range.comap c.form
def fixed : AddSubgroup A := c.pole.eqLocus (.id A) ⊓ c.cong

theorem mem_cong {c : Cond A} {a} : a ∈ c.cong ↔ ∃ b, c.form a = c.modulus • b := exists_congr fun _ => eq_comm

@[simps] def subgroups (π : A →+ B) (r : ℕ) : Shape B r where
  pole := QuotientAddGroup.leftRel (c.fixed.map π)
  cong := QuotientAddGroup.leftRel (c.cong.map π)
  isCell_pole := (isCell_leftRel _).mono r.zero_le
  isCell_cong := (isCell_leftRel _).mono r.zero_le
  le _ _ h := QuotientAddGroup.leftRel_apply.2 (AddSubgroup.map_mono inf_le_right (QuotientAddGroup.leftRel_apply.1 h))

end Cond

open Classical in
def divByUnitEquiv (J : Type) (N : ℕ) (n : ℤ) : (J → ZMod N) ≃+ (J → ZMod N) :=
  if h : IsUnit (n : ZMod N) then DistribMulAction.toAddEquiv _ h.unit⁻¹ else .refl _

def Shape.multiples (J : Type) [Fintype J] (N : ℕ) [NeZero N] (n : ℤ) (x : ℝ) : Shape (J → ZMod N) (Fintype.card J) :=
  .ofCell (isCell_boxCells (divByUnitEquiv J N n) fun _ => side_dvd N x)

namespace Mark
variable (W) (m : Mark A) (p : I.P) {r : I → ℕ}

def cond (n : I.Z) (i : I) : Cond (A i) := ⟨(m.pole p).out i, (m.form p).out i, n.out i⟩

def Shaped (π : A.To B) (Y : (W.gen I).Noise A) (S : ∀ i, Shape (B i) (r i)) : Prop :=
  ∃ V ≥ Y, V.Neutral ∧ V.Faithful π ∧ ∃ P C : (W.generic I).State B,
    (P.Spans fun i => cellDiffs (S i).pole) ∧ (C.Spans fun i => cellDiffs (S i).cong) ∧
    ∀ x ∈ V, ((W.generic I).ev π x ∈ P ↔ m.pole p x = x) ∧ ((W.generic I).ev π x ∈ C ↔ m.Cong p x)

theorem out_pole : ∀ᶠ i in I.𝒰, ∀ a,
    (m.pole p).out i ((m.pole p).out i a) = (m.pole p).out i a ∧ (m.form p).out i ((m.pole p).out i a) = 0 := by
  have key {f g : A.Hom A} (h : ∀ α : Point A, f α = g α) : ∀ᶠ i in I.𝒰, ∀ a, f.out i a = g.out i a := by
    have : ∀ᶠ i in I.𝒰, ∀ j, f.out i (A.unit i j) = g.out i (A.unit i j) := Index.eventually_forall.2 fun j => by
      filter_upwards [Point.out_of (A.short_unit j), Point.out_app f (.of _ (A.short_unit j)),
        Point.out_app g (.of _ (A.short_unit j))] with i a b c
      rw [← a, ← b, ← c, h]
    exact this.mono fun i h a => by rw [← A.sum_unit i a]; simp only [map_sum, map_zsmul, h]
  filter_upwards [key (f := (m.pole p).comp (m.pole p)) (g := m.pole p) (by simp [m.pole_pole]),
    key (f := (m.form p).comp (m.pole p)) (g := 0) (by simp [m.form_pole])] with i a b x using ⟨a x, b x⟩

variable {W m p} {π : A.To B} {Y : (W.gen I).Noise A} {n : I.Z}

theorem Shaped.congr {S S' : ∀ i, Shape (B i) (r i)} (h : m.Shaped W p π Y S) (e : ∀ᶠ i in I.𝒰, S' i = S i) :
    m.Shaped W p π Y S' :=
  let ⟨V, a, b, c, P, C, d, f, g⟩ := h
  ⟨V, a, b, c, P, C, d.congr (e.mono fun _ e => by rw [e]), f.congr (e.mono fun _ e => by rw [e]), g⟩

variable (same : ∀ x : (W.gen I).E A, (∃ y, x = n • y) ↔ ∃ y, x = m.modulus p • y)
include same

theorem shaped_subgroups {N : I.Z} (ne : N ≠ 0) (hπ : ∀ᶠ i in I.𝒰, ∀ a, π i a = 0 ↔ ∃ b, a = N.out i • b) (dvd : n ∣ N)
    (le : Y ≤ (W.gen I).box 0 N.size) (le' : ∀ x ∈ Y, x - m.pole p x ∈ (W.gen I).box 0 N.size) :
    m.Shaped W p π Y fun i => (m.cond p n i).subgroups (π i) (r i) := by
  have f : ((W.gen I).box 0 N.size).Faithful π := faithful le_rfl ⟨N, ne, le_rfl, hπ.mono fun _ h a => (h a).1⟩
  refine ⟨((W.gen I).box 0 N.size).pull (.id A - m.pole p) ((W.gen I).box 0 N.size),
    fun x h => mem_pull.2 ⟨le h, by simpa using le' x h⟩, neutral_pull (neutral_box _ _) _ (neutral_box _ _), f.mono pull_le, _, _,
    by simpa only [Cond.subgroups_pole, cellDiffs_leftRel] using spans_subgroup fun i => (m.cond p n i).fixed.map (π i),
    by simpa only [Cond.subgroups_cong, cellDiffs_leftRel] using spans_subgroup fun i => (m.cond p n i).cong.map (π i),
    fun x h => ⟨?_, ?_⟩⟩
  · have o : ∀ᶠ i in I.𝒰, (-1 : I.Z).out i = -1 := by simpa using Index.Z.out_intCast I (-1)
    rw [ev_mem_subgroup (π' := fun i => (π i).comp ((Hom.id A - m.pole p).out i)), ← Ground.ev_app, eq_comm (b := x),
      ← sub_eq_zero (a := x)]
    · exact ⟨fun e => by simpa using f _ (mem_pull.1 h).2 e, fun e => by simp [e]⟩
    filter_upwards [hπ, m.out_pole p, o] with i hπ k o a
    change _ ↔ π i (a + (-1 : I.Z).out i • (m.pole p).out i a) = 0
    rw [o, neg_one_zsmul, ← sub_eq_add_neg]
    refine ⟨fun ⟨c, hc, e⟩ => ?_, fun e => ⟨(m.pole p).out i a, ⟨(k a).1, Cond.mem_cong.2 ⟨0, by simp [cond, (k a).2]⟩⟩,
      (sub_eq_zero.1 ((map_sub ..).symm.trans e)).symm⟩⟩
    obtain ⟨b, hb⟩ := (hπ (a - c)).1 (by rw [map_sub, e, sub_self])
    refine (hπ _).2 ⟨b - (m.pole p).out i b, ?_⟩
    rw [zsmul_sub, ← map_zsmul, ← hb, map_sub, show (m.pole p).out i c = c from hc.1]
    abel
  · have n0 := ne_zero_of_dvd_ne_zero ne dvd
    rw [Cong, ← same, ← Ground.ev_red_eq_zero n0, Ground.ev_app]
    refine ev_mem_subgroup ?_ x
    filter_upwards [hπ, A.red_eq_zero n0, Index.Z.dvd_iff_out.1 dvd] with i hπ k ⟨d, e⟩ a
    rw [← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq_self, Cond.mem_cong]
    · exact (k _).symm
    intro c hc
    obtain ⟨b, rfl⟩ := (hπ c).1 hc
    exact Cond.mem_cong.2 ⟨d • (m.form p).out i b, by simp [cond, e, mul_zsmul]⟩

theorem shaped_multiples {N : Modulus I} {x : I → ℝ} {s} (ne : n ≠ 0) (form : m.form p = .id A) (hs : I.IsTameRepresentative (fun i => x i / I.U i) s)
    (le : Y ≤ (W.gen I).box 0 s) (long : s + n.size ≤ N.int.size) (dvd : ∀ i, 2 ^ bits (x i) ∣ N.val i)
    (unit : ∀ᶠ i in I.𝒰, IsUnit (n.out i : ZMod (N.val i))) :
    m.Shaped W p (A.toQuot N) Y fun i => .multiples (A.J i) (N.val i) (n.out i) (x i) := by
  have f : ((W.gen I).box 0 (s + n.size)).Faithful (A.toQuot N) := faithful le_rfl (A.separates_toQuot N long)
  have sub : (W.gen I).box (0 : A.Widths) s ≤ (W.gen I).box 0 (s + n.size) := Model.box_mono (by simp)
  have z (x : (W.gen I).E A) : m.pole p x = 0 := by
    simpa using Hom.app_eq_of_points (g := 0) (fun α => by simpa [form] using m.form_pole p α) x
  refine ⟨_, le, neutral_box _ _, f.mono sub, ⊥, (n • (W.gen I).box 0 s).state (A.toQuot N), ?_, ?_, fun x h => ⟨?_, ?_⟩⟩
  · have e (i) : cellDiffs (⊥ : Setoid (A.J i → ZMod (N.val i))) = {0} := by ext; simp [cellDiffs]
    exact fun Z => iff_of_true bot_le (State.receives_of_tiny (by simpa [Shape.multiples, e] using I.tiny_zero))
  · rw [smul_def, state_map]
    refine spans_boxCells (B := A.quot N) (fun i => divByUnitEquiv _ _ (n.out i)) (unit.mono fun i u a j => ?_) hs
      (fun _ _ => side_dvd ..) (.of_forall fun i j => ?_)
    · rw [divByUnitEquiv, dite_eq_left u]
      change (u.unit⁻¹).1 * (A.coord i (n.out i • a) j : ℤ) = _
      simp [← mul_assoc]
    · rw [show (0 : A.Widths).out i j = 0 from rfl, zero_add, div_mul_cancel₀ _ (I.U_pos i).ne']
      exact log_side (dvd i)
  · rw [State.mem_bot, z, eq_comm (b := x)]
    exact ⟨f x (sub h), fun e => by simp [e]⟩
  · refine (f.mem_iff (Model.smul_box_le le_rfl) (sub h)).symm.trans ?_
    rw [Cong, ← same, form, Hom.id_app, mem_smul]
    exact exists_congr fun y => ⟨fun h => h.2.symm, fun e => ⟨Model.mem_box_of_smul ne (e ▸ h), e.symm⟩⟩

end Mark
end FiniteCoverTheory.DivisibilityMarkings
