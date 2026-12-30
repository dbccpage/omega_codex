import Gln.GaussianModel.Arakelov.Hodge.GraphSupport
import Gln.GaussianModel.Arakelov.Hodge.MultiplicativeExtension

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory CartesianMonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Module
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Algebra Qbar ℂ] (C : Currents γ)

structure Classes where
  cls (m : ℤ) (W : Obj) [W.HasMovingFactors] : Form W.S →ₗ[ℂ] (super γ).H W
  zero {W : Obj} [W.HasMovingFactors] {a} : a ∈ cycles _ 0 → cls 0 W a = C.cls W a
  exact {W : Obj} [W.HasMovingFactors] {m a} : a ∈ exact _ → cls m W a = 0
  other {W : Obj} [W.HasMovingFactors] {m n a} : a ∈ cycles _ n → n ≠ m → cls m W a = 0
  par {W : Obj} [W.HasMovingFactors] {m a} : (cls m W a).par = (-1 : ℂ) ^ m • cls m W a
  pull {V W : Obj} [V.HasMovingFactors] [W.HasMovingFactors] (f : Arrow V W) {m a} : a ∈ cycles _ m → cls m V (f.pull a) = H.pull f.hom (cls m W a)
  times {V W : Obj} [V.HasMovingFactors] [W.HasMovingFactors] {m n a b} : a ∈ cycles _ m → b ∈ cycles _ n → cls (m + n) (V ⊗ W) (times a b) = cross (cls m V a) (cls n W b)

variable (γ) in
structure Pair where
  W : Obj
  [moving : W.HasMovingFactors]
  (m k : ℤ)
  x : (super γ).H W
  a : Form W.S
  par : x.par = (-1 : ℂ) ^ k • x
  mem : a ∈ cycles W.S m

attribute [instance] Pair.moving

theorem sign_sq (m : ℤ) : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by simp [← mul_zpow]

theorem par_comm {W : Obj} {x y : (super γ).H W} {m n : ℤ} (p : x.par = (-1 : ℂ) ^ m • x) (q : y.par = (-1 : ℂ) ^ n • y) : y * x = (-1 : ℂ) ^ (m * n) • (x * y) := by
  have e (m : ℤ) : (-1 : ℂ) ^ m = (-1) ^ m.natAbs := by simp [neg_one_zpow_eq_ite, neg_one_pow_eq_ite]
  rw [e] at p q ⊢; rw [Int.natAbs_mul]; exact H.mul_comm_of_par p q

namespace Pair

abbrev mul (p q : Pair γ) : Pair γ := ⟨p.W ⊗ q.W, p.m + q.m, p.k + q.k, H.pull (snd ..) q.x * H.pull (fst ..) p.x, times p.a q.a,
  by simp [p.par, q.par, zpow_add₀, smul_smul], times_cycles p.mem q.mem⟩

def Iso (ε : ℂ) (p q : Pair γ) : Prop := ∃ (e : Arrow p.W q.W) (c d : ℂ), (∃ π, IsBlock e.hom π ∧ π.Bijective) ∧
  IsIso e.hom ∧ p.W.dim = q.W.dim ∧ c * d = ε ∧ H.pull e.hom q.x = c • p.x ∧ e.pull q.a = d • p.a

theorem comm (p q : Pair γ) : Iso ((-1) ^ (q.k * p.k) * (-1) ^ (q.m * p.m)) (p.mul q) (q.mul p) :=
  ⟨.lift (.snd ..) (.fst ..), _, _, ⟨_, (isBlock_snd ..).lift (isBlock_fst ..), (Equiv.sumComm ..).bijective⟩,
    ⟨lift (snd ..) (fst ..), by simp, by simp⟩, by simp [Obj.dim_tensor, add_comm], rfl,
    by simpa using par_comm (x := H.pull (snd p.W _) q.x) (y := H.pull (fst ..) p.x) (m := q.k) (n := p.k) (by simp [q.par]) (by simp [p.par]),
    by simpa [Arrow.times_eq] using charge_comm ((Arrow.snd p.W _).pull_cycles q.mem).2 ((Arrow.fst ..).pull_cycles p.mem).2⟩

theorem assoc (p q r : Pair γ) : Iso 1 ((p.mul q).mul r) (p.mul (q.mul r)) := ⟨.lift (.comp (.fst ..) (.fst ..)) (.lift (.comp (.fst ..) (.snd ..)) (.snd ..)), 1, 1,
  ⟨_, ((isBlock_fst ..).comp (isBlock_fst ..)).lift (((isBlock_fst ..).comp (isBlock_snd ..)).lift (isBlock_snd ..)), (Equiv.sumAssoc ..).symm.bijective⟩,
  by convert (α_ p.W q.W r.W).isIso_hom; apply hom_ext; simp; apply hom_ext <;> simp, by simp [Obj.dim_tensor, add_assoc], by simp [Arrow.times_eq, mul_assoc]⟩

variable {p q : Pair γ} {ε : ℂ}

theorem Iso.mul (r) : Iso ε p q → Iso ε (p.mul r) (q.mul r) := fun ⟨e, c, d, ⟨_, b, i⟩, _, h⟩ => ⟨.lift (.comp (.fst ..) e) (.snd ..), c, d,
  ⟨_, ((isBlock_fst ..).comp b).lift (isBlock_snd ..), i.sumMap Function.bijective_id⟩,
  by convert (inferInstance : IsIso (e.hom ▷ r.W)); apply hom_ext <;> simp, by simp [Obj.dim_tensor, Arrow.times_eq, h]; simp [← H.pull_pull, h]⟩

def value (p : Pair γ) : ℂ := (p.x * C.cls p.W p.a).chi

theorem Iso.value : Iso ε p q → q.value C = ε * p.value C := fun ⟨e, c, d, ⟨_, b, i⟩, _, dim, sq, x, a⟩ => by
  have : H.pull e.hom (C.cls _ q.a) = C.cls _ (e.pull q.a) := by
    by_cases z : q.m = 0
    · exact (C.cls_block e dim b i (z ▸ q.mem)).symm
    · rw [C.cls_eq_zero_of_mem_cycles_ne_zero q.mem z, C.cls_eq_zero_of_mem_cycles_ne_zero (e.pull_cycles q.mem) z, map_zero]
  exact (chi_iso (asIso e.hom) dim).symm.trans (by simp [Pair.value, this, x, a, ← sq]; ring)

theorem value_eq_zero_of_m_ne_zero (n : p.m ≠ 0) : p.value C = 0 := by simp [value, C.cls_eq_zero_of_mem_cycles_ne_zero p.mem n]

theorem value_odd (n : Odd p.k) : p.value C = 0 := chi_odd (by simp [p.par, n.neg_one_zpow])

theorem value_wrong (n : Odd (p.k + p.m)) : (p.mul q).value C = 0 := by_contra fun nz => by
  have z : (p.mul q).m = 0 := not_not.1 (mt (value_eq_zero_of_m_ne_zero C) nz)
  have e : (p.mul q).x.par = (p.mul q).x := by rw [(p.mul q).par, (Int.not_odd_iff_even.1 (mt (value_odd C) nz)).neg_one_zpow, one_smul]
  refine mul_self_ne_zero.2 nz ((C.cls_even (z ▸ (p.mul q).mem) (z ▸ (p.mul q).mem) e e).symm.trans (?_ : ((p.mul q).mul (p.mul q)).value C = 0))
  have step {ε p q} (h : Iso ε p q) (z : p.value C = 0) : q.value C = 0 := by rw [h.value C, z, mul_zero]
  have := ((comm p p).mul (q.mul q)).value C
  rw [← zpow_add₀ (by simp), Odd.neg_one_zpow (by simpa [Int.odd_add, Int.even_mul, Int.odd_mul] using n), neg_one_mul, CharZero.eq_neg_self_iff] at this
  have := step (comm ..) (step (assoc ..) this)
  rw [((assoc p q q).mul p).value C, one_mul] at this
  exact step (comm ..) (step ((comm ..).mul _) (step (comm ..) (step (assoc ..) this)))

end Pair

theorem sign_induction {W : Obj} {P : (super γ).H W → Prop} (m : ℤ) (add : ∀ a b, P a → P b → P (a + b)) (right : ∀ x, x.par = (-1 : ℂ) ^ m • x → P x)
    (wrong : ∀ x, x.par = (-1 : ℂ) ^ (m + 1) • x → P x) (x) : P x := by
  by_cases e : Even m <;> simp only [neg_one_zpow_eq_ite, Int.even_add_one, e] at right wrong <;> simp at right wrong
  exacts [par_induction x add right wrong, par_induction x add wrong right]

theorem eq_cross {V W : Obj} {u : (super γ).H (V ⊗ W)} {a b} {m n : ℤ} (p : H.par a = (-1 : ℂ) ^ m • a) (q : H.par b = (-1 : ℂ) ^ n • b) (r : u.par = (-1 : ℂ) ^ (m + n) • u)
    (right : ∀ x y, H.par x = (-1 : ℂ) ^ m • x → H.par y = (-1 : ℂ) ^ n • y → (H.pull (snd ..) y * H.pull (fst ..) x * u).chi = (x * a).chi * (y * b).chi)
    (wrong : ∀ x y (k : ℤ), H.par x = (-1 : ℂ) ^ (m + 1) • x → H.par y = (-1 : ℂ) ^ k • y → (H.pull (snd ..) y * H.pull (fst ..) x * u).chi = 0) : u = cross a b := by
  refine ext_nest (sign_induction m (by simp +contextual only [map_add, add_mul, mul_add, implies_true]) (fun x h => ?_) fun x h => ?_) <;>
    refine sign_induction n (by simp +contextual only [map_add, add_mul, mul_add, implies_true]) (fun y k => ?_) (fun y k => ?_) <;> rw [chi_nest]
  · exact right x y h k
  · rw [chi_odd (x := y * b), mul_zero, chi_odd] <;> simp [h, k, q, r, zpow_add₀, smul_smul, sign_sq]
    rw [mul_mul_mul_comm, sign_sq, sign_sq, one_mul, one_smul]
  all_goals rw [wrong x y _ h k, chi_odd (by simp [h, p, zpow_add₀, smul_smul, sign_sq]), zero_mul]

theorem Currents.cls_times {V W : Obj} [V.HasMovingFactors] [W.HasMovingFactors] {a b} (h : a ∈ cycles V.S 0) (k : b ∈ cycles W.S 0) : C.cls (V ⊗ W) (times a b) = cross (C.cls V a) (C.cls W b) :=
  eq_cross (m := 0) (n := 0) (by simp) (by simp) (by simp) (fun x y p q => C.cls_even h k (by simpa using p) (by simpa using q))
    fun x y _ p q => Pair.value_wrong C (p := ⟨V, _, _, x, a, p, h⟩) (q := ⟨W, _, _, y, b, q, k⟩) (by simp)

theorem Pair.value_mul (p q : Pair γ) (z : p.m = 0) : (p.mul q).value C = p.value C * q.value C := by
  by_cases n : q.m = 0
  · exact (congrArg (fun y => H.chi (_ * y)) (C.cls_times (z ▸ p.mem) (n ▸ q.mem))).trans chi_nest
  · rw [value_eq_zero_of_m_ne_zero C n, value_eq_zero_of_m_ne_zero C (by simpa [z]), mul_zero]

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels] [C.Supports]

theorem Currents.cls_pull {V W : Obj} [V.HasMovingFactors] [W.HasMovingFactors] (f : Arrow V W) {b} (h : b ∈ cycles _ 0) : C.cls V (f.pull b) = H.pull f.hom (C.cls W b) := by
  have u := C.cls_times (f.pull_cycles h) (one_cycles (S := W.S))
  have v := C.cls_times (one_cycles (S := V.S)) h
  simp only [Arrow.times_eq, cross, C.cls_one, map_one, mul_one, one_mul] at u v
  have := C.graph f h
  rwa [map_sub, Arrow.pull_comp, u, v, map_sub, H.pull_pull, H.pull_pull, lift_fst, lift_snd, H.pull_id, sub_eq_zero] at this

theorem exists_slice {W U : Obj} (y) (u : (super γ).H (W ⊗ U)) : ∃ z, ∀ {V} (f : V ⟶ W) x,
    (H.pull (snd ..) y * H.pull (fst ..) x * H.pull (lift (fst .. ≫ f) (snd ..)) u).chi = (x * H.pull f z).chi := by
  induction u using H.box_induction with
  | add _ _ a b => exact let ⟨z, a⟩ := a; let ⟨w, b⟩ := b; ⟨z + w, by simp [mul_add, a, b]⟩
  | box a b => exact ⟨(y * b).chi • a, fun f x => by simpa [cross] using (chi_nest (x := x) (y := y) (x' := H.pull f a) (y' := b)).trans (mul_comm ..)⟩

set_option maxHeartbeats 800000 in
instance : Nonempty (Classes C) := by
  obtain ⟨v, -⟩ := exists_pt (P := space 0) (x := 1) ⟨0, one_ne_zero⟩ nofun
  have g : 𝟙_ Obj ⟶ obj (space 0) := { map := v.fromPoint, linear := ⟨v.eval.commutes⟩, moderate := ⟨0, fun _ _ => Variety.Generated.zero⟩ }
  let _ : Mul {p : Pair γ // p.k = p.m} := ⟨fun p q => ⟨p.1.mul q, congrArg₂ (· + ·) p.2 q.2⟩⟩
  obtain ⟨J, mul, zero, h⟩ := exists_references (P := {p : Pair γ // p.k = p.m}) (q := (·.1.m)) (I := (·.1.value C)) (r := (Pair.Iso 1 ·.1 ·.1)) (fun _ _ => rfl)
    (fun p q => by have := p.1.comm q; rwa [p.2, q.2, sign_sq] at this) (fun p q r => p.1.assoc q r) (fun r => Pair.Iso.mul r.1) (fun h => by simp [h.value C])
    (fun _ => Pair.value_eq_zero_of_m_ne_zero C) (fun p q => p.1.value_mul C q) (fun m => ⟨⟨⟨obj (space 0), m, m, 0, 0, by simp, zero_mem _⟩, rfl⟩, rfl⟩)
    fun c => ⟨⟨⟨_, 0, 0, c • toH γ (Λ.push g.map 1), 1, by rw [map_smul, par_toH, zpow_zero, one_smul], one_cycles⟩, rfl⟩, rfl, by
      simp only [Pair.value]; rw [C.cls_one, smul_mul_assoc, map_smul, chi_push_mul, map_one (H.pull g), mul_one, chi_toH, show Λ.chi _ = 1 from (normal_scaled γ).chi_unit]; simp⟩
  choose t charge val using h
  have exist (m) (W : Obj) [W.HasMovingFactors] : ∃ s : Form W.S →ₗ[ℂ] (super γ).H W, ∀ x a, (x * s a).chi = (H.pull (snd ..) (t m).1.x * H.pull (fst ..) x * C.cls _ (times a (t m).1.a)).chi :=
    (exists_dual γ W).elim fun D h => ⟨D ∘ₗ .mk₂ ℂ (fun a x => (H.pull (snd ..) (t m).1.x * H.pull (fst ..) x * C.cls _ (times a (t m).1.a)).chi)
      (by simp [Arrow.times_eq, add_mul, mul_add]) (by simp [Arrow.times_eq]) (by simp [add_mul, mul_add]) (by simp), fun _ _ => h ..⟩
  choose s spec using exist
  have par (m) (W : Obj) [W.HasMovingFactors] (a) : (s m W a).par = (-1 : ℂ) ^ m • s m W a := ext_dual fun x => by
    rw [← chi_par, map_mul H.par, H.par_par, mul_smul_comm, map_smul, spec, spec, ← chi_par]; simp [(t m).1.par, (t m).2, charge, ← inv_zpow]
  have key {W : Obj} [W.HasMovingFactors] {m x a} (p h) : (x * s m W a).chi = J ⟨⟨W, m, m, x, a, p, h⟩, rfl⟩ := (spec ..).trans (val m ⟨⟨W, m, m, x, a, p, h⟩, rfl⟩ rfl).symm
  refine ⟨s, fun h => ext_even (by simpa using par 0 ..) C.par_cls fun x => (key (by simp) h).trans (zero _ rfl), fun h => ext_dual fun x => ?_,
    fun h n => ext_dual fun x => ?_, par _ _ _, fun f m a h => ext_dual fun x => ?_, fun {V W _ _ m n a b} h k => eq_cross (par ..) (par ..) (par ..) (fun x y p q => ?_) fun x y _ p q => ?_⟩
  · rw [spec, Arrow.times_eq, C.cls_exact (exact_mul (a := (Arrow.fst ..).pull _) (IsMap.pull_exact _ h) ((Arrow.snd ..).pull_cycles (t _).1.mem).1)]; simp
  · rw [spec, C.cls_eq_zero_of_mem_cycles_ne_zero (times_cycles h (t _).1.mem) (by rw [charge]; omega)]; simp
  · have := C.cls_pull (.lift (.comp (.fst ..) f) (.snd ..)) (b := times a (t m).1.a) (recast (times_cycles h (t m).1.mem) (by simp [charge]))
    rw [Arrow.times_eq, map_mul, Arrow.pull_fst, Arrow.pull_snd, Arrow.pull_comp, ← Arrow.times_eq, ← Arrow.times_eq] at this
    obtain ⟨z, e⟩ := exists_slice (t m).1.x (C.cls _ (times a (t m).1.a))
    rw [spec, this, show s m _ a = z from ext_dual fun x => by simpa [spec] using e (𝟙 _) x]; exact e f.hom x
  · rw [key p h, key q k, ← mul]; exact key ..
  · have := (Pair.assoc ⟨V, _, _, x, a, p, h⟩ ⟨W, _, _, y, b, q, k⟩ (t (m + n))).value C
    rw [Pair.value_wrong C (p := ⟨V, _, _, x, a, p, h⟩) ⟨m, by simp only; omega⟩, one_mul] at this
    dsimp only [Pair.value] at this
    rw [spec, ← this]

end Arakelov.Hodge
