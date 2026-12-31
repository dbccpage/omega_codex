import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Models

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal.Gluing
open Rigidity WithZero Point
open Polynomial (aeval)

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}
  (X : Gluing k E) (j : Coordinate k G n E) (W : Cover G n k) (Δ : Polynomial k) (P : Point k E) {w f : E} {δ ε : E →ₗ[k] E}

structure IsDerivationAt (δ : E →ₗ[k] E) : Prop where
  leibniz : ∀ v w, j.expand v ∈ W.ring → j.expand w ∈ W.ring → δ (v * w) - v * δ w - w * δ v ∈ X.regular P
  continuous : ∃ m, ∀ w, j.expand w ∈ W.ring → w ∈ P.stalk m → w ∈ (X.partner P).stalk m → δ w ∈ X.regular P

structure IsTorsionDerivation (δ : E →ₗ[k] E) : Prop where
  leibniz : ∀ v w, j.expand v ∈ W.ring → j.expand w ∈ W.ring → j.expand (δ (v * w) - v * δ w - w * δ v) ∈ W.ring
  mul_apply : ∀ w, j.expand w ∈ W.ring → j.expand (δ w * aeval j.x Δ) ∈ W.ring
  apply_mul : ∀ w, j.expand w ∈ W.ring → j.expand (δ (aeval j.x Δ * w)) ∈ W.ring

theorem exists_simplePole : ∃ τ, τ - P.power 1 ∈ P.stalk 0 ∧ (P ∈ X.branches → τ ∈ (X.partner P).stalk 0) := by
  classical
  obtain ⟨τ, h⟩ := exists_approximation {P, X.partner P} (Pi.single P (P.power 1)) 0
  exact ⟨τ, by simpa using mem_of_valuation (h P (by simp)),
    fun e => by simpa [partner_ne e] using mem_of_valuation (h (X.partner P) (by simp))⟩

def nodeDerivation : E →ₗ[k] E := ((X.partner P).coeff (-1)).smulRight (X.exists_simplePole P).choose +
  (P.coeff (-1)).smulRight (X.exists_simplePole (X.partner P)).choose

variable {X j W Δ P}

theorem nodeDerivation_partner : X.nodeDerivation (X.partner P) = X.nodeDerivation P := by
  simp only [nodeDerivation, partner_partner]; exact add_comm ..

theorem nodeDerivation_sub_mem (e : P ∈ X.branches) (w : E) :
    X.nodeDerivation P w - (X.partner P).coeff (-1) w • P.power 1 ∈ P.stalk 0 := by
  rw [nodeDerivation, LinearMap.add_apply, add_sub_right_comm, LinearMap.smulRight_apply, ← smul_sub]
  exact add_mem (Submodule.smul_mem _ _ (X.exists_simplePole P).choose_spec.1) (Submodule.smul_mem _ _
    ((congrArg (stalk · 0) (X.partner_partner P)).le ((X.exists_simplePole _).choose_spec.2 (partner_mem e))))

theorem nodeDerivation_mem (e : P ∈ X.branches) (w : E) :
    X.nodeDerivation P w ∈ P.stalk 1 ∧ P.coeff 1 (X.nodeDerivation P w) = (X.partner P).coeff (-1) w :=
  have := nodeDerivation_sub_mem e w
  ⟨(Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (P.power_mem 1))).1 (mem_of_le this),
    by simpa using coeff_congr (l := 1) this⟩

theorem IsDerivationAt.sub_smul (h : X.IsDerivationAt j W P δ) (h' : X.IsDerivationAt j W P ε) (a : k) :
    X.IsDerivationAt j W P (δ - a • ε) := by
  obtain ⟨h₁, l, h₂⟩ := h
  obtain ⟨h₃, m, h₄⟩ := h'
  refine ⟨fun v w hv hw => ?_, min l m, fun w hw b c =>
    sub_mem (h₂ w hw (mem_of_le b) (mem_of_le c)) (Submodule.smul_mem _ a (h₄ w hw (mem_of_le b) (mem_of_le c)))⟩
  convert sub_mem (h₁ v w hv hw) (Submodule.smul_mem _ a (h₃ v w hv hw)) using 1
  simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  simp only [Algebra.smul_def]; ring

variable (j P) in
theorem exists_mul_derivation_mem (ξ : E) (l : ℤ) : ∃ m, ∀ w ∈ P.stalk m, ξ * derivation k j.x w ∈ P.stalk l :=
  let ⟨b, hb⟩ := P.exists_mem_stalk ξ
  ⟨l - b - 1 - P.ordDiff j.x, fun _ h => Point.mul_mem hb (derivation_mem j.isNonconstant h)⟩

theorem isDerivationAt_vectorField (ξ : E) : X.IsDerivationAt j W P (ξ • derivation k j.x).toLinearMap := by
  obtain ⟨l, hl⟩ := exists_mul_derivation_mem j P ξ (-1)
  obtain ⟨m, hm⟩ := exists_mul_derivation_mem j (X.partner P) ξ (-1)
  exact ⟨fun v w _ _ => by simp [mul_add, mul_left_comm], min l m,
    fun w _ a b => mem_regular_of_vanishing (hl w (mem_of_le a)) (hm w (mem_of_le b))⟩

namespace Presents
variable (H : X.Presents j W)
include H

theorem isDerivationAt_node (e : P ∈ X.branches) : X.IsDerivationAt j W P (X.nodeDerivation P) := by
  refine ⟨fun v w hv hw => ?_, -2, fun w _ a b => by simp [nodeDerivation, coeff_eq_zero (l := -1) a, coeff_eq_zero (l := -1) b]⟩
  have van {w} (hw : j.expand w ∈ W.ring) {P} (e : P ∈ X.branches) := sub_eval_mem (j.mem_stalk_of_mem_ring hw (H.finite P e))
  have lin {P} (e : P ∈ X.branches) : P.coeff (-1) (v * w) = P.eval v * P.coeff (-1) w + P.eval w * P.coeff (-1) v := by
    have := coeff_eq_zero (l := -1) (Point.mul_mem (van hv e) (van hw e) le_rfl)
    simp [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub] at this
    linear_combination this
  have key {P} (e : P ∈ X.branches) :
      let f := X.nodeDerivation P (v * w) - v * X.nodeDerivation P w - w * X.nodeDerivation P v
      f ∈ P.stalk 0 ∧ P.eval f = -(P.coeff (-1) v * (X.partner P).coeff (-1) w + P.coeff (-1) w * (X.partner P).coeff (-1) v) := by
    intro f
    have : f = -((v - algebraMap k E (P.eval v)) * X.nodeDerivation P w + (w - algebraMap k E (P.eval w)) * X.nodeDerivation P v) := by
      simp only [f, nodeDerivation, LinearMap.add_apply, LinearMap.smulRight_apply, lin e, lin (partner_mem e),
        H.eval_partner hv, H.eval_partner hw, Algebra.smul_def, map_add, map_mul]
      ring
    have N := nodeDerivation_mem e
    rw [this, map_neg, map_add, coeff_mul (van hv e) (N w).1, coeff_mul (van hw e) (N v).1]
    exact ⟨neg_mem (add_mem (Point.mul_mem (van hv e) (N w).1) (Point.mul_mem (van hw e) (N v).1)), by simp [N]⟩
  have := key (partner_mem e)
  rw [nodeDerivation_partner, partner_partner] at this
  exact X.mem_regular.2 ⟨(key e).1, this.1, this.2.trans (.trans (by ring) (key e).2.symm)⟩

theorem exists_mul_mem (h₁ : f ∈ P.stalk (-1)) (h₂ : f ∈ (X.partner P).stalk (-1)) (hP : j.x ∈ P.stalk 0) (m : ℤ) :
    ∃ s, j.expand s ∈ W.ring ∧ j.expand (s * f) ∈ W.ring ∧ s - 1 ∈ P.stalk m ∧ s - 1 ∈ (X.partner P).stalk m := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_of_eventually
    ((eventually_mem_stalk k f).and (insert P X.branches).eventually_cofinite_notMem)
  choose b hb using fun Q : Point k E => Q.exists_mem_stalk f
  obtain ⟨s, a, c⟩ := j.isNonconstant.exists_approximation T (fun Q => algebraMap k E (if Q = P ∨ Q = X.partner P then 1 else 0))
    fun Q => min m (-b Q - 1)
  have sub {Q} (e : Q ∈ X.branches) : Q ∈ T := by grind
  have reg (Q : Point k E) (fin : j.x ∈ Q.stalk 0) : s ∈ Q.stalk 0 := by
    by_cases e : Q ∈ T
    exacts [(Submodule.sub_mem_iff_left _ (Point.algebraMap_mem _)).1 (mem_of_le (a Q e fin)), c Q e fin]
  have van (Q : Point k E) (e : Q ∈ T) (fin : j.x ∈ Q.stalk 0) : s * f ∈ Q.stalk (-1) := by
    have := a Q e fin
    split_ifs at this with h
    · exact Point.mul_mem (m := -1) (reg Q fin) (h.elim (· ▸ h₁) (· ▸ h₂))
    · rw [map_zero, sub_zero] at this; exact Point.mul_mem this (hb Q)
  refine ⟨s, H.mem_ring_iff.2 ⟨reg, fun Q e => ?_⟩, H.mem_ring_of_eval (fun Q fin => ?_) fun Q e =>
    coeff_eq_zero (van Q (sub e) (H.finite Q e)), by simpa using mem_of_le (m := m) (a P (by grind) hP),
    by simpa using mem_of_le (m := m) (a _ (by grind [partner_eq, partner_mem]) (H.finite_partner hP))⟩
  · have (Q : Point k E) (e) := eval_eq_of_sub_mem (mem_of_le (a Q (sub e) (H.finite Q e)))
    simp [this, e, partner_eq_iff, or_comm]
  by_cases e : Q ∈ T
  exacts [mem_of_le (van Q e fin), Point.mul_mem (reg Q fin) (hT Q e).1]

theorem exists_localCoordinate (P : Point k E) : ∃ u, j.x ∈ P.stalk 0 → j.expand u ∈ W.ring ∧ u ∈ P.stalk (-1) ∧
    P.coeff (-1) u = 1 ∧ (P ∈ X.branches → u ∈ (X.partner P).stalk (-2 * P.ordDiff j.x - 4)) := by
  by_cases! hP : j.x ∉ P.stalk 0
  · simp [hP]
  have := ordDiff_nonneg j.isNonconstant hP
  obtain ⟨u, a, b, c⟩ := H.exists_single hP (P.power_mem _) {X.partner P} (-2 * P.ordDiff j.x - 4)
  exact ⟨u, fun _ => ⟨a, (valuation_eq_of_sub_mem (P.valuation_power _) b).le, by simpa using coeff_congr (l := -1) b,
    fun e => c _ (by simp) (partner_ne e) (H.finite_partner hP)⟩⟩

def localCoordinate (P : Point k E) : E := (H.exists_localCoordinate P).choose

theorem localCoordinate_spec (hP : j.x ∈ P.stalk 0) : j.expand (H.localCoordinate P) ∈ W.ring ∧
    H.localCoordinate P ∈ P.stalk (-1) ∧ P.coeff (-1) (H.localCoordinate P) = 1 ∧
      (P ∈ X.branches → H.localCoordinate P ∈ (X.partner P).stalk (-2 * P.ordDiff j.x - 4)) :=
  (H.exists_localCoordinate P).choose_spec hP

theorem apply_mem_regular (hP : j.x ∈ P.stalk 0) (h : X.IsDerivationAt j W P δ) (h₁ : δ (H.localCoordinate P) ∈ X.regular P)
    (h₂ : δ (H.localCoordinate (X.partner P)) ∈ X.regular P) (hw : j.expand w ∈ W.ring) : δ w ∈ X.regular P := by
  let R := W.ring.comap j.expand
  have reg {w} (hw : w ∈ R) := (H.mem_ring w).1 hw P hP
  let S : Subalgebra k E := (R.toSubmodule ⊓ (X.regular P).comap δ).toSubalgebra
    ⟨R.one_mem, by simpa using h.leibniz 1 1 R.one_mem R.one_mem⟩ fun v w hv hw => ⟨R.mul_mem hv.1 hw.1, by
      simpa using add_mem (add_mem (h.leibniz v w hv.1 hw.1) (mul_mem_regular (reg hw.1) hv.2)) (mul_mem_regular (reg hv.1) hw.2)⟩
  have step (i : ℕ) (Q : Point k E) (fin : j.x ∈ Q.stalk 0) (hS : δ (H.localCoordinate Q) ∈ X.regular P) (f)
      (hf : f ∈ Q.stalk (-i - 1)) : ∃ s ∈ S, f - s ∈ Q.stalk (-i - 2) ∧ (Q ∈ X.branches → s ∈ (X.partner Q).stalk (-i - 2)) := by
    obtain ⟨a, b, c, d⟩ := H.localCoordinate_spec fin
    have := ordDiff_nonneg j.isNonconstant fin
    exact ⟨Q.coeff ((i + 1 : ℕ) * -1) f • H.localCoordinate Q ^ (i + 1), S.smul_mem (S.pow_mem ⟨a, hS⟩ _) _,
      mem_of_coeff (sub_mem (mem_of_le hf) (Submodule.smul_mem _ _ (Point.pow_mem b _)))
        (by rw [map_sub, map_smul, coeff_pow b, c]; simp),
      fun e => Submodule.smul_mem _ _ (mem_of_le (Point.pow_mem (mem_of_le (m := -2) (d e)) _))⟩
  have dense (i : ℕ) : ∃ s ∈ S, w - s ∈ P.stalk (-i - 1) ∧ w - s ∈ (X.partner P).stalk (-i - 1) := by
    induction i with
    | zero => exact ⟨_, S.algebraMap_mem _, sub_eval_mem (reg hw).1, H.eval_partner hw P ▸ sub_eval_mem (reg hw).2.1⟩
    | succ i ih =>
      obtain ⟨s, hs, a, b⟩ := ih
      obtain ⟨u, hu, a, a'⟩ := step i P hP h₁ _ a
      by_cases! e : P ∉ X.branches
      · exact ⟨s + u, add_mem hs hu, by rw [partner_eq e, and_self, ← sub_sub]; exact mem_of_le a⟩
      obtain ⟨v, hv, b, b'⟩ := step i _ (H.finite_partner hP) h₂ _ b
      rw [partner_partner] at b'
      refine ⟨s + u + v, add_mem (add_mem hs hu) hv, ?_⟩
      simp only [← sub_sub]
      exact ⟨mem_of_le (sub_mem a (b' (partner_mem e))), sub_right_comm _ v u ▸ mem_of_le (sub_mem b (a' e))⟩
  obtain ⟨m, hm⟩ := h.continuous
  obtain ⟨s, hs, a, b⟩ := dense m.natAbs
  simpa using add_mem (hm _ (R.sub_mem hw hs.1) (mem_of_le a) (mem_of_le b)) (hs.2 : δ s ∈ _)

open Classical in
def nodeCoeff (P : Point k E) : (E →ₗ[k] E) →ₗ[k] k :=
  if P ∈ X.branches then P.coeff 1 ∘ₗ LinearMap.applyₗ (H.localCoordinate (X.partner P)) else 0

theorem nodeCoeff_of_mem (e : P ∈ X.branches) : H.nodeCoeff P δ = P.coeff 1 (δ (H.localCoordinate (X.partner P))) := by
  simp [nodeCoeff, e]

theorem nodeCoeff_of_notMem (e : P ∉ X.branches) : H.nodeCoeff P = 0 := by simp [nodeCoeff, e]

end Presents

namespace Models
variable (H : X.Models j W Δ)
include H

theorem mem_of_mul_branch (hP : j.x ∈ P.stalk 0) {m : ℤ} (h : f * aeval j.x Δ ∈ P.stalk m) :
    f ∈ P.stalk (m + 2 * P.ordDiff j.x + 2) := by
  have : Δ.rootMultiplicity (P.eval j.x) ≤ 2 := not_lt.1 fun ha => by
    obtain ⟨Q, e, h⟩ := H.one_lt_rootMultiplicity_iff.1 (one_lt_two.trans ha)
    exact ha.ne' (h ▸ H.branch.node Q e)
  exact mem_of_le ((mul_mem_iff (valuation_aeval j.isNonconstant hP H.branch.monic.ne_zero)).1 h)
    (by nlinarith [ordDiff_nonneg j.isNonconstant hP])

variable (h : IsTorsionDerivation j W Δ δ)
include h

theorem apply_mem_stalk (hP : j.x ∈ P.stalk 0) (hw : j.expand w ∈ W.ring) : δ w ∈ P.stalk (2 * P.ordDiff j.x + 2) :=
  mem_of_le (H.mem_of_mul_branch hP (j.mem_stalk_of_mem_ring (h.mul_apply w hw) hP))

theorem apply_mem_of_small (hP : j.x ∈ P.stalk 0) (hw : j.expand w ∈ W.ring) (h₁ : w ∈ P.stalk (-2 * P.ordDiff j.x - 3))
    (h₂ : w ∈ (X.partner P).stalk (-2 * P.ordDiff j.x - 3)) : δ w ∈ X.regular P := by
  have hP' := H.finite_partner hP
  have := H.ordDiff_partner P
  obtain ⟨f, e⟩ := exists_eq_mul_left_of_dvd ((j.isNonconstant.isUnit_aeval H.branch.monic.ne_zero).dvd (a := w))
  obtain ⟨s, a, b, c, d⟩ := H.exists_mul_mem (mem_of_le (H.mem_of_mul_branch hP (e ▸ h₁)))
    (mem_of_le (H.mem_of_mul_branch hP' (e ▸ h₂))) hP (-2 * P.ordDiff j.x - 3)
  have reg {w} (hw) := (H.mem_ring w).1 hw P hP
  have := reg (h.apply_mul _ b)
  rw [mul_rotate', ← e] at this
  convert sub_mem (sub_mem this (reg (h.leibniz s w a hw))) (mem_regular_of_vanishing
    (add_mem (Point.mul_mem c (H.apply_mem_stalk h hP hw)) (Point.mul_mem h₁ (H.apply_mem_stalk h hP a)))
    (add_mem (Point.mul_mem d (H.apply_mem_stalk h hP' hw)) (Point.mul_mem h₂ (H.apply_mem_stalk h hP' a)))) using 1
  ring

theorem node_equation (e : P ∈ X.branches) :
    let f := H.localCoordinate P * δ (H.localCoordinate (X.partner P)) + H.localCoordinate (X.partner P) * δ (H.localCoordinate P)
    δ (H.localCoordinate (X.partner P)) ∈ P.stalk 1 ∧ f ∈ X.regular P ∧ P.eval f = H.nodeCoeff P δ := by
  intro f
  have hP := H.finite P e
  obtain ⟨a, b, c, d⟩ := H.localCoordinate_spec hP
  obtain ⟨a', b', -, d'⟩ := H.localCoordinate_spec (H.finite_partner hP)
  rw [partner_partner, H.ordDiff_partner, partner_mem_iff] at d'
  have reg : f ∈ X.regular P := by
    simpa [sub_sub] using sub_mem (H.apply_mem_of_small h hP ((W.ring.comap j.expand).mul_mem a a') (Point.mul_mem b (d' e))
      (Point.mul_mem (d e) b')) ((H.mem_ring _).1 (h.leibniz _ _ a a') P hP)
  have small := Point.mul_mem (r := -1) (d' e) (H.apply_mem_stalk h hP a)
  have := (Submodule.add_mem_iff_left _ (mem_of_le small)).1 reg.1
  rw [mul_comm, mul_mem_iff (valuation_eq b (by simp [c]))] at this
  exact ⟨this, reg, by rw [map_add, coeff_eq_zero small, coeff_mul b this, c, H.nodeCoeff_of_mem e]; simp⟩

theorem nodeCoeff_partner (P : Point k E) : H.nodeCoeff (X.partner P) δ = H.nodeCoeff P δ := by
  by_cases! e : P ∉ X.branches
  · rw [partner_eq e]
  obtain ⟨-, a, b⟩ := H.node_equation h e
  rw [← b, ← Gluing.eval_partner a, ← (H.node_equation h (partner_mem e)).2.2, partner_partner, add_comm]

theorem exists_vectorField : ∃ ξ, ∀ w, j.expand w ∈ W.ring → ∀ P : Point k E, j.x ∈ P.stalk 0 →
    δ w - H.nodeCoeff P δ • X.nodeDerivation P w - ξ * derivation k j.x w ∈ X.regular P := by
  have hx := j.isNonconstant
  obtain ⟨ε, hε⟩ : ∃ ε : Point k E → E →ₗ[k] E, ∀ P, ε P = δ - H.nodeCoeff P δ • X.nodeDerivation P := ⟨_, fun _ => rfl⟩
  have symm (P : Point k E) : ε (X.partner P) = ε P := by rw [hε, hε, H.nodeCoeff_partner h, nodeDerivation_partner]
  have smooth {P} (e : P ∉ X.branches) : ε P = δ := by simp [hε, H.nodeCoeff_of_notMem e]
  obtain ⟨i, hi⟩ := (hx.isUnit_aeval H.branch.monic.ne_zero).exists_right_inv
  obtain ⟨T, hT⟩ := exists_finset_of_eventually ((eventually_mem_stalk k i).and (X.eventually_canonical j.x))
  have sub {P} (e : P ∈ X.branches) : P ∈ T := by_contra fun n => (H.canonical_pos e).ne' (hT P n).2
  have val {P : Point k E} (fin : j.x ∈ P.stalk 0) :
      P.valuation (derivation k j.x (H.localCoordinate P)) = exp (-1 + 1 + P.ordDiff j.x) :=
    let ⟨_, b, c, _⟩ := H.localCoordinate_spec fin
    valuation_derivation hx (valuation_eq b (by simp [c])) (by simp)
  choose inv hinv using fun P => exists_inverse k (derivation k j.x (H.localCoordinate P))
  let a (P : Point k E) := ε P (H.localCoordinate P) - algebraMap k E ((X.partner P).eval (ε P (H.localCoordinate P)))
  obtain ⟨ξ, h₁, h₂⟩ := hx.exists_approximation T (fun P => a P * inv P) fun P => -P.ordDiff j.x - 1
  have near {P} (e : P ∈ T) (fin : j.x ∈ P.stalk 0) : a P - ξ * derivation k j.x (H.localCoordinate P) ∈ P.stalk (-1) := by
    convert sub_mem ((hinv P P _ (val fin)).2 (a P) (-1)) (Point.mul_mem (h₁ P e fin) (val fin).le) using 1
    ring
  have cross {P} (e : P ∈ X.branches) : ε P (H.localCoordinate (X.partner P)) ∈ P.stalk 0 ∧
      ξ * derivation k j.x (H.localCoordinate (X.partner P)) ∈ P.stalk (-1) := by
    have fin := H.finite P e
    have := ordDiff_nonneg hx fin
    obtain ⟨-, -, c, d⟩ := H.localCoordinate_spec (H.finite_partner fin)
    rw [partner_partner, H.ordDiff_partner, partner_mem_iff] at d
    have N := nodeDerivation_mem e
    have : a P ∈ P.stalk (2 * P.ordDiff j.x + 2) := sub_mem (hε P ▸ sub_mem (H.apply_mem_stalk h fin (H.localCoordinate_spec fin).1)
      (Submodule.smul_mem _ _ (mem_of_le (N _).1))) (mem_of_le (Point.algebraMap_mem _))
    rw [hε]
    exact ⟨mem_of_coeff (m := 1) (sub_mem (H.node_equation h e).1 (Submodule.smul_mem _ _ (N _).1))
      (by simp [N, c, H.nodeCoeff_of_mem e]), Point.mul_mem ((mul_mem_iff (val fin)).1
        ((Submodule.sub_mem_iff_right _ this).1 (mem_of_le (near (sub e) fin)))) (derivation_mem hx (d e))⟩
  have gen {P : Point k E} (fin : j.x ∈ P.stalk 0) : ε P (H.localCoordinate P) - ξ * derivation k j.x (H.localCoordinate P) ∈ X.regular P := by
    by_cases! m : P ∉ T
    · have := X.canonical_bounds P j.x
      obtain ⟨b, _⟩ := hT P m
      rw [regular_of_notMem (mt sub m), smooth (mt sub m)]
      refine sub_mem ?_ (Point.mul_mem (h₂ P m fin) (val fin).le)
      simpa [mul_assoc, hi] using
        Point.mul_mem (r := 0) (j.mem_stalk_of_mem_ring (h.mul_apply _ (H.localCoordinate_spec fin).1) fin) b
    have : a P - ξ * derivation k j.x (H.localCoordinate P) ∈ X.regular P := mem_regular_of_vanishing (near m fin) <| by
      by_cases! e : P ∉ X.branches
      · rw [partner_eq e]; exact near m fin
      have := cross (partner_mem e)
      rw [partner_partner, symm] at this
      exact sub_mem (sub_eval_mem this.1) this.2
    rwa [sub_right_comm, Submodule.sub_mem_iff_left _ (by simp [mem_regular])] at this
  refine ⟨ξ, fun w hw P fin => ?_⟩
  have der : X.IsDerivationAt j W P (ε P) := by
    have : X.IsDerivationAt j W P δ :=
      ⟨fun v w a b => (H.mem_ring _).1 (h.leibniz v w a b) P fin, _, fun _ => H.apply_mem_of_small h fin⟩
    by_cases e : P ∈ X.branches
    exacts [hε P ▸ this.sub_smul (H.isDerivationAt_node e) _, (smooth e).symm ▸ this]
  simpa [hε] using H.apply_mem_regular fin (der.sub_smul (isDerivationAt_vectorField ξ) 1) (by simpa using gen fin)
    (by simpa [symm, regular_partner] using gen (H.finite_partner fin)) hw

end Models
end MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal.Gluing
