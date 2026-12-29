/-!
# JointConstraintResidual: Direct-Sum Wheeler-DeWitt (`C^1 ⊕ C^0`) & Coupled Matter-Geometry Equilibrium (`OWE-10705` / `F01`)

Synthesized and verified from the multi-provider derivation blast (`PKT_D2`, `U4`, `U5`:
`fugu-ultra-v2.0`, `gpt-6.2-astra`, `gpt-6.2-sol`, `fugu-max`).

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, zero `sorry`, `#print axioms` within `{propext, Quot.sound}`).

Formalizes:
1. **The Naive Scalar Hamiltonian Coboundary Blind Spot (`naive_wdw_hamiltonian_blind_spot`, `naive_phi`):**
   In `omegaNaive g p H = p + d_0 H`, translating the gauge shift by `a ↦ a + H` absorbs any scalar
   Hamiltonian violation `H ∈ C^0` into `im(d_0)`, leaving `IsPhi (edgeCost g (omegaNaive g p H)) m ↔ IsPhi (edgeCost g p) m`.
2. **Direct-Sum Regularization & Dual Witness Certificate (`joint_phi`, `direct_sum_wdw_dual_cert`, `sharp_receipt`):**
   Lifting to `OmegaJoint p H = (p, H) ∈ C^1 × C^0` with `DJoint g a = (d_0 a, 0)` preserves both
   the momentum quotient minimum `m` and `l1 H` (`m + l1 H`), certified by an exact rational/integer
   dual witness `(y, z)` with `d_0^T y = 0`, `|y_e| ≤ k`, `|z_v| ≤ k`.
3. **Fixed-Denominator Obstruction (`f01`) vs. Inhabited Half-Grid Coupled Matter-Geometry Equilibrium (`first_variation`, `curved_equilibrium`):**
   - On a unit integer step (`D = 1`), stiffness `K = 2` with load `-1` has no integer equilibrium (`¬ ∃ n : Int, 2*n - 1 = 0`).
   - On the cleared half-grid (`D = 2`), the coupled action `action8 x u w = 2*x^2 + u^2 + (w - u)^2 - 2*x*u`
     satisfies exact central first-variation identities for both geometry (`gradGeom x + stressEnergy u`)
     and matter phase current (`ia x u - ib u w`), and admits the inhabited curved equilibrium `(x, u, w) = (1, 2, 3)`
     where `stressEnergy u = -2 ≠ 0`, `deficit x ≠ 0`, discrete Bianchi `d2 (deficit x) = 0`, and direct-sum WDW
     residual `IsPhi (jointCost loopG ...) 0` all hold simultaneously (`OWE-10705` active finite-model split).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace OmegaCodex.ChalmersSurvival.JointConstraintResidual

abbrev Vec (n : Nat) := Fin n → Int
abbrev C0 (nV : Nat) := Vec nV
abbrev C1 (nE : Nat) := Vec nE

structure Ends (v e : Nat) where
  src : Fin e → Fin v
  dst : Fin e → Fin v

def plus {n : Nat} (b c : Vec n) : Vec n := fun i => b i + c i
def sub {n : Nat} (b c : Vec n) : Vec n := fun i => b i - c i
def tail {n : Nat} (b : Vec (n + 1)) : Vec n := fun i => b i.succ

def total : (n : Nat) → Vec n → Int
  | 0, _ => 0
  | n + 1, b => b 0 + total n (tail b)

def mag (x : Int) : Int := if 0 ≤ x then x else -x
def l1 {n : Nat} (b : Vec n) : Int := total n (fun i => mag (b i))
def dot {n : Nat} (w b : Vec n) : Int := total n (fun i => w i * b i)

def d0 {v e : Nat} (g : Ends v e) (a : C0 v) : C1 e :=
  fun i => a (g.dst i) - a (g.src i)

def omegaNaive {v e : Nat} (g : Ends v e) (p : C1 e) (H : C0 v) : C1 e :=
  plus p (d0 g H)

def OmegaJoint {v e : Nat} (p : C1 e) (H : C0 v) : C1 e × C0 v :=
  (p, H)

def DJoint {v e : Nat} (g : Ends v e) (a : C0 v) : C1 e × C0 v :=
  (d0 g a, fun _ => 0)

def edgeCost {v e : Nat} (g : Ends v e) (p : C1 e) (a : C0 v) : Int :=
  l1 (sub p (d0 g a))

def jointCost {v e : Nat} (g : Ends v e) (o : C1 e × C0 v) (a : C0 v) : Int :=
  edgeCost g o.1 a + l1 o.2

theorem joint_residual {v e : Nat} (g : Ends v e) (p : C1 e) (H a : C0 v) :
    l1 (sub p (DJoint g a).1) + l1 (sub H (DJoint g a).2) =
      jointCost g (OmegaJoint p H) a := by
  have hz : sub H (DJoint g a).2 = H := by
    funext i
    change H i - 0 = H i
    omega
  rw [hz]
  rfl

def IsPhi {A : Type} (cost : A → Int) (m : Int) : Prop :=
  ∃ a, cost a = m ∧ ∀ b, m ≤ cost b

theorem naive_wdw_hamiltonian_blind_spot {v e : Nat} (g : Ends v e)
    (p : C1 e) (H : C0 v) :
    sub (omegaNaive g p H) (d0 g H) = p ∧
    ∀ a : C0 v,
      sub (omegaNaive g p H) (d0 g (plus a H)) = sub p (d0 g a) := by
  constructor
  · funext i
    dsimp only [sub, omegaNaive, plus]
    omega
  · intro a
    funext i
    dsimp only [sub, omegaNaive, plus, d0]
    omega

theorem naive_phi {v e : Nat} (g : Ends v e) (p : C1 e)
    (H : C0 v) (m : Int) :
    IsPhi (edgeCost g (omegaNaive g p H)) m ↔ IsPhi (edgeCost g p) m := by
  have f (a : C0 v) :
      edgeCost g (omegaNaive g p H) (plus a H) = edgeCost g p a :=
    congrArg (fun b : C1 e => l1 b)
      ((naive_wdw_hamiltonian_blind_spot g p H).2 a)
  have s (b : C0 v) :
      edgeCost g (omegaNaive g p H) b = edgeCost g p (sub b H) := by
    have hb : plus (sub b H) H = b := by
      funext i
      dsimp only [plus, sub]
      omega
    have h := f (sub b H)
    rw [hb] at h
    exact h
  constructor
  · intro hm
    obtain ⟨b, hb, hmin⟩ := hm
    refine ⟨sub b H, (s b).symm.trans hb, ?_⟩
    intro a
    rw [← f a]
    exact hmin _
  · intro hm
    obtain ⟨a, ha, hmin⟩ := hm
    refine ⟨plus a H, (f a).trans ha, ?_⟩
    intro b
    rw [s b]
    exact hmin _

theorem joint_phi {v e : Nat} (g : Ends v e) (p : C1 e)
    (H : C0 v) (m : Int) :
    IsPhi (jointCost g (OmegaJoint p H)) (m + l1 H) ↔
      IsPhi (edgeCost g p) m := by
  constructor
  · intro hm
    obtain ⟨a, ha, hmin⟩ := hm
    change edgeCost g p a + l1 H = m + l1 H at ha
    refine ⟨a, by omega, ?_⟩
    intro b
    have hb := hmin b
    change m + l1 H ≤ edgeCost g p b + l1 H at hb
    omega
  · intro hm
    obtain ⟨a, ha, hmin⟩ := hm
    refine ⟨a, ?_, ?_⟩
    · change edgeCost g p a + l1 H = m + l1 H
      rw [ha]
    · intro b
      change m + l1 H ≤ edgeCost g p b + l1 H
      have hb := hmin b
      omega

theorem l1_nn : {n : Nat} → (b : Vec n) → 0 ≤ l1 b
  | 0, _ => Int.le_refl 0
  | _ + 1, b => by
    change 0 ≤ mag (b 0) + l1 (tail b)
    have h : 0 ≤ mag (b 0) := by
      unfold mag
      split <;> omega
    have ht := l1_nn (tail b)
    omega

theorem dot_sub {n : Nat} (w b c : Vec n) :
    dot w (sub b c) = dot w b - dot w c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change w 0 * (b 0 - c 0) + dot (tail w) (sub (tail b) (tail c)) =
      (w 0 * b 0 + dot (tail w) (tail b)) -
      (w 0 * c 0 + dot (tail w) (tail c))
    rw [ih (tail w) (tail b) (tail c), Int.mul_sub]
    omega

def Box {n : Nat} (k : Int) (w : Vec n) : Prop :=
  ∀ i, -k ≤ w i ∧ w i ≤ k

theorem scalar_cap (k w x : Int) (hw : -k ≤ w ∧ w ≤ k) :
    w * x ≤ k * mag x := by
  by_cases hx : 0 ≤ x
  · simpa only [mag, if_pos hx] using
      (Int.mul_le_mul_of_nonneg_right hw.2 hx)
  · have hw' : -w ≤ k := by omega
    have hx' : 0 ≤ -x := by omega
    have h := Int.mul_le_mul_of_nonneg_right hw' hx'
    simpa only [mag, if_neg hx, Int.neg_mul, Int.mul_neg, Int.neg_neg] using h

theorem box_dot (k : Int) {n : Nat} (w b : Vec n) (hw : Box k w) :
    dot w b ≤ k * l1 b := by
  induction n with
  | zero =>
    change (0 : Int) ≤ k * 0
    simp
  | succ n ih =>
    change w 0 * b 0 + dot (tail w) (tail b) ≤
      k * (mag (b 0) + l1 (tail b))
    rw [Int.mul_add]
    have h := scalar_cap k (w 0) (b 0) (hw 0)
    have ht := ih (tail w) (tail b) (fun i => hw i.succ)
    omega

def transpose0 {v e : Nat} (g : Ends v e) (y : C1 e) (a : C0 v) : Int :=
  dot y (d0 g a)

structure Terms {v e : Nat} (g : Ends v e) (k : Int)
    (y : C1 e) (z : C0 v) : Prop where
  positive : 0 < k
  closed : ∀ a, transpose0 g y a = 0
  edgeBox : Box k y
  vertexBox : Box k z

structure Receipt {v e : Nat} (g : Ends v e) (k : Int)
    (y : C1 e) (z : C0 v) : Prop where
  supplies_terms : Terms g k y z

theorem direct_sum_wdw_dual_cert {v e : Nat} (g : Ends v e)
    (k : Int) (y : C1 e) (z : C0 v) (r : Receipt g k y z)
    (p : C1 e) (H : C0 v) (a : C0 v) :
    dot y p + dot z H ≤ k * jointCost g (OmegaJoint p H) a := by
  have hr := dot_sub y p (d0 g a)
  have hc := r.supplies_terms.closed a
  change dot y (d0 g a) = 0 at hc
  rw [hc, Int.sub_zero] at hr
  have hp := box_dot k y (sub p (d0 g a)) r.supplies_terms.edgeBox
  rw [hr] at hp
  have hH := box_dot k z H r.supplies_terms.vertexBox
  change dot y p + dot z H ≤ k * (l1 (sub p (d0 g a)) + l1 H)
  rw [Int.mul_add]
  omega

def two {A : Type} (b c : A) (i : Fin 2) : A :=
  if i.val = 0 then b else c

def loopG : Ends 2 2 := ⟨two 0 1, two 1 0⟩

theorem sharp_receipt :
    Receipt loopG 2 (fun _ => 2) (two 2 (-2)) ∧
    dot (fun _ => 2) (two 3 0) + dot (two 2 (-2)) (two 2 (-1)) =
      2 * jointCost loopG (OmegaJoint (two 3 0) (two 2 (-1))) (two 0 2) := by
  refine ⟨⟨⟨by decide, ?_, ?_, ?_⟩⟩, by decide⟩
  · intro a
    change 2 * (a 1 - a 0) + (2 * (a 0 - a 1) + 0) = 0
    omega
  · intro i
    change (-2 : Int) ≤ 2 ∧ (2 : Int) ≤ 2
    decide
  · intro i
    by_cases h : i.val = 0 <;> simp [two, h] <;> decide

theorem f01 : ¬ ∃ n : Int, 2 * n - 1 = 0 := by
  intro he
  obtain ⟨n, hn⟩ := he
  omega

def action8 (x u w : Int) : Int :=
  2 * (x * x) + u * u + (w - u) * (w - u) - 2 * (x * u)

def gradGeom (x : Int) : Int := 2 * x
def stressEnergy (u : Int) : Int := -u
def ia (x u : Int) : Int := u - x
def ib (u w : Int) : Int := w - u

theorem first_variation (x u w : Int) :
    action8 (x + 1) u w - action8 (x - 1) u w =
      4 * (gradGeom x + stressEnergy u) ∧
    action8 x (u + 1) w - action8 x (u - 1) w =
      4 * (ia x u - ib u w) := by
  constructor <;>
    simp only [action8, gradGeom, stressEnergy, ia, ib, Int.mul_add,
      Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one,
      Int.mul_neg] <;> omega

def phaseStep (x u w : Int) : Int × Int :=
  (ib u w - ia x u, u + (ia x u - ib u w))

def d2 (faces : Vec 2) : Int := faces 0 - faces 1
def deficit (x : Int) : Vec 2 := fun _ => x

def momentum (x u w : Int) : C1 2 := two (ia x u) (-(ib u w))
def scalarH (x u w : Int) : C0 2 :=
  two (ia x u * ia x u - 1) (ib u w * ib u w - 1)

structure holds_on (x u w : Int) : Prop where
  geom : gradGeom x + stressEnergy u = 0
  matter : ia x u - ib u w = 0
  phase : phaseStep x u w = (0, u)
  bianchi : d2 (deficit x) = 0
  scalar : scalarH x u w = (fun _ => 0)
  wdw : IsPhi (jointCost loopG (OmegaJoint (momentum x u w) (scalarH x u w))) 0

theorem curved_equilibrium :
    (∀ x u : Int, gradGeom x + stressEnergy u = 0 →
      stressEnergy u ≠ 0 → deficit x 0 ≠ 0) ∧
    (∃ x u w : Int, w = 3 ∧ stressEnergy u ≠ 0 ∧
      deficit x 0 ≠ 0 ∧ ia x u ≠ 0 ∧ holds_on x u w) := by
  constructor
  · intro x u hg ht
    change 2 * x + -u = 0 at hg
    change -u ≠ 0 at ht
    change x ≠ 0
    omega
  · refine ⟨1, 2, 3, rfl, by decide, by decide, by decide, ?_⟩
    refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
    · funext i
      by_cases h : i.val = 0 <;> simp [scalarH, two, h, ia, ib] <;> decide
    · refine ⟨two 0 1, by decide, ?_⟩
      intro a
      exact Int.add_nonneg (l1_nn (sub (momentum 1 2 3) (d0 loopG a)))
        (l1_nn (scalarH 1 2 3))

theorem hostile_inputs :
    edgeCost loopG (omegaNaive loopG (two 0 0) (two 0 1)) (two 0 1) = 0 ∧
    jointCost loopG (OmegaJoint (two 0 0) (two 0 1)) (two 0 1) = 3 ∧
    transpose0 loopG (two 1 0) (two 0 1) = 1 ∧
    gradGeom 0 + stressEnergy 2 ≠ 0 ∧
    ia 1 2 - ib 2 4 ≠ 0 ∧
    scalarH 0 0 0 0 ≠ 0 ∧ d2 (two 1 0) ≠ 0 := by
  decide

#print axioms joint_residual
#print axioms naive_wdw_hamiltonian_blind_spot
#print axioms naive_phi
#print axioms joint_phi
#print axioms l1_nn
#print axioms dot_sub
#print axioms scalar_cap
#print axioms box_dot
#print axioms direct_sum_wdw_dual_cert
#print axioms sharp_receipt
#print axioms f01
#print axioms first_variation
#print axioms curved_equilibrium
#print axioms hostile_inputs

end OmegaCodex.ChalmersSurvival.JointConstraintResidual
