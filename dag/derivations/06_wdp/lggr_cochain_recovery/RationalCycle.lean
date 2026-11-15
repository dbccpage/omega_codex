import WitnessedDifference.CycleL1Minimum
import RationalDuality
import MinimaxRecovery

/-! Transport DER-114 to the already constructed rational field. Every finite
 rational table has a common positive scale, by the reused minimax helper;
 no density, continuity, choice of representatives, or optimum is assumed. -/
namespace LggrRationalCycle
open Lean.Grind Std WitnessedDifference FiniteHermitianization
open ConstructiveOrderedField LocalCalculus Preorder OrderedAdd
open LggrRationalDuality (sumF fieldCarrier)
open LggrMinimaxRecovery (scaled scaled_zero scaled_add scaled_sub scaled_mag
  scaled_le finite_common_scale unscale ofInt_le ofInt_mul)
attribute [local instance] Semiring.natCast Ring.intCast

def cobd (k : Nat) (u : Nat → Q) (e : Nat) : Q := u ((e+1)%k)-u (e%k)
def hol (k : Nat) (c : Nat → Q) : Q := sumF (List.range k) c
def cost (k : Nat) (w c u : Nat → Q) : Q :=
  sumF (List.range k) (fun e => w e*mag (c e-cobd k u e))

theorem sum_congr_on {E : Type} (es : List E) (f g : E → Q)
    (h : ∀ e ∈ es, f e=g e) : sumF es f=sumF es g := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change f e+sumF es f=g e+sumF es g
    rw [h e (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem sum_scaled {E : Type} (es : List E) (f : E → Int) (d : Int) :
    sumF es (fun e => scaled (f e) d)=scaled (Obstruction.sumOver es f) d := by
  induction es with
  | nil => exact (scaled_zero d).symm
  | cons e es ih =>
    change scaled (f e) d+sumF es (fun e => scaled (f e) d)=
      scaled (f e+Obstruction.sumOver es f) d
    rw [ih,scaled_add]

theorem scaled_mul (a b d : Int) :
    scaled a d*scaled b d=scaled (a*b) (d*d) := by
  unfold scaled
  rw [ofInt_mul,ofInt_mul,Q.inv_mul_rev]
  rat_ring

theorem scaled_abs (a d : Int) (hd : 0<d) :
    mag (scaled a d)=scaled (Obstruction.qabs a) d := scaled_mag a d hd

theorem hol_scaled (k : Nat) (c : Nat → Int) (d : Int) :
    hol k (fun e => scaled (c e) d)=scaled (CycleL1Minimum.hol k c) d :=
  sum_scaled _ _ _

theorem cobd_scaled (k : Nat) (u : Nat → Int) (d : Int) (e : Nat) :
    cobd k (fun v => scaled (u v) d) e=scaled (CycleL1Minimum.cobd k u e) d :=
  (scaled_sub _ _ d).symm

theorem cost_scaled (k : Nat) (w c u : Nat → Int) (d : Int) (hd : 0<d) :
    cost k (fun e => scaled (w e) d) (fun e => scaled (c e) d)
      (fun v => scaled (u v) d)=scaled (CycleL1Minimum.cost k w c u) (d*d) := by
  unfold cost CycleL1Minimum.cost
  rw [← sum_scaled]
  apply sum_congr_on
  intro e _
  rw [cobd_scaled,← scaled_sub,scaled_abs _ _ hd,scaled_mul]

theorem hol_congr (k : Nat) (c c' : Nat → Q) (hc : ∀ e, e<k → c e=c' e) :
    hol k c=hol k c' := sum_congr_on _ _ _ (fun e he => hc e (List.mem_range.mp he))

theorem cost_congr (k : Nat) (hk : 0<k) (w c u w' c' u' : Nat → Q)
    (hw : ∀ e, e<k → w e=w' e) (hc : ∀ e, e<k → c e=c' e)
    (hu : ∀ v, v<k → u v=u' v) : cost k w c u=cost k w' c' u' := by
  apply sum_congr_on
  intro e he
  unfold cobd
  rw [hw e (List.mem_range.mp he),hc e (List.mem_range.mp he),
    hu ((e+1)%k) (Nat.mod_lt _ hk),hu (e%k) (Nat.mod_lt _ hk)]

theorem rational_lower_bound (k : Nat) (w c : Nat → Q) (j : Nat)
    (hj : j<k) (h0 : 0≤w j) (hmin : ∀ e, e<k → w j≤w e) (u : Nat → Q) :
    w j*mag (hol k c)≤cost k w c u := by
  let qs := (List.range k).map w ++ (List.range k).map c ++ (List.range k).map u
  obtain ⟨d,hd,encode,hencode⟩ := finite_common_scale qs
  have ew : ∀ e, e<k → w e*Q.ofInt d=Q.ofInt (encode (w e)) := by
    intro e he; apply hencode
    simp only [qs,List.mem_append]
    exact Or.inl (Or.inl (List.mem_map.mpr ⟨e,List.mem_range.mpr he,rfl⟩))
  have ec : ∀ e, e<k → c e*Q.ofInt d=Q.ofInt (encode (c e)) := by
    intro e he; apply hencode
    simp only [qs,List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨e,List.mem_range.mpr he,rfl⟩))
  have eu : ∀ e, e<k → u e*Q.ofInt d=Q.ofInt (encode (u e)) := by
    intro e he; apply hencode
    simp only [qs,List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨e,List.mem_range.mpr he,rfl⟩)
  let W := fun e => encode (w e)
  let C := fun e => encode (c e)
  let U := fun e => encode (u e)
  have wd : (0:Q)≤Q.ofInt d := (ofInt_le 0 d).mpr (by omega)
  have hi0 : 0≤W j := by
    apply (ofInt_le 0 (W j)).mp
    rw [← ew j hj]
    exact mul_nonneg h0 wd
  have him : ∀ e, e<k → W j≤W e := by
    intro e he
    apply (ofInt_le (W j) (W e)).mp
    rw [← ew j hj,← ew e he]
    exact mul_le_right (hmin e he) wd
  have lb := scaled_le (CycleL1Minimum.cycle_lower_bound k W C (W j) hi0 him U)
    (Int.mul_pos hd hd)
  have hw : ∀ e, e<k → scaled (W e) d=w e := fun e he => unscale hd (ew e he)
  have hc : ∀ e, e<k → scaled (C e) d=c e := fun e he => unscale hd (ec e he)
  have hu : ∀ e, e<k → scaled (U e) d=u e := fun e he => unscale hd (eu e he)
  rw [← cost_scaled k W C U d hd,
    cost_congr k (by omega) _ _ _ w c u hw hc hu] at lb
  rw [← scaled_mul,← scaled_abs _ _ hd,hw j hj,← hol_scaled,hol_congr k _ c hc] at lb
  exact lb

theorem rational_attained (k : Nat) (w c : Nat → Q) (j : Nat) (hj : j<k) :
    ∃ u : Nat → Q, cost k w c u=w j*mag (hol k c) := by
  let qs := (List.range k).map w ++ (List.range k).map c
  obtain ⟨d,hd,encode,hencode⟩ := finite_common_scale qs
  have hw : ∀ e, e<k → scaled (encode (w e)) d=w e := by
    intro e he; apply unscale hd; apply hencode
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e,List.mem_range.mpr he,rfl⟩))
  have hc : ∀ e, e<k → scaled (encode (c e)) d=c e := by
    intro e he; apply unscale hd; apply hencode
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,List.mem_range.mpr he,rfl⟩))
  let W := fun e => encode (w e)
  let C := fun e => encode (c e)
  let U := CycleL1Minimum.concPot k C j
  refine ⟨fun v => scaled (U v) d,?_⟩
  rw [← cost_congr k (by omega) _ _ _ w c (fun v => scaled (U v) d) hw hc (fun _ _ => rfl),
    cost_scaled k W C U d hd]
  rw [CycleL1Minimum.cycle_attained k W C j hj,← scaled_mul,← scaled_abs _ _ hd,
    hw j hj,← hol_scaled,hol_congr k _ c hc]

/-- All rational potentials, attained at a minimum-weight edge. Nonnegative
weights suffice; source streaming admission requires strictly positive weights. -/
theorem rational_cycle_minimum (k : Nat) (w c : Nat → Q) (j : Nat)
    (hj : j<k) (h0 : 0≤w j) (hmin : ∀ e, e<k → w j≤w e) :
    (∀ u, w j*mag (hol k c)≤cost k w c u) ∧
    (∃ u, cost k w c u=w j*mag (hol k c)) :=
  ⟨rational_lower_bound k w c j hj h0 hmin,rational_attained k w c j hj⟩

def along (forward : Nat → Bool) (c : Nat → Q) (e : Nat) : Q :=
  if forward e then c e else -c e

def orientedCobd (k : Nat) (forward : Nat → Bool) (u : Nat → Q) (e : Nat) : Q :=
  if forward e then cobd k u e else -(cobd k u e)

def orientedCost (k : Nat) (forward : Nat → Bool) (w c u : Nat → Q) : Q :=
  sumF (List.range k) (fun e => w e*mag (c e-orientedCobd k forward u e))

theorem orientation_cost (k : Nat) (forward : Nat → Bool) (w c u : Nat → Q) :
    orientedCost k forward w c u=cost k w (along forward c) u := by
  apply sum_congr_on
  intro e _
  unfold orientedCobd along
  cases forward e with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have h : -c e-cobd k u e= -(c e- -(cobd k u e)) := by rat_ring
    rw [h,mag_neg]

theorem oriented_cycle_minimum (k : Nat) (forward : Nat → Bool) (w c : Nat → Q)
    (j : Nat) (hj : j<k) (h0 : 0≤w j) (hmin : ∀ e, e<k → w j≤w e) :
    (∀ u, w j*mag (hol k (along forward c))≤orientedCost k forward w c u) ∧
    (∃ u, orientedCost k forward w c u=w j*mag (hol k (along forward c))) := by
  obtain ⟨bound,u,attain⟩ := rational_cycle_minimum k w (along forward c) j hj h0 hmin
  exact ⟨fun u => by rw [orientation_cost]; exact bound u,
    u,by rw [orientation_cost]; exact attain⟩

theorem nonzero_circulation_obstructs (k : Nat) (hk : 0<k) (c : Nat → Q)
    (h : hol k c≠0) : ¬∃ u, ∀ e, e<k → c e=cobd k u e := by
  rintro ⟨u,hu⟩
  have bound := rational_lower_bound k (fun _ => 1) c 0 hk (by decide) (fun _ _ => le_refl _) u
  have hz : cost k (fun _ => 1) c u=0 := by
    unfold cost
    calc
      sumF (List.range k) (fun e => 1*mag (c e-cobd k u e))=
          sumF (List.range k) (fun _ => 0) := by
        apply sum_congr_on
        intro e he
        rw [hu e (List.mem_range.mp he),Q.sub_self,mag_zero,Q.mul_zero]
      _=0 := PathSum.sum_zero fieldCarrier _
  rw [hz,Q.one_mul] at bound
  exact (ConstructiveOrderedField.not_lt_of_le bound) (mag_pos h)

end LggrRationalCycle
#print axioms LggrRationalCycle.rational_lower_bound
#print axioms LggrRationalCycle.rational_attained
#print axioms LggrRationalCycle.rational_cycle_minimum
#print axioms LggrRationalCycle.oriented_cycle_minimum
#print axioms LggrRationalCycle.nonzero_circulation_obstructs
