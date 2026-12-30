import Reasoning.GradeOne.RationalGates.Rational
import Reasoning.GradeOne.RationalGates.Unicode
import Tfqm.Imported.OperatorLifts.Lifts
import Regulate

namespace Reasoning.GradeOne.RationalGates

open WitnessedDifference.FiniteHermitianization (Q)

def admits (rMax eps : _root_.Rat) (cur cand : Gate) : Bool :=
  if cand.finiteRatio = false then false
  else if rMax < cand.rcl then false
  else if q cand.phi < q cur.phi - q eps then true
  else if cur.phi < cand.phi then false
  else if q cand.gamma < q cur.gamma - q eps then true
  else if cur.gamma < cand.gamma then false
  else if q cand.xi < q cur.xi - q eps then true
  else false

theorem guardrail_rejects_before_primary (rMax eps : _root_.Rat) (cur cand : Gate)
    (_hdown : q cand.phi < q cur.phi - q eps)
    (hbad : cand.finiteRatio = false ∨ rMax < cand.rcl) : admits rMax eps cur cand = false := by
  rcases hbad with h | h
  · simp [admits, h]
  · cases hf : cand.finiteRatio <;> simp [admits, hf, h]

theorem primary_decrease_accepts (rMax eps : _root_.Rat) (cur cand : Gate)
    (hf : cand.finiteRatio = true) (hgate : ¬rMax < cand.rcl)
    (hdown : q cand.phi < q cur.phi - q eps) : admits rMax eps cur cand = true := by
  simp [admits, hf, hgate, hdown]

private theorem no_decrease_of_increase {a b eps : _root_.Rat}
    (he : 0 ≤ eps) (h : a < b) : ¬q b < q a - q eps :=
  not_lt_q.mpr (Std.le_trans (sub_eps_le _ _ ((le_q 0 eps).mp he)) (Std.le_of_lt ((lt_q a b).mp h)))

theorem primary_increase_rejects (rMax eps : _root_.Rat) (cur cand : Gate)
    (hf : cand.finiteRatio = true) (hgate : cand.rcl ≤ rMax)
    (heps : 0 ≤ eps) (hphi : cur.phi < cand.phi) : admits rMax eps cur cand = false := by
  simp [admits, hf, _root_.Rat.not_lt.mpr hgate, no_decrease_of_increase heps hphi, hphi]

theorem secondary_increase_rejects (rMax eps : _root_.Rat) (cur cand : Gate)
    (hf : cand.finiteRatio = true) (hgate : ¬rMax < cand.rcl) (heps : 0 ≤ eps)
    (hlo : q cur.phi - q eps ≤ q cand.phi) (hhi : cand.phi ≤ cur.phi)
    (hgamma : cur.gamma < cand.gamma) : admits rMax eps cur cand = false := by
  simp [admits, hf, hgate, not_lt_q.mpr hlo, _root_.Rat.not_lt.mpr hhi,
    no_decrease_of_increase heps hgamma, hgamma]

def ratioAdmits (geom curv rMax : _root_.Rat) : Bool :=
  if decide (geom < 0) || decide (curv < 0) || decide (rMax ≤ 0) then false
  else if decide (geom = 0) then decide (curv = 0)
  else decide (q curv ≤ q rMax * q geom)

def passesGuards (curGeom candGeom candCurv rMax : _root_.Rat) : Bool :=
  if descentOk curGeom candGeom = false then false else ratioAdmits candGeom candCurv rMax

private theorem not_neg_of_pos {a : _root_.Rat} (h : 0 < a) : ¬a < 0 :=
  _root_.Rat.not_lt.mpr ((le_q 0 a).mpr (Std.le_of_lt ((lt_q 0 a).mp h)))

private theorem ne_zero_of_pos {a : _root_.Rat} (h : 0 < a) : a ≠ 0 := by
  rintro rfl
  exact (by decide : ¬(0 : _root_.Rat) < 0) h

theorem ratio_infinite_rejects (curv rMax : _root_.Rat) (hc : 0 < curv) (hr : 0 < rMax) :
    ratioAdmits 0 curv rMax = false := by
  simp [ratioAdmits, ne_zero_of_pos hc, not_neg_of_pos hc, _root_.Rat.not_le.mpr hr,
    show ¬(0 : _root_.Rat) < 0 by decide]

theorem collapsed_pair_passes (rMax : _root_.Rat) (hr : 0 < rMax) : ratioAdmits 0 0 rMax = true := by
  simp [ratioAdmits, _root_.Rat.not_le.mpr hr, show ¬(0 : _root_.Rat) < 0 by decide]

theorem ratio_positive_rejects (geom curv rMax : _root_.Rat)
    (hg : 0 < geom) (hc : 0 ≤ curv) (hr : 0 < rMax) (h : q rMax * q geom < q curv) :
    ratioAdmits geom curv rMax = false := by
  simp [ratioAdmits, not_neg_of_pos hg, _root_.Rat.not_lt.mpr hc, _root_.Rat.not_le.mpr hr,
    ne_zero_of_pos hg, Std.not_le.mpr h]

theorem ratio_positive_admits (geom curv rMax : _root_.Rat)
    (hg : 0 < geom) (hc : 0 ≤ curv) (hr : 0 < rMax) (h : q curv ≤ q rMax * q geom) :
    ratioAdmits geom curv rMax = true := by
  simp [ratioAdmits, not_neg_of_pos hg, _root_.Rat.not_lt.mpr hc, _root_.Rat.not_le.mpr hr,
    ne_zero_of_pos hg, h]

theorem tearing_after_descent (curGeom candGeom candCurv rMax : _root_.Rat)
    (hdesc : candGeom ≤ curGeom) (hratio : ratioAdmits candGeom candCurv rMax = false) :
    passesGuards curGeom candGeom candCurv rMax = false := by
  simp [passesGuards, descentOk, hdesc, hratio]

theorem deletion_shaped_passes (rMax : _root_.Rat) (hr : 0 < rMax) :
    passesGuards 3 0 0 rMax = true := by
  exact collapsed_pair_passes rMax hr

def half : Q := Q.mk ⟨1, 2, by decide⟩

def liftAdmitted (dGeom dSat penalty : _root_.Rat) : Bool :=
  decide (q penalty < q dGeom + half * q dSat)

theorem lift_rejects (dGeom dSat penalty : _root_.Rat) (h : q dGeom + half * q dSat ≤ q penalty) :
    liftAdmitted dGeom dSat penalty = false := by
  simp [liftAdmitted, not_lt_q.mpr h]

theorem lift_accepts (dGeom dSat penalty : _root_.Rat) (h : q penalty < q dGeom + half * q dSat) :
    liftAdmitted dGeom dSat penalty = true := by
  simp [liftAdmitted, h]

def better (a b : Scored) : Bool :=
  if decide (a.score < b.score) then true
  else if decide (b.score < a.score) then false
  else if decide (a.xi < b.xi) then true
  else if decide (b.xi < a.xi) then false
  else decide (nameLT a.name b.name) || decide (a.name = b.name)

def select2 (eps : _root_.Rat) (a b : Scored) : Scored :=
  let fMin := if a.score ≤ b.score then a.score else b.score
  let aIn := decide (q a.score ≤ q fMin + q eps)
  let bIn := decide (q b.score ≤ q fMin + q eps)
  if aIn && !bIn then a
  else if bIn && !aIn then b
  else
    let xiMin := if a.xi ≤ b.xi then a.xi else b.xi
    let aXi := decide (q a.xi ≤ q xiMin + q eps)
    let bXi := decide (q b.xi ≤ q xiMin + q eps)
    if aXi && !bXi then a
    else if bXi && !aXi then b
    else if better a b then a else b

private theorem le_self (a : _root_.Rat) : a ≤ a := (le_q a a).mpr (Std.le_refl _)

theorem outside_eps_loses (eps : _root_.Rat) (a b : Scored) (he : 0 ≤ eps)
    (h : q a.score + q eps < q b.score) : select2 eps a b = a := by
  have ha := le_add_of_nonneg (q a.score) (q eps) ((le_q 0 eps).mp he)
  have hmin := (le_q a.score b.score).mpr (Std.le_trans ha (Std.le_of_lt h))
  simp [select2, hmin, ha, Std.not_le.mpr h]

theorem lower_xi_in_score_tie (eps : _root_.Rat) (a b : Scored) (he : 0 ≤ eps)
    (hs : a.score = b.score) (hx : q a.xi + q eps < q b.xi) : select2 eps a b = a := by
  have ha := le_add_of_nonneg (q a.xi) (q eps) ((le_q 0 eps).mp he)
  have hmin := (le_q a.xi b.xi).mpr (Std.le_trans ha (Std.le_of_lt hx))
  simp only [select2, hs, if_pos (le_self _), if_pos hmin]
  simp [le_add_of_nonneg _ _ ((le_q 0 eps).mp he), Std.not_le.mpr hx]

theorem name_orders_exact_tie (eps : _root_.Rat) (a b : Scored) (he : 0 ≤ eps)
    (hs : a.score = b.score) (hx : a.xi = b.xi) (hn : nameLT a.name b.name) :
    select2 eps a b = a := by
  have tie (x : _root_.Rat) : ¬x < x := _root_.Rat.not_lt.mpr (le_self x)
  simp only [select2, better, hs, hx, if_pos (le_self _)]
  simp [tie, hn, le_add_of_nonneg _ _ ((le_q 0 eps).mp he)]

end Reasoning.GradeOne.RationalGates
