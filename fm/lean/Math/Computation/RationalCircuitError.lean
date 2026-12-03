import PhaseKernels.QiMatrixCayley
import WitnessedDifference.F2.DyadicSchedules

namespace OmegaCodex.Computation.RationalCircuitError

open PhaseKernels.QiMatrixCayley WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveOrderedField

/-- Move a matrix to the test-vector slot of the Hermitian pairing. -/
theorem dual_action {n} (a : QiMat n) (u v : QiVec n) :
    hermInner u (matVec a v) = hermInner (matVec (mstar a) u) v := by
  unfold hermInner matVec mstar
  simp only [sumFin_mul_left,sumFin_conj,sumFin_mul_right,gconj_mul,gconj_involutive]
  rw [sumFin_swap]
  apply sumFin_congr; intro i
  apply sumFin_congr; intro j
  rw [gmul_comm (a j i) (gconj (u j)), gmul_assoc]

def Ball {n} (v : QiVec n) := (hermInner v v).re ≤ 1

def Unitary {n} (a : QiMat n) :=
  mmul (mstar a) a = mone n ∧ mmul a (mstar a) = mone n

theorem unitary_ball {n} {a : QiMat n} (h : Unitary a) {v : QiVec n} (hv : Ball v) :
    Ball (matVec a v) := by
  unfold Ball
  rw [dual_action, ← matVec_mul,h.1,matVec_one]
  exact hv

theorem adjoint_unitary {n} {a : QiMat n} (h : Unitary a) : Unitary (mstar a) := by
  have inv : mstar (mstar a) = a := (qiMatStarAlg n).star_star a
  unfold Unitary; rw [inv]; exact ⟨h.2,h.1⟩

/-- Rational upper bound on the spectral norm of A-B, tested by the real
parts of complex dual pairings on the dense rational unit balls. -/
def Within {n} (a b : QiMat n) (r : Q) :=
  ∀ u v, Ball u → Ball v → (hermInner u (matVec a v)).re - (hermInner u (matVec b v)).re ≤ r

theorem compose {n} {a b c d : QiMat n} {r s : Q}
    (ha : Unitary a) (hd : Unitary d) (hab : Within a b r) (hcd : Within c d s) :
    Within (mmul a c) (mmul b d) (s+r) := by
  intro u v hu hv
  have h1 := hcd (matVec (mstar a) u) v (unitary_ball (adjoint_unitary ha) hu) hv
  have h2 := hab u (matVec d v) hu (unitary_ball hd hv)
  rw [← dual_action,← dual_action] at h1
  rw [matVec_mul,matVec_mul]
  have add := Lean.Grind.OrderedAdd.add_le_add h1 h2
  apply Std.le_trans _ add
  apply (Q.le_iff_sub_nonneg _ _).mpr
  have id (x y z : Q) : x-y+(y-z)-(x-z) = 0 := by rat_ring
  rw [id]; exact Std.le_refl _

def product {n} : List (QiMat n) → QiMat n
  | [] => mone n
  | a::as => mmul a (product as)

theorem unitary_product {n} (as : List (QiMat n)) (hs : ∀ a ∈ as, Unitary a) :
    Unitary (product as) := by
  induction as with
  | nil =>
    change Unitary (mone n)
    have h : mstar (mone n) = mone n := (qiMatStarAlg n).star_one
    exact ⟨by rw [h,mmul_one],by rw [h,mmul_one]⟩
  | cons a as ih =>
    have ha := hs a (by simp)
    have hb := ih fun b h => hs b (List.mem_cons_of_mem _ h)
    let b := product as
    have star : mstar (mmul a b) = mmul (mstar b) (mstar a) := (qiMatStarAlg n).star_mul _ _
    change Unitary (mmul a b)
    unfold Unitary; rw [star]
    constructor
    · rw [mmul_assoc,← mmul_assoc (mstar a) a b,ha.1,mone_mul]; exact hb.1
    · rw [mmul_assoc,← mmul_assoc b (mstar b) (mstar a),hb.2,mone_mul]; exact ha.2

theorem telescope {n} (events : List (QiMat n × QiMat n × Q))
    (ok : ∀ e ∈ events, Unitary e.1 ∧ Unitary e.2.1 ∧ Within e.1 e.2.1 e.2.2) :
    Within (product (events.map Prod.fst)) (product (events.map (fun e => e.2.1)))
      (events.foldr (fun e total => total + e.2.2) 0) := by
  induction events with
  | nil =>
    intro u v _ _; simp only [List.map_nil,List.foldr_nil,Q.sub_self]; exact Std.le_refl _
  | cons e es ih =>
    have he := ok e (by simp)
    have rest := fun f (hf : f ∈ es) => ok f (List.mem_cons_of_mem _ hf)
    apply compose he.1 _ he.2.2 (ih rest)
    apply unitary_product
    intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    exact (rest f hf).2.1

end OmegaCodex.Computation.RationalCircuitError
