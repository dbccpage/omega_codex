import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.ConstantSubfield

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

theorem pow_apply_constant {K : Type} [Field K] {p : ℕ} (g : HE.GK K) (N : ℕ)
    (hg : ∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ N) (k : ℕ) :
    ∀ c ∈ HE.kSet (K := K) p, (g ^ k) c = c ^ p ^ (N * k) := by
  induction k with
  | zero => intro c _; simp
  | succ k ih =>
    intro c hc
    rw [pow_succ', AlgEquiv.mul_apply, ih c hc, map_pow, hg c hc, ← pow_mul, ← pow_add, Nat.mul_succ, add_comm]

theorem frobenius_pow_mem_iff {K : Type} [Field K] {p : ℕ} {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {N : ℕ}
    (hF : HE.Fr p g w N) (k : ℕ) : ∀ y, (g ^ k) y ∈ w ↔ y ∈ w := by
  induction k with
  | zero => intro y; simp
  | succ k ih => intro y; rw [pow_succ', AlgEquiv.mul_apply, hF.2.1, ih]

theorem trace_conj_generalLinearGroup {m R : Type} [Fintype m] [DecidableEq m] [CommRing R]
    (A B : Matrix.GeneralLinearGroup m R) : (A * B * A⁻¹).val.trace = B.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

section PlB

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {a : ℕ} {dg : X.I → ℕ} {gF : X.I → X.G}

def frobeniusPlaceOver (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (v : X.I) : ValuationSubring (HE.Cl K) :=
  Classical.choose (hFz v).2

theorem frobeniusPlaceOver_spec (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (v : X.I) :
    (frobeniusPlaceOver hFz v).comap (algebraMap X.F (HE.Cl K)) = v.1 ∧ HE.Fr p (gF v).1 (frobeniusPlaceOver hFz v) (a * dg v) :=
  Classical.choose_spec (hFz v).2

theorem comap_act_eq_of_mem_group (g : X.G) (w : ValuationSubring (HE.Cl K)) :
    (HE.act g.1 w).comap (algebraMap X.F (HE.Cl K)) = w.comap (algebraMap X.F (HE.Cl K)) := by
  ext y
  simp only [HE.act, ValuationSubring.mem_comap]
  change g.1.symm (y : HE.Cl K) ∈ w ↔ (y : HE.Cl K) ∈ w
  rw [show g.1.symm (y : HE.Cl K) = y from (IntermediateField.mem_fixingSubgroup_iff _ _).1 (X.G.inv_mem g.2) y y.2]

def conjFrobeniusPow (gF : X.I → X.G) (g0 : X.G) (n : ℕ) (dg : X.I → ℕ) (v : X.I) (i : ℕ) : X.G :=
  g0 ^ i * gF v ^ (n / dg v) * (g0 ^ i)⁻¹

theorem conjFrobeniusPow_keeps (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G) (n : ℕ) (v : X.I) (i : ℕ) (y : HE.Cl K) :
    (conjFrobeniusPow gF g0 n dg v i).1 y ∈ HE.act (g0 ^ i).1 (frobeniusPlaceOver hFz v) ↔ y ∈ HE.act (g0 ^ i).1 (frobeniusPlaceOver hFz v) := by
  simp only [HE.act, ValuationSubring.mem_comap, conjFrobeniusPow]
  change (g0 ^ i).1.symm ((g0 ^ i).1 ((gF v ^ (n / dg v)).1 ((g0 ^ i).1.symm y))) ∈ _ ↔ _
  rw [AlgEquiv.symm_apply_apply]
  change ((gF v).1 ^ (n / dg v)) _ ∈ _ ↔ _
  exact frobenius_pow_mem_iff (frobeniusPlaceOver_spec hFz v).2 _ _

theorem conjFrobeniusPow_const (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G) {n : ℕ} {v : X.I} (hd : dg v ∣ n) (i : ℕ)
    {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : (conjFrobeniusPow gF g0 n dg v i).1 c = c ^ p ^ (a * n) := by
  simp only [conjFrobeniusPow]
  change (g0 ^ i).1 ((gF v ^ (n / dg v)).1 ((g0 ^ i).1.symm c)) = _
  change (g0 ^ i).1 (((gF v).1 ^ (n / dg v)) ((g0 ^ i).1.symm c)) = _
  rw [pow_apply_constant _ _ (fun c hc => frobenius_apply_constant_eq_pow (frobeniusPlaceOver_spec hFz v).2 hc) _ _ (symm_map_mem_constants _ hc),
    map_pow, AlgEquiv.apply_symm_apply, mul_assoc, Nat.mul_div_cancel' hd]

end PlB

section PlB2

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {a : ℕ} {dg : X.I → ℕ} {gF : X.I → X.G}

theorem conjFrobeniusPow_mul_inv_mem_geometricPart (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G) (hg0 : ∀ c ∈ HE.kSet (K := K) p, g0.1 c = c ^ p ^ a)
    {n : ℕ} {v : X.I} (hd : dg v ∣ n) (i : ℕ) :
    (conjFrobeniusPow gF g0 n dg v i * (g0 ^ n)⁻¹).1 ∈ HE.barPart (K := K) p X.G := by
  refine ⟨(conjFrobeniusPow gF g0 n dg v i * (g0 ^ n)⁻¹).2, fun z hz => ?_⟩
  have hz' := symm_map_mem_constants (g0 ^ n).1 hz
  change (conjFrobeniusPow gF g0 n dg v i).1 ((g0 ^ n).1.symm z) = z
  rw [conjFrobeniusPow_const hFz g0 hd i hz']
  have := pow_apply_constant g0.1 a hg0 n _ hz'
  change (g0 ^ n).1 _ = _ at this
  rw [← this, AlgEquiv.apply_symm_apply]

theorem comap_act_frobeniusPlaceOver_ne_top (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G) (v : X.I) (i : ℕ) :
    (HE.act (g0 ^ i).1 (frobeniusPlaceOver hFz v)).comap (algebraMap X.F (HE.Cl K)) ≠ ⊤ := by
  rw [comap_act_eq_of_mem_group, (frobeniusPlaceOver_spec hFz v).1]; exact v.2.1

theorem conjFrobenius_keeps (h : GeometricFunctionFieldClauses p l X L S rs) (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G)
    (hg0 : ∀ c ∈ HE.kSet (K := K) p, g0.1 c = c ^ p ^ a) {n : ℕ} {v : X.I} (hd : dg v ∣ n) (i : ℕ) :
    CurveTraceFormula.keeps (rs (g0 ^ n)) (towerElementOfGeometric h _ (conjFrobeniusPow_mul_inv_mem_geometricPart hFz g0 hg0 hd i))
      (towerPlaceUnderClosure h (HE.act (g0 ^ i).1 (frobeniusPlaceOver hFz v)) (comap_act_frobeniusPlaceOver_ne_top hFz g0 v i)) := by
  intro t
  simp only [towerPlaceUnderClosure, ValuationSubring.mem_comap, towerElementOfGeometric_apply]
  have e : rs (conjFrobeniusPow gF g0 n dg v i * (g0 ^ n)⁻¹) (rs (g0 ^ n) t) = rs (conjFrobeniusPow gF g0 n dg v i) t := by
    rw [map_mul, map_inv]
    change rs (conjFrobeniusPow gF g0 n dg v i) ((rs (g0 ^ n)).symm (rs (g0 ^ n) t)) = _
    rw [RingEquiv.symm_apply_apply]
  rw [e]
  change ((rs (conjFrobeniusPow gF g0 n dg v i) t : twT _ L (HE.Cl K) l S) : HE.Cl K) ∈ _ ↔ (t : HE.Cl K) ∈ _
  rw [h.2.2.2.2.2.2.1]
  exact conjFrobeniusPow_keeps hFz g0 n v i t

theorem trace_conjFrobeniusPow {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    (g0 : X.G) (n : ℕ) (v : X.I) (i : ℕ) :
    (W (conjFrobeniusPow gF g0 n dg v i * (g0 ^ n)⁻¹ * g0 ^ n)).val.trace = (W (gF v) ^ (n / dg v)).val.trace := by
  rw [inv_mul_cancel_right, conjFrobeniusPow, map_mul, map_mul, map_inv, map_pow (f := W) (gF v), trace_conj_generalLinearGroup]

end PlB2

end AffineCurveCorrespondences
end G
end PadicSections
