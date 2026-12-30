import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneLattice

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
open Matrix
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg)
variable {S : Type} [CommRing S] {R : ℕ}

def lzA (T : Matrix (Fin R) (Fin R) S) (μ : S) : Matrix (Fin (R * R)) (Fin (R * R)) S := fun q q' =>
  (if q'.modNat = q.modNat then T q.divNat q'.divNat else 0) +
    (if q'.divNat = q.divNat then T q.modNat q'.modNat else 0) +
    if q'.divNat = q.divNat then (if q'.modNat = q.modNat then μ else 0) else 0

theorem divNat_finProdFinEquiv (a b : Fin R) : (finProdFinEquiv (a, b)).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
theorem modNat_finProdFinEquiv (a b : Fin R) : (finProdFinEquiv (a, b)).modNat = b :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))

theorem wedgeConnection_mulVec_wedge (T : Matrix (Fin R) (Fin R) S) (μ : S) (c v : Fin R → S) (q : Fin (R * R)) :
    (lzA T μ *ᵥ wg c v) q = wg c (T *ᵥ v) q + wg (T *ᵥ c) v q + μ * wg c v q := by
  simp only [mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [lzA, wg, divNat_finProdFinEquiv, modNat_finProdFinEquiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, mulVec, dotProduct, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  have e1 : ∀ (a : Fin R) (u w : Fin R → S) (z : S), ∑ x, T a x * (u x * z) = ∑ x, T a x * u x * z :=
    fun a u w z => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ (a : Fin R) (u : Fin R → S) (z : S), ∑ x, T a x * (z * u x) = ∑ x, z * (T a x * u x) :=
    fun a u z => Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∀ (a : Fin R) (u : Fin R → S) (z : S), ∑ x, T a x * (u x * z) = ∑ x, T a x * u x * z :=
    fun a u z => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e2, e3]
  ring

theorem wedge_connection_eigenvector (E : S → S) (hE : ∀ a b, E (a * b) = E a * b + a * E b) (hE' : ∀ a b, E (a - b) = E a - E b)
    (T : Matrix (Fin R) (Fin R) S) (la y : S) (c v : Fin R → S) (hc : ∀ i, E (c i) + (T *ᵥ c) i = c i)
    (hv : wg c (fun i => E (v i) + ((T + Matrix.diagonal fun _ => la) *ᵥ v) i - (1 + y) * v i) = 0)
    (q : Fin (R * R)) : E (wg c v q) + (lzA T (la - 2) *ᵥ wg c v) q = y * wg c v q := by
  have h := congrFun hv q
  rw [wedgeConnection_mulVec_wedge]
  simp only [wg, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.zero_apply, hE, hE'] at h ⊢
  linear_combination h + v q.divNat * hc q.modNat - v q.modNat * hc q.divNat

theorem wedge_finset_sum_smul {ι : Type} (t : Finset ι) (c : Fin R → S) (f : ι → S) (w : ι → Fin R → S) :
    wg c (∑ j ∈ t, f j • w j) = ∑ j ∈ t, f j • wg c (w j) := by
  funext q
  simp only [wg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem wedge_sub_right (c v w : Fin R → S) : wg c (v - w) = wg c v - wg c w := by
  funext q
  simp only [wg, Pi.sub_apply]
  ring

theorem wedge_map_ringHom_apply {S' : Type} [CommRing S'] (φ : S →+* S') (c v : Fin R → S) (q : Fin (R * R)) :
    wg (fun i => φ (c i)) (fun i => φ (v i)) q = φ (wg c v q) := by simp [wg]

end AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
