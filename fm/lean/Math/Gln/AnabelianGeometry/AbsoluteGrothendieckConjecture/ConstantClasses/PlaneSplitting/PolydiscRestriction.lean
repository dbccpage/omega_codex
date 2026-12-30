import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.IsogenyComponents

namespace AbsoluteGrothendieck.ConstantClassPlane.Lg
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.ConstantClassPlane.Rho Filter Topology
noncomputable section

section Gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] {S : W4Base p K G}
  {L : LeafData S} (Y : leafFunctionData S L)

def tateAlgebraToTowerHom (n : ℕ) (hn : L.n0 ≤ n) : tateAlgebraEqualRadius K S.g (Y.rho n) →+* S.Ainf where
  toFun f := Y.jt n f
  map_one' := by
    have h := Y.jt_C n hn 1
    rw [map_one] at h
    exact h
  map_mul' f g := Y.jt_mul n hn _ f.2 _ g.2
  map_zero' := by
    have h := Y.jt_C n hn 0
    rw [map_zero] at h
    exact h.trans (by simp [W4Base.mono])
  map_add' f g := Y.jt_add n hn _ f.2 _ g.2

variable {n : ℕ} (hn : L.n0 ≤ n)
include hn
theorem polydisc_jt_zero : Y.jt n 0 = 0 := map_zero (tateAlgebraToTowerHom Y n hn)
theorem polydisc_jt_one : Y.jt n 1 = 1 := map_one (tateAlgebraToTowerHom Y n hn)
theorem polydisc_jt_sub {f g : S.PS} (hf : f ∈ tateAlgebraEqualRadius K S.g (Y.rho n)) (hg : g ∈ tateAlgebraEqualRadius K S.g (Y.rho n)) :
    Y.jt n (f - g) = Y.jt n f - Y.jt n g := map_sub (tateAlgebraToTowerHom Y n hn) ⟨f, hf⟩ ⟨g, hg⟩

theorem polydisc_jt_sum {ι : Type} (t : Finset ι) (x : ι → S.PS) (hx : ∀ i ∈ t, x i ∈ tateAlgebraEqualRadius K S.g (Y.rho n)) :
    Y.jt n (∑ i ∈ t, x i) = ∑ i ∈ t, Y.jt n (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [polydisc_jt_zero Y hn]
  | insert a t ha ih =>
    have h := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Y.jt_add n hn _ (hx a (Finset.mem_insert_self a t)) _ (Subring.sum_mem _ h), ih h]

theorem polydisc_jt_sum_mul {ι : Type} [Fintype ι] (a b : ι → S.PS) (ha : ∀ i, a i ∈ tateAlgebraEqualRadius K S.g (Y.rho n))
    (hb : ∀ i, b i ∈ tateAlgebraEqualRadius K S.g (Y.rho n)) :
    Y.jt n (∑ i, a i * b i) = ∑ i, Y.jt n (a i) * Y.jt n (b i) := by
  rw [polydisc_jt_sum Y hn _ _ fun i _ => mul_mem (ha i) (hb i)]
  exact Finset.sum_congr rfl fun i _ => Y.jt_mul n hn _ (ha i) _ (hb i)

theorem polydisc_jt_mulVec {k l : ℕ} (A : Matrix (Fin k) (Fin l) S.PS) (w : Fin l → S.PS)
    (hA : ∀ i j, A i j ∈ tateAlgebraEqualRadius K S.g (Y.rho n)) (hw : ∀ j, w j ∈ tateAlgebraEqualRadius K S.g (Y.rho n)) (i : Fin k) :
    Y.jt n (A.mulVec w i) = (A.map (Y.jt n)).mulVec (fun j => Y.jt n (w j)) i :=
  polydisc_jt_sum_mul Y hn (A i) w (hA i) hw
end Gen

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z) {L : LeafData s.S}
  (Y : leafFunctionData s.S L) {n : ℕ} (hn : L.n0 ≤ n)

theorem planeRestriction_monomial_zero₂ (n : ℕ) (f : s.S.PS) : rho s n (s.S.mono 0 f) = levelLeafSeriesToPlane s n f := by
  rw [rho_mono]
  simp [W4Base.be, ex_zero]

include hn
theorem planeRestriction_C₂ (a : s.G.CC) : rho s n (Y.jt n (MvPowerSeries.C a)) = kC a := by
  rw [Y.jt_C n hn, planeRestriction_monomial_zero₂, levelLeafSeriesToPlane, leafSeriesToPlane_C]

theorem planeRestriction_coordinate_eq_mul_X : rho s n (Y.jt n Y.sF) = kC (firstGaussVariable₂ s) * PowerSeries.X := by
  rw [Y.levelRestriction_leafCoord n hn, planeRestriction_monomial_zero₂, map_mul, levelLeafSeriesToPlane, leafSeriesToPlane_C, levelLeafSeriesToPlane_X0, ← mul_assoc, ← map_mul]
  congr 2
  show _ * ((p : s.G.CC) ^ n * firstGaussVariable₂ s) = _
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), one_mul]

theorem planeRestriction_mul_deriv_eq_planeEulerOperator {f : s.S.PS} (hf : f ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n)) :
    rho s n (Y.jt n (Y.sF * Y.ds f)) = PlaneEulerOperator (rho s n (Y.jt n f)) := by
  rw [Y.jt_mul n hn _ (Y.leafCoord_mem _ (Y.rho_mem n)) _ (ds_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) hf), map_mul, planeRestriction_coordinate_eq_mul_X s Y hn,
    Y.levelRestriction_leafDeriv n hn f hf, planeEulerOperator_rho s Y n]

end
end AbsoluteGrothendieck.ConstantClassPlane.Lg
