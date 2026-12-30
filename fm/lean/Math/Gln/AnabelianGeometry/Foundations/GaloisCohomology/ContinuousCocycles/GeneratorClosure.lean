import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.GeometricFixesCompositum

set_option linter.unusedSectionVars false

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

namespace CocycleOnGenerators

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K} {L : Type} [Field L]
  [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)] {S : Set (HPlace (kF (K := K) p) L)}
  {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}

def sig (hR : (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (hrs : ∀ g t, ((rs g t : twT _ L (HE.Cl K) l S) : HE.Cl K) = g.1 t) (g : X.G) (hg : g.1 ∈ HE.barPart (K := K) p X.G) :
    towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S :=
  AlgEquiv.ofRingEquiv (f := rs g) fun r => Subtype.ext (by
    rw [hrs]; exact GeometricPartFixesCompositum.fixes_compositum_of_mem_geometricPart hR g hg r)

theorem sig_apply (hR : (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (hrs : ∀ g t, ((rs g t : twT _ L (HE.Cl K) l S) : HE.Cl K) = g.1 t) (g : X.G) (hg : g.1 ∈ HE.barPart (K := K) p X.G) (t) :
    sig hR hrs g hg t = rs g t := rfl

theorem lift_closure {d : ℕ} (x : Fin d → towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (gs : Fin d → X.G)
    (hgs : ∀ i t, rs (gs i) t = x i t) :
    ∀ δ ∈ Subgroup.closure (Set.range x), ∃ w ∈ Subgroup.closure (Set.range gs), ∀ t, rs w t = δ t := by
  intro δ hδ
  induction hδ using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨gs i, Subgroup.subset_closure ⟨i, rfl⟩, hgs i⟩
  | one => exact ⟨1, one_mem _, fun t => by simp⟩
  | mul y z _ _ hy hz =>
    obtain ⟨w1, h1, e1⟩ := hy
    obtain ⟨w2, h2, e2⟩ := hz
    refine ⟨w1 * w2, mul_mem h1 h2, fun t => ?_⟩
    rw [map_mul]
    show rs w1 (rs w2 t) = y (z t)
    rw [e2, e1]
  | inv y _ hy =>
    obtain ⟨w, h, e⟩ := hy
    refine ⟨w⁻¹, inv_mem h, fun t => ?_⟩
    have h1 : rs w (y⁻¹ t) = t := by
      rw [e]; show y (y.symm t) = t; exact y.apply_symm_apply t
    rw [map_inv]
    show (rs w).symm t = y.symm t
    conv_lhs => rw [← h1]
    exact (rs w).symm_apply_apply _

variable {m : Type} [Fintype m] [DecidableEq m]

theorem bar_one : (1 : X.G).1 ∈ HE.barPart (K := K) p X.G := ⟨one_mem _, fun _ _ => rfl⟩

theorem bar_mul {a b : X.G} (ha : a.1 ∈ HE.barPart (K := K) p X.G) (hb : b.1 ∈ HE.barPart (K := K) p X.G) :
    (a * b).1 ∈ HE.barPart (K := K) p X.G :=
  ⟨(a * b).2, fun c hc => by show a.1 (b.1 c) = c; rw [hb.2 c hc, ha.2 c hc]⟩

theorem bar_inv {a : X.G} (ha : a.1 ∈ HE.barPart (K := K) p X.G) : (a⁻¹).1 ∈ HE.barPart (K := K) p X.G :=
  ⟨(a⁻¹).2, fun c hc => by show (a.1).symm c = c; exact (AlgEquiv.symm_apply_eq _).mpr (ha.2 c hc).symm⟩

theorem z_one {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)} (z : GeometricCocycles p l X W) : z.1 1 = 0 := by
  have h := z.2.2.2.1 1 1 bar_one bar_one
  simp only [mul_one, map_one, Units.val_one, Matrix.one_mulVec] at h
  have : z.1 1 + z.1 1 - z.1 1 = z.1 1 - z.1 1 := by rw [← h]
  simpa using this

theorem z_closure {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)} (z : GeometricCocycles p l X W) {d : ℕ} (gs : Fin d → X.G)
    (hb : ∀ i, (gs i).1 ∈ HE.barPart (K := K) p X.G) (h0 : ∀ i, z.1 (gs i) = 0) :
    ∀ w ∈ Subgroup.closure (Set.range gs), w.1 ∈ HE.barPart (K := K) p X.G ∧ z.1 w = 0 := by
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨hb i, h0 i⟩
  | one => exact ⟨bar_one, z_one z⟩
  | mul a b _ _ ha hb' =>
    refine ⟨bar_mul ha.1 hb'.1, ?_⟩
    rw [z.2.2.2.1 a b ha.1 hb'.1, ha.2, hb'.2, Matrix.mulVec_zero, add_zero]
  | inv a _ ha =>
    refine ⟨bar_inv ha.1, ?_⟩
    have h := z.2.2.2.1 a a⁻¹ ha.1 (bar_inv ha.1)
    rw [mul_inv_cancel, z_one z, ha.2, zero_add] at h
    have h2 := congrArg (fun v => (W a⁻¹).val.mulVec v) h
    simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h2
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec] at h2
    exact h2.symm

end CocycleOnGenerators
end AffineCurveCorrespondences
end G
end PadicSections
