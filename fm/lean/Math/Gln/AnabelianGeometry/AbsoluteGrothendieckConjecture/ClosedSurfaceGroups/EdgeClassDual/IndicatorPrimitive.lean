import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EdgeClassDual.ExactnessInduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.TopologicalLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
  {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V)

theorem smul_edge_sigma_mk (w x : F) (i : Fin k) :
    (w • (⟨i, (x : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c)) = ⟨i, ((w * x : F) : F ⧸ Cyc (c i))⟩ := rfl

theorem exists_const_translate_eq_of_edgeDifference_eq {n : ℕ} (hE1 : edgeDifferenceKernelConstant o t n) (heo : ∀ (g : F) e, o (g • e) = g • o e)
    (het : ∀ (g : F) e, t (g • e) = g • t e) (A B C : LocallyConstant V (ZMod n)) (w : F) (r : ZMod n)
    (h : ∀ e, A (t (w • e)) - A (o (w • e)) = (B (t e) - B (o e)) + r * (C (t e) - C (o e))) :
    ∃ κ, ∀ v, A (w • v) = B v + r * C v + κ := by
  let G : LocallyConstant V (ZMod n) :=
    ⟨fun v => A (w • v) - B v - r * C v,
      ((A.isLocallyConstant.comp_continuous (continuous_const_smul w)).sub B.isLocallyConstant).sub
        (C.isLocallyConstant.comp (fun y => r * y))⟩
  obtain ⟨s, hs⟩ := hE1 G (fun e => by
    show A (w • t e) - B (t e) - r * C (t e) = A (w • o e) - B (o e) - r * C (o e)
    rw [← het, ← heo]
    linear_combination h e)
  refine ⟨s, fun v => ?_⟩
  have := hs v
  change A (w • v) - B v - r * C v = s at this
  linear_combination this

def edgePartIndicator (n : ℕ) (s : Fin k) : procyclicCosetSpace c → ZMod n := fun e => if e.1 = s then 1 else 0

theorem edgePartIndicator_smul (n : ℕ) (s : Fin k) (w : F) (e : procyclicCosetSpace c) : edgePartIndicator c n s (w • e) = edgePartIndicator c n s e := rfl

def orbitDifference {n : ℕ} (A : LocallyConstant V (ZMod n)) (v0 : V) (w : F) : ZMod n := A (w • v0) - A v0

theorem indicatorPrimitive_smul_eq_add_lambda {n : ℕ} (hE1 : edgeDifferenceKernelConstant o t n) (heo : ∀ (g : F) e, o (g • e) = g • o e)
    (het : ∀ (g : F) e, t (g • e) = g • t e) (s : Fin k) (A : LocallyConstant V (ZMod n))
    (hA : ∀ e, A (t e) - A (o e) = edgePartIndicator c n s e) (v0 : V) (w : F) (v : V) :
    A (w • v) = A v + orbitDifference A v0 w := by
  obtain ⟨κ, hκ⟩ := exists_const_translate_eq_of_edgeDifference_eq c o t hE1 heo het A A A w 0 (fun e => by
    rw [hA, hA, edgePartIndicator_smul]; ring)
  rw [hκ v, orbitDifference, hκ v0]; ring

theorem indicatorPrimitive_lambda_mul {n : ℕ} (hE1 : edgeDifferenceKernelConstant o t n) (heo : ∀ (g : F) e, o (g • e) = g • o e)
    (het : ∀ (g : F) e, t (g • e) = g • t e) (s : Fin k) (A : LocallyConstant V (ZMod n))
    (hA : ∀ e, A (t e) - A (o e) = edgePartIndicator c n s e) (v0 : V) (w w' : F) :
    orbitDifference A v0 (w * w') = orbitDifference A v0 w + orbitDifference A v0 w' := by
  have := indicatorPrimitive_smul_eq_add_lambda c o t hE1 heo het s A hA v0 w (w' • v0)
  simp only [orbitDifference, mul_smul] at this ⊢
  rw [this]; ring

theorem indicatorPrimitive_lambda_isLocallyConstant {n : ℕ} (A : LocallyConstant V (ZMod n)) (v0 : V) :
    IsLocallyConstant (orbitDifference A v0 : F → ZMod n) :=
  (A.isLocallyConstant.comp_continuous (continuous_id.smul continuous_const)).sub
    (IsLocallyConstant.const _)

theorem indicatorPrimitive_lambda_eq_zero_of_smul_eq {n : ℕ} (hE1 : edgeDifferenceKernelConstant o t n) (heo : ∀ (g : F) e, o (g • e) = g • o e)
    (het : ∀ (g : F) e, t (g • e) = g • t e) (s : Fin k) (A : LocallyConstant V (ZMod n))
    (hA : ∀ e, A (t e) - A (o e) = edgePartIndicator c n s e) (v0 v : V) (d : F) (hd : d • v = v) :
    orbitDifference A v0 d = 0 := by
  have := indicatorPrimitive_smul_eq_add_lambda c o t hE1 heo het s A hA v0 d v
  rw [hd] at this
  linear_combination -this
end
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
