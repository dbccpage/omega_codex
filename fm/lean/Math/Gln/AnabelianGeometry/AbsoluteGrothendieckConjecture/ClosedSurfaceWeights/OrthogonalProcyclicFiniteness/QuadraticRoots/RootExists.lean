import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.NoDoubleRoot
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} {c : Fin k → F}

def edgeQuadratic (s t : ZMod p) : (ZMod p)[X] := C 1 * X ^ 2 + C (-s) * X + C (-t)

theorem quadraticPoly_eval (s t y : ZMod p) : (edgeQuadratic p s t).eval y = y ^ 2 - s * y - t := by
  simp [edgeQuadratic]
  ring

theorem quadraticPoly_eval_ringHom {S : Type} [CommRing S] (ι : ZMod p →+* S) (r : S) (s t : ZMod p) :
    (edgeQuadratic p s t).eval₂ ι r = r ^ 2 - ι s * r - ι t := by
  simp [edgeQuadratic]
  ring

theorem quadraticPoly_irreducible_of_no_root (s t : ZMod p) (hno : ∀ y : ZMod p, y ^ 2 - s * y - t ≠ 0) :
    Irreducible (edgeQuadratic p s t) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [edgeQuadratic, natDegree_quadratic one_ne_zero]
    simp
  · intro y hy
    exact hno y (by rw [← quadraticPoly_eval]; exact hy)

def rootEvalMap {S : Type} [CommRing S] (ι : ZMod p →+* S) (r : S) (d : F → measureModP p (procyclicCosetSpace c))
    (μ : Fin k → measureModP p (procyclicCosetSpace c)) (i : Fin k) (h : F) (a : affineFunctionSpace p c) : S :=
  ι (evalAtTranslatedShiftedBase p c d μ a h i) + ι (edgeValueAt p c i h a) * r

section
variable {d : F → measureModP p (procyclicCosetSpace c)} {μ : Fin k → measureModP p (procyclicCosetSpace c)}
  {mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c} {ν : Fin k → ZMod p} {κ : Fin k → ZMod p}
  {S : Type} [CommRing S] (ι : ZMod p →+* S) (r : S)

theorem rootCharacter_phi_mul (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (i : Fin k)
    (hr : r ^ 2 = ι (1 + ν i) * r + ι (κ i)) (h : F) (a b : affineFunctionSpace p c) :
    rootEvalMap p ι r d μ i h (mul a b) = rootEvalMap p ι r d μ i h a * rootEvalMap p ι r d μ i h b := by
  unfold rootEvalMap
  rw [evalAtTranslatedShiftedBase_mul p hs hq, edgeValue_mul p hs]
  simp only [map_add, map_mul, map_one] at hr ⊢
  linear_combination (-(ι (edgeValueAt p c i h a) * ι (edgeValueAt p c i h b))) * hr

theorem rootCharacter_phi_pow (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (i : Fin k)
    (hr : r ^ 2 = ι (1 + ν i) * r + ι (κ i)) (h : F) (a : affineFunctionSpace p c) (n : ℕ) :
    rootEvalMap p ι r d μ i h (affineProductPow p c mul a n) = rootEvalMap p ι r d μ i h a ^ n := by
  induction n with
  | zero => simp [affineProductPow, rootEvalMap, evalAtTranslatedShiftedBase_one, edgeValue_one]
  | succ n ih =>
    show rootEvalMap p ι r d μ i h (mul a (affineProductPow p c mul a n)) = _
    rw [rootCharacter_phi_mul p ι r hs hq i hr, ih]
    ring

theorem false_of_quadratic_no_root (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (i : Fin k)
    (hno : ∀ y : ZMod p, y ^ 2 - (1 + ν i) * y - κ i ≠ 0) (f : locallyConstantModP p (procyclicCosetSpace c))
    (hf : ∀ e : procyclicCosetSpace c, e.1 ≠ i → f e = 0) (h0 : f (baseEdge c i) = 0) (x : F)
    (hx : f (x • baseEdge c i) ≠ 0) : False := by
  have hirr := quadraticPoly_irreducible_of_no_root p _ _ hno
  have : Fact (Irreducible (edgeQuadratic p (1 + ν i) (κ i))) := ⟨hirr⟩
  have : Module.Finite (ZMod p) (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : Finite (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) := Module.finite_of_finite (ZMod p)
  let _ : Fintype (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) := Fintype.ofFinite _
  have hr : AdjoinRoot.root (edgeQuadratic p (1 + ν i) (κ i)) ^ 2 =
      AdjoinRoot.of (edgeQuadratic p (1 + ν i) (κ i)) (1 + ν i) *
        AdjoinRoot.root (edgeQuadratic p (1 + ν i) (κ i)) +
      AdjoinRoot.of (edgeQuadratic p (1 + ν i) (κ i)) (κ i) := by
    have := AdjoinRoot.eval₂_root (edgeQuadratic p (1 + ν i) (κ i))
    rw [quadraticPoly_eval_ringHom] at this
    linear_combination this
  have hnot : ∀ u v w : ZMod p, AdjoinRoot.of (edgeQuadratic p (1 + ν i) (κ i)) u +
      AdjoinRoot.of (edgeQuadratic p (1 + ν i) (κ i)) v * AdjoinRoot.root (edgeQuadratic p (1 + ν i) (κ i)) =
      AdjoinRoot.of (edgeQuadratic p (1 + ν i) (κ i)) w → v = 0 := by
    intro u v w huv
    by_contra hv
    have hιv : AdjoinRoot.of (edgeQuadratic p (1 + ν i) (κ i)) v ≠ 0 := (_root_.map_ne_zero _).mpr hv
    have hr' : AdjoinRoot.root (edgeQuadratic p (1 + ν i) (κ i)) =
        AdjoinRoot.of (edgeQuadratic p (1 + ν i) (κ i)) ((w - u) * v⁻¹) := by
      rw [map_mul, map_inv₀, map_sub, ← huv]
      field_simp
      ring
    have hz := AdjoinRoot.eval₂_root (edgeQuadratic p (1 + ν i) (κ i))
    rw [hr', Polynomial.eval₂_at_apply, _root_.map_eq_zero, quadraticPoly_eval] at hz
    exact hno _ hz
  set ι := AdjoinRoot.of (edgeQuadratic p (1 + ν i) (κ i)) with hι
  set r := AdjoinRoot.root (edgeQuadratic p (1 + ν i) (κ i)) with hrr
  set t := evalAtTranslatedShiftedBase p c d μ ((0, f) : affineFunctionSpace p c) 1 i with ht
  have hsup : supportedOnEdgeOrbit p c i ((-t, f) : affineFunctionSpace p c) := fun e he => hf e he
  have hΦ1 : rootEvalMap p ι r d μ i 1 ((-t, f) : affineFunctionSpace p c) = 0 := by
    simp only [rootEvalMap, edgeValueAt, one_smul, h0, ht, evalAtTranslatedShiftedBase, affineEval]
    simp
  have hΦx : rootEvalMap p ι r d μ i x ((-t, f) : affineFunctionSpace p c) ≠ 0 := by
    intro hz
    exact hx (hnot _ _ 0 (hz.trans (map_zero ι).symm))
  have hcard : 1 < Fintype.card (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) := Fintype.one_lt_card
  have hq1 : Fintype.card (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) - 1 ≠ 0 := by omega
  have hsupe := edgeTypeSupport_pow p hs i hsup (Fintype.card (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) - 1)
  have hR : ∀ g : F, edgeValueAt p c i g (affineProductPow p c mul ((-t, f) : affineFunctionSpace p c)
      (Fintype.card (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) - 1)) = 0 := by
    intro g
    have hpg := rootCharacter_phi_pow p ι r hs hq i hr g ((-t, f) : affineFunctionSpace p c)
      (Fintype.card (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) - 1)
    by_cases hz : rootEvalMap p ι r d μ i g ((-t, f) : affineFunctionSpace p c) = 0
    · rw [hz, zero_pow hq1] at hpg
      exact hnot _ _ 0 (hpg.trans (map_zero ι).symm)
    · rw [FiniteField.pow_card_sub_one_eq_one _ hz] at hpg
      exact hnot _ _ 1 (hpg.trans (map_one ι).symm)
  have h2 := snd_eq_zero_of_edgeValue_eq_zero p i hsupe hR
  have hc : ∀ g : F, rootEvalMap p ι r d μ i g (affineProductPow p c mul ((-t, f) : affineFunctionSpace p c)
      (Fintype.card (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) - 1)) =
      ι (affineProductPow p c mul ((-t, f) : affineFunctionSpace p c)
        (Fintype.card (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) - 1)).1 := by
    intro g
    simp only [rootEvalMap, evalAtTranslatedShiftedBase_of_snd_eq_zero p i g _ h2, edgeValueAt, h2]
    simp
  have e1 := rootCharacter_phi_pow p ι r hs hq i hr 1 ((-t, f) : affineFunctionSpace p c)
    (Fintype.card (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) - 1)
  have ex := rootCharacter_phi_pow p ι r hs hq i hr x ((-t, f) : affineFunctionSpace p c)
    (Fintype.card (AdjoinRoot (edgeQuadratic p (1 + ν i) (κ i))) - 1)
  rw [hΦ1, zero_pow hq1, hc] at e1
  rw [FiniteField.pow_card_sub_one_eq_one _ hΦx, hc, e1] at ex
  exact zero_ne_one ex
end
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
