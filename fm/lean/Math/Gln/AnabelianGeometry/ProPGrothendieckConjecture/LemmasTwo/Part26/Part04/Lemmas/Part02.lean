import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part45
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {y : F} {W : ValuationSubring F}

theorem d1_g (σ : RingAut F) (f : ∀ c : ℚ_[p], σ (algebraMap (Qb p) F (algebraMap _ _ c)) = algebraMap (Qb p) F (algebraMap _ _ c)) :
    ∃ g : padicAbsGaloisGroup p, ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c) := by
  let _ : Algebra ℚ_[p] F := ((algebraMap (Qb p) _).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) F := .of_algebraMap_eq fun _ => rfl
  exact ⟨(AlgEquiv.ofRingEquiv (f := σ) f).restrictNormal (Qb p), fun c => (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) f) (Qb p) c).symm⟩

variable (p L y) in
structure d1A (σ : RingAut F) : Prop where
  g : ∃ g : padicAbsGaloisGroup p, ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ _ (g c)
  y : σ y = y
  L : ∀ a ∈ L, σ a ∈ L

theorem d1_A {N : Subfield F} (e : adjoin (Qb p) (N : Set F) = L) (n0 : ∀ c : ℚ_[p], algebraMap (Qb p) F (algebraMap _ _ c) ∈ N) (yN : y ∈ N)
    {σ : RingAut F} (h : ∀ a ∈ N, σ a = a) : d1A p L y σ := by
  obtain ⟨g, k⟩ := d1_g σ fun c => h _ (n0 c)
  refine ⟨⟨g, k⟩, h y yN, fun a ha => ?_⟩
  rw [← e] at ha ⊢
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx => rw [h x hx]; exact subset_adjoin _ _ hx
  | algebraMap c => rw [k c]; exact IntermediateField.algebraMap_mem _ _
  | add a b _ _ ia ib => rw [map_add]; exact add_mem ia ib
  | inv a _ ia => rw [map_inv₀]; exact inv_mem ia
  | mul a b _ _ ia ib => rw [map_mul]; exact mul_mem ia ib

namespace d1A
variable {σ τ : RingAut F} (A : d1A p L y σ)
include A
theorem P : integralPolynomialRing p y ≤ (integralPolynomialRing p y).comap σ.toRingHom := by
  obtain ⟨g, k⟩ := A.g
  refine (Subring.closure_le (t := (Subring.closure _).comap σ.toRingHom)).2 ?_
  rintro _ (rfl | ⟨c, l, rfl⟩) <;> apply Subring.subset_closure
  exacts [.inl A.y, .inr ⟨_, (isom_bar g c).trans_le l, (k c).symm⟩]
theorem B {a : F} (m : a ∈ dsB L y) : σ a ∈ dsB L y :=
  ⟨A.L a m.1, m.2.map_of_comp_eq (σ.toRingHom.restrict _ _ A.P) σ.toRingHom rfl⟩
theorem le (H : dsC v D L y) {a : F} (m : a ∈ dsB L y) : v (σ a) ≤ v a := by
  obtain ⟨g, k⟩ := A.g
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨c, c0, e, e1⟩ := H.nrm' m.1 a0
  have h := H.abs_le_one_of_isIntegral_polynomialRing (A.B (H.sat a m c⁻¹ e1.le)).2
  rw [Algebra.smul_def, map_mul, k, map_mul, H.hc, isom_bar, norm_inv, ← e] at h
  have : 0 < v a := v.pos a0
  rwa [inv_mul_le_iff₀ this, mul_one] at h
theorem eqB (H : dsC v D L y) (A' : d1A p L y τ) (i : ∀ a, τ (σ a) = a) {a : F} (m : a ∈ dsB L y) : v (σ a) = v a :=
  (A.le H m).antisymm (by simpa [i] using A'.le H (A.B m))
theorem eq1 (H : dsC v D L y) (A' : d1A p L y τ) (i : ∀ a, τ (σ a) = a) {a : F} (m : a ∈ L) (a1 : v a ≤ 1) : v (σ a) = v a := by
  obtain ⟨q, dq, hq⟩ := H.den m a1
  have e := A.eqB H A' i hq
  rw [map_mul, map_mul, map_mul, A.eqB H A' i (mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 (mem_integralPolynomialRing_of_isNormOneDenominator dq)), H.vD dq, one_mul, one_mul] at e
  exact e
theorem eq (H : dsC v D L y) (A' : d1A p L y τ) (i : ∀ a, τ (σ a) = a) {a : F} (m : a ∈ L) : v (σ a) = v a := by
  rcases le_total (v a) 1 with a1 | a1
  · exact A.eq1 H A' i m a1
  · have := A.eq1 H A' i (inv_mem m) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ a1)
    rwa [map_inv₀, map_inv₀, map_inv₀, inv_inj] at this
end d1A

end ProPGrothendieck.MotivicMarkedExtensions.T1.D
