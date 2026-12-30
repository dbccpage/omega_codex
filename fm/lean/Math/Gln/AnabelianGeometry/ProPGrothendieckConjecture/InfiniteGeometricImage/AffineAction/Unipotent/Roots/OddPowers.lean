import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.TwistedLift

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Polynomial Module ProPGrothendieck.IR ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
def SmallFiniteOuterOrderInner : Prop := ForallSurfaceGroups fun p _ Y => ∀ k : MulAut Y.Q, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k⁻¹ → (∃ m ≠ 0, k ^ (m : ℕ) ∈ In Y) → k ∈ In Y
def RCn : Prop := ForallSurfaceGroups fun p _ Y => ∀ (G : Subgroup (MulAut Y.Q)) x, (∀ t ∈ G, Continuous t) → (∀ t ∈ G, HoldsForPowersOnAllLayers p (.zpowers t) x) → HoldsForPowersOnAllLayers p G x
theorem rc_det {F M : Type} [Field F] [IsAlgClosed F] [AddCommGroup M] [Module F M] (A : End F M) {r : ℕ} (τ : Fin r → F) (D : ∀ b : F, LinearMap.det (b • 1 - A) = ∏ i, (b - τ i)) {n : ℕ} (hn : Odd n) (a : F) :
    LinearMap.det (a • 1 - A ^ n) = ∏ i, (a - τ i ^ n) := by
  have sp : (X ^ n - C a : F[X]).Splits := IsAlgClosed.splits _
  have hP := sp.eq_prod_roots_of_monic (monic_X_pow_sub_C a hn.pos.ne')
  have card : (X ^ n - C a : F[X]).roots.card = n := by rw [← sp.natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  generalize (X ^ n - C a : F[X]).roots = R at hP card
  have hQ : (C a - X ^ n : F[X]) = (R.map fun r => C r - X).prod := by
    have := Multiset.prod_map_neg (R.map fun r => (X - C r : F[X]))
    rw [Multiset.map_map, Multiset.card_map, card, hn.neg_one_pow, ← hP] at this
    calc (C a - X ^ n : F[X]) = -1 * (X ^ n - C a) := by ring
      _ = _ := this.symm
      _ = _ := congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => neg_sub _ _)
  let φ : F[X] →* F := (LinearMap.det : End F M →* F).comp ((aeval A : F[X] →ₐ[F] End F M) : F[X] →* End F M)
  have h1 : φ (C a - X ^ n) = LinearMap.det (a • 1 - A ^ n) := by simp [φ, Algebra.algebraMap_eq_smul_one]
  have h2 : ∀ r, φ (C r - X) = ∏ i, (r - τ i) := fun r => by rw [← D r]; simp [φ, Algebra.algebraMap_eq_smul_one]
  rw [← h1, hQ, map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, h2]
  rw [show (fun r => ∏ i, (r - τ i)) = fun r => (Finset.univ.val.map fun i => r - τ i).prod from rfl, Multiset.prod_map_prod_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_)
  have := congrArg (eval (τ i)) hQ
  rw [eval_multiset_prod, Multiset.map_map] at this
  simp only [eval_sub, eval_C, eval_pow, eval_X, Function.comp_def] at this
  exact this.symm
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V B : Subgroup Y.Q} {t : MulAut Y.Q}
theorem relative_condition_pow (kb : Kb V t B) (n : ℕ) : Kb V (t ^ n) B := by
  induction n with
  | zero => exact ⟨continuous_id, fun y => ⟨Iff.rfl, fun _ => by simp⟩⟩
  | succ n i =>
    rw [pow_succ']
    exact ⟨kb.1.comp i.1, fun y => ⟨((kb.2 _).1).trans (i.2 y).1, fun m => by
      have a := (kb.2 ((t ^ n) y)).2 ((i.2 y).1.2 m)
      simpa [mul_assoc] using B.mul_mem a ((i.2 y).2 m)⟩⟩
theorem liesOverRationalPointOutside_odd_pow {r : ℕ} {c : Fin r → V} (kb : Kb V t B) (rt : SO.U.HasRootsOnCharacters V t B c) {n : ℕ} (hn : Odd n) : SO.U.HasRootsOnCharacters V (t ^ n) B fun i => c i ^ n := by
  intro k2 ψ A2 a hk cψ n1 kψ on
  obtain ⟨k1, A, h1, oa⟩ := t1_ex kb kψ
  obtain rfl : A2 = A ^ n := gi_uniq on (by
    convert t1_op oa n using 1
    exact funext fun y => Subtype.ext ((hk y).trans (coe_iterate_eq_pow_apply₂ h1 n y).symm))
  simp only [map_pow]
  exact rc_det A _ (fun b => rt k1 ψ A b h1 cψ n1 kψ oa) hn a
end ProPGrothendieck.SO.A.U
