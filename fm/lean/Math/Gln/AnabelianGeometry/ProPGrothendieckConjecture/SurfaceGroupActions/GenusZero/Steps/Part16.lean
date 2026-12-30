import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Decomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.JordanDecomposition

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
theorem Pl_comap_comp {p : ℕ} [Fact p.Prime] {X Y : Fr p} (f : Y.Q →* X.Q) (h : Continuous f) {O : Subgroup X.Q} {c g} (a : IsKilledByIteratedDifferences O c g) : IsKilledByIteratedDifferences (O.comap f) c (g ∘ f) := by
  have d : ∀ l : List Y.Q, IteratedDifference₂ l (g ∘ f) = IteratedDifference₂ (l.map f) g ∘ f := fun l => by
    induction l with
    | nil => rfl
    | cons x l i => funext y; simp [IteratedDifference₂, i]
  exact ⟨a.1.comp h, fun l u v => by rw [d, a.2 _ (by simp [u]) (by simpa using v)]; rfl⟩
theorem TT_of_AN : LogarithmConvergenceBounds₂ → TT := by
  intro an p _ X M H s Θ Θ' a _ b _ ν ν' T T' O c f n n' o o' hO hf
  obtain ⟨N, le, hN, -, st, -⟩ := dc_of_an an p X O hO
  obtain ⟨d, ρ, φ, t, -, sp, pl⟩ := ((an p X).2 N c hN).2.2
  obtain ⟨d', ρ', φ', t', li, sp', -⟩ := ((an p M.B).2 (N.comap M.f) c (hN.preimage M.con.2.1)).2.2
  obtain ⟨x, rfl⟩ := sp f (unipotent_mono hf le le_rfl)
  choose y hy using fun i => sp' _ (Pl_comap_comp M.f M.con.2.1 (pl st (Pi.single i 1)))
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
  have r1 : r 1 = 1 := by simpa using congr($hr 1)
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin d') (Fin d) ℚ_[p], ∀ i q, φ i (M.f q) = ∑ k, A k i * φ' k q := ⟨of fun k i => r (y i k), fun i q => by
    simpa [cb, Pi.single_apply, r1, mul_comm] using congrArg r (congrFun (hy i) q)⟩
  have e : ∀ x, cb φ x ∘ M.f = cb φ' (bc A *ᵥ x) := fun x => funext fun q => by
    simp only [cb, Function.comp, hA, mulVec, dotProduct, map_apply, Finset.sum_smul, Finset.smul_sum, ← Algebra.smul_def, smul_smul, mul_comm (φ' _ q)]
    exact Finset.sum_comm
  have i : ∀ g, A * ρ g = (ρ'.comp M.φ) g * A := fun g => Matrix.ext fun m i => by
    refine Fintype.linearIndependent_iffₛ.1 li (fun m => (A * ρ g) m i) (fun m => (ρ' (M.φ g) * A) m i) (funext fun q => ?_) m
    have u := (t.2 i).2 g (M.f q)
    rw [← M.auxiliaryFullCondition.2.1, map_inv M.φ] at u
    simp only [hA, (t'.2 _).2, Finset.mul_sum] at u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (γ := Fin d') (α := Fin d')]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using u.symm
  have c' : Continuous (ρ'.comp M.φ) := t'.1.comp M.con.2.2
  obtain ⟨S, -, hS⟩ := se_holds₂ p H X.odd a.1
  have k := (hS _ ((ρ'.comp M.φ).comp s) (c'.comp a.2.1)).1
  have j := (a.2.2.2.1.2 _ _ ρ _ t.1 c').1 A (.of_forall i)
  rw [(k _).1 (a.2.2.2.2 _ _ c'), ← (k _).1 (b.2.2.2.2 _ _ t'.1)] at j
  rw [e, o _ _ _ t, o' _ _ _ t', e, mulVec_mulVec, mulVec_mulVec, C.IsJordanNilpotentPart.nat (n _ ρ) (n' _ ρ') j]
end ProPGrothendieck.SurfaceGroupOuterActions.K
