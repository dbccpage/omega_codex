import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.Pullback

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {A : Arith X}

theorem eval2_const_mul_of_isHomogeneous {σ R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S) {f : MvPolynomial σ R}
    {k : ℕ} (hf : f.IsHomogeneous k) (c : S) (y : σ → S) :
    MvPolynomial.eval₂ φ (fun j => c * y j) f = c ^ k * MvPolynomial.eval₂ φ y f := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hf.degree_eq_sum_deg_support hd]
  ring

theorem embedding_aeval_eq_eval2 (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₃ T G io) {m : ℕ}
    (g : Fin m → T.KK) (f : MvPolynomial (Fin m) (Qb p)) :
    io (MvPolynomial.aeval g f) =
      MvPolynomial.eval₂ (G.io.comp (algebraMap (Qb p) ℂ_[p])) (fun j => io (g j)) f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext fun s => hio s

theorem same_curve_of_proportional (T T' : Pre0 A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (io' : T'.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₃ T G io) (hio' : IsEmbeddingOverAlgClosure₃ T' G io') (α β : G.CC) (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHomomorphisms A V → T.IsFormOfHomomorphism V w g → T'.IsFormOfHomomorphism V w g' →
      io g * α = io' g' * β) : T.SameQuotientCurve T' V := by
  intro m w g g' hj k f hf
  have key : α ^ k * io (MvPolynomial.aeval g f) = β ^ k * io' (MvPolynomial.aeval g' f) := by
    rw [embedding_aeval_eq_eval2 T G io hio, embedding_aeval_eq_eval2 T' G io' hio', ← eval2_const_mul_of_isHomogeneous _ hf, ← eval2_const_mul_of_isHomogeneous _ hf]
    congr 1
    funext j
    rw [mul_comm α, mul_comm β]
    exact h _ _ _ (hj j).1 (hj j).2.1 (hj j).2.2
  constructor
  · intro h0
    rw [h0, map_zero, mul_zero] at key
    exact (map_eq_zero io').mp ((mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hβ))
  · intro h0
    rw [h0, map_zero, mul_zero] at key
    exact (map_eq_zero io).mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hα))

theorem embeddings_agree_of_proportional (T : Pre0 A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io io' : T.KK →+* G.CC)
    (hio : IsEmbeddingOverAlgClosure₃ T G io) (hio' : IsEmbeddingOverAlgClosure₃ T G io') (α β : G.CC) (hα : α ≠ 0)
    (h : ∀ g ∈ T.Frm V, io g * α = io' g * β) (h0 : ∃ g ∈ T.Frm V, g ≠ 0) :
    ∀ a ∈ T.CoverFunctionField V, io a = io' a := by
  obtain ⟨g0, hg0, hne⟩ := h0
  have hβ : β ≠ 0 := by
    intro hb
    have := h g0 hg0
    rw [hb, mul_zero] at this
    exact hne ((map_eq_zero io).mp ((mul_eq_zero.mp this).resolve_right hα))
  have key : ∀ g ∈ T.Frm V, io g = io' g * (β / α) := fun g hg => by
    rw [← mul_div_assoc, eq_div_iff hα, h g hg]
  let S : IntermediateField (Qb p) T.KK :=
    (RingHom.eqLocusField io io').toIntermediateField fun s => (hio s).trans (hio' s).symm
  have hS : T.CoverFunctionField V ≤ S := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z ⟨g, hg, g', hg', rfl⟩
    change io (g / g') = io' (g / g')
    rw [map_div₀, map_div₀, key g hg, key g' hg', mul_div_mul_right _ _ (div_ne_zero hβ hα)]
  intro a ha
  exact hS ha

theorem exists_factors_of_same_class (h : In p) (hSp : AlgebraicFormsSpan p) (hFL : FiniteSetInFiniteExtension p) (M : Mod X) (hfull : M.IsFull) {n : ℕ}
    (G : GaussField₂ p n) (T T' : Pre A) (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (q q' : G.De → X.F)
    (hP : IsPt T.toPre0 M.V G io q) (hP' : IsPt T'.toPre0 M.V G io' q')
    (hE : G.hy (fun δ => M.ab (q δ)) = G.hy (fun δ => M.ab (q' δ))) :
    ∃ α β : G.CC, α ≠ 0 ∧ ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHomomorphisms A M.V → T.IsFormOfHomomorphism M.V w g →
      T'.IsFormOfHomomorphism M.V w g' → io g * α = io' g' * β := by
  classical
  obtain ⟨L, x0, F, hL, D, hsub, hD, -, hnz⟩ := hFL n G {io T.x, io' T'.x} (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hP.2.2.1
    · rw [Finset.mem_singleton.mp hs]; exact hP'.2.2.1)
  have hx : io T.x ∈ L := hsub _ (Finset.mem_insert_self _ _)
  have hx' : io' T'.x ∈ L := hsub _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨k, hk⟩ := hnz _ hx hP.2.1
  exact ⟨_, _, hk, fun w g g' hw hg hg' =>
    pullback_mul_derivation_eq_of_same_class h hSp M hfull G T T' io io' q q' hP hP' hE L x0 F hL D hx hx' hD hw hg hg' k⟩

end
end AbsoluteGrothendieck.TowerFormsPoints.S8
