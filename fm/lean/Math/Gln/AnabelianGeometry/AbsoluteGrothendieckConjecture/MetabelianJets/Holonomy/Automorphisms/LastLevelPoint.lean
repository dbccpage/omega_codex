import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Levels.LevelPoints

namespace AbsoluteGrothendieck.TM.HolonomyTower.Iso
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.TM.HolonomyTower.Lat AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : AbsoluteGrothendieck.TM.Ctx p} {T : Tow X} {i : ℕ} {M : AbsoluteGrothendieck.TM.Mod X} (Λ : Lat T i M) (n : ℕ → ℕ)

theorem is_line : M.IsPt (pt Λ.lv Λ.c n i) Fin.elim0 Fin.elim0 :=
  isPt_levelPoint M.toDat Λ.c_wt Λ.c_ind Λ.existsLevelEqZero n i

theorem is_plane : M.IsPt (pt Λ.lv Λ.c n i) ![Λ.z] ![-(T.b : ℤ)] := by
  obtain ⟨h1, h2, -, h4⟩ := is_line Λ n
  have hb := T.b_pos
  refine ⟨h1, h2, fun k => ?_, ?_⟩
  · fin_cases k
    exact ⟨by simp; omega, Λ.z_wt⟩
  · have h5 : LinearIndependent ℂ_[p] fun k : {k : Fin Λ.g // pt Λ.lv Λ.c n i k ≠ 0} => pt Λ.lv Λ.c n i k :=
      h4.comp Sum.inl Sum.inl_injective
    refine h5.sum_type (linearIndependent_unique_iff.2 Λ.z_ne) (Submodule.disjoint_def.2 fun x hx hx' => ?_)
    have e1 : M.N.mulVec x = x := by
      refine Submodule.span_induction (p := fun x _ => M.N.mulVec x = x) ?_ (by simp) ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩
        simpa using M.sen 1 _ (h2 k)
      · intro x y _ _ a b
        rw [Matrix.mulVec_add, a, b]
      · intro a x _ b
        rw [Matrix.mulVec_smul, b]
    have e2 : M.N.mulVec x = -(T.b : ℂ_[p]) • x := by
      refine Submodule.span_induction (p := fun x _ => M.N.mulVec x = -(T.b : ℂ_[p]) • x) ?_ (by simp) ?_ ?_ hx'
      · rintro _ ⟨k, rfl⟩
        fin_cases k
        simpa using M.sen _ _ Λ.z_wt
      · intro x y _ _ a b
        rw [Matrix.mulVec_add, a, b, smul_add]
      · intro a x _ b
        rw [Matrix.mulVec_smul, b, smul_comm]
    have e3 : (((T.b + 1 : ℕ)) : ℂ_[p]) • x = 0 := by
      rw [Nat.cast_add, add_smul, Nat.cast_one, one_smul]
      rw [e1, neg_smul] at e2
      exact neg_eq_iff_add_eq_zero.1 e2.symm
    exact (smul_eq_zero.1 e3).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))

theorem is_form (k : ℕ) (l : Fin Λ.g) {y : X.F} (hy : y ∈ T.W i) :
    form (pt Λ.lv Λ.c n k l) (M.ab y) = if Λ.lv l ≤ k then (p : ℂ_[p]) ^ n (Λ.lv l) * Λ.C l y else 0 := by
  unfold pt
  split_ifs
  · rw [lt_form_smul, Λ.c_eq l y hy]
  · exact lt_form_zero _

theorem is_form_top (l : Fin Λ.g) {y : X.F} (hy : y ∈ T.W i) :
    form (pt Λ.lv Λ.c n i l) (M.ab y) = (p : ℂ_[p]) ^ n (Λ.lv l) * Λ.C l y := by
  rw [is_form Λ n i l hy, if_pos (Λ.levelLe l)]

theorem line_levelPoint_form_eq_levelForm (G : GaussField₂ p Λ.g) (k : ℕ) {y : X.F} (hy : y ∈ T.W i) :
    (M.ln G (pt Λ.lv Λ.c n k)).β 0 (M.ab y) = Λ.bk G n k y := by
  show ∑ l, G.θ l * G.io (form (pt Λ.lv Λ.c n k l) (M.ab y)) = _
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [is_form Λ n k l hy]
  split_ifs <;> simp

theorem is_le (T : Tow X) (k : ℕ) : T.W k ≤ T.V :=
  (antitone_nat_of_succ_le T.anti : Antitone T.W) (Nat.zero_le k)

theorem is_add (T : Tow X) : ∀ x ∈ T.V, ∀ y ∈ T.V, T.ζ (x * y) = T.ζ x + T.ζ y :=
  fun x hx y hy => T.hom.2 ⟨x, hx⟩ ⟨y, hy⟩

theorem is_rho (T : Tow X) {σ : X.H0} (hσ : σ ∈ T.H) {y : X.F} (hy : y ∈ T.V) : X.ρ σ y ∈ T.V := by
  have := (T.keep 0 1 T.V.one_mem σ hσ y).2 hy
  rw [one_mul, inv_one, mul_one] at this
  exact this

theorem galoisAct_prime_pow (σ : X.H0) (k : ℕ) : ga σ ((p : ℂ_[p]) ^ k) = (p : ℂ_[p]) ^ k := by
  rw [galoisAct_eq_galoisExtendCompletion, map_pow, map_natCast]

end
end AbsoluteGrothendieck.TM.HolonomyTower.Iso
