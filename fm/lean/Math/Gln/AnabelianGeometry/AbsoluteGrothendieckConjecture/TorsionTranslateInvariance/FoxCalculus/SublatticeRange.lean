import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.Lemmas

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_action_pair₄ {X : Ctx p} (M : Mod X) : ∃ act : OpenInertiaAction p M.h, Pair p X.ρ M.V act M.ab := by
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := M.ex
  exact ⟨act, hP⟩

theorem isHom_map_pow_eq_nsmul {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ} {ab : F → Fin h → ℤ_[p]}
    (hab : ∀ i, IsHom p V fun y => ab y i) {v : F} (hv : v ∈ V) (n : ℕ) :
    ab (v ^ n) = n • ab v := by
  induction n with
  | zero =>
    funext i
    have h1 := (hab i).2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at h1
    simpa using (add_eq_left.mp h1.symm)
  | succ n ih =>
    funext i
    have e := (hab i).2 _ (V.pow_mem hv n) _ hv
    simp only at e
    rw [pow_succ, e, ih, succ_nsmul]
    rfl

theorem range_comp_iff_exists_cong {X : Ctx p} (M M' : Mod X) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k M'.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {CC : Type} (β : M.B → CC) (y : CC) :
    (∃ a', y = β (π a')) ↔ ∃ a, Cong k a 0 ∧ y = β a := by
  obtain ⟨act, hP⟩ := exists_action_pair₄ M
  obtain ⟨act', hP'⟩ := exists_action_pair₄ M'
  constructor
  · rintro ⟨a', rfl⟩
    obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a'
    refine ⟨π (M'.ab v), fun i => ?_, rfl⟩
    rw [Pi.zero_apply, sub_zero, ← hπ v hv]
    exact ((hV v).1 hv).2 i
  · rintro ⟨a, ha, rfl⟩
    have hdiv : ∀ i, ∃ c : ℤ_[p], a i = (p : ℤ_[p]) ^ k * c := fun i => by
      obtain ⟨c, hc⟩ := ha i
      exact ⟨c, by rw [← hc, Pi.zero_apply, sub_zero]⟩
    choose c hc using hdiv
    obtain ⟨v, hv, hvc⟩ := hP.2.2.2.1 c
    have hpow := isHom_map_pow_eq_nsmul hP.2.2.1 hv (p ^ k)
    have hmem : v ^ p ^ k ∈ M'.V := by
      refine (hV _).2 ⟨M.V.pow_mem hv _, fun i => ?_⟩
      rw [hpow, hvc]
      exact ⟨c i, by simp [nsmul_eq_mul]⟩
    refine ⟨M'.ab (v ^ p ^ k), ?_⟩
    rw [← hπ _ hmem, hpow, hvc]
    congr 1
    funext i
    rw [hc i]
    simp [nsmul_eq_mul]

end
end AbsoluteGrothendieck.W72.Fox
