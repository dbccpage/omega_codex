import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FamilyExistence.FineStep02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02


namespace AbsoluteGrothendieck.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem step_property_transfer_of_forms_atEveryPrime {M M' : L0.ModAtEveryPrime X} {z0 : PtAtEveryPrime M} (Q : ∀ z1 : PtAtEveryPrime M', StepAtEveryPrime z0 z1 → Prop) (z1 : PtAtEveryPrime M') (s : StepAtEveryPrime z0 z1)
    (c : Fin (M'.d + 1) → Fin M'.h → ℂ_[p]) (h : c = z1.c) (wt : ∀ j, M'.FormHasWeight 1 (c j)) (ind : LinearIndependent ℂ_[p] c)
    (hc : ∀ j a, form (c (s.ι j)) a = form (z0.c j) (s.π a)) (hQ : Q z1 s) :
    Q ⟨c, wt, ind, z1.G⟩ ⟨s.k, s.hV, s.π, s.hπ, s.ι, hc, s.φ, s.φ_norm, s.mapCompEmbedding, s.φ_θ⟩ := by
  subst h
  exact hQ

theorem pt_scale_zero_exponent_atEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) : scAtEveryPrime z (fun _ => 0) = z := by
  have h : ∀ (c : Fin (M.d + 1) → Fin M.h → ℂ_[p]) (_ : c = z.c) wt ind, (⟨c, wt, ind, z.G⟩ : PtAtEveryPrime M) = z := by
    intro c h wt ind
    subst h
    rfl
  exact h _ (funext fun j => by simp) _ _

def isFineLevelStepAtEveryPrime (t : ℕ) {M M' : L0.ModAtEveryPrime X} {z0 : PtAtEveryPrime M} (z1 : PtAtEveryPrime M') (s : StepAtEveryPrime z0 z1) : Prop :=
  z1.Level ∧ (∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ s.Fine μ C) ∧
  (∀ x', z1.Cl x' → ∀ i j, ‖z1.eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + cHAtEveryPrime M)) ∧
  ∀ (T : TrAtEveryPrime z0 z0) (T' : TrAtEveryPrime z1 z1) (v : X.F), T'.y.Conj v → s.Compat s T T' → ∀ x' κ, z1.Cl x' →
    s.Clu x' κ → s.Clu (T'.map x') (T.map κ)

theorem eventually_isFineLevelStep_scale_atEveryPrime (hI : InAtEveryPrime p) (t : ℕ) {M M' : L0.ModAtEveryPrime X} {z0 : PtAtEveryPrime M} {z1 : PtAtEveryPrime M'} (s : StepAtEveryPrime z0 z1) (h0 : z0.Level) :
    ∀ᶠ N in atTop, isFineLevelStepAtEveryPrime t (s.pt N) (s.scale N) := by
  obtain ⟨⟨μ0, h1, h2⟩, ⟨C, h3⟩, h4⟩ := hI.step X M M' z0 z1 s
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(t : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have a1 := h3 (min μ0 ((p : ℝ) ^ (-(t : ℝ)))) (lt_min h1 hp) fun κ κ' a b c => h2 κ κ' a b (c.trans (min_le_left _ _))
  have a2 := Classical.epsilon_spec (hI.hi X M) z0 M' z1 s
  have a3 := (((hI.pair.2 X M).2.2 z0).2 M' M M' z1 z0 z1 s s).2.2
  filter_upwards [a1, a2, a3, h4 h0] with N b1 b2 b3 b4
  exact ⟨b4, ⟨_, C, min_le_right _ _, b1⟩, b2, b3⟩

theorem exists_exponents_isFineLevelStep_atEveryPrime (hI : InAtEveryPrime p) (t : ℕ) {M M' : L0.ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    (e : Fin (M.d + 1) → ℕ) (h0 : (scAtEveryPrime z e).Level) :
    ∃ (e' : Fin (M'.d + 1) → ℕ) (h : ∀ j, e' (s.ι j) = e j), (∀ j, j ∉ Set.range s.ι → t ≤ e' j) ∧
      (∀ j j', j ∉ Set.range s.ι → j' ∉ Set.range s.ι → e' j = e' j') ∧ isFineLevelStepAtEveryPrime t (scAtEveryPrime z' e') (scSAtEveryPrime s e e' h) := by
  classical
  have h1 : ∀ j, Function.extend s.ι e (fun _ => 0) (s.ι j) = e j := fun j => s.ι.injective.extend_apply _ _ _
  obtain ⟨N, hN, hQ⟩ := ((eventually_ge_atTop t).and (eventually_isFineLevelStep_scale_atEveryPrime hI t (scSAtEveryPrime s e _ h1) h0)).exists
  have h2 : ∀ j, j ∉ Set.range s.ι → Function.extend s.ι e (fun _ => N) j = N := fun j hj =>
    Function.extend_apply' _ _ _ hj
  have h3 : ∀ j, Function.extend s.ι e (fun _ => N) (s.ι j) = e j := fun j => s.ι.injective.extend_apply _ _ _
  refine ⟨_, h3, fun j hj => (h2 j hj).symm ▸ hN, fun j j' a b => (h2 j a).trans (h2 j' b).symm, ?_⟩
  refine step_property_transfer_of_forms_atEveryPrime (isFineLevelStepAtEveryPrime t) _ ((scSAtEveryPrime s e _ h1).scale N) (scAtEveryPrime z' (Function.extend s.ι e fun _ => N)).c
    (funext fun j => ?_) _ _ (scSAtEveryPrime s e _ h3).hc hQ
  simp only [PtAtEveryPrime.scale, scAtEveryPrime]
  by_cases hj : j ∈ Set.range s.ι
  · rw [if_pos (show j ∈ Set.range (scSAtEveryPrime s e _ h1).ι from hj)]
    obtain ⟨i, rfl⟩ := hj
    rw [h1, h3, one_smul]
  · rw [if_neg (show j ∉ Set.range (scSAtEveryPrime s e _ h1).ι from hj), h2 j hj, Function.extend_apply' _ _ _ hj, pow_zero,
      one_smul]

theorem exists_levelApproximants_isFineLevelStep_atEveryPrime (hI : InAtEveryPrime p) (S : ScAtEveryPrime A) : ∃ Φ : ApAtEveryPrime A, Φ.toScAtEveryPrime = S ∧ (∀ t, Φ.e t 0 = fun _ => 0) ∧
    (∀ t l, (Φ.zt t l).Level) ∧ ∀ t l, isFineLevelStepAtEveryPrime t (Φ.zt t (l + 1)) (Φ.st t l) := by
  choose f h1 h2 h3 h4 using fun t l (e : {e : S.J l → ℕ // (scAtEveryPrime (S.z l) e).Level}) => exists_exponents_isFineLevelStep_atEveryPrime hI t (S.s l) e.1 e.2
  let E : ∀ t l : ℕ, {e : S.J l → ℕ // (scAtEveryPrime (S.z l) e).Level} := fun t l =>
    Nat.rec ⟨fun _ => 0, (pt_scale_zero_exponent_atEveryPrime (S.z 0)).symm ▸ S.lev0⟩ (fun l e => ⟨f t l e, (h4 t l e).1⟩) l
  exact ⟨⟨S, fun t l => (E t l).1, fun _ _ => rfl, fun t l => h1 t l (E t l), fun t l => h2 t l (E t l),
    fun t l => h3 t l (E t l)⟩, rfl, fun _ => rfl, fun t l => (E t l).2, fun t l => h4 t l (E t l)⟩

end

end AbsoluteGrothendieck.LevelTower.Fm
