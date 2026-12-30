import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.Forms

namespace AbsoluteGrothendieck.TM.HolonomyTower.Tow
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.TM.HolonomyTower.Lat
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_isWeightHomOn_of_mem_weightHom {X : AbsoluteGrothendieck.TM.Ctx p} {W : Subgroup X.F} {k : ℤ} {φ : W → ℂ_[p]} (hφ : φ ∈ HomsOfWeight₂ p X.ρ W k) :
    ∃ f, isWeightHomOn X W k f ∧ ∀ y : W, φ y = f y := by
  classical
  refine ⟨fun x => if hx : x ∈ W then φ ⟨x, hx⟩ else 0, (mem_weightHom_iff_isWeightHomOn X W k _).1 ?_, fun y => by simp⟩
  simpa using hφ

theorem tw_mem (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) (v : X.F) : v ∈ nxt p X.ρ W ↔ v ∈ W ∧ ∀ l : X.F → ℤ_[p],
    IsHom p W l → (∀ y : W, (∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ y = 0) → l y = 0) → (p : ℤ_[p]) ∣ l v := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  have one : ∀ l : X.F → ℤ_[p], IsHom p W l → l 1 = 0 := fun l hl => by
    have := hl.2 1 W.one_mem 1 W.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨W.one_mem, fun l hl _ => by rw [one l hl]; exact dvd_zero _⟩
  | mul x y _ _ hx hy =>
    exact ⟨W.mul_mem hx.1 hy.1, fun l hl h => by
      rw [hl.2 x hx.1 y hy.1]; exact dvd_add (hx.2 l hl h) (hy.2 l hl h)⟩
  | inv x _ hx =>
    refine ⟨W.inv_mem hx.1, fun l hl h => ?_⟩
    have := hl.2 x hx.1 _ (W.inv_mem hx.1)
    rw [mul_inv_cancel, one l hl] at this
    rw [(neg_eq_of_add_eq_zero_right this.symm).symm]
    exact (hx.2 l hl h).neg_right

theorem tw_le (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) : nxt p X.ρ W ≤ W := fun v hv => ((tw_mem X W v).1 hv).1

theorem pow_prime_mem_tower_successor (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) {y : X.F} (hy : y ∈ W) : y ^ p ∈ nxt p X.ρ W := by
  refine (tw_mem X W _).2 ⟨W.pow_mem hy p, fun l hl _ => ⟨l y, ?_⟩⟩
  have : ∀ n : ℕ, l (y ^ (n + 1)) = ((n + 1 : ℕ) : ℤ_[p]) * l y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hl.2 _ (W.pow_mem hy _) _ hy, ih]; push_cast; ring
  have h := this (p - 1)
  rwa [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at h

theorem tw_ker (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) (y : W) (h : ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ y = 0) :
    (y : X.F) ∈ nxt p X.ρ W :=
  (tw_mem X W _).2 ⟨y.2, fun l _ hl => by rw [hl y h]; exact dvd_zero _⟩

theorem tw_open (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    IsOpen (nxt p X.ρ W : Set X.F) := by
  obtain ⟨M, hM⟩ := (hE X).1 W hW
  have hab := hM ▸ M.pair.2.2.1
  have h1 : ∀ j, M.ab 1 j = 0 := fun j => by
    have := (hab j).2 1 W.one_mem 1 W.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  have h2 : ∀ᶠ v in 𝓝 (1 : X.F), ∀ j, ‖M.ab v j‖ < 1 := by
    refine eventually_all.2 fun j => ?_
    have := ((hab j).1.continuousAt (hW.mem_nhds W.one_mem)).norm
    exact this.eventually_lt continuousAt_const (by simp [h1 j])
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [h2, hW.mem_nhds W.one_mem] with v hv hvW
  refine (tw_mem X W v).2 ⟨hvW, fun l hl _ => ?_⟩
  obtain ⟨c, hc⟩ := lt_ev_ex M hE hM (fun y => GaussFieldAbelConverse.zc p (l y)) (continuous_padicIntCoe.comp_continuousOn hl.1)
    fun x hx y hy => by rw [hl.2 x hx y hy, map_add]
  choose y hy hj using fun j : Fin M.h => M.pair.2.2.2.1 (Pi.single j 1)
  have e : l v = ∑ j, M.ab v j * l (y j) := by
    have hi : Function.Injective (GaussFieldAbelConverse.zc p) :=
      (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
    apply hi
    rw [← hc v hvW, map_sum, form]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← hc _ (hM ▸ hy j), hj, lt_form_single]
  rw [e]
  exact Finset.dvd_sum fun j _ => ((PadicInt.norm_lt_one_iff_dvd _).1 (hv j)).mul_right _

theorem eventually_act_preserves_open_subgroup (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    ∀ᶠ τ : X.H0 in 𝓝 1, ∀ u ∈ W, X.ρ τ u ∈ W := by
  obtain ⟨M, hM⟩ := (hE X).1 W hW
  exact lt_ev_keep M hM

theorem tw_fwd (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) (v : X.F)
    (σ : X.H0) (hm : ∀ y ∈ W, v * X.ρ σ y * v⁻¹ ∈ W) : ∀ y ∈ nxt p X.ρ W, v * X.ρ σ y * v⁻¹ ∈ nxt p X.ρ W := by
  intro y hy
  rw [tw_mem] at hy ⊢
  refine ⟨hm y hy.1, fun l hl h => hy.2 (fun y => l (v * X.ρ σ y * v⁻¹))
    ⟨hl.1.comp (lt_m_cont X v σ).continuousOn hm, fun a ha b hb => ?_⟩
    fun z hz => h ⟨_, hm z z.2⟩ fun φ hφ => ?_⟩
  · beta_reduce
    rw [← hl.2 _ (hm a ha) _ (hm b hb), map_mul]
    congr 1
    group
  · obtain ⟨f, hf, e⟩ := exists_isWeightHomOn_of_mem_weightHom hφ
    have := hz _ ((mem_weightHom_iff_isWeightHomOn X W 1 _).2 (lt_twist hW (eventually_act_preserves_open_subgroup hE X W hW) v σ hm hf))
    have h3 := congrArg (ga σ) this
    rw [galoisAct_inv_cancel, galoisAct_eq_galoisExtendCompletion, map_zero] at h3
    exact (e _).trans h3

theorem tw_step (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) (v : X.F)
    (σ : X.H0) (hm : ∀ y, v * X.ρ σ y * v⁻¹ ∈ W ↔ y ∈ W) (y : X.F) :
    v * X.ρ σ y * v⁻¹ ∈ nxt p X.ρ W ↔ y ∈ nxt p X.ρ W := by
  refine ⟨fun h => ?_, tw_fwd hE X W hW v σ (fun y => (hm y).2) y⟩
  have := tw_fwd hE X W hW (X.ρ σ⁻¹ v⁻¹) σ⁻¹ (fun z hz => (hm _).1 (by simpa [mul_assoc] using hz)) _ h
  simpa [mul_assoc] using this

end
end AbsoluteGrothendieck.TM.HolonomyTower.Tow
