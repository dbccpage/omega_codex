import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.SemilinearMatrix02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Defs02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.TwistedFormWeight


namespace AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {b : sc_B0 A}

theorem cj_one_apply₃ (v : X.F) : cjAtEveryPrime (1 : ArithSemidirectProduct₂AtEveryPrime A) v = v := by simp [cjAtEveryPrime]

theorem cj_inv_cj_apply (e : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : cjAtEveryPrime e⁻¹ (cjAtEveryPrime e v) = v := by
  rw [← cj_mul_apply₃_atEveryPrime, inv_mul_cancel, cj_one_apply₃]

theorem mem_stableLevel_iff_cj_mem (L : sc_St b) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ b.E0) (w : X.F) : w ∈ L.M.V ↔ cjAtEveryPrime e w ∈ L.M.V :=
  ⟨fun hw => (L.N_eq e he w hw).1, fun hw => by
    have := (L.N_eq e⁻¹ (inv_mem he) _ hw).1
    rwa [cj_inv_cj_apply] at this⟩

theorem sc_sym (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (hM : M.IsFull) {e : ArithSemidirectProduct₂AtEveryPrime A} (hk : ∀ w, w ∈ M.V ↔ cjAtEveryPrime e w ∈ M.V) :
    ∃ y : SymAtEveryPrime M M, y.σ = glAtEveryPrime e ∧ ∀ w ∈ M.V, y.φ w = cjAtEveryPrime e w :=
  (hI.pair.2 X M).2.1 A e.left e.right hM hk

theorem cj_mem_of_isModPowerKernel₄ (hI : InAtEveryPrime p) (L : sc_St b) {M' : ModAtEveryPrime X} {k : ℕ} (hV : L.M.IsModPowerKernel k M'.V) {e : ArithSemidirectProduct₂AtEveryPrime A}
    (he : e ∈ b.E0) {w : X.F} (hw : w ∈ M'.V) : cjAtEveryPrime e w ∈ M'.V := by
  obtain ⟨y, -, hy⟩ := sc_sym hI L.full (mem_stableLevel_iff_cj_mem L he)
  obtain ⟨hwV, hd⟩ := (hV w).1 hw
  refine (hV (cjAtEveryPrime e w)).2 ⟨(mem_stableLevel_iff_cj_mem L he w).1 hwV, fun i => ?_⟩
  choose a ha using hd
  have h1 : L.M.ab w = (p : ℤ_[p]) ^ k • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact ha j
  rw [← hy w hwV, y.hq w hwV, h1, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Dvd.intro _ rfl

theorem sc_keep' (hI : InAtEveryPrime p) (L : sc_St b) {M' : ModAtEveryPrime X} {k : ℕ} (hV : L.M.IsModPowerKernel k M'.V) {e : ArithSemidirectProduct₂AtEveryPrime A}
    (he : e ∈ b.E0) (w : X.F) : w ∈ M'.V ↔ cjAtEveryPrime e w ∈ M'.V :=
  ⟨cj_mem_of_isModPowerKernel₄ hI L hV he, fun hw => by
    have := cj_mem_of_isModPowerKernel₄ hI L hV (inv_mem he) hw
    rwa [cj_inv_cj_apply] at this⟩

theorem exists_semilinear_matrix_on_forms₇ (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (y : SymAtEveryPrime M M) :
    ∃ N1 : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p], ∀ v ∈ M.V, ∀ i,
      form (z.c i) (M.ab (y.φ v)) = chi p y.σ * ∑ j, N1 i j * y.σ • form (z.c j) (M.ab v) := by
  have h : ∀ i, ∃ μ : Fin (M.d + 1) → ℂ_[p], ∑ j, μ j • z.c j = sc_tw y.σ y.q.toLinearMap (z.c i) := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp
      ((((hI.ex.2.2.2 X).2.2 M).2.2.2.2 z).1 _ (sc_twist y (z.c i) (z.c_wt i)).1)
  choose μ hμ using h
  refine ⟨fun i j => y.σ • μ i j, fun v hv i => ?_⟩
  rw [(sc_twist y (z.c i) (z.c_wt i)).2 v hv, ← hμ i, form_sum_smul₅, padicAbsGalois_smul_sum]
  simp only [padicAbsGalois_smul_mul₂]

end

end AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
