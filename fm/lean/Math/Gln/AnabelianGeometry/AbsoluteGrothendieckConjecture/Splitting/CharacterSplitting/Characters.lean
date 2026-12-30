import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.TorsionPointValues

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W N : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {M : Subgroup F} {k : ℕ} {Ξ : Set (Fin h → ℂ_[p])}
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
set_option linter.unusedSectionVars false

def sh_f (hC : Chr p W ab ψ) : W →* Multiplicative (Fin h → ℤ_[p]) :=
  MonoidHom.mk' (fun v => Multiplicative.ofAdd (ab v)) fun a b => by
    rw [← ofAdd_add]; congr 1; funext i; exact (hC.1 i).2 a a.2 b b.2
theorem sh_ab (hC : Chr p W ab ψ) (v : W) : ab v = (sh_f hC v).toAdd := rfl

theorem sh_comm (hC : Chr p W ab ψ) (hL : sh_L W ab M k Ξ) (a b : W) : a * b * a⁻¹ * b⁻¹ ∈ M.subgroupOf W := by
  refine Subgroup.mem_subgroupOf.2 (hL.ker _ (Subtype.prop _) fun j => ?_)
  rw [sh_ab hC]
  simp
theorem sh_normal (hC : Chr p W ab ψ) (hL : sh_L W ab M k Ξ) : (M.subgroupOf W).Normal :=
  ⟨fun m hm v => by simpa using mul_mem (sh_comm hC hL v m) hm⟩
theorem sh_conj (hC : Chr p W ab ψ) (hL : sh_L W ab M k Ξ) : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M := fun v hv u hu =>
  Subgroup.mem_subgroupOf.1 ((sh_normal hC hL).conj_mem ⟨u, hL.MLeW hu⟩ (Subgroup.mem_subgroupOf.2 hu) ⟨v, hv⟩)

theorem sh_open (hW : IsOpen (W : Set F)) (hC : Chr p W ab ψ) (hL : sh_L W ab M k Ξ) : IsOpen (M : Set F) := by
  refine Subgroup.isOpen_of_mem_nhds M (g := 1) ?_
  have hW1 : (W : Set F) ∈ nhds (1 : F) := hW.mem_nhds W.one_mem
  have h0 : ab 1 = 0 := (sh_ab hC 1).trans (by simp)
  have : ∀ᶠ v in nhds (1 : F), ∀ j, (p : ℤ_[p]) ^ k ∣ ab v j := by
    refine Filter.eventually_all.2 fun j => ?_
    have hc : ContinuousAt (fun y => ab y j) 1 := (hC.1 j).1.continuousAt hW1
    have hp : (0 : ℝ) < (p : ℝ) ^ (-k : ℤ) := zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hp)] with v hv
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    simpa [h0] using (le_of_lt hv)
  filter_upwards [this, hW1] with v h1 h2 using hL.ker v h2 h1

theorem sh_chi_spec (ψ : W →* (padicIntMvPowerSeries p h)ˣ) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (v : W) :
    (sh_chi W ψ ζ v : ℂ_[p]) = ev p ζ (ψ v) := by
  have hE : ∃ E : padicIntMvPowerSeries p h →+* ℂ_[p], ∀ f, E f = ev p ζ f := ⟨torsionEvalHom hζ, torsionEvalHom_apply hζ⟩
  rw [sh_chi, dif_pos hE]
  exact Classical.choose_spec hE _
theorem sh_chi_th (hC : Chr p W ab ψ) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (v : W) :
    (sh_chi W ψ ζ v : ℂ_[p]) = ev p ζ (th p (ab v)) := by rw [sh_chi_spec ψ hζ, hC.2.2]
theorem sh_lev (hL : sh_L W ab M k Ξ) {ζ : Fin h → ℂ_[p]} (hζ : ζ ∈ Ξ) : ∀ i, ζ i ^ p ^ k = 1 := (hL.XiEq₂ ▸ hζ).1
theorem sh_tor (hL : sh_L W ab M k Ξ) {ζ : Fin h → ℂ_[p]} (hζ : ζ ∈ Ξ) : Tor p ζ := ⟨k, sh_lev hL hζ⟩
theorem sh_chi_M (hC : Chr p W ab ψ) (hL : sh_L W ab M k Ξ) {ζ : Fin h → ℂ_[p]} (hζ : ζ ∈ Ξ) (m : W)
    (hm : (m : F) ∈ M) : sh_chi W ψ ζ m = 1 :=
  Units.ext ((sh_chi_th hC (sh_tor hL hζ) m).trans ((hL.XiEq₂ ▸ hζ).2 m hm))
theorem sh_chi_inv (hC : Chr p W ab ψ) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : sh_chi W ψ ζ⁻¹ = (sh_chi W ψ ζ)⁻¹ := by
  ext v
  rw [sh_chi_th hC (ap_tor_inv hζ), sh_ev_inv hζ, ← sh_chi_th hC hζ, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
theorem sh_chi_inj (hC : Chr p W ab ψ) {ζ ξ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (hξ : Tor p ξ)
    (e : sh_chi W ψ ζ = sh_chi W ψ ξ) : ζ = ξ := by
  funext i
  obtain ⟨v, hv, hi⟩ := hC.2.1 (Pi.single i 1)
  rw [← sh_ev_single hζ, ← sh_ev_single hξ, ← hi, ← sh_chi_th hC hζ ⟨v, hv⟩, ← sh_chi_th hC hξ ⟨v, hv⟩, e]

theorem sh_one_mem (hL : sh_L W ab M k Ξ) : (1 : Fin h → ℂ_[p]) ∈ Ξ :=
  hL.XiEq₂ ▸ ⟨fun _ => by simp, fun _ _ => sh_ev_one _⟩
theorem sh_inv_mem (hL : sh_L W ab M k Ξ) {ζ : Fin h → ℂ_[p]} (hζ : ζ ∈ Ξ) : ζ⁻¹ ∈ Ξ := by
  have h1 := sh_lev hL hζ
  have h2 := (hL.XiEq₂ ▸ hζ).2
  rw [hL.XiEq₂]
  exact ⟨fun i => by rw [Pi.inv_apply, inv_pow, h1, inv_one], fun v hv => by rw [sh_ev_inv ⟨k, h1⟩, h2 v hv, inv_one]⟩
theorem sh_fin (hL : sh_L W ab M k Ξ) : Ξ.Finite := by
  classical
  refine (Set.Finite.pi' fun _ : Fin h => (Polynomial.nthRoots (p ^ k) (1 : ℂ_[p])).toFinset.finite_toSet).subset ?_
  intro ζ hζ i
  simpa [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos k)] using sh_lev hL hζ i

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
