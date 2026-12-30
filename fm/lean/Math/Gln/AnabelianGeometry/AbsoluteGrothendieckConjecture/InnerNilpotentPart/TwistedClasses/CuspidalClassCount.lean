import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.TwistedWeightOneClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.KernelDimension

namespace AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup Topology
noncomputable section
open Module AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
variable {p : ℕ} [Fact p.Prime] {B : Base p} (c : Cap p B)

theorem exists_freeProPBasis_and_character_cusp_eq_one {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n : ℕ} {α β : Fin g → F}
    {x : Fin n → F} (hn : n = 1) (hM : MarkSys p α β x) :
    (∃ b : Fin (g + g) → (⊤ : Subgroup F), IsFreeProPBasis p ⊤ (g + g) b) ∧
      ∀ (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (i : Fin n), ψ ⟨x i, Subgroup.mem_top _⟩ = 1 := by
  subst hn
  refine ⟨⟨_, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p (m := 0) hM⟩, fun ψ i => ?_⟩
  rw [Subsingleton.elim i (Fin.last 0)]
  exact AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.char_last_cusp_eq_one p (m := 0) α β x hM.2.2.1 ψ fun j => j.elim0

theorem rad_le_characterKerInAmbient {ψ : (⊤ : Subgroup c.F) →* ℂ_[p]ˣ} (hψ : IsLocallyConstant ψ)
    (hx : ∀ i, ψ ⟨c.x i, Subgroup.mem_top _⟩ = 1) : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ characterKerInAmbient ⊤ ψ := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun z hz => ?_)
    (Subgroup.isClosed_of_isOpen _ (characterKerInAmbient_open isOpen_univ hψ))
  obtain ⟨_, ⟨i, rfl⟩, hcj⟩ := Group.mem_conjugatesOfSet_iff.1 hz
  obtain ⟨t, rfl⟩ := isConj_iff.1 hcj
  exact (characterKerInAmbient_mem ⊤ ψ (⟨t, trivial⟩ * ⟨c.x i, trivial⟩ * ⟨t, trivial⟩⁻¹)).2 (by simp [hx i])

theorem cusp_generator_mem_rad (i : Fin c.n) : c.x i ∈ ClosedSurfaceGroupGalois.Up.L0.Rad c.x :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)

theorem kills_cusps_of_homPsiPart_eq_zero {M : Subgroup c.F} (hMo : IsOpen (M : Set c.F)) (hNM : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ M)
    (hN : ∀ v ∈ (⊤ : Subgroup c.F), ∀ u ∈ M, v * u * v⁻¹ ∈ M) {ψ : (⊤ : Subgroup c.F) →* ℂ_[p]ˣ}
    {φ : M → ℂ_[p]} (hφ : φ ∈ homPsiPart p hN ψ) (h0 : ∀ i, φ ⟨c.x i, hNM (cusp_generator_mem_rad c i)⟩ = 0) : KillsInterCuspSubgroup M φ := by
  have hle : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ GenusZeroAndOpenSubgroups.CappedGroupWeights.homKernelSubgroup p M φ hφ.1 := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun z hz => ?_)
      (GenusZeroAndOpenSubgroups.CappedGroupWeights.isClosed_homKernelSubgroup p M (M.isClosed_of_isOpen hMo) φ hφ.1)
    obtain ⟨_, ⟨i, rfl⟩, hcj⟩ := Group.mem_conjugatesOfSet_iff.1 hz
    obtain ⟨t, rfl⟩ := isConj_iff.1 hcj
    have h := hφ.2 ⟨t, trivial⟩ ⟨c.x i, hNM (cusp_generator_mem_rad c i)⟩
    rw [h0, mul_zero] at h
    exact ⟨_, h⟩
  intro r hr
  obtain ⟨_, h0⟩ := hle hr
  exact h0

theorem two_genus_le_card_spanning_add_two (hn : c.n = 1) {M : Subgroup c.F} (hMo : IsOpen (M : Set c.F)) (hNM : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ M)
    (hN : ∀ v ∈ (⊤ : Subgroup c.F), ∀ u ∈ M, v * u * v⁻¹ ∈ M) {ψ : (⊤ : Subgroup c.F) →* ℂ_[p]ˣ}
    (hψ : IsPPowerOrderChar p ⊤ ψ) (hψM : ∀ u : M, ψ ⟨u, Subgroup.mem_top _⟩ = 1) {e : ℕ} (f : Fin e → M → ℂ_[p])
    (hsp : ∀ h ∈ homPsiPart p hN ψ, KillsInterCuspSubgroup M h → ∃ a : Fin e → ℂ_[p], ∑ i, a i • f i = h) :
    c.g + c.g ≤ e + 2 := by
  obtain ⟨b, hb⟩ := (exists_freeProPBasis_and_character_cusp_eq_one hn c.hyp.2.1).1
  let i0 : Fin c.n := ⟨0, by omega⟩
  have hi : ∀ i : Fin c.n, i = i0 := fun i => Fin.ext (by have := i.2; simp only [i0]; omega)
  let x0 : M := ⟨c.x i0, hNM (cusp_generator_mem_rad c i0)⟩
  by_cases hex : ∃ h0 ∈ homPsiPart p hN ψ, h0 x0 ≠ 0
  · obtain ⟨h0, hh0, hne⟩ := hex
    refine rank_le_succ_of_span_homPsiPart le_top isOpen_univ hMo hN hψ hψM hb (Fin.cons h0 f : Fin (e + 1) → M → ℂ_[p]) fun h hh => ?_
    have hm := Submodule.sub_mem _ hh (Submodule.smul_mem _ (h x0 / h0 x0) hh0)
    obtain ⟨a, ha⟩ := hsp _ hm (kills_cusps_of_homPsiPart_eq_zero c hMo hNM hN hm fun i => by
      rw [hi i]
      show h x0 - h x0 / h0 x0 * h0 x0 = 0
      rw [div_mul_cancel₀ _ hne, sub_self])
    refine ⟨Fin.cons (h x0 / h0 x0) a, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ha, add_sub_cancel]
  · push_neg at hex
    have := rank_le_succ_of_span_homPsiPart le_top isOpen_univ hMo hN hψ hψM hb f fun h hh =>
      hsp h hh (kills_cusps_of_homPsiPart_eq_zero c hMo hNM hN hh fun i => by rw [hi i]; exact hex h hh)
    omega

end
end AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
