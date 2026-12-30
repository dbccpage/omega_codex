import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.OpenSubgroupPreimage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0
open AbsoluteGrothendieck.L0 (form chi GaussField₂ eps)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {V : Subgroup X.F} {W : Subgroup X.P.F}

theorem isOpen_of_isOpen_preimage_subgroup_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) (ho : IsOpen (W : Set X.P.F)) : IsOpen (V : Set X.F) := by
  have h : (V : Set X.F)ᶜ = X.pr '' (W : Set X.P.F)ᶜ := by
    ext v
    obtain ⟨y, rfl⟩ := X.pr_surjective₅ v
    refine ⟨fun h => ⟨y, fun hy => h ((hW y).1 hy), rfl⟩, ?_⟩
    rintro ⟨y', h1, h2⟩ h3
    exact h1 ((hW y').2 (h2 ▸ h3))
  rw [← isClosed_compl_iff, h]
  exact X.pr_cont.isClosedMap _ ho.isClosed_compl

theorem exists_mem_preimage_subgroup_proj_eq_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) {v : X.F} (hv : v ∈ V) : ∃ y ∈ W, X.pr y = v := by
  obtain ⟨y, rfl⟩ := X.pr_surjective₅ v
  exact ⟨y, (hW y).2 hv, rfl⟩

theorem continuous_of_continuous_comp_proj_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) (ho : IsOpen (W : Set X.P.F)) {Y : Type} [TopologicalSpace Y]
    (f : V → Y) (hf : Continuous fun y : W => f ⟨X.pr y, (hW y).1 y.2⟩) : Continuous f := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp (W.isClosed_of_isOpen ho).isCompact
  have hc : Continuous fun y : W => (⟨X.pr y, (hW y).1 y.2⟩ : V) :=
    (X.pr_cont.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective fun y : W => (⟨X.pr y, (hW y).1 y.2⟩ : V) := fun v => by
    obtain ⟨y, hy, e⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime hW v.2
    exact ⟨⟨y, hy⟩, Subtype.ext e⟩
  exact (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 hf

theorem isHom_of_isHom_preimage₂_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) (ho : IsOpen (W : Set X.P.F)) {l : X.F → ℤ_[p]}
    {l' : X.P.F → ℤ_[p]} (he : ∀ y ∈ W, l' y = l (X.pr y)) (h : IsHom p W l') : IsHom p V l := by
  refine ⟨continuousOn_iff_continuous_restrict.2 (continuous_of_continuous_comp_proj_atEveryPrime hW ho (fun v : V => l v) ?_), fun u hu v hv => ?_⟩
  · exact (continuousOn_iff_continuous_restrict.1 h.1).congr fun y => he y y.2
  · obtain ⟨y, hy, rfl⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime hW hu
    obtain ⟨z, hz, rfl⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime hW hv
    rw [← map_mul, ← he _ (mul_mem hy hz), h.2 y hy z hz, he y hy, he z hz]

theorem isHom_comp_proj_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) {l : X.F → ℤ_[p]} (h : IsHom p V l) :
    IsHom p W fun y => l (X.pr y) :=
  ⟨h.1.comp X.pr_cont.continuousOn fun y hy => (hW y).1 hy, fun y hy z hz => by
    simp only [map_mul]; exact h.2 _ ((hW y).1 hy) _ ((hW z).1 hz)⟩

theorem stable_preimage_iff_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) (G : Subgroup (padicInertiaSubgroup p)) :
    actionPreservesSubgroup p X.P.ρ G W ↔ actionPreservesSubgroup p X.ρ G V := by
  refine ⟨fun h σ hσ u => ?_, fun h σ hσ y => ?_⟩
  · obtain ⟨y, rfl⟩ := X.pr_surjective₅ u
    rw [← X.pr_eq ⟨σ, (X.mem_H0_iff₂ σ).2 σ.2⟩ σ rfl, ← hW, ← hW]
    exact h _ hσ y
  · rw [hW, hW, X.pr_eq σ ⟨σ, (X.mem_H0_iff₂ σ).1 σ.2⟩ rfl]
    exact h _ hσ _

theorem pair_comp_proj_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) {h : ℕ} {act : OpenInertiaAction p h} {ab : X.F → Fin h → ℤ_[p]}
    (hP : Pair p X.ρ V act ab) : Pair p X.P.ρ W act fun y => ab (X.pr y) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  refine ⟨fun τ hτ => (X.mem_H0_iff₂ τ).2 (h1 hτ), (stable_preimage_iff_atEveryPrime hW _).2 h2, fun i => isHom_comp_proj_atEveryPrime hW (h3 i), fun a => ?_,
    fun σ hσ y hy i => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := h4 a
    obtain ⟨y, hy, rfl⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime hW hv
    exact ⟨y, hy, rfl⟩
  · simp only
    rw [X.pr_eq σ ⟨σ, (X.mem_H0_iff₂ σ).1 σ.2⟩ rfl]
    exact h5 ⟨σ, (X.mem_H0_iff₂ σ).1 σ.2⟩ hσ _ ((hW y).1 hy) i

theorem pair_of_pair_preimage₂_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) (ho : IsOpen (W : Set X.P.F)) {h : ℕ} {act : OpenInertiaAction p h}
    {ab : X.F → Fin h → ℤ_[p]} {ab' : X.P.F → Fin h → ℤ_[p]} (he : ∀ y ∈ W, ab' y = ab (X.pr y))
    (hP : Pair p X.P.ρ W act ab') : Pair p X.ρ V act ab := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  refine ⟨fun τ hτ => (X.mem_H0_iff₂ τ).1 (h1 hτ), (stable_preimage_iff_atEveryPrime hW _).1 h2,
    fun i => isHom_of_isHom_preimage₂_atEveryPrime hW ho (fun y hy => congrFun (he y hy) i) (h3 i), fun a => ?_, fun σ hσ v hv i => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := h4 a
    exact ⟨_, (hW y).1 hy, (he y hy).symm⟩
  · obtain ⟨y, hy, rfl⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime hW hv
    have h6 := h5 ⟨σ, (X.mem_H0_iff₂ σ).2 σ.2⟩ hσ y hy i
    rw [he _ ((h2 ⟨σ, (X.mem_H0_iff₂ σ).2 σ.2⟩ hσ y).2 hy), he y hy, X.pr_eq _ σ rfl] at h6
    exact h6

theorem isHom_comp_pr_preimage_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) {φ : V → ℂ_[p]} (h : isContinuousHomToCp p V φ) :
    isContinuousHomToCp p W fun y => φ ⟨X.pr y, (hW y).1 y.2⟩ :=
  ⟨h.1.comp ((X.pr_cont.comp continuous_subtype_val).subtype_mk _), fun y z => by
    rw [← h.2]; exact congrArg φ (Subtype.ext (map_mul X.pr _ _))⟩

theorem comp_proj_mem_weightHoms_iff_atEveryPrime (hW : ∀ y, y ∈ W ↔ X.pr y ∈ V) (ho : IsOpen (W : Set X.P.F)) (φ : V → ℂ_[p]) (k : ℤ) :
    (fun y : W => φ ⟨X.pr y, (hW y).1 y.2⟩) ∈ HomsOfWeight₂ p X.P.ρ W k ↔ φ ∈ HomsOfWeight₂ p X.ρ V k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨H, h1, h2, ⟨h3, h4⟩, h5⟩
    refine ⟨H, h1, fun τ hτ => (X.mem_H0_iff₂ τ).1 (h2 hτ), ⟨continuous_of_continuous_comp_proj_atEveryPrime hW ho φ h3, ?_⟩, ?_⟩
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      obtain ⟨y, hy, rfl⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime hW hu
      obtain ⟨z, hz, rfl⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime hW hv
      refine Eq.trans ?_ (h4 ⟨y, hy⟩ ⟨z, hz⟩)
      exact congrArg φ (Subtype.ext (map_mul X.pr _ _).symm)
    · rintro σ hσ ⟨u, hu⟩ hm
      obtain ⟨y, hy, rfl⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime hW hu
      have e := X.pr_eq ⟨σ, (X.mem_H0_iff₂ σ).2 σ.2⟩ σ rfl y
      refine Eq.trans ?_ (h5 ⟨σ, (X.mem_H0_iff₂ σ).2 σ.2⟩ hσ ⟨y, hy⟩ ((hW _).2 (e ▸ hm)))
      exact congrArg φ (Subtype.ext e.symm)
  · rintro ⟨H, h1, h2, h3, h5⟩
    refine ⟨H, h1, fun τ hτ => (X.mem_H0_iff₂ τ).2 (h2 hτ), isHom_comp_pr_preimage_atEveryPrime hW h3, fun σ hσ y hm => ?_⟩
    have e := X.pr_eq σ ⟨σ, (X.mem_H0_iff₂ σ).1 σ.2⟩ rfl y
    refine Eq.trans ?_ (h5 ⟨σ, (X.mem_H0_iff₂ σ).1 σ.2⟩ hσ ⟨X.pr y, (hW y).1 y.2⟩ (e ▸ (hW _).1 hm))
    exact congrArg φ (Subtype.ext e)

theorem lift_weight_iff_atEveryPrime (M : ModAtEveryPrime X) (k : ℤ) (c : Fin M.h → ℂ_[p]) : M.up.MarkedFormHasWeight₂ k c ↔ M.ClosedFormHasWeight k c := by
  refine Iff.trans ?_ (comp_proj_mem_weightHoms_iff_atEveryPrime M.hV M.up.ex.1 (fun v : M.V => form c (M.ab v)) k)
  have : (fun y : M.up.V => form c (M.up.ab y)) = fun y : M.up.V => form c (M.ab (X.pr y)) :=
    funext fun y => by rw [M.hab y y.2]
  unfold Up.L0.ModAtEveryPrime.MarkedFormHasWeight₂
  rw [this]

theorem isOpen_and_exists_pair_of_module_atEveryPrime (M : ModAtEveryPrime X) : IsOpen (M.V : Set X.F) ∧ ∃ act : OpenInertiaAction p M.h, Pair p X.ρ M.V act M.ab := by
  obtain ⟨hV, -, act, -, -, -, hP, -⟩ := M.up.ex
  exact ⟨isOpen_of_isOpen_preimage_subgroup_atEveryPrime M.hV hV, act, pair_of_pair_preimage₂_atEveryPrime M.hV hV M.hab hP⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
