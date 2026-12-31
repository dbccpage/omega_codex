import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.WeightZeroCountOnCover
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.CrossedHomomorphismCount

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps Module Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F E : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {ρ1 : H1 →* MulAut E}

theorem weight_zero_count_on_cover_atEveryPrime (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p ρ s) {V : Subgroup F}
    (hV : IsOpen (V : Set F)) {ψ : V →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p V ψ) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0) (hH1 : H ≤ H1) (hK : actionPreservesSubgroup p ρ H V)
    (pr : E →* F) (hc : Continuous pr) (hs : Function.Surjective pr)
    (he : ∀ (τ : H1) (τ' : H0), (τ : padicInertiaSubgroup p) = τ' → ∀ y, pr (ρ1 τ y) = ρ τ' (pr y))
    {W : Subgroup E} (hW : ∀ y, y ∈ W ↔ pr y ∈ V) {ψ1 : W →* ℂ_[p]ˣ} (h1 : ∀ y : W, ψ1 y = ψ ⟨pr y, (hW y).1 y.2⟩)
    {R : ℕ} (Φ : Fin R → W → ℂ_[p]) (w : Fin R → ℕ) (hZ : ∀ l, Φ l ∈ crossedHomSubmodule p W ψ1)
    (hli : LinearIndependent ℂ_[p] Φ)
    (hsp : ∀ φ ∈ crossedHomSubmodule p W ψ1, (∀ y : W, pr y = 1 → φ y = 0) → ∃ c : Fin R → ℂ_[p], φ = ∑ l, c l • Φ l)
    (hw : ∀ l, hasWeightOnKernel ψ1 (acW p ρ1 W) H (w l) (Φ l)) (hw1 : ∀ l, w l ≤ 1)
    (h0 : ∀ l, ∀ y : W, pr y = 1 → Φ l y = 0) (dl : Fin R → ℂ_[p]) (hdl : ∀ l, w l ≠ 0 → dl l = 0)
    (hψw : (fun y => (ψ1 y : ℂ_[p]) - 1) = ∑ l, dl l • Φ l) :
    Fintype.card {l // w l = 0} = V.index * s 0 + 1 := by
  classical
  let q : W →* V := (pr.comp W.subtype).codRestrict V fun y => (hW y).1 y.2
  have hq : Function.Surjective q := fun v => by
    obtain ⟨y, hy⟩ := hs v
    exact ⟨⟨y, (hW y).2 (hy ▸ v.2)⟩, Subtype.ext hy⟩
  have hqc : Continuous q := (hc.comp continuous_subtype_val).subtype_mk _
  have hWo : IsOpen (W : Set E) := by
    rw [show (W : Set E) = pr ⁻¹' V from Set.ext hW]; exact hV.preimage hc
  have : CompactSpace W := isCompact_iff_compactSpace.mp (W.isClosed_of_isOpen hWo).isCompact
  have hqq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hq
  have h1' : ∀ y, ψ1 y = ψ (q y) := h1
  have hac : ∀ σ ∈ H, ∀ y, q (acW p ρ1 W σ y) = acW p ρ V σ (q y) := fun σ hσ y => by
    have e := he ⟨σ, hH1 hσ⟩ ⟨σ, hH0 hσ⟩ rfl y
    have m := (hK ⟨σ, hH0 hσ⟩ hσ _).2 (q y).2
    rw [CleanQuotientHodgeTate.restrictedAction_eq_of_mem p ρ (hH0 hσ) _ m, CleanQuotientHodgeTate.restrictedAction_eq_of_mem p ρ1 (hH1 hσ) _ ((hW _).2 (e ▸ m))]
    exact Subtype.ext e
  have hwt : ∀ (k : ℤ) (g : V → ℂ_[p]), hasWeightOnKernel ψ1 (acW p ρ1 W) H k (g ∘ q) → hasWeightOnKernel ψ (acW p ρ V) H k g :=
    fun k g hg σ hσ v hv => by
      obtain ⟨y, rfl⟩ := hq v
      rw [← hac σ hσ]
      exact hg σ hσ y ((h1' y).trans hv)
  have hd : ∀ f ∈ crossedHomSubmodule p W ψ1, (∀ y, q y = 1 → f y = 0) → ∃ g ∈ crossedHomSubmodule p V ψ, g ∘ q = f := fun f hf hf0 => by
    have e : (fun v => f (Function.surjInv hq v)) ∘ q = f := funext fun y => by
      have := hf.2 y (y⁻¹ * Function.surjInv hq (q y))
      rw [mul_inv_cancel_left, hf0 (y⁻¹ * _) (by rw [map_mul, Function.surjInv_eq hq, map_inv, inv_mul_cancel]),
        mul_zero, add_zero] at this
      exact this
    refine ⟨_, ⟨hqq.continuous_iff.2 (by rw [e]; exact hf.1), fun v v' => ?_⟩, e⟩
    obtain ⟨y, rfl⟩ := hq v
    obtain ⟨y', rfl⟩ := hq v'
    rw [← map_mul, ← h1']
    exact (congrFun e _).trans ((hf.2 y y').trans (by rw [← congrFun e y, ← congrFun e y']; rfl))
  have hup : ∀ g ∈ crossedHomSubmodule p V ψ, g ∘ q ∈ crossedHomSubmodule p W ψ1 := fun g hg =>
    ⟨hg.1.comp hqc, fun y y' => by simp only [Function.comp, map_mul, hg.2, h1']⟩
  let π : (V → ℂ_[p]) →ₗ[ℂ_[p]] (W → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] q
  have hπ : Function.Injective π := LinearMap.funLeft_injective_of_surjective _ _ _ hq
  choose Ψ hΨ hΨq using fun l => hd (Φ l) (hZ l) fun y hy => h0 l y (congrArg Subtype.val hy)
  have hup' : ∀ c : Fin R → ℂ_[p], π (∑ l, c l • Ψ l) = ∑ l, c l • Φ l := fun c => by
    rw [map_sum]
    simp only [map_smul, ← hΨq]
    rfl
  have hm : ∀ c : Fin R → ℂ_[p], ∑ l : {l // w l = 0}, c l • Ψ l ∈
      Submodule.span ℂ_[p] (Set.range fun l : {l // w l = 0} => Ψ l) := fun c =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hwΨ : ∀ l, hasWeightOnKernel ψ (acW p ρ V) H (w l) (Ψ l) := fun l => hwt _ _ (by rw [hΨq]; exact hw l)
  refine card_eq_index_mul_add_one_atEveryPrime hG hU hV hψ hH hH0 (fun l : {l // w l = 0} => Ψ l) (fun l => hΨ l) (LinearIndependent.of_comp π ?_)
    (fun l => by simpa [l.2] using hwΨ l) ?_ fun φ hφ => ?_
  · rw [show π ∘ (fun l : {l // w l = 0} => Ψ l) = Φ ∘ Subtype.val from funext fun l => hΨq l]
    exact hli.comp _ Subtype.val_injective
  · rw [hπ (a₁ := fun v => (ψ v : ℂ_[p]) - 1) (a₂ := ∑ l, dl l • Ψ l)
      (((funext fun y => by rw [h1']; rfl).trans hψw).trans (hup' dl).symm),
      ← Fintype.sum_subtype_add_sum_subtype (fun l => w l = 0),
      Finset.sum_eq_zero (s := Finset.univ) (f := fun l : {l // ¬ w l = 0} => dl l • Ψ l)
        fun l _ => by rw [hdl l l.2, zero_smul], add_zero]
    exact hm dl
  obtain ⟨c, hc⟩ := hsp _ (hup φ hφ) fun y hy =>
    (congrArg φ (show q y = 1 from Subtype.ext hy)).trans (crossedHom_apply_one₂ hφ)
  rw [hπ (a₁ := φ) (a₂ := ∑ l, c l • Ψ l) (hc.trans (hup' c).symm),
    ← Fintype.sum_subtype_add_sum_subtype (fun l => w l = 0)]
  refine Submodule.add_mem_sup (hm c) (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨hΨ l, ?_⟩))
  have := hwΨ l
  rwa [show w l = 1 by have := hw1 l; have := l.2; omega, Nat.cast_one] at this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
