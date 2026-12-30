import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.AbelRelation.CrossedHomomorphismCount

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.AbelRelation₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps Module Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F E : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {ρ1 : H1 →* MulAut E}

theorem ab0_desc (hp : 3 ≤ p) (hG : GalHypS p H0 F ρ) {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p ρ s) {V : Subgroup F}
    (hV : IsOpen (V : Set F)) {ψ : V →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p V ψ) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0) (hH1 : H ≤ H1) (hK : actionPreservesSubgroup p ρ H V)
    (pr : E →* F) (hc : Continuous pr) (hs : Function.Surjective pr)
    (he : ∀ (τ : H1) (τ' : H0), (τ : padicInertiaSubgroup p) = τ' → ∀ y, pr (ρ1 τ y) = ρ τ' (pr y))
    {W : Subgroup E} (hW : ∀ y, y ∈ W ↔ pr y ∈ V) {ψ1 : W →* ℂ_[p]ˣ} (h1 : ∀ y : W, ψ1 y = ψ ⟨pr y, (hW y).1 y.2⟩)
    {R : ℕ} (Φ : Fin R → W → ℂ_[p]) (w : Fin R → ℕ) (hZ : ∀ l, Φ l ∈ crossedHomSubmodule p W ψ1)
    (hli : LinearIndependent ℂ_[p] Φ) (hsp : ∀ φ ∈ crossedHomSubmodule p W ψ1, ∃ c : Fin R → ℂ_[p], φ = ∑ l, c l • Φ l)
    (hw : ∀ l, WtA p (acW p ρ1 W) H (w l) (Φ l)) (hw1 : ∀ l, w l ≤ 1)
    (h0 : ∀ l, w l = 0 → ∀ y : W, pr y = 1 → Φ l y = 0)
    (hψw : WtA p (acW p ρ1 W) H 0 fun y => (ψ1 y : ℂ_[p]) - 1) :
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
  have hwt : ∀ (k : ℤ) (g : V → ℂ_[p]), WtA p (acW p ρ1 W) H k (g ∘ q) → WtA p (acW p ρ V) H k g :=
    fun k g hg σ hσ v => by
      obtain ⟨y, rfl⟩ := hq v
      rw [← hac σ hσ]
      exact hg σ hσ y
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
  choose Ψ hΨ hΨq using fun l : {l // w l = 0} => hd (Φ l) (hZ l) fun y hy => h0 l l.2 y (congrArg Subtype.val hy)
  have hsplit : ∀ c : Fin R → ℂ_[p], ∑ l, c l • Φ l =
      π (∑ l : {l // w l = 0}, c l • Ψ l) + ∑ l : {l // ¬ w l = 0}, c l • Φ l := fun c => by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => w l = 0), map_sum]
    simp only [map_smul, ← hΨq]
    rfl
  have hm : ∀ c : Fin R → ℂ_[p], ∑ l : {l // w l = 0}, c l • Ψ l ∈ Submodule.span ℂ_[p] (Set.range Ψ) := fun c =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine card_weight_zero_crossedHom_eq hG hU hV hψ hH hH0 Ψ hΨ (LinearIndependent.of_comp π ?_)
    (fun l => hwt _ _ (by rw [hΨq]; simpa [l.2] using hw l)) ?_ fun φ hφ => ?_
  · rw [show π ∘ Ψ = Φ ∘ Subtype.val from funext hΨq]
    exact hli.comp _ Subtype.val_injective
  · obtain ⟨c, hc⟩ := hsp (fun y => (ψ1 y : ℂ_[p]) - 1)
      ⟨(Units.continuous_val.comp ((hψ.1.comp_continuous hqc).continuous.congr fun y => (h1' y).symm)).sub
        continuous_const, fun y y' => by simp only [map_mul, Units.val_mul]; ring⟩
    have h2 := coeff_eq_zero_of_weight_zero_sum hp _ hH Φ _ hw hli c (hc ▸ hψw)
    rw [hsplit, Finset.sum_eq_zero (s := Finset.univ) (f := fun l : {l // ¬ w l = 0} => c l • Φ l)
      fun l _ => by rw [h2 l (by exact_mod_cast l.2), zero_smul], add_zero] at hc
    rw [hπ (a₁ := fun v => (ψ v : ℂ_[p]) - 1) ((funext fun y => by rw [h1']; rfl).trans hc)]
    exact hm c
  obtain ⟨c, hc⟩ := hsp _ (hup φ hφ)
  let Φ1 : {l // ¬ w l = 0} → W → ℂ_[p] := fun l => Φ l
  have hw' : ∀ l, WtA p (acW p ρ1 W) H 1 (Φ1 l) := fun l => by
    have := hw l
    rwa [show w l = 1 by have := hw1 l; have := l.2; omega, Nat.cast_one] at this
  let K : Submodule ℂ_[p] (W → ℂ_[p]) :=
    { carrier := {f | ∀ y, q y = 1 → f y = 0}
      add_mem' := fun ha hb y hy => by rw [Pi.add_apply, ha y hy, hb y hy, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a f hf y hy => by rw [Pi.smul_apply, hf y hy, smul_zero] }
  obtain ⟨m, f, k, hf, -, hfs⟩ := WeightLinearAlgebra.stableSubspaceWeightBasis_holds p W (acW p ρ1 W) H {1} (Submodule.span ℂ_[p] (Set.range Φ1) ⊓ K)
    (by
      have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range Φ1)
      exact Submodule.finiteDimensional_of_le inf_le_left)
    (inf_le_left.trans (Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨1, rfl, hw' l⟩)))
    (fun σ hσ g hg => by
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hg.1
      refine ⟨?_, fun y hy => ?_⟩
      · rw [WeightLinearAlgebra.twisted_action_sum_weightVectors p _ H Φ1 _ hw' σ hσ]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · have : q (acW p ρ1 W σ y) = 1 := by
          rw [hac σ hσ, hy, CleanQuotientHodgeTate.restrictedAction_eq_of_mem p ρ (hH0 hσ) _ (by simp)]
          exact Subtype.ext (map_one _)
        show σ⁻¹ • _ = _
        rw [hg.2 _ this]
        exact padicInertia_smul_zero _)
  have hfm : ∀ i, f i ∈ Submodule.span ℂ_[p] (Set.range Φ1) ⊓ K := fun i =>
    hfs ▸ Submodule.subset_span ⟨i, rfl⟩
  choose g hg hgq using fun i => hd (f i)
    ((Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hZ l) : _ ≤ crossedHomSubmodule p W ψ1) (hfm i).1) (hfm i).2
  have h3 : π (φ - ∑ l : {l // w l = 0}, c l • Ψ l) = ∑ l : {l // ¬ w l = 0}, c l • Φ l := by
    rw [map_sub, sub_eq_iff_eq_add', ← hsplit, ← hc]; rfl
  have hZ0 : φ - ∑ l : {l // w l = 0}, c l • Ψ l ∈ crossedHomSubmodule p V ψ :=
    sub_mem hφ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hΨ l))
  have h4 : π (φ - ∑ l : {l // w l = 0}, c l • Ψ l) ∈ Submodule.span ℂ_[p] (Set.range f) := by
    rw [hfs]
    refine ⟨h3 ▸ Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩),
      fun y hy => ?_⟩
    exact (congrArg _ hy).trans (crossedHom_apply_one₂ hZ0)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 h4
  have h5 : φ - ∑ l : {l // w l = 0}, c l • Ψ l = ∑ i, a i • g i := hπ (by
    rw [← ha, map_sum]
    simp only [map_smul, ← hgq]
    rfl)
  rw [sub_eq_iff_eq_add'.1 h5]
  refine Submodule.add_mem_sup (hm c) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨hg i, hwt _ _ ?_⟩))
  rw [hgq, ← show k i = 1 from (hf i).1]
  exact (hf i).2

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.AbelRelation₂
