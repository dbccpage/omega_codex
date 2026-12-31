import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.IsotypicProjection

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}
  (ψ' : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (ψ : V →* ℂ_[p]ˣ)

theorem mem_coboundarySubmodule_top_iff₂ (hψ : ∀ v, ψ v = ψ' ⟨v, Subgroup.mem_top v⟩) (g : V → ℂ_[p]) :
    (fun w : (⊤ : Subgroup V) => g w) ∈ coboundarySubmodule p ⊤ ψ' ↔ g ∈ coboundarySubmodule p V ψ := by
  unfold coboundarySubmodule
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun v => ?_⟩
    have := congrFun ha ⟨v, Subgroup.mem_top v⟩
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [hψ, ← this]
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun w => ?_⟩
    have := congrFun ha (w : V)
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [← this, hψ]

theorem mem_crossedHomSubmodule_top (hψ : ∀ v, ψ v = ψ' ⟨v, Subgroup.mem_top v⟩) {g : V → ℂ_[p]} (hg : g ∈ crossedHomSubmodule p V ψ) :
    (fun w : (⊤ : Subgroup V) => g w) ∈ crossedHomSubmodule p ⊤ ψ' := by
  refine ⟨hg.1.comp continuous_subtype_val, fun w w' => ?_⟩
  have := hg.2 (w : V) (w' : V)
  rw [hψ] at this
  exact this

theorem mem_crossedHomSubmodule_of_top (hψ : ∀ v, ψ v = ψ' ⟨v, Subgroup.mem_top v⟩) {g : (⊤ : Subgroup V) → ℂ_[p]}
    (hg : g ∈ crossedHomSubmodule p ⊤ ψ') : (fun v : V => g ⟨v, Subgroup.mem_top v⟩) ∈ crossedHomSubmodule p V ψ := by
  refine ⟨hg.1.comp (Continuous.subtype_mk continuous_id _), fun v v' => ?_⟩
  have := hg.2 ⟨v, Subgroup.mem_top v⟩ ⟨v', Subgroup.mem_top v'⟩
  rw [hψ]
  exact this
end

theorem hasCohomologyWeights_top_of_restrict {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) (h1 : H1 ≤ H0) (ρ1 : H1 →* MulAut V)
    (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h1 σ.2⟩ v)
    (ψ' : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ v, ψ v = ψ' ⟨v, Subgroup.mem_top v⟩)
    {r : ℕ} {ks : Fin r → ℤ} (hW : HasCohomologyWeights p ρ V ψ r ks) : HasCohomologyWeights p ρ1 ⊤ ψ' r ks := by
  obtain ⟨H, hHo, hHH0, ⟨hKV, hKψ⟩, φ, hφZ, hind, hspan, htw⟩ := hW
  have hmem : ∀ (σ : H1) (w : V), ρ ⟨σ, h1 σ.2⟩ (w : F) ∈ V := fun σ w => by
    rw [← hρ1]; exact (ρ1 σ w).2
  have hcoe : ∀ (σ : H1) (w : V), ρ1 σ w = ⟨ρ ⟨σ, h1 σ.2⟩ (w : F), hmem σ w⟩ := fun σ w =>
    Subtype.ext (hρ1 σ w)
  refine ⟨H ⊓ H1, by rw [Subgroup.coe_inf]; exact hHo.inter hH1, inf_le_right,
    ⟨fun σ _ u => ⟨fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩, fun σ hσ w _ => ?_⟩,
    fun i w => φ i w, fun i => mem_crossedHomSubmodule_top ψ' ψ hψ (hφZ i), fun c hc => ?_, fun f hf => ?_, fun σ hσ i => ?_⟩
  · have := hKψ ⟨σ, h1 σ.2⟩ hσ.1 (w : V) (hmem σ w)
    rw [hψ, hψ] at this
    have e1 : (⟨ρ1 σ w, Subgroup.mem_top _⟩ : (⊤ : Subgroup V)) =
        ⟨⟨ρ ⟨σ, h1 σ.2⟩ ((w : V) : F), hmem σ w⟩, Subgroup.mem_top _⟩ := Subtype.ext (hcoe σ w)
    rw [e1]
    exact this
  · apply hind c
    rw [← mem_coboundarySubmodule_top_iff₂ ψ' ψ hψ]
    convert hc using 1
    funext w
    simp [Finset.sum_apply]
  · obtain ⟨c, hc⟩ := hspan _ (mem_crossedHomSubmodule_of_top ψ' ψ hψ hf)
    refine ⟨c, ?_⟩
    rw [← mem_coboundarySubmodule_top_iff₂ ψ' ψ hψ] at hc
    convert hc using 1
    funext w
    simp [Finset.sum_apply]
  · have h := htw ⟨σ, h1 σ.2⟩ hσ.1 i
    rw [← mem_coboundarySubmodule_top_iff₂ ψ' ψ hψ] at h
    convert h using 1
    funext w
    simp only [twistedEquivarianceDefect, dif_pos (Subgroup.mem_top _), dif_pos (hmem σ w)]
    rw [hcoe σ w]

end
end AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
