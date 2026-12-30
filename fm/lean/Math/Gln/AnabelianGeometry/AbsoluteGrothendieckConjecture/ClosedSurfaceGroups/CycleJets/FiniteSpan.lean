import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.StableSubspaceBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inertia_smul_mul (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  map_mul (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) x y

theorem inertia_smul_inv_smul (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • σ⁻¹ • x = x := smul_inv_smul σ x

theorem WS_antitone_subgroup {X : Type} (a : padicInertiaSubgroup p → X → X) {H H' : Subgroup (padicInertiaSubgroup p)} (h : H' ≤ H) :
    WeightFunctionSpan p a H Set.univ ≤ WeightFunctionSpan p a H' Set.univ :=
  Submodule.span_mono fun _ ⟨k, hk, hf⟩ => ⟨k, hk, fun σ hσ => hf σ (h hσ)⟩

theorem comp_mem_WS_of_equivariant {X Z : Type} (a : padicInertiaSubgroup p → X → X) (a' : padicInertiaSubgroup p → Z → Z) (H : Subgroup (padicInertiaSubgroup p))
    (Γ : X → Z) (hΓ : ∀ σ ∈ H, ∀ x, Γ (a σ x) = a' σ (Γ x)) {φ : Z → ℂ_[p]}
    (hφ : φ ∈ WeightFunctionSpan p a' H Set.univ) : (fun x => φ (Γ x)) ∈ WeightFunctionSpan p a H Set.univ := by
  induction hφ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, -, hk⟩ := hf
    exact Submodule.subset_span ⟨k, trivial, fun σ hσ y => by
      show f (Γ (a σ y)) = _
      rw [hΓ σ hσ]
      exact hk σ hσ _⟩
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

theorem const_mem_WS {X : Type} (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p)) (c : ℂ_[p]) :
    (fun _ : X => c) ∈ WeightFunctionSpan p a H Set.univ := by
  have h1 : (fun _ : X => (1 : ℂ_[p])) ∈ WeightFunctionSpan p a H Set.univ :=
    Submodule.subset_span ⟨0, trivial, fun σ _ _ => by
      rw [chiPow_zero, one_mul]
      exact (map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).symm⟩
  have := Submodule.smul_mem _ c h1
  convert this using 1
  funext y
  simp

theorem le_span_weight_functions_of_descent {X Z : Type} (a : padicInertiaSubgroup p → X → X) (a' : padicInertiaSubgroup p → Z → Z) (H : Subgroup (padicInertiaSubgroup p))
    (Γ : X → Z) (hΓ : ∀ σ ∈ H, ∀ x, Γ (a σ x) = a' σ (Γ x)) (E : Submodule ℂ_[p] (Z → ℂ_[p]))
    (hfin : FiniteDimensional ℂ_[p] E) (hst : ∀ σ ∈ H, ∀ f ∈ E, (fun z : Z => σ⁻¹ • f (a' σ z)) ∈ E)
    (hinj : ∀ f ∈ E, (∀ x, f (Γ x) = 0) → f = 0)
    (hW : ∀ f ∈ E, (fun x => f (Γ x)) ∈ WeightFunctionSpan p a H Set.univ) :
    E ≤ Submodule.span ℂ_[p] {f | f ∈ E ∧ ∃ k : ℤ, WtA p a' H k f} := by
  let L : (Z → ℂ_[p]) →ₗ[ℂ_[p]] (X → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] Γ
  have hL : ∀ f x, L f x = f (Γ x) := fun _ _ => rfl
  obtain ⟨m, f, k, hk, -, hsp⟩ := stableSubspaceWeightBasis_holds p X a H Set.univ (E.map L) inferInstance
    (by rintro _ ⟨g, hg, rfl⟩; exact hW g hg)
    (by
      rintro σ hσ _ ⟨g, hg, rfl⟩
      refine ⟨_, hst σ hσ g hg, funext fun x => ?_⟩
      rw [hL, hL, hΓ σ hσ])
  have hf : ∀ i, ∃ g ∈ E, L g = f i := fun i => by
    have : f i ∈ E.map L := hsp ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  choose g hg hgf using hf
  have hgw : ∀ i, WtA p a' H (k i) (g i) := by
    intro i σ hσ z
    have h0 := hinj _ (E.sub_mem (hst σ hσ _ (hg i)) (E.smul_mem (cyclotomicCharPow p σ (k i)) (hg i))) (by
      intro x
      have := (hk i).2 σ hσ x
      rw [← hgf i, hL, hL, hΓ σ hσ] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this, inertia_smul_mul, smul_cyclotomicCharPow, inertia_inv_smul_smul₂, sub_self])
    have h1 := sub_eq_zero.1 (congrFun h0 z)
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [← smul_cyclotomicCharPow p σ σ (k i), ← inertia_smul_mul, ← h1, inertia_smul_inv_smul]
  intro φ hφ
  have h2 : L φ ∈ Submodule.span ℂ_[p] (Set.range f) := hsp ▸ Submodule.mem_map_of_mem hφ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 h2
  have h3 := hinj (φ - ∑ i, c i • g i) (E.sub_mem hφ (E.sum_mem fun i _ => E.smul_mem _ (hg i))) (by
    intro x
    have : L (φ - ∑ i, c i • g i) = 0 := by
      rw [map_sub, map_sum, ← hc]
      simp only [map_smul, hgf, sub_self]
    exact congrFun this x)
  rw [sub_eq_zero.1 h3]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hg i, k i, hgw i⟩)

theorem exists_linearIndependent_le_span {K M : Type} [Field K] [AddCommGroup M] [Module K M] (S : Set M) (E : Submodule K M)
    (hfin : FiniteDimensional K E) (hE : E ≤ Submodule.span K S) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → M), (∀ i, w i ∈ S) ∧ LinearIndependent K w ∧
      E ≤ Submodule.span K (Set.range w) := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional E).2 hfin
  have hT : ∀ i : s, ∃ T : Finset M, ↑T ⊆ S ∧ (i : M) ∈ Submodule.span K (T : Set M) :=
    fun i => Submodule.mem_span_finite_of_mem_span (hE (hs ▸ Submodule.subset_span i.2))
  choose T hTS hTm using hT
  let T0 : Finset M := Finset.univ.biUnion T
  obtain ⟨κ, ai, hai, hsp, hli⟩ := exists_linearIndependent' K (fun z : T0 => (z : M))
  have : Finite κ := Finite.of_injective ai hai
  refine ⟨κ, Fintype.ofFinite κ, _, fun i => ?_, hli, ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (ai i).2
    exact hTS j hj
  · rw [hsp, ← hs, Submodule.span_le]
    intro x hx
    refine Submodule.span_mono ?_ (hTm ⟨x, hx⟩)
    intro z hz
    exact ⟨⟨z, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hz⟩⟩, rfl⟩

theorem eval_mem_WS {X Y : Type} (a : padicInertiaSubgroup p → X → X) (b : padicInertiaSubgroup p → Y → Y) (H : Subgroup (padicInertiaSubgroup p))
    (E : Submodule ℂ_[p] (X → ℂ_[p])) (hfin : FiniteDimensional ℂ_[p] E) (hE : E ≤ WeightFunctionSpan p a H Set.univ)
    (κ : Y → X → ℂ_[p]) (hκ : ∀ y, κ y ∈ E) (k : ℤ)
    (hk : ∀ σ ∈ H, ∀ y x, κ (b σ y) (a σ x) = cyclotomicCharPow p σ k * σ • κ y x) (x : X) :
    (fun y => κ y x) ∈ WeightFunctionSpan p b H Set.univ := by
  obtain ⟨ι, _, w, hw, hli, hsp⟩ := exists_linearIndependent_le_span _ E hfin hE
  choose kw _ hkw using hw
  choose c hc using fun y => (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hsp (hκ y))
  have hcw : ∀ i, WtA p b H (k - kw i) fun y => c y i := by
    intro i σ hσ y
    have h1 := twisted_action_sum_weightVectors p a H w kw hkw σ hσ (c (b σ y))
    rw [hc] at h1
    have h2 : ∑ i, (σ⁻¹ • c (b σ y) i * cyclotomicCharPow p σ (kw i) - cyclotomicCharPow p σ k * c y i) • w i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul (cyclotomicCharPow p σ k)]
      rw [← h1, ← Finset.smul_sum, hc]
      funext z
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk σ hσ, inertia_smul_mul, smul_cyclotomicCharPow, inertia_inv_smul_smul₂, sub_self,
        Pi.zero_apply]
    have h3 := congrArg (fun t => σ • t) (sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h2 i))
    simp only [inertia_smul_mul, smul_cyclotomicCharPow, inertia_smul_inv_smul] at h3
    have h4 := chiPow_add σ (k - kw i) (kw i)
    rw [sub_add_cancel] at h4
    apply mul_right_cancel₀ (chiPow_ne σ (kw i))
    show c (b σ y) i * _ = _ * σ • c y i * _
    rw [h3, ← h4]
    ring
  have : (fun y => κ y x) = ∑ i, w i x • fun y => c y i := by
    funext y
    rw [← hc y]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, hcw i⟩)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
