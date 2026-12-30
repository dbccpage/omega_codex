import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.QuotientSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.StableSubspaceBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightsOnInertia

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ex_Wt {h : ℕ} (act : OpenInertiaAction p h) (H : Subgroup (padicInertiaSubgroup p)) (w : ℤ) (c : Fin h → ℂ_[p]) : Prop :=
  ∀ σ ∈ H, ∀ a, form c (acZ p act σ a) = chi p (σ : padicAbsGaloisGroup p) ^ w * (σ : padicAbsGaloisGroup p) • form c a

theorem ex_smul_form {h : ℕ} (σ : padicAbsGaloisGroup p) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    σ • form c a = form (fun l => σ • c l) a := by
  show MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ (∑ i, GaussFieldAbelConverse.zc p (a i) * c i) =
    ∑ i, GaussFieldAbelConverse.zc p (a i) * MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ (c i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  congr 1
  exact padicAbsGalois_smul_algebraMap σ (a l : ℚ_[p])

theorem ex_basis {h : ℕ} (act : OpenInertiaAction p h) (H : Subgroup (padicInertiaSubgroup p)) (c : Fin h → Fin h → ℂ_[p]) (w : Fin h → ℤ)
    (hc : LinearIndependent ℂ_[p] c) (hw : ∀ k, ex_Wt act H (w k) (c k))
    (K : Submodule ℤ_[p] (Fin h → ℤ_[p])) (hK : ∀ σ ∈ H, ∀ a ∈ K, acZ p act σ a ∈ K) :
    ∃ (N : ℕ) (v : Fin N → Fin h → ℂ_[p]) (k : Fin N → ℤ), (∀ i, ex_Wt act H (k i) (v i)) ∧
      Submodule.span ℂ_[p] (Set.range v) = ex_ann K := by
  obtain ⟨N, f, k, h1, -, h2⟩ := WeightLinearAlgebra.stableSubspaceWeightBasis_holds p (Fin h → ℤ_[p]) (acZ p act) H Set.univ
    ((ex_ann K).map (formLinearMap₂ p h)) inferInstance (by
      rintro _ ⟨d, -, rfl⟩
      have hd : d ∈ Submodule.span ℂ_[p] (Set.range c) := by
        rw [hc.span_eq_top_of_card_eq_finrank' (by simp)]; trivial
      obtain ⟨μ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hd
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨w i, trivial, fun σ hσ y => ?_⟩)
      rw [W71.Ex.cyclotomicCharPow_eq_chi_zpow]
      exact hw i σ hσ y) (by
      rintro σ hσ _ ⟨d, hd, rfl⟩
      have h0 : ∀ y, form (fun l => σ⁻¹ • form d (acZ p act σ (Pi.single l 1))) y =
          σ⁻¹ • form d (acZ p act σ y) := fun y => by
        refine (ex_smul_form ((σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) _ y).symm.trans ?_
        exact congrArg (((σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ·) (ex_form_map d (ex_ac act σ) y)
      refine ⟨fun l => σ⁻¹ • form d (acZ p act σ (Pi.single l 1)), fun a ha => ?_, funext fun y => h0 y⟩
      rw [h0, hd _ (hK σ hσ a ha)]
      exact smul_zero ((σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
  have h3 : ∀ i, ∃ v ∈ ex_ann K, formLinearMap₂ p h v = f i := fun i =>
    (h2 ▸ Submodule.subset_span ⟨i, rfl⟩ : f i ∈ (ex_ann K).map (formLinearMap₂ p h))
  choose v hv hvf using h3
  refine ⟨N, v, k, fun i σ hσ a => ?_, ?_⟩
  · have := (h1 i).2 σ hσ a
    rw [W71.Ex.cyclotomicCharPow_eq_chi_zpow, ← hvf] at this
    exact this
  · apply Submodule.map_injective_of_injective (formLinearMap_injective (p := p) (h := h))
    rw [← h2, Submodule.map_span, ← Set.range_comp]
    congr 2
    exact funext hvf

theorem ex_compl {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] {N : ℕ} (u : ι → V) (v : Fin N → V)
    (hu : LinearIndependent F u) : ∃ (m2 : ℕ) (e : Fin m2 → Fin N),
      LinearIndependent F (Sum.elim u fun i => v (e i)) ∧
      ∀ i, v i ∈ Submodule.span F (Set.range u ∪ Set.range fun i => v (e i)) := by
  classical
  have h0 : LinearIndepOn F (Sum.elim u v) (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective _).2 hu
  obtain ⟨b, -, h1, h2, h3⟩ := exists_linearIndepOn_extension h0 (Set.subset_univ _)
  let e := (Fintype.equivFin {i : Fin N // Sum.inr i ∈ b}).symm
  refine ⟨_, fun i => e i, ?_, fun i => ?_⟩
  · let q : ι ⊕ Fin (Fintype.card {i : Fin N // Sum.inr i ∈ b}) → b :=
      Sum.elim (fun i => ⟨Sum.inl i, h1 ⟨i, rfl⟩⟩) fun i => ⟨Sum.inr (e i), (e i).2⟩
    have hq : Function.Injective q := by
      rintro (i | i) (j | j) hij <;> simp [q] at hij ⊢
      · exact hij
      · exact e.injective (Subtype.ext hij)
    have := h3.linearIndependent.comp q hq
    convert this using 1
    funext x
    rcases x with i | i <;> rfl
  · refine Submodule.span_mono ?_ (h2 ⟨Sum.inr i, trivial, rfl⟩)
    rintro _ ⟨j | j, hj, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨e.symm ⟨j, hj⟩, by simp⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
