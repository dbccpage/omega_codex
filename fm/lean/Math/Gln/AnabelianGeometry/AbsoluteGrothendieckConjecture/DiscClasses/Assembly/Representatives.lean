import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.Nearness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoboundaryNorm

namespace AbsoluteGrothendieck.DiscClassDeformation.Top
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation
open AbsoluteGrothendieck.L0 (shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem charZero_of_padicComplex_ringHom {CC : Type} [NontriviallyNormedField CC] (io : ℂ_[p] →+* CC) : CharZero CC :=
  (io.charZero_iff io.injective).1 inferInstance

theorem exists_horizontalCoordinates_split_generators (hSt : St_Cut p) (hCh : Chart_Cut p) (hSpl : Spl_Cut p) (hTh : Th_Cut p) (M : Dat p) (CC : Type)
    [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] [CharZero CC]
    (io : ℂ_[p] →+* CC) (m : ℕ) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) (w : Fin (m + 1) → ℤ)
    (r : Fin (m + 1) → ℝ) (μ : ℝ) (hT : M.Tan io β w) (hw : ∀ j : Fin m, w j.succ ≤ 0)
    (hL : ∀ ζ : Fin M.h → ℂ_[p], (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) →
      ∃ wt : Fin M.n → ℤ, (M.lfF (shift p ζ) io β w).Loc wt) (hμ : 0 < μ) (hG : (M.lf io β w).Good μ r) :
    ExistsDiscData (M.lf io β w) r ∧ HasHorizontalCoordinates (M.lf io β w) r ∧ Split (M.lf io β w) r μ ∧
      ∃ (q : ℕ) (v : Fin q → Fin M.R → LeafSeriesFractionField m CC) (γ : Fin q → CC), Gens (M.lf io β w) r μ v γ := by
  have h1 : ExistsDiscData (M.lf io β w) r := hSt M CC io m β w r hT (fun j => by have := hw j; omega) hG.1
  have h2 := hCh M CC io m β w r hT h1 hL
  obtain ⟨Γ, hΓ⟩ := hG.2.2.2
  have h3 := hSpl CC m _ _ _ _ r μ Γ h1 hμ hw h2 hΓ
  exact ⟨h1, h2, h3, (hTh CC m _ _ _ _ r μ h1 (good_cond hμ hG)).1 h3⟩

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]
  [CharZero CC] {m h R f : ℕ} {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {μ : ℝ} {q : ℕ}
  {v : Fin q → Fin R → LeafSeriesFractionField m CC} {γ : Fin q → CC}

theorem good_of_generators (hTh : Th_Cut p) (hS : ExistsDiscData L r) (hC : Cond L μ r) (hG : Gens L r μ v γ) : L.Good μ r := by
  obtain ⟨Γ, -, hA, -⟩ := ((hTh CC m h R f L r μ hS hC).2 q v γ hG).1
  obtain ⟨hh, U, hD⟩ := hS
  exact ⟨hD.rg.gen, hC.2.1, hC.2.2, Γ, hA⟩

theorem cond_and_generators_mono (hS : ExistsDiscData L r) (hC : Cond L μ r) (hG : Gens L r μ v γ) {μ' : ℝ} (hμ : μ ≤ μ') :
    Cond L μ' r ∧ Gens L r μ' v γ := by
  obtain ⟨hh, U, hD⟩ := hS
  have hr : 0 < r 0 := (hD.rg.gen 0).1
  have h1 : μ * r 0 ≤ μ' * r 0 := mul_le_mul_of_nonneg_right hμ hr.le
  refine ⟨⟨hC.1.trans_le hμ, hC.2.1.trans h1, fun i a => (hC.2.2 i a).trans h1⟩, fun k => ?_, hG.2⟩
  obtain ⟨h2, K, hK⟩ := hG.1 k
  refine ⟨h2, max K 0, fun n => OpenSubgroupModule.CoboundaryClassNorm.classNormLe_mono L hr.le (hK n) ?_⟩
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hC.1.le hμ n) (pow_nonneg hC.1.le n) (le_max_right _ _)

theorem Wc_eq_of_near (hTh : Th_Cut p) (hS : ExistsDiscData L r) (hC : Cond L μ r) (hG : Gens L r μ v γ) {x x' : CC}
    (hx : Near (L.β 0) μ x x') : L.GrowthClassSpan r μ x = L.GrowthClassSpan r μ x' := by
  have h1 := ((hTh CC m h R f L r μ hS hC).2 q v γ hG).2.1
  obtain ⟨hh, U, hD⟩ := hS
  have ha := hD.rg.add 0
  rw [h1, h1]
  congr 3
  ext k
  exact ⟨fun hk => near_trans_of_additive₂ ha (near_symm_of_additive₂ ha hx) hk, fun hk => near_trans_of_additive₂ ha hx hk⟩

theorem baseSpace_le_classSpace (hTh : Th_Cut p) (hS : ExistsDiscData L r) (hC : Cond L μ r) (hG : Gens L r μ v γ) (x : CC) :
    L.W0 ≤ L.GrowthClassSpan r μ x := by
  rw [((hTh CC m h R f L r μ hS hC).2 q v γ hG).2.1]
  exact le_sup_left

theorem generator_mem_classSpace (hG : Gens L r μ v γ) (k : Fin q) : v k ∈ L.GrowthClassSpan r μ (γ k) := Submodule.subset_span (hG.1 k)

open Classical in
theorem sup_classSpace_representatives_eq (hB : Base_Cut p) (hTh : Th_Cut p) (hS : ExistsDiscData L r) (hC : Cond L μ r) (hG : Gens L r μ v γ)
    (XX : Finset CC) (hX : ∀ x, 0 < Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) - 1 → ∃ x0 ∈ XX, Near (L.β 0) μ x0 x) :
    L.W0 ⊔ ⨆ x ∈ XX, L.GrowthClassSpan r μ x = L.W1 ∧ ∀ μ', μ ≤ μ' → ∀ x', L.GrowthClassSpan r μ' x' =
      L.W0 ⊔ ⨆ x ∈ XX.filter (fun x => Near (L.β 0) μ' x' x), L.GrowthClassSpan r μ x := by
  have h1 := (hTh CC m h R f L r μ hS hC).2 q v γ hG
  obtain ⟨hh, U, hD⟩ := id hS
  have ha := hD.rg.add 0
  have hd := (hB CC m h R f L r hh U hD).2.2.2.1
  have key : ∀ k, v k ∈ L.W0 ∨ ∃ x0 ∈ XX, Near (L.β 0) μ x0 (γ k) ∧ v k ∈ L.GrowthClassSpan r μ x0 := fun k => by
    by_cases h0 : Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ (γ k)) - 1 = 0
    · left
      rw [← le_W0 L hd _ (baseSpace_le_classSpace hTh hS hC hG _) h0]
      exact generator_mem_classSpace hG k
    · obtain ⟨x0, h2, h3⟩ := hX _ (Nat.pos_of_ne_zero h0)
      exact Or.inr ⟨x0, h2, h3, by rw [Wc_eq_of_near hTh hS hC hG h3]; exact generator_mem_classSpace hG k⟩
  refine ⟨le_antisymm ?_ ?_, fun μ' hμ x' => ?_⟩
  · rw [h1.2.2.1]
    refine sup_le le_sup_left (iSup₂_le fun x _ => ?_)
    rw [h1.2.1]
    exact sup_le_sup_left (Submodule.span_mono (Set.image_subset_range _ _)) _
  · rw [h1.2.2.1]
    refine sup_le le_sup_left (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    rcases key k with h2 | ⟨x0, h2, -, h3⟩
    · exact Submodule.mem_sup_left h2
    · exact Submodule.mem_sup_right ((le_iSup₂ (f := fun x (_ : x ∈ XX) => L.GrowthClassSpan r μ x) x0 h2) h3)
  · obtain ⟨hC', hG'⟩ := cond_and_generators_mono hS hC hG hμ
    rw [((hTh CC m h R f L r μ' hS hC').2 q v γ hG').2.1]
    refine le_antisymm (sup_le le_sup_left (Submodule.span_le.2 ?_)) (sup_le le_sup_left (iSup₂_le fun x hx => ?_))
    · rintro _ ⟨k, hk, rfl⟩
      rcases key k with h2 | ⟨x0, h2, h3, h4⟩
      · exact Submodule.mem_sup_left h2
      · have h5 : x0 ∈ XX.filter (fun x => Near (L.β 0) μ' x' x) :=
          Finset.mem_filter.2 ⟨h2, near_trans_of_additive₂ ha hk (near_symm_of_additive₂ ha (near_of_radius_le hμ h3))⟩
        exact Submodule.mem_sup_right
          ((le_iSup₂ (f := fun x (_ : x ∈ XX.filter (fun x => Near (L.β 0) μ' x' x)) => L.GrowthClassSpan r μ x) x0 h5) h4)
    · rw [h1.2.1]
      refine sup_le_sup_left (Submodule.span_mono (Set.image_mono fun k hk => ?_)) _
      exact near_trans_of_additive₂ ha (Finset.mem_filter.1 hx).2 (near_of_radius_le hμ hk)

open Classical in
theorem exists_class_representatives (hB : Base_Cut p) (hTh : Th_Cut p) (hS : ExistsDiscData L r) (hC : Cond L μ r) (hG : Gens L r μ v γ) :
    ∃ XX : Finset CC, (∀ x ∈ XX, 0 < Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) - 1) ∧
      (∀ x ∈ XX, ∀ x' ∈ XX, Near (L.β 0) μ x x' → x = x') ∧
      ∀ x, 0 < Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) - 1 → ∃ x0 ∈ XX, Near (L.β 0) μ x0 x := by
  obtain ⟨hh, U, hD⟩ := id hS
  have ha := hD.rg.add 0
  have hd := (hB CC m h R f L r hh U hD).2.2.2.1
  obtain ⟨S', h1, h2, h3⟩ := exists_separated_subset_representatives (Near (L.β 0) μ) (near_refl_of_additive ha hC.1.le) (fun _ _ => near_symm_of_additive₂ ha)
    ((Finset.univ.image γ).filter fun x => 0 < Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) - 1)
  refine ⟨S', fun x hx => (Finset.mem_filter.1 (h1 hx)).2, h2, fun x hx => ?_⟩
  by_cases hk : ∃ k, Near (L.β 0) μ x (γ k)
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨x0, h4, h5⟩ := h3 (γ k) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), by
      rwa [← Wc_eq_of_near hTh hS hC hG hk]⟩)
    exact ⟨x0, h4, near_trans_of_additive₂ ha h5 (near_symm_of_additive₂ ha hk)⟩
  · exfalso
    have h4 : {k | Near (L.β 0) μ x (γ k)} = ∅ := Set.eq_empty_of_forall_notMem fun k h => hk ⟨k, h⟩
    rw [((hTh CC m h R f L r μ hS hC).2 q v γ hG).2.1, h4, Set.image_empty, Submodule.span_empty, sup_bot_eq] at hx
    have h2 : Module.finrank (LeafSeriesFractionField m CC) L.W0 = 1 := finrank_span_singleton hd
    omega

end
end AbsoluteGrothendieck.DiscClassDeformation.Top
