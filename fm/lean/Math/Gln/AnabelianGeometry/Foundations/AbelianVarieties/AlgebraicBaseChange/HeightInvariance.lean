import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Main

noncomputable section

open Classical

namespace PadicSections.G.BaseChangeHeight

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.BaseChangeSections₂ PadicSections.G.BaseChangeAdjoin

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem lift_fixes_base_field (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) : ∀ c ∈ k0 k k Ω, (lft σ hσ) c = c := by
  intro c hc
  obtain ⟨y, rfl⟩ := (mem_k0 (K := k) c).1 hc
  exact hσ _ ((mem_k0 _).2 ⟨y, rfl⟩)

theorem hom_eq (T T' : ThetaVarietyData K Ω) : ZarhinThetaJacobians.Hom k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T') = ZarhinThetaJacobians.Hom k T T' := by
  ext u
  simp only [ZarhinThetaJacobians.Hom, Set.mem_ofPred_eq]
  constructor
  · intro h X X' hu
    obtain ⟨h1, h2⟩ := h X X' hu
    refine ⟨fun σ hσ => ?_, fun s hs => h2 s ((ov_k0_self_iff s).2 hs)⟩
    have e : u (ZarhinThetaJacobians.cl T (restrictScalarsAutHom K k Ω (lft σ hσ) • X)) = ZarhinThetaJacobians.cl T' (restrictScalarsAutHom K k Ω (lft σ hσ) • X') :=
      h1 (lft σ hσ) (lift_fixes_base_field σ hσ)
    rw [restrictScalarsAutHom_lift] at e
    exact e
  · intro h X X' hu
    obtain ⟨h1, h2⟩ := h X X' hu
    exact ⟨fun σ _ => h1 (restrictScalarsAutHom K k Ω σ) (restrictScalarsAutHom_fixes_base σ), fun s hs => h2 s ((ov_k0_self_iff s).1 hs)⟩

theorem overBaseChange_iff (T : ThetaVarietyData K Ω) (τ : Ω) (y : T.M) : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) τ y ↔ ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ y := by
  unfold ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension
  constructor
  · intro h a ha
    exact h a (IntermediateField.subset_adjoin k _ ha)
  · intro h
    have : IntermediateField.adjoin k (T.fl y : Set Ω) ≤
        (algebraicClosure (IntermediateField.adjoin k {τ}) Ω).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro a ha
      exact mem_algebraicClosure_iff.2 (h a ha)
    intro a ha
    exact mem_algebraicClosure_iff.1 (this ha)

theorem family_condition_algebraicBaseChange_iff (T : ThetaVarietyData K Ω) {N : ℕ} (n : ℕ) (A : T.M) (ψ : Fin N → T.M → Ω) :
    ZarhinThetaJacobians.IsBasePointFreeFamily k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) n A ψ ↔ ZarhinThetaJacobians.IsBasePointFreeFamily k T n A ψ := by
  unfold ZarhinThetaJacobians.IsBasePointFreeFamily
  rw [fx_upk_k0_iff, sec_k0]
  exact Iff.rfl

theorem isHt_iff (T : ThetaVarietyData K Ω) (τ : Ω) (y : T.M) (x : ℚ) :
    ZarhinThetaJacobians.IsHt k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) τ y x ↔ ZarhinThetaJacobians.IsHt k T τ y x := by
  unfold ZarhinThetaJacobians.IsHt
  refine forall_congr' fun E => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have e : (∀ a ∈ (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).fl y, a ∈ E) ↔ ∀ a ∈ T.fl y, a ∈ E := by
    constructor
    · intro h a ha; exact h a (IntermediateField.subset_adjoin k _ ha)
    · intro h
      have : IntermediateField.adjoin k (T.fl y : Set Ω) ≤ E := (le_up_iff _ _).2 (fun a ha => h a ha)
      exact fun a ha => this ha
  refine imp_congr e ?_
  refine forall_congr' fun n => forall_congr' fun A => forall_congr' fun N => forall_congr' fun ψ => ?_
  refine forall_congr' fun c => forall_congr' fun a => forall_congr' fun D => ?_
  exact imp_congr (family_condition_algebraicBaseChange_iff T n A ψ) Iff.rfl

theorem ht_eq (T : ThetaVarietyData K Ω) (τ : Ω) (y : T.M) : ZarhinThetaJacobians.ht k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) τ y = ZarhinThetaJacobians.ht k T τ y := by
  have e : (fun x => ZarhinThetaJacobians.IsHt k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) τ y x) = fun x => ZarhinThetaJacobians.IsHt k T τ y x :=
    funext fun x => propext (isHt_iff T τ y x)
  unfold ZarhinThetaJacobians.ht
  simp only [e]

end PadicSections.G.BaseChangeHeight
