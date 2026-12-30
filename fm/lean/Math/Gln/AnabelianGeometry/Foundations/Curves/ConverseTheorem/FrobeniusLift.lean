import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.FixedElements

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap Polynomial

namespace CapConvD

open CapConvA CapConvB CapConvC

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  {T : IntermediateField L A}

theorem exists_F0 [Fact p.Prime] [CharP (HE.Cl K) p] [IsGalois L0 T]
    (hgen : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) = ⊤)
    (H : Subgroup (TowerAutomorphismGroup L0 T)) (Φ : IntermediateField L T) [FiniteDimensional L Φ]
    (hΦ : ∀ t : T, (∀ k ∈ H, k t = t) → t ∈ Φ) :
    ∃ F0 : Subgroup (TowerAutomorphismGroup L0 T), F0 ≤ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T ∧
      IsOpen ((F0.subgroupOf (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) : Subgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) :
        Set (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) ∧ F0.Normal ∧
      ∀ U : Subgroup (TowerAutomorphismGroup L0 T), IsOpen (U : Set (TowerAutomorphismGroup L0 T)) → H ≤ U → F0 ≤ U := by
  classical
  let b := Module.finBasis L Φ
  let M : IntermediateField L0 T := IntermediateField.adjoin L0 (Set.range fun i => (b i : T))
  haveI : FiniteDimensional L0 M := IntermediateField.finiteDimensional_adjoin (fun x _ =>
    (Algebra.IsIntegral.isIntegral (R := L0) x))
  let Mt : IntermediateField L0 T := IntermediateField.normalClosure L0 M T
  haveI : FiniteDimensional L0 Mt := normalClosure.is_finiteDimensional L0 M T
  haveI : Normal L0 Mt := normalClosure.normal L0 M T
  let Lb : IntermediateField L0 T := (⊥ : IntermediateField L T).restrictScalars L0
  let W : IntermediateField L0 T := Lb ⊔ Mt
  have hLW : ∀ y : L, algebraMap L T y ∈ W := fun y =>
    (le_sup_left : Lb ≤ W) (IntermediateField.algebraMap_mem _ y)
  have hMW : M ≤ W := (IntermediateField.le_normalClosure M).trans le_sup_right
  have hΦW : ∀ t ∈ Φ, t ∈ W := by
    intro t ht
    have hs := b.sum_repr ⟨t, ht⟩
    have : t = ∑ i, algebraMap L T (b.repr ⟨t, ht⟩ i) * (b i : T) := by
      have h2 : ((∑ i, b.repr ⟨t, ht⟩ i • b i : Φ) : T) = t := congrArg Subtype.val hs
      conv_lhs => rw [← h2]
      simp [Algebra.smul_def]
    rw [this]
    refine W.sum_mem (fun i _ => W.mul_mem (hLW _) (hMW ?_))
    exact IntermediateField.subset_adjoin L0 _ ⟨i, rfl⟩
  refine ⟨W.fixingSubgroup, ?_, ?_, ?_, ?_⟩
  · intro h hh c
    exact hh ⟨_, hLW _⟩
  · have hle : (Mt.fixingSubgroup.subgroupOf (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) ≤
        (W.fixingSubgroup.subgroupOf (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) := by
      intro f hf
      rw [Subgroup.mem_subgroupOf] at hf ⊢
      rw [IntermediateField.fixingSubgroup_sup]
      refine ⟨?_, hf⟩
      rintro ⟨w, hw⟩
      obtain ⟨y, rfl⟩ := hw
      exact aut_fixes_functionField_of_trivial_on_constants hgen f.2 y
    refine Subgroup.isOpen_mono hle ?_
    exact (IntermediateField.fixingSubgroup_isOpen Mt).preimage continuous_subtype_val
  · have hst : ∀ σ : TowerAutomorphismGroup L0 T, ∀ w ∈ W, σ w ∈ W := by
      intro σ w hw
      have hmap : W.map (σ : T →ₐ[L0] T) ≤ W := by
        rw [IntermediateField.map_sup]
        refine sup_le_sup ?_ ?_
        · rintro _ ⟨v, ⟨y, rfl⟩, rfl⟩
          obtain ⟨y', hy'⟩ := aut_preserves_functionField (K := K) (p := p) (L0 := L0) (T := T) hgen σ y
          exact ⟨y', hy'.symm⟩
        · exact (IntermediateField.normal_iff_forall_map_le'.1 inferInstance) σ
      exact hmap ⟨w, hw, rfl⟩
    refine ⟨fun n hn g => ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
    intro w hw
    have h1 := hn _ (hst g⁻¹ w hw)
    show g (n (g⁻¹ w)) = w
    rw [show n (g⁻¹ w) = g⁻¹ w from h1]
    exact g.apply_symm_apply w
  · intro U hU hHU h hh
    obtain ⟨N, hNfd, hNn, hNU⟩ := (krullTopology_mem_nhds_one_iff_of_normal L0 T (U : Set (TowerAutomorphismGroup L0 T))).1
      (hU.mem_nhds U.one_mem)
    haveI := hNfd
    haveI := hNn
    haveI : Algebra.IsSeparable L0 N := Algebra.isSeparable_tower_bot_of_isSeparable L0 N T
    haveI : IsGalois L0 N := ⟨⟩
    let r : TowerAutomorphismGroup L0 T →* (N ≃ₐ[L0] N) := AlgEquiv.restrictNormalHom N
    have hr : ∀ (σ : TowerAutomorphismGroup L0 T) (x : N), ((r σ x : N) : T) = σ x := fun σ x =>
      AlgEquiv.restrictNormal_commutes σ N x
    let Hf : Subgroup (N ≃ₐ[L0] N) := H.map r
    have hrh : r h ∈ Hf := by
      rw [← IntermediateField.fixingSubgroup_fixedField Hf]
      rintro ⟨x, hx⟩
      show r h x = x
      have hxT : ∀ k ∈ H, k (x : T) = x := by
        intro k hk
        have := hx ⟨r k, ⟨k, hk, rfl⟩⟩
        rw [← hr]
        exact congrArg Subtype.val this
      have hxW : (x : T) ∈ W := hΦW _ (hΦ _ hxT)
      apply Subtype.ext
      rw [hr]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ hxW
    obtain ⟨k, hkH, hk⟩ := hrh
    have hker : k⁻¹ * h ∈ U := by
      apply hNU
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h1 := congrArg (fun σ => ((σ ⟨x, hx⟩ : N) : T)) hk
      simp only [hr] at h1
      show k.symm (h x) = x
      rw [← h1]
      exact k.symm_apply_apply x
    have := U.mul_mem (hHU hkH) hker
    rwa [mul_inv_cancel_left] at this

end CapConvD

end G
end PadicSections
