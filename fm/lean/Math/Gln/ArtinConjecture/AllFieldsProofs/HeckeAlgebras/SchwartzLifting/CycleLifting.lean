import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.CycleLiftingStatement

set_option autoImplicit false

open CategoryTheory
noncomputable section

namespace ArtinAllFieldsLemmas.CoefficientwiseCycleLifting

open groupHomology

variable {O Γ : Type} [CommRing O] [Group Γ]

theorem d_lift (A B : Rep O Γ) (B₀ : Submodule O B) (s : B₀ →ₗ[O] A) (m : ℕ)
    (f : (Fin (m + 1) → Γ) →₀ B) (hf : inhomogeneousChains.d B m f = 0)
    (a : (Fin (m + 1) → Γ) → B₀) (ha : ∀ g ∈ f.support, (a g : B) = f g)
    (c : (Fin (m + 1) → Γ) → B₀) (hc : ∀ g ∈ f.support, (c g : B) = B.ρ (g 0)⁻¹ (f g))
    (hs : ∀ g ∈ f.support, s (c g) = A.ρ (g 0)⁻¹ (s (a g))) :
    inhomogeneousChains.d A m (∑ g ∈ f.support, Finsupp.single g (s (a g))) = 0 := by
  classical
  let w : (Fin m → Γ) →₀ B₀ := ∑ g ∈ f.support, (Finsupp.single (fun i => g i.succ) (c g) +
    ∑ j : Fin (m + 1), (-1 : O) ^ ((j : ℕ) + 1) • Finsupp.single (Fin.contractNth j (· * ·) g) (a g))
  have h1 : Finsupp.mapRange.linearMap B₀.subtype w =
      inhomogeneousChains.d B m (∑ g ∈ f.support, Finsupp.single g (f g)) := by
    simp only [w, map_sum, map_add, map_smul, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single]
    refine Finset.sum_congr rfl fun g hg => ?_
    simp [ha g hg, hc g hg, inhomogeneousChains.d_single (k := O)]
  have hw : w = 0 := by
    refine Finsupp.mapRange_injective (e := fun x : B₀ => (x : B)) rfl Subtype.val_injective ?_
    have h2 : Finsupp.mapRange.linearMap B₀.subtype w = 0 := by
      rw [h1]
      have : (∑ g ∈ f.support, Finsupp.single g (f g)) = f := f.sum_single
      rw [this]; exact hf
    simpa using h2
  have h3 : Finsupp.mapRange.linearMap s w =
      inhomogeneousChains.d A m (∑ g ∈ f.support, Finsupp.single g (s (a g))) := by
    simp only [w, map_sum, map_add, map_smul, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single]
    refine Finset.sum_congr rfl fun g hg => ?_
    simp [hs g hg, inhomogeneousChains.d_single (k := O)]
  rw [← h3, hw, map_zero]

end ArtinAllFieldsLemmas.CoefficientwiseCycleLifting

namespace ArtinAllFieldsProofs.P3_11

open groupHomology

theorem homLiftCls_holds : ArtinAllFieldsProofs.P3_11.HomLiftCls := by
  classical
  unfold ArtinAllFieldsProofs.P3_11.HomLiftCls
  intro O Γ _ _ B k x
  induction x using groupHomology_induction_on with
  | h z =>
  let f : (Fin k → Γ) →₀ B := iCycles B k z
  let Γ₀ : Finset Γ := match k, f with
    | 0, _ => ∅
    | _ + 1, f => f.support.image fun g => (g 0)⁻¹
  refine ⟨f.support.image f, Γ₀, fun A E B₀ s hS hSΓ hE hcomm => ?_⟩
  have mem : ∀ g ∈ f.support, f g ∈ B₀ := fun g hg => hS _ (Finset.mem_image_of_mem _ hg)
  let a : (Fin k → Γ) → B₀ := fun g => if h : f g ∈ B₀ then ⟨f g, h⟩ else 0
  have ha : ∀ g ∈ f.support, (a g : B) = f g := fun g hg => by simp [a, mem g hg]
  let t : (Fin k → Γ) →₀ A := ∑ g ∈ f.support, Finsupp.single g (s (a g))
  have ht : (inhomogeneousChains A).d k ((ComplexShape.down ℕ).next k) t = 0 := by
    cases k with
    | zero => rw [(inhomogeneousChains A).shape _ _ (by simp)]; rfl
    | succ m =>
      rw [ChainComplex.next_nat_succ, inhomogeneousChains.d_def]
      have hf : inhomogeneousChains.d B m f = 0 := by
        rw [← inhomogeneousChains.d_def]
        show ((inhomogeneousChains B).iCycles (m + 1) ≫ (inhomogeneousChains B).d (m + 1) m).hom z = 0
        rw [HomologicalComplex.iCycles_d]; rfl
      have hmem : ∀ g ∈ f.support, B.ρ (g 0)⁻¹ (f g) ∈ B₀ := fun g hg =>
        hSΓ _ (Finset.mem_image_of_mem _ hg) _ (Finset.mem_image_of_mem _ hg)
      let c : (Fin (m + 1) → Γ) → B₀ := fun g =>
        if h : B.ρ (g 0)⁻¹ (f g) ∈ B₀ then ⟨_, h⟩ else 0
      refine ArtinAllFieldsLemmas.CoefficientwiseCycleLifting.d_lift A B B₀ s m f hf a ha c
        (fun g hg => by simp [c, hmem g hg]) (fun g hg => ?_)
      have := hcomm _ (Finset.mem_image_of_mem f hg) (g 0)⁻¹ (Finset.mem_image_of_mem _ hg)
        (mem g hg) (hmem g hg)
      simpa [a, c, mem g hg, hmem g hg] using this
  let z' : cycles A k := cyclesMk k _ rfl t ht
  refine ⟨π A k z', ?_⟩
  have hz : cyclesMap (MonoidHom.id Γ) E k z' = z := by
    apply (ModuleCat.mono_iff_injective (iCycles B k)).1 inferInstance
    show (cyclesMap (MonoidHom.id Γ) E k ≫ iCycles B k).hom z' = f
    rw [HomologicalComplex.cyclesMap_i]
    show ((chainsMap (MonoidHom.id Γ) E).f k).hom (iCycles A k z') = f
    rw [iCycles_mk, chainsMap_id_f_hom_eq_mapRange]
    simp only [t, map_sum, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    conv_rhs => rw [← f.sum_single]
    refine Finset.sum_congr rfl fun g hg => ?_
    exact congrArg (Finsupp.single g) ((hE (a g)).trans (ha g hg))
  rw [← hz]
  exact π_map_apply (MonoidHom.id Γ) E k z'

end ArtinAllFieldsProofs.P3_11
