import Gln.ArtinConjecture.GaloisFields.Families.TowerCompactness.EndomorphismReduction
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.TowerImageFiniteness
open ArtinSoluble

variable {p : ℕ} [hp : Fact p.Prime]

theorem coefficientChange_finite_of_finite_span {O : Subring ℂ_[p]} (hO : ArtinGalois.Z.IsO O) (Bc : Subring ℂ_[p]) (hW : ArtinSoluble.Z.WittSubring p ≤ Bc)
    (hs : ∃ s : Finset ℂ_[p], ∀ x ∈ Bc, ∃ a : ℂ_[p] → ℂ_[p], (∀ t, a t ∈ ArtinGalois.Z.WittExtendedSubring O) ∧ x = ∑ t ∈ s, a t * t) :
    letI := (Subring.inclusion hW).toAlgebra; Module.Finite (ArtinSoluble.Z.WittSubring p) Bc := by
  letI := (Subring.inclusion hW).toAlgebra
  classical
  obtain ⟨s, hs⟩ := hs
  obtain ⟨S, hS⟩ := ArtinGaloisProofs.WittModuleLinearCompactness.coefficientRingSubmodule_fg hO
  let N : Submodule (ArtinSoluble.Z.WittSubring p) ℂ_[p] := Submodule.span (ArtinSoluble.Z.WittSubring p) (Set.image2 (· * ·) (S : Set ℂ_[p]) (s : Set ℂ_[p]))
  let M : Submodule (ArtinSoluble.Z.WittSubring p) ℂ_[p] :=
    { carrier := Bc
      add_mem' := Bc.add_mem
      zero_mem' := Bc.zero_mem
      smul_mem' := fun w _ hx => Bc.mul_mem (hW w.2) hx }
  have hN : N.FG := Submodule.fg_span ((S.finite_toSet).image2 _ s.finite_toSet)
  have hMN : M ≤ N := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hs x hx
    refine Submodule.sum_mem _ fun t ht => ?_
    have hat : a t ∈ Submodule.span (ArtinSoluble.Z.WittSubring p) (S : Set ℂ_[p]) := by
      rw [hS]; exact ha t
    suffices h : ∀ u ∈ Submodule.span (ArtinSoluble.Z.WittSubring p) (S : Set ℂ_[p]), u * t ∈ N from h _ hat
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, t, ht, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul w y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ w hy
  have hM : M.FG := Submodule.FG.of_le hN hMN
  haveI : Module.Finite (ArtinSoluble.Z.WittSubring p) M := Module.Finite.iff_fg.2 hM
  let e : M ≃ₗ[ArtinSoluble.Z.WittSubring p] Bc :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

theorem mapCoeff_finite {O : Subring ℂ_[p]} (hO : ArtinGalois.Z.IsO O) (Bc : Subring ℂ_[p]) (hW : ArtinSoluble.Z.WittSubring p ≤ Bc)
    (hs : ∃ s : Finset ℂ_[p], ∀ x ∈ Bc, ∃ a : ℂ_[p] → ℂ_[p], (∀ t, a t ∈ ArtinGalois.Z.WittExtendedSubring O) ∧ x = ∑ t ∈ s, a t * t)
    (W : Type) [CommGroup W] [TopologicalSpace W] :
    (Iwasawa.mapCoeff W (Subring.inclusion hW)).Finite := by
  letI := (Subring.inclusion hW).toAlgebra
  haveI := coefficientChange_finite_of_finite_span hO Bc hW hs
  haveI : Module.IsTorsionFree (ArtinSoluble.Z.WittSubring p) Bc :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (Subring.inclusion_injective hW)
  classical
  let b := Module.Free.chooseBasis (ArtinSoluble.Z.WittSubring p) Bc
  let ℓ : Module.Free.ChooseBasisIndex (ArtinSoluble.Z.WittSubring p) Bc → (Bc →+ ArtinSoluble.Z.WittSubring p) := fun i => (b.coord i).toAddMonoidHom
  have key : ∀ a : Bc, ∑ i, (Subring.inclusion hW (ℓ i a)) * b i = a := fun a => by
    conv_rhs => rw [← b.sum_repr a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  letI := (Iwasawa.mapCoeff W (Subring.inclusion hW)).toAlgebra
  refine ⟨⟨Finset.univ.image fun i => algebraMap Bc (Iwasawa Bc W) (b i), Submodule.eq_top_iff'.2 fun y => ?_⟩⟩
  have hy : y = ∑ i, Iwasawa.mapCoeff W (Subring.inclusion hW) (Iwasawa.mapAdd W (ℓ i) y) *
      algebraMap Bc (Iwasawa Bc W) (b i) := by
    refine Iwasawa.ext fun U => ?_
    simp only [map_sum, map_mul, Iwasawa.proj_mapCoeff, Iwasawa.proj_mapAdd, Iwasawa.proj_algebraMap]
    induction Iwasawa.proj U y using Iwasawa.Level.induction with
    | single g a =>
      simp only [Iwasawa.levelMapAdd_single, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.single_mul_single,
        QuotientGroup.mk_one, mul_one]
      exact ((map_sum (MonoidAlgebra.singleAddHom _) _ _).symm.trans (congrArg _ (key a))).symm
    | add x z hx hz => simp only [map_add, add_mul, Finset.sum_add_distrib, ← hx, ← hz]
  rw [hy]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : Iwasawa.mapCoeff W (Subring.inclusion hW) (Iwasawa.mapAdd W (ℓ i) y) * algebraMap Bc (Iwasawa Bc W) (b i) =
      (Iwasawa.mapAdd W (ℓ i) y) • algebraMap Bc (Iwasawa Bc W) (b i) := (Algebra.smul_def _ _).symm
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

end ArtinGaloisProofs.TowerImageFiniteness
