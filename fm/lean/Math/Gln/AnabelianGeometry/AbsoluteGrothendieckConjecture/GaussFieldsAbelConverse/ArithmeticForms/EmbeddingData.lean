import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.GeneratorChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.CompletedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

structure ho_Dat (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] (iK : K →+* ℂ_[p]) (d : ℕ) where
  S0 : gaussFieldSetting p CC
  hx0 : S0.x ∈ S0.FF0
  io : ℂ_[p] →+* CC
  io_norm : ∀ z, ‖io z‖ = ‖z‖
  gaussEmbeddingRange : ∀ c, c ∈ S0.C' ↔ ∃ z, io z = c
  hg : S0.g = d + 1
  ι : GaussCompletion K d →+* CC
  ι_norm : ∀ f, ‖ι f‖ = ‖f‖
  ι_κ : ∀ c, ι (gaussCompletionConst K d c) = io (iK c)
  ι_θ : ∀ a, ι (gaussCompletionVar K d a) = S0.y (Fin.cast hg.symm a)

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {iK : K →+* ℂ_[p]} {d : ℕ}

variable (B : ho_Dat p CC K iK d)

theorem ho_ι_cont : Continuous B.ι :=
  (AddMonoidHomClass.isometry_of_norm _ B.ι_norm).continuous

theorem ho_ΦK : B.ι.comp ((toGaussCompletion K d).comp (algebraMap _ (MvRationalFunctionField K d))) =
    MvPolynomial.eval₂Hom (B.io.comp iK) (fun a => B.S0.y (Fin.cast B.hg.symm a)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    show B.ι (toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) (MvPolynomial.C c))) = _
    rw [← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d)]
    exact B.ι_κ c
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    exact B.ι_θ i

theorem ho_ι_closure (T : Subfield CC) (hκ : ∀ c, B.io (iK c) ∈ T) (hy : ∀ i, B.S0.y i ∈ T)
    (f : GaussCompletion K d) : B.ι f ∈ closure (T : Set CC) := by
  have hsub : Set.range (B.ι ∘ toGaussCompletion K d) ⊆ (T : Set CC) := by
    rintro z ⟨f, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin (d + 1)) K) f
    have polarization_condition : ∀ q : MvPolynomial (Fin (d + 1)) K,
        B.ι (toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) q)) ∈ T := by
      intro q
      have h := congrArg (fun φ : MvPolynomial (Fin (d + 1)) K →+* CC => φ q) (ho_ΦK B)
      simp only [RingHom.comp_apply] at h
      rw [h, MvPolynomial.coe_eval₂Hom]
      exact MvPolynomial.eval₂_mem (fun i _ => hκ _) (fun i => hy _)
    simp only [Function.comp_apply, map_div₀]
    exact T.div_mem (polarization_condition a) (polarization_condition b)
  have hx : f ∈ closure (Set.range (toGaussCompletion K d)) :=
    (denseRange_ι (K := K)).closure_eq ▸ Set.mem_univ f
  have h1 := image_closure_subset_closure_image (f := B.ι) (ho_ι_cont B)
    (Set.mem_image_of_mem _ hx)
  rw [← Set.range_comp] at h1
  exact closure_mono hsub h1

theorem ho_ι_mem (f : GaussCompletion K d) : B.ι f ∈ B.S0.FF0 := by
  have h := ho_ι_closure B (Subfield.closure ((B.S0.C' : Set CC) ∪ Set.range B.S0.y))
    (fun c => Subfield.subset_closure (Or.inl ((B.gaussEmbeddingRange _).2 ⟨_, rfl⟩)))
    (fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)) f
  show B.ι f ∈ (B.S0.FF0 : Set CC)
  rw [B.S0.FF0_eq]
  exact h

theorem gaussCompletion_embedding_mem_FF (f : GaussCompletion K d) : B.ι f ∈ B.S0.FF := coe_FF0_subset_FF B.S0 (ho_ι_mem B f)

def ho_H0 : Subfield CC := B.ι.fieldRange

theorem ho_H0_le : (ho_H0 B : Set CC) ⊆ B.S0.FF0 := by
  rintro z ⟨f, rfl⟩
  exact ho_ι_mem B f

theorem ho_H0_eq (U : Subgroup (padicInertiaSubgroup p)) (hK : ∀ z : ℂ_[p], z ∈ fixSet U ↔ ∃ c : K, iK c = z) :
    (ho_H0 B : Set CC) =
      closure (Subfield.closure (B.io '' fixSet U ∪ Set.range B.S0.y) : Set CC) := by
  set T := Subfield.closure (B.io '' fixSet U ∪ Set.range B.S0.y) with hT
  apply subset_antisymm
  · rintro z ⟨f, rfl⟩
    exact ho_ι_closure B T (fun c => Subfield.subset_closure (Or.inl ⟨iK c, (hK _).2 ⟨c, rfl⟩, rfl⟩))
      (fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)) f
  · have hTle : T ≤ ho_H0 B := by
      rw [hT, Subfield.closure_le]
      rintro z (⟨w, hw, rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨c, rfl⟩ := (hK w).1 hw
        exact ⟨gaussCompletionConst K d c, B.ι_κ c⟩
      · refine ⟨gaussCompletionVar K d (Fin.cast B.hg i), ?_⟩
        rw [B.ι_θ]
        simp
    have hcl : IsClosed (ho_H0 B : Set CC) := by
      rw [ho_H0, RingHom.coe_fieldRange]
      exact (AddMonoidHomClass.isometry_of_norm _ B.ι_norm).isClosedEmbedding.isClosed_range
    exact closure_minimal hTle hcl

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
