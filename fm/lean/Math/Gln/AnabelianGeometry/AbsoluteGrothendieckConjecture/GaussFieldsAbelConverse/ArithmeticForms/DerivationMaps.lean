import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.FiniteExtensionEmbedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.BoundedDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {iK : K →+* ℂ_[p]} {d : ℕ}

variable (B : ho_Dat p CC K iK d) [CharZero K]
  (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]

theorem ho_ιpol : (toGaussCompletion K d).comp (algebraMap _ (MvRationalFunctionField K d)) =
    MvPolynomial.eval₂Hom (gaussCompletionConst K d) (gaussCompletionVar K d) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    show toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) (MvPolynomial.C c)) = _
    rw [← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d)]
    rfl
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    rfl

theorem ho_gen_dense :
    closure (Subfield.closure (Set.range (gaussCompletionConst K d) ∪ Set.range (gaussCompletionVar K d)) :
      Set (GaussCompletion K d)) = Set.univ := by
  set T := Subfield.closure (Set.range (gaussCompletionConst K d) ∪ Set.range (gaussCompletionVar K d))
  apply Set.eq_univ_of_univ_subset
  rw [← (denseRange_ι (K := K) (d := d)).closure_eq]
  apply closure_mono
  rintro z ⟨f, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin (d + 1)) K) f
  have polarization_condition : ∀ q : MvPolynomial (Fin (d + 1)) K,
      toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) q) ∈ T := by
    intro q
    have h := congrArg (fun φ : MvPolynomial (Fin (d + 1)) K →+* GaussCompletion K d => φ q)
      (ho_ιpol (K := K) (d := d))
    simp only [RingHom.comp_apply] at h
    rw [h, MvPolynomial.coe_eval₂Hom]
    refine MvPolynomial.eval₂_mem (fun i _ => ?_) (fun i => ?_)
    · exact Subfield.subset_closure (Or.inl ⟨q.coeff i, rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  rw [map_div₀]
  exact T.div_mem (polarization_condition a) (polarization_condition b)

theorem gaussCompletion_embedding_mem_extension_FF (f : GaussCompletion K d) : B.ι f ∈ (ho_S B HH).FF :=
  coe_FF0_subset_FF (ho_S B HH) (ho_ι_mem B f)

abbrev extensionSettingIndex (k : Fin (d + 1)) : Fin (ho_S B HH).g := Fin.cast B.hg.symm k

variable (D : Fin (ho_S B HH).g → CC → CC) (hD : isLogDerivations (ho_S B HH) D) (k : Fin (d + 1))

def ho_δ1 : GaussCompletion K d →+ CC where
  toFun f := D (extensionSettingIndex B HH k) (B.ι f)
  map_zero' := by
    have h := (hD (extensionSettingIndex B HH k)).2.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h
    rw [map_zero]
    linear_combination -h
  map_add' f g := by
    rw [map_add]
    exact (hD _).2.1 _ (gaussCompletion_embedding_mem_extension_FF B HH f) _ (gaussCompletion_embedding_mem_extension_FF B HH g)

def ho_δ2 : GaussCompletion K d →+ CC where
  toFun f := B.S0.y (Fin.cast B.hg.symm k) * B.ι (completedPartialDerivation k f)
  map_zero' := by rw [map_zero, map_zero, mul_zero]
  map_add' f g := by rw [map_add, map_add, mul_add]

theorem ho_δ1_cont : Continuous (ho_δ1 B HH D hD k) := by
  obtain ⟨M, -, hM⟩ := ho_D_lip (ho_S B HH) hD (extensionSettingIndex B HH k)
  refine AddMonoidHomClass.continuous_of_bound _ M fun f => ?_
  have h := hM _ (ho_ι_mem B f)
  rw [B.ι_norm] at h
  exact h

theorem ho_δ2_cont : Continuous (ho_δ2 B k) :=
  continuous_const.mul ((ho_ι_cont B).comp (gaussCompletionPderiv_continuous k))

theorem ho_δ1_mul (f g : GaussCompletion K d) : ho_δ1 B HH D hD k (f * g) =
    B.ι f * ho_δ1 B HH D hD k g + B.ι g * ho_δ1 B HH D hD k f := by
  show D _ (B.ι (f * g)) = _
  rw [map_mul]
  exact (hD _).2.2.1 _ (gaussCompletion_embedding_mem_extension_FF B HH f) _ (gaussCompletion_embedding_mem_extension_FF B HH g)

theorem ho_δ2_mul (f g : GaussCompletion K d) : ho_δ2 B k (f * g) =
    B.ι f * ho_δ2 B k g + B.ι g * ho_δ2 B k f := by
  show B.S0.y _ * B.ι (completedPartialDerivation k (f * g)) = _
  rw [completedPartialDerivation_apply, gaussCompletionPderiv_mul, map_add, map_mul, map_mul]
  show _ = B.ι f * (B.S0.y _ * B.ι (gaussCompletionPderiv K d k g)) + B.ι g * (B.S0.y _ * B.ι (gaussCompletionPderiv K d k f))
  ring

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
