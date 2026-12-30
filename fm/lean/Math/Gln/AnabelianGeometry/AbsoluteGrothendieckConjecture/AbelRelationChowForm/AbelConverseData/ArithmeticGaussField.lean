import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.TrivialGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.SeparableDerivations

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {M : Mod X}

theorem fieldRange_eq_closure_fixSet_theta {d : ℕ} (G : GaussField₂ p (d + 1)) (U : Subgroup (padicInertiaSubgroup p))
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (iK : K →+* ℂ_[p]) (hK : GaussFieldAbelConverse.IsFixedFieldOf U iK)
    (ι : GaussCompletion K d →+* G.CC) (hιn : ∀ f, ‖ι f‖ = ‖f‖) (hικ : ∀ c, ι (gaussCompletionConst K d c) = G.io (iK c))
    (hιθ : ∀ l, ι (gaussCompletionVar K d l) = G.θ l) :
    (ι.fieldRange : Set G.CC) = closure (Subfield.closure (G.io '' GaussFieldAbelConverse.fixSet U ∪ Set.range G.θ) : Set G.CC) := by
  have hiso : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hιn
  apply Set.Subset.antisymm
  · rintro _ ⟨f, rfl⟩
    let S := (Subfield.closure (G.io '' GaussFieldAbelConverse.fixSet U ∪ Set.range G.θ)).topologicalClosure
    refine gaussCompletion_induction K d {f | ι f ∈ S} (isClosed_closure.preimage hiso.continuous) (fun c => ?_) (fun l => ?_)
      (fun a ha b hb => ?_) (fun a ha b hb => ?_) (fun a ha => ?_) f
    · exact subset_closure (Subfield.subset_closure (Or.inl ⟨iK c, (hK.2 _).2 ⟨c, rfl⟩, (hικ c).symm⟩))
    · exact subset_closure (Subfield.subset_closure (Or.inr ⟨l, (hιθ l).symm⟩))
    · show ι (a + b) ∈ S
      rw [RingHom.map_add]; exact S.add_mem ha hb
    · show ι (a * b) ∈ S
      rw [map_mul]; exact S.mul_mem ha hb
    · show ι a⁻¹ ∈ S
      rw [map_inv₀]; exact S.inv_mem ha
  · refine closure_minimal (Subfield.closure_le.2 ?_) hiso.isClosedEmbedding.isClosed_range
    rintro _ (⟨a, ha, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨c, rfl⟩ := (hK.2 a).1 ha
      exact ⟨_, hικ c⟩
    · exact ⟨_, hιθ l⟩

theorem exists_arithmetic_gaussField (hG : GaussFieldCocycleHypotheses p) (hp : 3 ≤ p) (z : Pt M) (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (iK : K →+* ℂ_[p]) (hK : GaussFieldAbelConverse.IsFixedFieldOf U iK)
    (ι : GaussCompletion K M.d →+* z.G.CC) (hιn : ∀ f, ‖ι f‖ = ‖f‖) (hικ : ∀ c, ι (gaussCompletionConst K M.d c) = z.G.io (iK c))
    (hιθ : ∀ l, ι (gaussCompletionVar K M.d l) = z.G.θ l) :
    ∃ (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext (genOver_self_zero_X z.G))) (res : isometricAutFixing A.H →* A.U), GaussFieldAbelConverse.IsRes A res ∧ A.io = z.G.io ∧
      A.U = U ∧ (A.H : Set z.G.CC) = Set.range ι ∧ (∀ c, (∀ σ : isometricAutFixing A.H, σ.1 c = c) → c ∈ A.H) ∧
      ∀ σ : isometricAutFixing A.H, z.G.IsIsometricAutomorphismOver σ.1 ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by
  have hR := fieldRange_eq_closure_fixSet_theta z.G U K iK hK ι hιn hικ hιθ
  have hH : ι.fieldRange = Subfield.closure ((ι.fieldRange : Set z.G.CC) ∪ {0}) := by
    apply le_antisymm
    · intro a ha
      exact Subfield.subset_closure (Or.inl ha)
    refine Subfield.closure_le.2 ?_
    rintro a (ha | ha)
    · exact ha
    · rw [Set.mem_singleton_iff.1 ha]; exact ι.fieldRange.zero_mem
  have hle : ι.fieldRange ≤ z.G.FF := by
    intro a ha
    have h1 : a ∈ (ι.fieldRange : Set z.G.CC) := ha
    show a ∈ (z.G.FF : Set z.G.CC)
    rw [hR] at h1
    rw [z.G.FF_eq]
    refine closure_mono (Subfield.closure_mono (Set.union_subset_union_left _ ?_)) h1
    rintro _ ⟨b, -, rfl⟩
    exact (z.G.memIffMemRangeEmbedding _).2 ⟨b, rfl⟩
  let A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext (genOver_self_zero_X z.G)) :=
    { io := z.G.io, io_norm := z.G.io_norm, memIffMemRangeEmbedding := z.G.memIffMemRangeEmbedding, U := U, U_open := hU,
      H0 := ι.fieldRange, H0_eq := hR,
      x_alg := ⟨Polynomial.X, Polynomial.X_ne_zero, fun n => by
        rw [Polynomial.coeff_X]
        split_ifs
        · exact ι.fieldRange.one_mem
        · exact ι.fieldRange.zero_mem, Polynomial.eval_X⟩,
      H := ι.fieldRange, H_eq := hH, H_le := hle }
  obtain ⟨res, hres⟩ := (hG.res p z.G.CC _ A).1
  exact ⟨A, res, hres, rfl, rfl, ι.coe_fieldRange, (hG.ax1 p z.G.CC _ A res hp hres).2.1,
    fun σ => ⟨σ.2.1, fun a => hres σ a, fun k => σ.2.2 _ ⟨_, hιθ k⟩⟩⟩

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
