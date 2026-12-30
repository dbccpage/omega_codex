import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.SeparableDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.RankOneRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Main

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {M : Mod X}

theorem extension_derivations_eq_in_gaussField (hC : InC p) (hDU : DerivationAgreementNormBound p) (z : Pt M) (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (iK : K →+* ℂ_[p])
    (HH : Type) [Field HH] [Algebra (GaussCompletion K M.d) HH] [FiniteDimensional (GaussCompletion K M.d) HH]
    [IsGalois (GaussCompletion K M.d) HH] (j : HH →+* z.G.CC)
    (hιn : ∀ f : GaussCompletion K M.d, ‖j (algebraMap _ HH f)‖ = ‖f‖)
    (hικ : ∀ c, j (extensionConstHom K M.d HH c) = z.G.io (iK c))
    (hιθ : ∀ l, j (extensionVar K M.d HH l) = z.G.θ l)
    (hιF : ∀ f : GaussCompletion K M.d, j (algebraMap _ HH f) ∈ z.G.FF)
    (hL : ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧ ∀ a, j a ∈ L) :
    ∃ D' : Fin (M.d + 1) → Derivation ℤ HH HH,
      (∀ k f, D' k (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K M.d k f)) ∧ isGaussFieldEmbedding₂ z K iK HH D' j := by
  choose D' hD' using fun k => partialsExtendToGalois_thm K hK M.d HH k
  refine ⟨D', hD', hικ, hιθ, hL, ?_⟩
  obtain ⟨L1, x1, F1, hL1, hj⟩ := hL
  obtain ⟨D1, hD1⟩ := ((hC.hy (M.d + 1) 0 z.G).2.2 L1 x1 F1 hL1).1
  intro L x0 F hL D hD k a ha
  obtain ⟨hU1, hU2⟩ := hDU (M.d + 1) z.G L1 L x1 x0 F1 F hL1 hL D1 D hD1 hD
  rw [← hU1 k _ (hj a) ha, ← sub_eq_zero]
  obtain ⟨-, hadd, hmul, hC', hy, -⟩ := hD1 k
  let δ : HH → z.G.CC := fun a => j (D' k a) * z.G.θ k - D1 k (j a)
  have dadd : ∀ a b, δ (a + b) = δ a + δ b := fun a b => by
    have h := hadd _ (hj a) _ (hj b)
    simp only [δ, map_add, h]
    ring
  have dmul : ∀ a b, δ (a * b) = j a * δ b + j b * δ a := fun a b => by
    have h := hmul _ (hj a) _ (hj b)
    simp only [δ, Derivation.leibniz, smul_eq_mul, map_add, map_mul, h]
    ring
  let ι : GaussCompletion K M.d →+* z.G.CC := j.comp (algebraMap _ HH)
  have hιc : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hιn).continuous
  let e : GaussCompletion K M.d →+ z.G.CC := AddMonoidHom.mk' (fun f => D1 k (ι f)) fun f g => by
    rw [RingHom.map_add]; exact hadd _ (hj _) _ (hj _)
  have hec : Continuous e := AddMonoidHomClass.continuous_of_bound e 1 fun f => by
    rw [one_mul, ← hιn f]; exact (hU2 k _ (hιF f)).2
  have d1 : δ 1 = 0 := by
    have h := dmul 1 1
    rw [mul_one, map_one] at h
    linear_combination -h
  refine derivation_eq_zero_of_separable (F := GaussCompletion K M.d) j δ dadd dmul (fun f => ?_) a
  refine gaussCompletion_induction K M.d {f | δ (algebraMap _ HH f) = 0} ?_ (fun c => ?_) (fun l => ?_)
    (fun a ha b hb => ?_) (fun a ha b hb => ?_) (fun a ha => ?_) f
  · have : {f : GaussCompletion K M.d | δ (algebraMap _ HH f) = 0} =
        {f | ι (gaussCompletionPderiv K M.d k f) * z.G.θ k - e f = 0} := by
      ext f
      simp only [Set.mem_setOf_eq, δ, hD']
      rfl
    rw [this]
    exact isClosed_eq (((hιc.comp (gaussCompletionPderiv_continuous k)).mul continuous_const).sub hec) continuous_const
  · show j (D' k (algebraMap _ HH _)) * z.G.θ k - D1 k (j (extensionConstHom K M.d HH c)) = 0
    rw [hD', gaussCompletionPderiv_κ, hικ, hC' _ ((z.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)]
    simp
  · show j (D' k (algebraMap _ HH _)) * z.G.θ k - D1 k (j (extensionVar K M.d HH l)) = 0
    have h : D1 k (z.G.θ l) = if k = l then z.G.θ l else 0 := hy l
    rw [hD', gaussCompletionPderiv_th, hιθ, h]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  · show δ (algebraMap _ HH (a + b)) = 0
    rw [RingHom.map_add, dadd, ha, hb, add_zero]
  · show δ (algebraMap _ HH (a * b)) = 0
    rw [map_mul, dmul, ha, hb]; ring
  · show δ (algebraMap _ HH a⁻¹) = 0
    by_cases h0 : a = 0
    · rw [h0, inv_zero, ← h0]; exact ha
    have h := dmul (algebraMap _ HH a) (algebraMap _ HH a⁻¹)
    rw [← map_mul, mul_inv_cancel₀ h0, map_one, d1, ha, mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left ((map_ne_zero j).2 ((map_ne_zero _).2 h0))

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
