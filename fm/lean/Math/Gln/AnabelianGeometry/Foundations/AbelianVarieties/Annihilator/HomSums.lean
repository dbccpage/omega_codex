import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.ClassMapAdditivity

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem cl_smul {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) {X Y : T.M}
    (hXY : cl T X = cl T Y) : cl T (σ • X) = cl T (σ • Y) := by
  have h1 : -X + Y ∈ T.Λ := QuotientAddGroup.eq.mp hXY
  apply QuotientAddGroup.eq.mpr
  have := (hT.o4 σ).1 _ h1
  rwa [smul_add, smul_neg] at this

theorem cl_red {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) {X Y : T.M}
    (hXY : cl T X = cl T Y) : cl T (T.red s X) = cl T (T.red s Y) := by
  have h1 : -X + Y ∈ T.Λ := QuotientAddGroup.eq.mp hXY
  apply QuotientAddGroup.eq.mpr
  have := (hT.o8 s hs).1 _ h1
  rwa [map_add, map_neg] at this

theorem hom_zero {p h' : ℕ} (T : ThetaVarietyData K Ω) {T' : ThetaVarietyData K Ω} (hT' : T'.IsThetaVariety p k h') :
    (0 : ThetaQuotientGroup T →+ ThetaQuotientGroup T') ∈ Hom k T T' := by
  intro X X' hX
  have h0 : cl T' X' = cl T' 0 := by rw [← hX]; rfl
  refine ⟨fun σ _ => ?_, fun s hs => ?_⟩
  · rw [AddMonoidHom.zero_apply, cl_smul hT' σ h0, smul_zero]; rfl
  · rw [AddMonoidHom.zero_apply, cl_red hT' s hs h0, map_zero]; rfl

theorem hom_add {p h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT' : T'.IsThetaVariety p k h') {u w : ThetaQuotientGroup T →+ ThetaQuotientGroup T'}
    (hu : u ∈ Hom k T T') (hw : w ∈ Hom k T T') : u + w ∈ Hom k T T' := by
  intro X X' hX
  have hXu : u (cl T X) = cl T' (Quotient.out (u (cl T X))) := (Quotient.out_eq _).symm
  have hXw : w (cl T X) = cl T' (Quotient.out (w (cl T X))) := (Quotient.out_eq _).symm
  have hsum : cl T' X' = cl T' (Quotient.out (u (cl T X)) + Quotient.out (w (cl T X))) := by
    rw [← hX, AddMonoidHom.add_apply]
    exact (congrArg₂ (· + ·) hXu hXw).trans (QuotientAddGroup.mk_add _ _ _).symm
  obtain ⟨u1, u2⟩ := hu X _ hXu
  obtain ⟨w1, w2⟩ := hw X _ hXw
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · rw [AddMonoidHom.add_apply, u1 σ hσ, w1 σ hσ, cl_smul hT' σ hsum, smul_add]; rfl
  · rw [AddMonoidHom.add_apply, u2 s hs, w2 s hs, cl_red hT' s hs hsum, map_add]; rfl

theorem hom_neg {p h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT' : T'.IsThetaVariety p k h') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'}
    (hu : u ∈ Hom k T T') : -u ∈ Hom k T T' := by
  intro X X' hX
  have hX2 : u (cl T X) = cl T' (-X') := by
    rw [AddMonoidHom.neg_apply] at hX
    rw [← neg_neg (u (cl T X)), hX]; rfl
  obtain ⟨u1, u2⟩ := hu X _ hX2
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · rw [AddMonoidHom.neg_apply, u1 σ hσ, smul_neg]; simp only [cl, QuotientAddGroup.mk_neg, neg_neg]
  · rw [AddMonoidHom.neg_apply, u2 s hs, map_neg]; simp only [cl, QuotientAddGroup.mk_neg, neg_neg]

theorem hom_zsmul {p h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT' : T'.IsThetaVariety p k h') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'}
    (hu : u ∈ Hom k T T') (m : ℤ) : m • u ∈ Hom k T T' := by
  induction m using Int.induction_on with
  | zero => rw [zero_smul]; exact hom_zero T hT'
  | succ i ih => rw [add_smul, one_smul]; exact hom_add hT' ih hu
  | pred i ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact hom_add hT' ih (hom_neg hT' hu)

theorem hom_sum {p h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT' : T'.IsThetaVariety p k h') {r : ℕ} (m : Fin r → ℤ)
    (a : Fin r → ThetaQuotientGroup T →+ ThetaQuotientGroup T') (ha : ∀ i, a i ∈ Hom k T T') : ∑ i, m i • a i ∈ Hom k T T' := by
  refine Finset.sum_induction _ (· ∈ Hom k T T') (fun _ _ h1 h2 => hom_add hT' h1 h2)
    (hom_zero T hT') (fun i _ => hom_zsmul hT' (ha i) (m i))

end PadicSections.G.ClassMapAdditivity
