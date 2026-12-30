import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.NilpotentThetaLift.Main
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open Ch _root_.ArtinAllFields.Cx ArtinAllFields.Zeta ArtinAllFields.Zeta.ZetaThetaLift
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}

set_option maxHeartbeats 600000 in
theorem down (κ : X.KroneckerData R) {H : Hyp n R X S} {χ O U F₁} (h : H.Ok χ) (sm : IsLastVectorLevel X S χ O) (le : (big n X S O).V ≤ U)
    (t : Kron.IsTest .univ (U : Set (GA K (n + 1)))) (gd : ∀ a : GA K (n + 1), a • (U : Set (GA K (n + 1))) ∈ X.good)
    (l : (one X S O).IsLift (R := R) (· * ·) (deg K - 1) F₁) : ∃ e : H.low.Ch ⊗[R] (line X S χ).Ch →ₗ[R] (H.edge χ false).Ch,
    IsHom (deg K * n + (deg K - 1)) e ∧ Htpy R (deg K * n + (deg K - 1)) (inc _ (H.high χ {false}) ∘ₗ e) 0 ∧
      Htpy R (deg K - 1) (H.endMap χ false ∘ₗ e) (TensorProduct.map (X.zeta S (kernel κ n n) 1 H.low) (push₁ X S χ O ∘ₗ (one X S O).real _ F₁)) := by
  obtain ⟨tr, T, k₁⟩ := FaceKernel.endCap_pushFaceNilpotent_comparison false κ h ⟨h.nil, rfl⟩ sm
  obtain ⟨F, E, l, hE, k₃⟩ := exists_levi_nilpotent h sm (isKernel κ n n) l
  have w : (base χ H).Valid := valid_base
  obtain ⟨Q, hQ, k₂⟩ := exists_theta T h.pos h.nil gd le t w (fun _ => rfl) (default, 1) l
  have fa := face_faceFib (X := X) (S := S) (O := O) h.pos false
  have A := ((valid_big.isHom_toFace fa w fun _ => rfl).comp hQ).comp hE
  obtain ⟨v, m, -⟩ := h.shapiro false
  obtain ⟨v', -, aw⟩ := h.kunneth
  refine ⟨inc _ _ ∘ₗ pushFaceNilpotent χ O false H (kernel κ _ _) ∘ₗ ((big n X S O).toFace _ _ ∘ₗ Q) ∘ₗ E, ?_, ?_, ?_⟩
  · simp only [LinearMap.coe_comp]
    exact ((m.isHom v X.valid_rel).comp (((ThetaLiftFace.isCocycle_capFaceNilpotent h sm (isKernel κ _ _) false).isHom ((valid_big.piece fa).tot w) v).comp A)).cast
      (by simp only [dimX, deg]; push_cast; ring)
  · exact (((ThetaLiftFace.pushFaceNilpotent_nullHomotopic h sm (isKernel κ _ _) false (valid_big.tot w) ((ThetaLiftFace.valid_whole valid_big).tot w) ((valid_big.piece fa).tot w)).right hQ).right hE).cast (by simp only [dimX, deg]; push_cast; ring)
  simp only [← LinearMap.coe_comp] at A
  have a := ((k₁.right A).left aw.toIsHom).cast (e' := deg K - 1) (by simp only [dimX, deg]; push_cast; ring)
  have c := (((k₂.right hE).left ((isCocycle_leviCap_nilpotent h sm (isKernel κ n n)).isHom (valid_lev.tot w) v')).left aw.toIsHom).cast (e' := deg K - 1) (by ring)
  simp only [← h.toLevi_comp, Side.endMap, LinearMap.coe_comp, Function.comp_assoc] at a c ⊢
  exact (a.trans c).trans k₃

end ArtinAllFields.EF.Rat.CompressionRigidity
