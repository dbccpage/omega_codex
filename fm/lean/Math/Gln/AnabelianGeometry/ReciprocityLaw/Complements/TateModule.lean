import Gln.AnabelianGeometry.ReciprocityLaw.Complements.JacobianStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.ConstantExtension
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.TateBasis
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Torsion
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Homology
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.FieldOfCurve
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelIntegral
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory AlgebraicGeometry MonObj Matrix Jacobians ProPGrothendieck.FW
open AbelianCuspForms (AbelianVariety Tate)

namespace JacobianTate
variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {J J' : AbelianVariety K}

theorem exists_iso {C : SmoothCurve K} (h : C.HasJacobian J) (h' : C.HasJacobian J') :
    ∃ e : J.X ≅ J'.X, IsMonHom e.hom := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  obtain ⟨f, _, hf⟩ := (h J' δ' hδ').exists
  obtain ⟨g, _, hg⟩ := (h' J δ hδ).exists
  exact ⟨⟨f, g,
    (h J δ hδ).unique ⟨inferInstance, by simp [← Category.assoc, hf, hg]⟩ ⟨inferInstance, by simp⟩,
    (h' J' δ' hδ').unique ⟨inferInstance, by simp [← Category.assoc, hf, hg]⟩ ⟨inferInstance, by simp⟩⟩, ‹_›⟩

def transport (T : Tate ℓ J) (e : J.X ≅ J'.X) [IsMonHom e.hom] : Tate ℓ J' where
  N := T.N
  ρ := T.ρ
  p := (IsMonHom.monoidHom e.hom _).comp T.p
  ker x := (map_eq_one_iff (IsMonHom.monoidHom e.hom _) fun _ _ => (cancel_mono e.hom).1).trans
    (T.ker x)
  range y := by
    refine (exists_congr fun _ => e.eq_comp_inv.symm).trans
      ((T.range (y ≫ e.inv)).trans (exists_congr fun m => ?_))
    rw [← MonObj.pow_comp, e.comp_inv_eq, MonObj.one_comp]
  gal σ x := (T.gal σ x =≫ e.hom.left).trans (Category.assoc _ _ _)

section classes
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra K k] [Algebra k F] [Algebra K F]
  [IsScalarTower K k F] {α : Point J F} {a : Pl k F → Point J k}

theorem pushForward_of_sumsTo (h : IsJacobian J α a) (hF : Fn k F) {g : k ≃ₐ[K] k} {s : F ≃ₐ[K] F}
    (hs : ∀ c, s (algebraMap k F c) = algebraMap k F (g c)) {c : Point J k}
    (hα : mapPoint J s.toAlgHom α = α * mapPoint J (IsScalarTower.toAlgHom K k F) c)
    {x x' : To k F} {y : Point J k} (hx : SumsTo J a x y)
    (hx' : SumsTo J a x' (mapPoint J g.toAlgHom y)) : Ph s.toRingEquiv.symm.toRingHom x x' := by
  have ha (V : Pl k F) : mapPoint J g.toAlgHom (a V) = a (conjugatePlace hs V) * c := by
    obtain ⟨v, hv⟩ := exists_valueHom J hF (conjugatePlace hs V)
    rw [← (hv _ _).1 (h.value _), ← (hv _ _).1 (hasValue_const J hF _ c), ← map_mul, ← hα, eq_comm,
      ← hv]
    refine (h.value V).map hF hs (SetLike.ext fun z => ?_)
    change _ ↔ s.symm (s z) ∈ V.1
    rw [s.symm_apply_apply]
  obtain ⟨D, hD, rfl⟩ := hx
  have hdeg : (D.sum fun _ n => n) = 0 := by rw [← h.classDegree_mk, ← hD, h.classDegree_torsion]
  have hc : (D.prod fun _ n => c ^ n) = 1 :=
    (map_finsuppSum (zmultiplesHom _ (Additive.ofMul c)) D fun _ n => n).symm.trans
      (by rw [hdeg]; exact zpow_zero c)
  refine ⟨D, conjugatePlace hs, fun _ => rfl, hD, h.class_ext ?_ (Additive.toMul.injective ?_)⟩
  · rw [h.classDegree_mk, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl, hdeg,
      h.classDegree_torsion]
  · rw [(h.sumsTo_iff_classSum _ _).1 hx', h.classSum_mk, map_finsuppProd,
      Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) fun _ => _root_.zpow_add _]
    simp only [map_zpow, ha, mul_zpow, Finsupp.prod_mul, hc, _root_.mul_one]

end classes

section field
variable (D : FieldCurve K) (k : Type) [Field k] [Algebra K k] [IsAlgClosure K k]

open TensorProduct in
theorem exists_isPushout [CharZero K] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra k F) (_ : Algebra D.F F)
      (_ : IsScalarTower K k F) (_ : IsScalarTower K D.F F), Algebra.IsPushout K k D.F F :=
  have := Schemes.Model.isDomain_tensorProduct D.constants k
  ⟨D.F ⊗[K] k, (isField_of_isIntegral_of_isField' (Field.toIsField D.F)).toField,
    Algebra.TensorProduct.instAlgebra, Algebra.TensorProduct.rightAlgebra,
    Algebra.TensorProduct.leftAlgebra, _, _, TensorProduct.isPushout' (R := K) (S := D.F) (T := k)⟩

variable {k} (F : Type) [Field F] [Algebra K F] [Algebra k F] [Algebra D.F F] [IsScalarTower K k F]
  [IsScalarTower K D.F F] [Algebra.IsPushout K k D.F F]

theorem exists_isGeometricField (θ : k →ₐ[K] D.Ω) : ∃ i : F →ₐ[K] D.Ω,
    (∀ c, i (algebraMap k F c) = θ c) ∧ (∀ z, i (algebraMap D.F F z) = z) ∧
      Reduction.IsGeometricField D k i.toRingHom := by
  obtain ⟨i, hk, hF⟩ : ∃ i : F →ₐ[K] D.Ω,
      (∀ c, i (algebraMap k F c) = θ c) ∧ ∀ z, i (algebraMap D.F F z) = z :=
    ⟨Algebra.pushoutDesc F θ D.F.val fun _ _ => _root_.mul_comm _ _,
      Algebra.pushoutDesc_left _ _ _ _, Algebra.pushoutDesc_right _ _ _ _⟩
  have hθ := Reduction.Homology.range_eq_setOf_isAlgebraic θ
  refine ⟨i, hk, hF, (congrArg Set.range (funext hk)).trans hθ, ?_⟩
  have htop : Subfield.closure _ = ⊤ := congrArg IntermediateField.toSubfield
    (ConstantExtension.adjoin_image_eq_top k F (IntermediateField.adjoin_univ K D.F))
  rw [RingHom.fieldRange_eq_map, ← htop, RingHom.map_field_closure, ← hθ]
  congr 1
  ext z
  simp [Set.image_union, hk, hF, or_comm, -Set.image_univ]

end field

theorem exists_equiv_of_form {H : Type} [AddCommGroup H] [Module K H] {m n : ℕ}
    (b : Module.Basis (Fin n) K H) (e : (Fin m → K) ≃ₗ[K] H) {B : Matrix (Fin n) (Fin n) K}
    (hdet : B.det ≠ 0) : ∃ g : (Fin n → K) ≃ₗ[K] (Fin m → K),
      ∀ (A : GL (Fin n) K) (M : Matrix (Fin m) (Fin m) K) (c : K), A.valᵀ * B * A.val = c • B →
        (LinearMap.toMatrix b b (e.conj M.toLin'))ᵀ * A.val = c • 1 →
        ∀ x, g (A.val *ᵥ x) = M *ᵥ g x := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → K) ≃ₗ[K] (Fin m → K), ∀ x, b.equivFun (e (g x)) = B *ᵥ x :=
    ⟨B.toLinearEquiv' (B.invertibleOfIsUnitDet hdet.isUnit) ≪≫ₗ (e ≪≫ₗ b.equivFun).symm,
      fun x => (e ≪≫ₗ b.equivFun).apply_symm_apply (B *ᵥ x)⟩
  refine ⟨g, fun A M c hB hdual x => e.injective (b.equivFun.injective ?_)⟩
  apply_fun transpose at hdual
  rw [transpose_mul, transpose_transpose, transpose_smul, transpose_one] at hdual
  have hcomm : B * A.val = LinearMap.toMatrix b b (e.conj M.toLin') * B := by
    refine ((isUnit_transpose _).2 A.isUnit).mul_left_cancel ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, hdual, Matrix.smul_mul, Matrix.one_mul]
  rw [hg, mulVec_mulVec, hcomm, ← mulVec_mulVec, ← hg x, b.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]
  simp

variable [NumberField K]

theorem exists_jacobian (h : AbelJacobi) {C : SmoothCurve K} [IsProper C.X.hom] {D : FieldCurve K}
    (G : Schemes.GenericPoint C.X D) : ∃ J, C.HasJacobian J ∧ (Reduction.Kummer →
      ∀ (θ : AlgebraicClosure K →ₐ[K] D.Ω) (ℓ : ℕ) [Fact ℓ.Prime] (T : Tate ℓ J),
      ∃ e : (Fin T.N → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] Reduction.cohomology D ℓ,
        ∀ (σ : GaloisGroup K) (s : D.Ω ≃ₐ[D.F] D.Ω), (∀ y, θ (σ y) = s (θ y)) →
        ∀ v (x y : D.geometric), y.1 = s * x.1 * s⁻¹ → (e ((T.ρ σ).val *ᵥ v)).1 y =
          ((cyclotomicCharacter _ ℓ σ.toRingEquiv : ℤ_[ℓ]) : ℚ_[ℓ]) * (e v).1 x) := by
  classical
  obtain ⟨F, _, _, _, _, _, _, _⟩ := exists_isPushout D (AlgebraicClosure K)
  have := IntermediateField.essFiniteType_iff.2 D.fg
  obtain ⟨S, hS⟩ := IntermediateField.fg_top K D.F
  have hgen := ConstantExtension.adjoin_image_eq_top (AlgebraicClosure K) F hS
  rw [← Finset.coe_image] at hgen
  have hF : Fn (AlgebraicClosure K) F :=
    ⟨⟨_, hgen⟩, (ConstantExtension.trdeg_eq K _ D.F F).trans D.trdeg⟩
  obtain ⟨J, α, a, hC, hJ, hα⟩ := h K (AlgebraicClosure K) D.F F C (Over.homMk G.η G.comp_hom)
    G.isPreimmersion G.isDominant ⟨⟨S, hS⟩, D.trdeg⟩ hF
  refine ⟨J, hC, fun kummer θ ℓ _ T => ?_⟩
  obtain ⟨i, hik, hiF, hi⟩ := exists_isGeometricField D F θ
  obtain ⟨b, hb⟩ := exists_isTateBasis torsionOfJacobian hF hJ T .refl
  obtain ⟨e, he⟩ := kummer K _ F D _ ℓ T.N b hi hb.ker hb.range
  refine ⟨e, fun σ s hs => ?_⟩
  obtain ⟨t, htk, htF⟩ := ConstantExtension.exists_algEquiv D.F F σ
  obtain ⟨c, hc⟩ := hα σ t htk htF
  have hit : i.comp t.toAlgHom = (s.restrictScalars K).toAlgHom.comp i :=
    Algebra.IsPushout.algHom_ext (S := AlgebraicClosure K) (R' := D.F) F
      (AlgHom.ext fun z => by simpa [htF, hiF] using (s.commutes z).symm)
      (AlgHom.ext fun z => by simpa [htk, hik] using hs z)
  have : CharZero D.Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  rw [Weights.Embedding.cyclotomicCharacter_eq θ.toRingHom (σ := σ.toRingEquiv)
    (s := s.toRingEquiv) hs]
  refine he s t.toRingEquiv _ (AlgHom.congr_fun hit) fun v =>
    pushForward_of_sumsTo hJ hF htk hc ((hb.sumsTo v _).2 rfl) ?_
  have hσ : T.p (.ofAdd ((T.ρ σ).val *ᵥ v)) = mapPoint J σ.toAlgHom (T.p (.ofAdd v)) :=
    Over.OverMorphism.ext (T.gal σ v)
  have hsum := (hb.sumsTo ((T.ρ σ).val *ᵥ v) _).2 rfl
  rw [hσ] at hsum
  rw [TateBasis.mapPoint_mapPoint] at hsum ⊢
  exact hsum

end JacobianTate
open JacobianTate

theorem jacobianOfCurve_of_abelJacobi (h : AbelJacobi) : JacobianOfCurve := by
  intro L _ _ C _
  obtain ⟨D, ⟨G⟩⟩ := Schemes.fieldOfCurve L C.X C.isSmoothCurve
  exact (exists_jacobian h G).imp fun _ => And.left

theorem homologyIsTate_of_abelJacobi (h : AbelJacobi) (kummer : Reduction.Kummer)
    (weil : WeilPairingExists) : HomologyIsTate := by
  intro L _ _ C _ D J θ ℓ N _ ρ T G hJ hθ hρ
  obtain ⟨J', hJ', he⟩ := exists_jacobian h G
  obtain ⟨f, _⟩ := exists_iso hJ hJ'
  suffices ∀ T : Tate ℓ J', ∃ e : (Fin N → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin T.N → ℚ_[ℓ]),
      ∀ σ x, e ((ρ σ).val *ᵥ x) = (T.ρ σ).val *ᵥ e x from this (transport T f)
  intro T
  obtain ⟨e, he⟩ := he kummer ⟨θ, hθ⟩ ℓ T
  obtain ⟨B, hdet, hB⟩ := weil L D θ ℓ N ρ hθ hρ
  obtain ⟨b, hb⟩ := hρ
  obtain ⟨g, hg⟩ := exists_equiv_of_form b e hdet
  refine ⟨g, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := D.exists_lift ⟨θ, hθ⟩ σ
  refine hg (ρ σ) _ _ (hB σ) (Reduction.Homology.transpose_toMatrix_mul (hb s σ hs) fun u x y hy => ?_)
  simpa using he σ s hs (e.symm u) x y hy

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
