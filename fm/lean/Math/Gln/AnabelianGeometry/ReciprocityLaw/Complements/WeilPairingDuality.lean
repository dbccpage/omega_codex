import Gln.AnabelianGeometry.ReciprocityLaw.Complements.DualityForm
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Duality
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.HomologyField
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part24

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open Matrix Reduction Multiplicative

namespace Duality
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine FixesMaxProPUnramifiedExtension)

theorem eq_one_of_inertia {ℓ : ℕ} [Fact ℓ.Prime] (C : ProPGrothendieck.CuspidalExtension.FunctionFieldGaloisData) (l : C.H →* Multiplicative ℤ_[ℓ])
    (hc : Continuous l) (hl : ∀ (P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place C.k C.M) V δ, Ine P V δ → l δ = 1) {δ : C.H}
    (hδ : FixesMaxProPUnramifiedExtension ℓ (∅ : Finset (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place C.k C.M)) δ) : l δ = 1 := by
  refine toAdd_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  rw [map_zero]
  refine hδ ((PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp l).ker inferInstance
    (((ProPGrothendieck.MeasureValuedCocycles.isLocallyConstant_toZModPow₉ n).comp_continuous hc).isOpen_fiber 0) ?_ fun P V δ _ h => ?_
  · rw [Subgroup.index_ker]
    exact IsPGroup.iff_card.1 ((IsPGroup.of_card (n := n) (by simp)).to_subgroup _)
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hl P V δ h, map_one]

variable {k : Type} [Field k] [CharZero k] (D : FieldCurve k) (ℓ : ℕ) [Fact ℓ.Prime]

theorem normal_geometricField [Algebra D.F (GeometricFunctionField D.F)] [IsScalarTower D.F (GeometricFunctionField D.F) D.Ω] :
    Normal D.F (GeometricFunctionField D.F) := by
  let i := IsScalarTower.toAlgHom D.F (GeometricFunctionField D.F) D.Ω
  have : Normal D.F i.fieldRange := IntermediateField.normal_iff_forall_map_le'.2 fun s => by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨_, Homology.apply_mem_adjoin (κ := algebraicClosure k D.Ω) D s y.2⟩, rfl⟩
  exact .of_algEquiv (h := this) (AlgEquiv.ofInjectiveField i).symm

theorem nonempty_symplecticBasis_of {κ M : Type} [Field κ] [CharZero κ] [IsAlgClosed κ] [Field M]
    [Algebra κ M] [Algebra M D.Ω] [Algebra D.F M] [IsScalarTower D.F M D.Ω] [Normal D.F M]
    (hg : ∃ g, ProPGrothendieck.IsFunctionFieldOfGenus κ M g) (constants : ∀ (s : D.Ω ≃ₐ[D.F] D.Ω) (c : κ), ∃ c',
      s (algebraMap M D.Ω (algebraMap κ M c)) = algebraMap M D.Ω (algebraMap κ M c'))
    (places : ∀ V, V ∈ D.places ↔ ∃ P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M, V.comap (algebraMap M D.Ω) = P.1)
    (ψ : (D.Ω ≃ₐ[M] D.Ω) ≃* D.geometric) (hψ : Continuous ψ) (hψ' : Continuous ψ.symm)
    (hψx : ∀ δ z, (ψ δ).1 z = δ z)
    (inertia : ∀ {V}, V ∈ D.places → ∀ δ, (ψ δ).1 ∈ D.inertia V ↔ ∀ z, z ∈ V ↔ δ z ∈ V) :
    Nonempty (SymplecticBasis D ℓ) := by
  obtain ⟨_, _, _, _, -⟩ := hg
  have : IsAlgClosure M D.Ω := ⟨inferInstance, .tower_top (K := D.F) M⟩
  let C : ProPGrothendieck.CuspidalExtension.FunctionFieldGaloisData := { k := κ, M, Ω := D.Ω, L := D.F, kp := constants }
  obtain ⟨V, hV, hne⟩ := D.exists_place_notMem (Set.finite_singleton ⊤)
  obtain ⟨P, hP⟩ := (places V).1 hV
  obtain ⟨t, ht⟩ : ∃ t : D.F, algebraMap D.F D.Ω t ∉ V :=
    not_forall.1 fun h => hne (top_unique fun t _ => h t)
  obtain ⟨g, x, f, hdual, hunr, hspan, hsim⟩ := ProPGrothendieck.MotivicMarkedExtensions.mu_action_eq_cy_mul_mu_single (p := ℓ) C t P fun h => ht <| by
    rw [IsScalarTower.algebraMap_apply D.F M D.Ω]
    exact hP.ge h
  have hres (δ) : ProPGrothendieck.CuspidalExtension.geometricGaloisInclusion₃ C δ = (ψ δ).1 := AlgEquiv.ext fun z => (hψx δ z).symm
  have hf (i) : (fun y => ((f i (ψ.symm y)).toAdd : ℚ_[ℓ])) ∈ cohomology D ℓ := by
    refine ⟨continuous_subtype_val.comp ((f i).continuous.comp hψ'), fun y z => ?_,
      fun V hV y hy => ?_⟩
    · exact congrArg (fun u => (u.toAdd : ℤ_[ℓ]).1)
        (((f i).toMonoidHom.comp ψ.symm.toMonoidHom).map_mul y z)
    · obtain ⟨P, hP⟩ := (places V).1 hV
      exact congrArg (fun u => (u.toAdd : ℤ_[ℓ]).1)
        (hunr i P V (ψ.symm y) ⟨hP, (inertia hV _).1 (by simpa using hy)⟩)
  have hone (a b : Fin g ⊕ Fin g) : (1 : Matrix _ _ ℚ_[ℓ]) a b =
      ((Pi.single a 1 : _ → ℤ_[ℓ]) b : ℚ_[ℓ]) := by
    obtain rfl | hab := eq_or_ne a b
    · simp
    · simp [hab, hab.symm]
  refine ⟨g, fun i => ψ (x i), fun i => ⟨_, hf i⟩, Matrix.ext fun i j => ?_, fun l y => ?_,
    fun s => Matrix.ext fun i j => ?_⟩
  · simp only [of_apply, ψ.symm_apply_apply, hone, congrFun (hdual i) j]
  · have := isCompact_iff_compactSpace.1 D.isClosed_geometric.isCompact
    obtain ⟨d, m, hm, hl⟩ := DeRham.Duality.exists_integral ℓ (F := D.geometric) l.2.1 l.2.2.1
    obtain rfl | hd := eq_or_ne d 0
    · simp [hl]
    let μ : C.H →* Multiplicative ℤ_[ℓ] :=
      (MonoidHom.mk' (fun y => ofAdd (m y)) fun y z => hm.2 y trivial z trivial).comp ψ.toMonoidHom
    have hc : Continuous μ := (continuousOn_univ.1 hm.1).comp hψ
    have hμ (P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place C.k C.M) V δ (h : Ine P V δ) : μ δ = 1 := by
      have hV := (places V).2 ⟨P, h.1⟩
      change m (ψ δ) = 0
      simpa [hl, hd] using l.2.2.2 V hV (ψ δ) ((inertia hV δ).2 h.2)
    have h : m (ψ (ψ.symm y)) = ∑ i, m (ψ (x i)) * (f i (ψ.symm y)).toAdd := ProPGrothendieck.MotivicMarkedExtensions.continuous_and_injective_zC.2 <| by
      simp only [map_sum, map_mul]
      exact hspan ((ProPGrothendieck.zC ℓ).toAddMonoidHom.toMultiplicative.comp μ) (ProPGrothendieck.MotivicMarkedExtensions.continuous_and_injective_zC.1.comp hc)
        (fun δ hδ => by rw [MonoidHom.comp_apply, eq_one_of_inertia C μ hc hμ hδ, map_one]) _
    rw [ψ.apply_symm_apply] at h
    simp only [hl, h, PadicInt.coe_sum, PadicInt.coe_mul, Finset.mul_sum, mul_assoc]
  · obtain ⟨c, hc, hconj⟩ := ProPGrothendieck.CuspidalExtension.exists_conj_geometricGaloisInclusion (C := C) s
    have h (δ) : ψ.symm (MulAut.conjNormal s (ψ δ)) = c δ :=
      ψ.symm_apply_eq.2 (Subtype.ext (by rw [← hres, hconj, hres]; rfl))
    conv_rhs => rw [show J (Fin g) ℚ_[ℓ] = 1 * J (Fin g) ℚ_[ℓ] * 1ᵀ by simp]
    rw [Matrix.smul_apply, DeRham.Duality.mul_J_mul_transpose_apply,
      DeRham.Duality.mul_J_mul_transpose_apply, smul_neg, neg_inj]
    simp only [of_apply, h, hone, ← PadicInt.coe_mul, ← PadicInt.coe_sub, ← PadicInt.coe_sum,
      smul_eq_mul]
    exact congrArg Subtype.val (hsim s c hc hconj i j)

theorem nonempty_symplecticBasis : Nonempty (SymplecticBasis D ℓ) := by
  have : IsAlgClosed (algebraicClosure k D.Ω) := IsAlgClosure.isAlgClosed k
  obtain ⟨hg, -, -, hin, ψ, -, hψ, hψ', hψx, -⟩ :=
    ProPGrothendieck.geometricGroup_comparison 2 k D.Ω D.F D.cusps ⟨D.fg, D.trdeg, D.constants, D.algebraic, D.finite⟩
  let := (geometricFunctionFieldInclusion D.F).toAlgebra
  have : IsScalarTower D.F (GeometricFunctionField D.F) D.Ω := .of_algebraMap_eq' rfl
  have := normal_geometricField D
  refine nonempty_symplecticBasis_of D ℓ hg (fun s c => ?_) D.mem_places_iff_exists_geometric ψ hψ
    hψ' hψx fun {V} hV δ => (hin V hV (ψ δ)).symm.trans (forall_congr' fun z => ?_)
  · exact ⟨⟨s c, mem_algebraicClosure_iff.2
      ((mem_algebraicClosure_iff.1 c.2).algHom (s.restrictScalars k).toAlgHom)⟩, rfl⟩
  · exact iff_of_eq (congrArg (z ∈ V ↔ · ∈ V) (hψx δ z))

end Duality

theorem weilPairingExists : WeilPairingExists := by
  intro L _ _ D θ ℓ N _ ρ hθ ⟨b, hb⟩
  have : CharZero D.Ω := charZero_of_injective_algebraMap (algebraMap L D.Ω).injective
  obtain ⟨S⟩ := Duality.nonempty_symplecticBasis D ℓ
  obtain ⟨W, W', hW, h⟩ := S.exists_form b
  refine ⟨W', det_ne_zero_of_left_inverse hW, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := D.exists_lift ⟨θ, hθ⟩ σ
  rw [Weights.Embedding.cyclotomicCharacter_eq θ (σ := σ.toRingEquiv) (s := s.toRingEquiv) hs]
  exact DeRham.Duality.transpose_mul_inverse_mul _ hW (h s _ (hb s σ hs))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
