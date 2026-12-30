import Gln.AnabelianGeometry.ReciprocityLaw.Complements.GenusForms
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelIntegral

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Genus
open CategoryTheory AlgebraicGeometry SectionsAndComplements.SchemesToFields SectionsAndComplements.FunctionField₂ TensorProduct
open KaehlerDifferential (D tensorKaehlerEquivBase)

variable {k : Type} [Field k]

variable (k) in
theorem isDedekindDomain_of_isStandardSmooth (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k A] : IsDedekindDomain A := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 k A
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin 1) k) A := hg
  let e := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  have := IsPrincipalIdealRing.of_surjective e e.surjective
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.2
    ⟨Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin 1) k) A, fun P hP _ => ?_⟩
  have := (atPrime_of_etale (A := MvPolynomial (Fin 1) k) P).2
  exact { not_a_field' := fun h => IsLocalization.AtPrime.not_isField _ hP (Localization.AtPrime P) <|
    IsLocalRing.isField_iff_maximalIdeal_eq.2 h }

variable {κ : Type} [Field κ] [Algebra k κ]

theorem baseChange_iInf {V : Type} {ι : Sort*} [AddCommGroup V] [Module k V] (W : ι → Submodule k V) :
    (⨅ i, W i).baseChange κ = ⨅ i, (W i).baseChange κ := by
  classical
  let e := equivFinsuppOfBasisLeft (N := V) (Module.Basis.ofVectorSpace k κ)
  have key (W : Submodule k V) (x) : x ∈ W.baseChange κ ↔ ∀ j, e x j ∈ W := by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨x, rfl⟩ j
      induction x with
      | tmul c w => simpa [e] using W.smul_mem _ w.2
      | add x y hx hy => simpa using add_mem hx hy
    · rw [← e.symm_apply_apply x, equivFinsuppOfBasisLeft_symm_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.tmul_mem_baseChange_of_mem _ (h j)
  ext x
  simp only [key, Submodule.mem_iInf]
  exact forall_comm

variable {F Φ : Type} [Field F] [Field Φ] [Algebra k F] [Algebra k Φ] [Algebra κ Φ] [Algebra F Φ]
  [IsScalarTower k κ Φ] [IsScalarTower k F Φ]

theorem isPushout_of_adjoin [CharZero k] [Algebra.IsAlgebraic k κ] (hF : algebraicClosure k F = ⊥)
    (h : IntermediateField.adjoin κ (Set.range (algebraMap F Φ)) = ⊤) : Algebra.IsPushout k κ F Φ := by
  have := Schemes.Model.isDomain_tensorProduct hF κ
  let := (isField_of_isIntegral_of_isField' (S := F ⊗[k] κ) (Field.toIsField F)).toField
  let f : F ⊗[k] κ →ₐ[F] Φ :=
    Algebra.TensorProduct.lift (Algebra.ofId F Φ) (IsScalarTower.toAlgHom k κ Φ) fun _ _ => .all _ _
  have hf : Function.Surjective f := fun z =>
    IntermediateField.adjoin_le_subfield κ _ (K := f.toRingHom.fieldRange)
      (by rintro _ ⟨c, rfl⟩; exact ⟨1 ⊗ₜ c, by simp [f]⟩)
      (by rintro _ ⟨a, rfl⟩; exact ⟨a ⊗ₜ 1, by simp [f]⟩) (h.ge (IntermediateField.mem_top (x := z)))
  exact .symm ⟨.of_equiv (.ofBijective f.toLinearMap ⟨f.toRingHom.injective, hf⟩)
    fun c => show f (1 ⊗ₜ c) = _ by simp [f]⟩

variable (k) in
def regularAt (v : ValuationSubring F) : Submodule k Ω[F⁄k] :=
  .span k {ω | ∃ a ∈ v, ∃ b ∈ v, ω = a • D k F b}

theorem regular_eq : regular k F = ⨅ (v : ValuationSubring F) (_ : IsPlace k v), regularAt k v := rfl

theorem map_mem_regularAt {A : Type} [CommRing A] [Algebra k A] [Algebra A F] [IsScalarTower k A F]
    {v : ValuationSubring F} (hv : ∀ a, algebraMap A F a ∈ v) (ω : Ω[A⁄k]) :
    KaehlerDifferential.map k k A F ω ∈ regularAt k v := by
  induction ω using kaehler_induction with
  | h0 => simp
  | hadd x y hx hy => simpa using add_mem hx hy
  | hD a b => exact Submodule.subset_span ⟨_, hv a, _, hv b, by simp⟩

theorem map_mem_regular {ω : Ω[F⁄k]} (hω : ω ∈ regular k F) :
    KaehlerDifferential.map k κ F Φ ω ∈ regular κ Φ := by
  simp only [regular_eq, Submodule.mem_iInf] at hω ⊢
  intro w hw
  have h : ω ∈ regularAt k (w.comap (algebraMap F Φ)) := by
    by_cases h : w.comap (algebraMap F Φ) = ⊤
    · obtain ⟨ω, rfl⟩ := KaehlerDifferential.map_surjective k k F ω
      exact map_mem_regularAt (fun _ => h ▸ trivial) ω
    · refine hω _ ⟨h, fun c => ?_⟩
      simpa only [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] using
        hw.mem (algebraMap k κ c)
  refine (Submodule.span_le (p := ((regularAt κ w).restrictScalars k).comap
    ((KaehlerDifferential.map k κ F Φ).restrictScalars k))).2 ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Submodule.subset_span ⟨algebraMap F Φ a, ha, algebraMap F Φ b, hb, by simp⟩

variable [Algebra.IsPushout k κ F Φ]

theorem regular_le_baseChange (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra A F]
    [IsScalarTower k A F] [IsFractionRing A F] [Algebra.IsStandardSmoothOfRelativeDimension 1 k A]
    {v : ValuationSubring F} (hv : ∀ a, algebraMap A F a ∈ v) :
    regular κ Φ ≤ ((regularAt k v).baseChange κ).map (tensorKaehlerEquivBase k κ F Φ).toLinearMap := by
  let f : κ ⊗[k] A →ₐ[κ] Φ := (Algebra.IsPushout.equiv k κ F Φ).toAlgHom.comp
    (Algebra.TensorProduct.map (.id κ κ) (IsScalarTower.toAlgHom k A F))
  have hf : Function.Injective f := (Algebra.IsPushout.equiv k κ F Φ).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := κ)
      (IsScalarTower.toAlgHom k A F).toLinearMap (IsFractionRing.injective A F))
  let := f.toAlgebra
  have := IsScalarTower.of_algHom f
  have htmul (c : κ) (a : A) :
      algebraMap (κ ⊗[k] A) Φ (c ⊗ₜ a) = c • algebraMap F Φ (algebraMap A F a) :=
    (Algebra.IsPushout.equiv_tmul k κ F Φ c _).trans (Algebra.smul_def _ _).symm
  have : IsDomain (κ ⊗[k] A) := hf.isDomain f
  have := isDedekindDomain_of_isStandardSmooth κ (κ ⊗[k] A)
  have : FaithfulSMul (κ ⊗[k] A) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hf
  have : IsFractionRing (κ ⊗[k] A) Φ := .of_field _ _ fun z => by
    suffices z ∈ Subfield.closure ((algebraMap (κ ⊗[k] A) Φ).range : Set Φ) by
      rw [Subfield.mem_closure_iff, Subring.closure_eq] at this
      obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩ := this
      exact ⟨x, y, h.symm⟩
    obtain ⟨z, rfl⟩ := (Algebra.IsPushout.equiv k κ F Φ).surjective z
    induction z with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul c z =>
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
      rw [Algebra.IsPushout.equiv_tmul, map_div₀, ← mul_div_assoc, ← Algebra.smul_def]
      exact div_mem (Subfield.subset_closure ⟨_, htmul c a⟩)
        (Subfield.subset_closure ⟨_, (htmul 1 b).trans (one_smul _ _)⟩)
  intro ω hω
  obtain ⟨ω, rfl⟩ := mem_range_of_regular (κ ⊗[k] A) hω
  clear hω
  induction ω using kaehler_induction with
  | h0 => rw [map_zero]; exact zero_mem _
  | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
  | hD x y =>
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul Φ x]
    induction x with
    | add _ _ h h' => rw [map_add, add_smul]; exact add_mem h h'
    | tmul c a =>
      induction y with
      | add _ _ h h' => rw [map_add, map_add, smul_add]; exact add_mem h h'
      | tmul d b =>
        refine ⟨_, Submodule.tmul_mem_baseChange_of_mem (c * d)
          (Submodule.subset_span ⟨_, hv a, _, hv b, rfl⟩), ?_⟩
        rw [LinearEquiv.coe_coe, KaehlerDifferential.tensorKaehlerEquivBase_tmul, map_smul,
          KaehlerDifferential.map_D, htmul, htmul, Derivation.map_smul, smul_assoc, smul_comm _ d,
          mul_smul, algebraMap_smul Φ]

variable {X : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
  (G : Generic X F)
include G

theorem regular_eq_baseChange :
    regular κ Φ = ((regular k F).baseChange κ).map (tensorKaehlerEquivBase k κ F Φ).toLinearMap := by
  refine le_antisymm ?_ ?_
  · simp only [regular_eq (F := F), baseChange_iInf, Submodule.map_equiv_eq_comap_symm,
      Submodule.comap_iInf, le_iInf_iff]
    intro v hv
    obtain ⟨c, hc⟩ := (existsUnique_centre G.overK v hv.mem).exists
    obtain ⟨V, -, U, hU, hx, e, hs⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := X.hom)
        (c (IsLocalRing.closedPoint v))
    obtain rfl : V = ⊤ := top_unique fun y _ => by
      have : X.hom (c (IsLocalRing.closedPoint v)) ∈ V := e hx
      rwa [Subsingleton.elim y (X.hom _)]
    have hne : (U : Set X.left).Nonempty := ⟨_, hx⟩
    have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (SectionsAndComplements.Fn X U) :=
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_left_isIso
        (Scheme.ΓSpecIso (.of k)).inv _).2 hs
    let := (evK G.overK hU (G.top_le hne)).toAlgebra
    have := IsScalarTower.of_algHom (evK G.overK hU (G.top_le hne))
    have := G.dedekind hU hne
    have := G.frac hU hne
    rw [← Submodule.map_equiv_eq_comap_symm]
    refine regular_le_baseChange (SectionsAndComplements.Fn X U) fun a => ?_
    have h : algebraMap _ F a = (ev c U (top_le_of_closedPoint c hx) a : F) :=
      congr($(ev_comp v.subtype hc hU (top_le_of_closedPoint c hx) (G.top_le hne)) a)
    exact h ▸ Subtype.prop _
  · rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨ω, hω, rfl⟩
    simpa using map_mem_regular (κ := κ) (Φ := Φ) hω

variable (κ Φ) in
theorem genus_eq_baseChange : SectionsAndComplements.genus X = genus κ Φ := by
  rw [genus_eq_functionField G, genus, genus, regular_eq_baseChange (κ := κ) (Φ := Φ) G,
    LinearEquiv.rank_map_eq, ← (Submodule.toBaseChange.toLinearEquiv κ _).rank_eq,
    Module.rank_baseChange, Cardinal.lift_id]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Genus
