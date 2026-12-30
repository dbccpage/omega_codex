import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.FiniteExtensionForm
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.AutomorphismRestriction
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]

theorem gk_apply_algebraMap_padic {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) (a : ℚ_[l]) :
    σ (algebraMap ℚ_[l] ℂ_[l] a) = algebraMap ℚ_[l] ℂ_[l] a := hσ.2 _ (k.1.algebraMap_mem a)

theorem exists_embedding_eq_galois_apply (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) (c : Ω) :
    ∃ c', b.j c' = σ (b.j c) := by
  obtain ⟨p, hp0, hp⟩ := (b.ok.2.2.2 (b.j c)).1 ⟨c, rfl⟩
  let f : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l] := { σ.toRingHom with commutes' := gk_apply_algebraMap_padic hσ }
  have h2 := Polynomial.aeval_algHom_apply f (b.j c) p
  rw [hp, map_zero] at h2
  exact (b.ok.2.2.2 _).2 ⟨p, hp0, h2⟩

def GaloisRestrictFun (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) (c : Ω) : Ω :=
  Classical.choose (exists_embedding_eq_galois_apply b hσ c)

theorem embedding_galoisRestrictFun (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) (c : Ω) :
    b.j (GaloisRestrictFun b hσ c) = σ (b.j c) := Classical.choose_spec (exists_embedding_eq_galois_apply b hσ c)

def GaloisRestrictHom₂ (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) : Ω →+* Ω where
  toFun := GaloisRestrictFun b hσ
  map_one' := b.j.injective (by rw [embedding_galoisRestrictFun, map_one, map_one])
  map_mul' x y := b.j.injective (by rw [embedding_galoisRestrictFun, map_mul, map_mul, map_mul, embedding_galoisRestrictFun, embedding_galoisRestrictFun])
  map_zero' := b.j.injective (by rw [embedding_galoisRestrictFun, map_zero, map_zero])
  map_add' x y := b.j.injective (by rw [embedding_galoisRestrictFun, map_add, map_add, map_add, embedding_galoisRestrictFun, embedding_galoisRestrictFun])

theorem embedding_galoisRestrictHom (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) (c : Ω) :
    b.j (GaloisRestrictHom₂ b hσ c) = σ (b.j c) := embedding_galoisRestrictFun b hσ c

def GaloisRestrictEquiv (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) : Ω ≃+* Ω :=
  RingEquiv.ofBijective (GaloisRestrictHom₂ b hσ) ⟨(GaloisRestrictHom₂ b hσ).injective, fun c =>
    ⟨GaloisRestrictHom₂ b (fixesBase_inv hσ) c, b.j.injective (by
      rw [embedding_galoisRestrictHom, embedding_galoisRestrictHom, ← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply])⟩⟩

theorem embedding_galoisRestrictEquiv (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) (c : Ω) :
    b.j (GaloisRestrictEquiv b hσ c) = σ (b.j c) := embedding_galoisRestrictFun b hσ c

theorem galoisRestrictEquiv_mul (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {σ σ' : Au l} (hσ : IsIsometryFixingField k σ) (hσ' : IsIsometryFixingField k σ') :
    (GaloisRestrictEquiv b (fixesBase_mul hσ hσ') : Ω →+* Ω) = (GaloisRestrictEquiv b hσ : Ω →+* Ω).comp (GaloisRestrictEquiv b hσ') := by
  ext c
  apply b.j.injective
  simp only [RingEquiv.coe_toRingHom, RingHom.coe_comp, Function.comp_apply]
  rw [embedding_galoisRestrictEquiv, embedding_galoisRestrictEquiv, embedding_galoisRestrictEquiv, RingAut.mul_apply]

theorem isAlgClosed_of_Bs (b : ConstantFieldWithResidueMap l Ω κ) : IsAlgClosed Ω := by
  have e : Ω ≃+* algebraicClosure ℚ_[l] ℂ_[l] := RingEquiv.ofBijective
    (b.j.codRestrict (algebraicClosure ℚ_[l] ℂ_[l]).toSubfield (fun c => by
      show b.j c ∈ algebraicClosure ℚ_[l] ℂ_[l]
      exact mem_algebraicClosure_iff.2 ((b.ok.2.2.2 _).1 ⟨c, rfl⟩)))
    ⟨fun x y h => b.j.injective (congrArg Subtype.val h), fun ⟨z, hz⟩ => by
      obtain ⟨c, hc⟩ := (b.ok.2.2.2 z).2 (mem_algebraicClosure_iff.1 hz)
      exact ⟨c, Subtype.ext hc⟩⟩
  have : IsAlgClosed (algebraicClosure ℚ_[l] ℂ_[l]) := IsAlgClosure.isAlgClosed ℚ_[l]
  exact IsAlgClosed.of_ringEquiv _ _ e.symm

theorem mem_range_embedding_of_mem_finite_ext (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (c : ℂ_[l]) (hc : c ∈ k.1) : c ∈ b.j.range := by
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  have h : IsAlgebraic ℚ_[l] (⟨c, hc⟩ : k.1) := Algebra.IsAlgebraic.isAlgebraic _
  exact (b.ok.2.2.2 c).2 (IntermediateField.isAlgebraic_iff.1 h)
end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

abbrev GeneratorEval (s : Set F) : MvPolynomial s Ω →ₐ[Ω] F := MvPolynomial.aeval ((↑) : s → F)

theorem isFractionRing_range_generatorEval (s : Set F) (hs : IntermediateField.adjoin Ω s = ⊤) :
    IsFractionRing (GeneratorEval (Ω := Ω) s).range F := by
  have : FaithfulSMul (GeneratorEval (Ω := Ω) s).range F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (R := (GeneratorEval (Ω := Ω) s).range) (K := F) fun z => ?_
  have hz : z ∈ IntermediateField.adjoin Ω s := hs ▸ IntermediateField.mem_top
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [Algebra.adjoin_eq_range] at hr ht
  exact ⟨⟨r, hr⟩, ⟨t, ht⟩, rfl⟩

theorem exists_eq_generatorEval_div (s : Set F) [IsFractionRing (GeneratorEval (Ω := Ω) s).range F] (z : F) :
    ∃ p q, z = GeneratorEval (Ω := Ω) s p / GeneratorEval (Ω := Ω) s q := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, -, rfl⟩ := IsFractionRing.div_surjective (GeneratorEval (Ω := Ω) s).range z
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hx
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 hy
  exact ⟨p, q, rfl⟩

theorem map_galoisRestrictEquiv_eq_of_coeff_fixed (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) {ι : Type} (p : MvPolynomial ι Ω)
    (h : ∀ m, σ (b.j (p.coeff m)) = b.j (p.coeff m)) : MvPolynomial.map (GaloisRestrictEquiv b hσ : Ω →+* Ω) p = p := by
  ext m
  rw [CompatibilityTheory.MvPolynomial.coeff_map]
  exact b.j.injective (by rw [RingEquiv.coe_toRingHom, embedding_galoisRestrictEquiv, h m])

def CoeffImageFinset (b : ConstantFieldWithResidueMap l Ω κ) {ι : Type} (S : Finset (MvPolynomial ι Ω)) : Finset ℂ_[l] :=
  S.biUnion fun p => p.support.image fun m => b.j (p.coeff m)

def CoeffDefinitionField (b : ConstantFieldWithResidueMap l Ω κ) {ι : Type} (S : Finset (MvPolynomial ι Ω)) : FinitePadicSubfield l :=
  ⟨IntermediateField.adjoin ℚ_[l] (CoeffImageFinset b S : Set ℂ_[l]),
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      obtain ⟨p, -, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
      exact ((b.ok.2.2.2 _).1 ⟨_, rfl⟩).isIntegral⟩

theorem map_eq_self_of_fix_coeffDefinitionField (b : ConstantFieldWithResidueMap l Ω κ) {ι : Type} (S : Finset (MvPolynomial ι Ω)) {k : FinitePadicSubfield l} {σ : Au l}
    (hσ : IsIsometryFixingField k σ) (hfix : ∀ a ∈ (CoeffDefinitionField b S).1, σ a = a) (p : MvPolynomial ι Ω) (hp : p ∈ S) :
    MvPolynomial.map (GaloisRestrictEquiv b hσ : Ω →+* Ω) p = p := by
  refine map_galoisRestrictEquiv_eq_of_coeff_fixed b hσ p fun m => ?_
  by_cases hm : p.coeff m = 0
  · rw [hm, map_zero, map_zero]
  · apply hfix; apply IntermediateField.subset_adjoin
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨m, MvPolynomial.mem_support_iff.2 hm, rfl⟩⟩)

theorem ker_generatorEval_galois_stable (b : ConstantFieldWithResidueMap l Ω κ) (s : Set F) (S : Finset (MvPolynomial s Ω))
    (hS : Ideal.span (S : Set (MvPolynomial s Ω)) = RingHom.ker (GeneratorEval (Ω := Ω) s))
    {σ : Au l} (hσ : IsIsometryFixingField (CoeffDefinitionField b S) σ) :
    RingHom.ker (GeneratorEval (Ω := Ω) s) =
      Ideal.map (MvPolynomial.mapEquiv s (GaloisRestrictEquiv b hσ)) (RingHom.ker (GeneratorEval (Ω := Ω) s)) := by
  rw [← hS, Ideal.map_span]
  congr 1
  ext x
  constructor
  · intro hx; exact ⟨x, hx, by rw [MvPolynomial.mapEquiv_apply, map_eq_self_of_fix_coeffDefinitionField b S hσ hσ.2 x hx]⟩
  · rintro ⟨y, hy, rfl⟩; rw [MvPolynomial.mapEquiv_apply, map_eq_self_of_fix_coeffDefinitionField b S hσ hσ.2 y hy]; exact hy

def GeneratorQuotientEquivRange (s : Set F) :
    (MvPolynomial s Ω ⧸ RingHom.ker (GeneratorEval (Ω := Ω) s)) ≃+* (GeneratorEval (Ω := Ω) s).range :=
  (Ideal.quotientKerEquivRange (GeneratorEval (Ω := Ω) s)).toRingEquiv

theorem generatorQuotientEquivRange_mk (s : Set F) (p : MvPolynomial s Ω) :
    GeneratorQuotientEquivRange s (Ideal.Quotient.mk _ p) = (GeneratorEval (Ω := Ω) s).rangeRestrict p := rfl

def GeneratorRangeGaloisEquiv (b : ConstantFieldWithResidueMap l Ω κ) (s : Set F) (S : Finset (MvPolynomial s Ω))
    (hS : Ideal.span (S : Set (MvPolynomial s Ω)) = RingHom.ker (GeneratorEval (Ω := Ω) s))
    {σ : Au l} (hσ : IsIsometryFixingField (CoeffDefinitionField b S) σ) : (GeneratorEval (Ω := Ω) s).range ≃+* (GeneratorEval (Ω := Ω) s).range :=
  ((GeneratorQuotientEquivRange s).symm.trans (Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv s (GaloisRestrictEquiv b hσ))
    (ker_generatorEval_galois_stable b s S hS hσ))).trans (GeneratorQuotientEquivRange s)

theorem generatorRangeGaloisEquiv_eval (b : ConstantFieldWithResidueMap l Ω κ) (s : Set F) (S : Finset (MvPolynomial s Ω))
    (hS : Ideal.span (S : Set (MvPolynomial s Ω)) = RingHom.ker (GeneratorEval (Ω := Ω) s))
    {σ : Au l} (hσ : IsIsometryFixingField (CoeffDefinitionField b S) σ) (p : MvPolynomial s Ω) :
    GeneratorRangeGaloisEquiv b s S hS hσ ((GeneratorEval (Ω := Ω) s).rangeRestrict p) =
      (GeneratorEval (Ω := Ω) s).rangeRestrict (MvPolynomial.map (GaloisRestrictEquiv b hσ : Ω →+* Ω) p) := by
  rw [← generatorQuotientEquivRange_mk, ← generatorQuotientEquivRange_mk]
  simp only [GeneratorRangeGaloisEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rfl

def FunctionFieldGaloisEquiv (b : ConstantFieldWithResidueMap l Ω κ) (s : Set F) [IsFractionRing (GeneratorEval (Ω := Ω) s).range F]
    (S : Finset (MvPolynomial s Ω))
    (hS : Ideal.span (S : Set (MvPolynomial s Ω)) = RingHom.ker (GeneratorEval (Ω := Ω) s))
    {σ : Au l} (hσ : IsIsometryFixingField (CoeffDefinitionField b S) σ) : F ≃+* F :=
  IsFractionRing.ringEquivOfRingEquiv (GeneratorRangeGaloisEquiv b s S hS hσ)

theorem functionFieldGaloisEquiv_eval (b : ConstantFieldWithResidueMap l Ω κ) (s : Set F) [IsFractionRing (GeneratorEval (Ω := Ω) s).range F]
    (S : Finset (MvPolynomial s Ω))
    (hS : Ideal.span (S : Set (MvPolynomial s Ω)) = RingHom.ker (GeneratorEval (Ω := Ω) s))
    {σ : Au l} (hσ : IsIsometryFixingField (CoeffDefinitionField b S) σ) (p : MvPolynomial s Ω) :
    FunctionFieldGaloisEquiv b s S hS hσ (GeneratorEval (Ω := Ω) s p) =
      GeneratorEval (Ω := Ω) s (MvPolynomial.map (GaloisRestrictEquiv b hσ : Ω →+* Ω) p) := by
  have h1 : ∀ q, GeneratorEval (Ω := Ω) s q =
      algebraMap (GeneratorEval (Ω := Ω) s).range F ((GeneratorEval (Ω := Ω) s).rangeRestrict q) := fun q => rfl
  rw [h1, h1, FunctionFieldGaloisEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap, generatorRangeGaloisEquiv_eval]
end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
variable (b : ConstantFieldWithResidueMap l Ω κ) (s : Set F) [IsFractionRing (GeneratorEval (Ω := Ω) s).range F]
  (S : Finset (MvPolynomial s Ω))
  (hS : Ideal.span (S : Set (MvPolynomial s Ω)) = RingHom.ker (GeneratorEval (Ω := Ω) s))

theorem functionFieldGaloisEquiv_algebraMap {σ : Au l} (hσ : IsIsometryFixingField (CoeffDefinitionField b S) σ) (c : Ω) :
    FunctionFieldGaloisEquiv b s S hS hσ (algebraMap Ω F c) = algebraMap Ω F (GaloisRestrictEquiv b hσ c) := by
  rw [← MvPolynomial.aeval_C ((↑) : s → F) c, functionFieldGaloisEquiv_eval, MvPolynomial.map_C, MvPolynomial.aeval_C]
  rfl

theorem functionFieldGaloisEquiv_div {σ : Au l} (hσ : IsIsometryFixingField (CoeffDefinitionField b S) σ) (p q : MvPolynomial s Ω) :
    FunctionFieldGaloisEquiv b s S hS hσ (GeneratorEval (Ω := Ω) s p / GeneratorEval (Ω := Ω) s q) =
      GeneratorEval (Ω := Ω) s (MvPolynomial.map (GaloisRestrictEquiv b hσ : Ω →+* Ω) p) /
        GeneratorEval (Ω := Ω) s (MvPolynomial.map (GaloisRestrictEquiv b hσ : Ω →+* Ω) q) := by
  rw [map_div₀, functionFieldGaloisEquiv_eval, functionFieldGaloisEquiv_eval]

def FunctionFieldGaloisAction (σ : Au l) : ConstantPreservingAut₃ Ω F :=
  if hσ : IsIsometryFixingField (CoeffDefinitionField b S) σ then
    ⟨FunctionFieldGaloisEquiv b s S hS hσ, fun c => ⟨GaloisRestrictEquiv b hσ c, functionFieldGaloisEquiv_algebraMap b s S hS hσ c⟩,
      fun c => ⟨(GaloisRestrictEquiv b hσ).symm c, (FunctionFieldGaloisEquiv b s S hS hσ).symm_apply_eq.2
        (by rw [functionFieldGaloisEquiv_algebraMap, RingEquiv.apply_symm_apply])⟩⟩
  else ⟨RingEquiv.refl F, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

theorem functionFieldGaloisAction_of_gk {σ : Au l} (hσ : IsIsometryFixingField (CoeffDefinitionField b S) σ) :
    (FunctionFieldGaloisAction b s S hS σ).σ = FunctionFieldGaloisEquiv b s S hS hσ := by
  unfold FunctionFieldGaloisAction; rw [dif_pos hσ]

theorem ac_functionFieldGaloisAction (hF : IsFunField Ω F) : ArtinSchreierPicard.Ac b.j (CoeffDefinitionField b S) (FunctionFieldGaloisAction b s S hS) where
  ff := ⟨isAlgClosed_of_Bs b, hF, mem_range_embedding_of_mem_finite_ext b _⟩
  mul σ σ' hσ hσ' := by
    rw [functionFieldGaloisAction_of_gk b s S hS hσ, functionFieldGaloisAction_of_gk b s S hS hσ',
      functionFieldGaloisAction_of_gk b s S hS (fixesBase_mul hσ hσ')]
    ext z
    obtain ⟨p, q, rfl⟩ := exists_eq_generatorEval_div (Ω := Ω) s z
    rw [RingAut.mul_apply, functionFieldGaloisEquiv_div, functionFieldGaloisEquiv_div, functionFieldGaloisEquiv_div, MvPolynomial.map_map,
      MvPolynomial.map_map, galoisRestrictEquiv_mul]
  cst σ hσ c := ⟨GaloisRestrictEquiv b hσ c, by rw [functionFieldGaloisAction_of_gk b s S hS hσ, functionFieldGaloisEquiv_algebraMap], embedding_galoisRestrictEquiv b hσ c⟩
  smooth₅ z := by
    obtain ⟨p, q, rfl⟩ := exists_eq_generatorEval_div (Ω := Ω) s z
    have h0 := (CoeffDefinitionField b S).2
    have h1 := (CoeffDefinitionField b ({p, q} : Finset (MvPolynomial s Ω))).2
    refine ⟨⟨(CoeffDefinitionField b S).1 ⊔ (CoeffDefinitionField b ({p, q} : Finset (MvPolynomial s Ω))).1, inferInstance⟩,
      fun σ hσ => ?_⟩
    have hσ0 : IsIsometryFixingField (CoeffDefinitionField b S) σ := ⟨hσ.1, fun a ha => hσ.2 a (le_sup_left (a := (CoeffDefinitionField b S).1) ha)⟩
    have hf : ∀ a ∈ (CoeffDefinitionField b ({p, q} : Finset (MvPolynomial s Ω))).1, σ a = a :=
      fun a ha => hσ.2 a (le_sup_right (b := (CoeffDefinitionField b ({p, q} : Finset (MvPolynomial s Ω))).1) ha)
    beta_reduce
    rw [functionFieldGaloisAction_of_gk b s S hS hσ0, functionFieldGaloisEquiv_div,
      map_eq_self_of_fix_coeffDefinitionField b _ hσ0 hf p (by simp), map_eq_self_of_fix_coeffDefinitionField b _ hσ0 hf q (by simp)]
end

theorem finite_extension_form_holds : A0 := by
  intro l _ Ω κ F _ _ _ _ b hF
  obtain ⟨s, hs⟩ := hF.1
  have := isFractionRing_range_generatorEval (Ω := Ω) (s : Set F) hs
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (RingHom.ker (GeneratorEval (Ω := Ω) (s : Set F)))
  exact ⟨CoeffDefinitionField b S, FunctionFieldGaloisAction b (s : Set F) S hS, ac_functionFieldGaloisAction b (s : Set F) S hS hF⟩
end PadicSections.G.LocalCurveModels
