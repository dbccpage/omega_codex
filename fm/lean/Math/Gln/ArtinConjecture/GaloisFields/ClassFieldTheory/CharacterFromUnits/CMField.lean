import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.Statements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.TotallyRealComposite
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.LocalArtinMap
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CMFieldArtinMap
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine DecompositionGroupAt)
open ArtinGalois.Fam ArtinGalois.Data ArtinGaloisProofs.F10_two

theorem exists_cc (φ : Qb →+* ℂ) : ∃ c : AbsGaloisRat, ∀ z, φ (c z) = star (φ z) := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast φ q).symm
  refine ⟨(Complex.conjAe.toAlgHom.restrictScalars ℚ).restrictNormal' Qb, fun z => ?_⟩
  exact AlgHom.restrictNormal_commutes (Complex.conjAe.toAlgHom.restrictScalars ℚ) Qb z

section
variable {B : Base} {D : Datum B} (A : F0 D)

theorem cc_sq {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun z => φ.injective ?_
  show φ (c (c z)) = φ z
  rw [hφ, hφ, star_star]

theorem cc_M {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal A.M := by
  have hMt : c ∈ Gal A.Mt := (IntermediateField.mem_fixingSubgroup_iff _ _).2 (A.real c hc)
  obtain ⟨h1, h2, -⟩ := (A.hMt c).1 hMt
  exact (A.hM c).2 ⟨h1, h2⟩

theorem complexConj_mem_gal {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal D.F :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 (cc_F (D := D) hc)

theorem act (φ : Qb →+* ℂ) : ∀ x ∈ (D.kF ⊔ A.M : Fld), φ (A.c0 x) = star (φ x) := by
  intro x hx
  obtain ⟨c, hc⟩ := exists_cc φ
  have hcc : RegularReciprocity.St.IsComplexConjugationElement c := ⟨φ, hc⟩
  have hE : c⁻¹ * A.c0 ∈ Gal B.E :=
    (E_two (B := B) hcc A.c0).resolve_left (complexConj_notMem_gal (B := B) A.hc0)
  have hg : c⁻¹ * A.c0 ∈ Gal (D.kF ⊔ A.M) := mem_sup.2 ⟨(mem_sup (k := B.E) (l := D.F)).2
    ⟨hE, mul_mem (inv_mem (complexConj_mem_gal hcc)) (complexConj_mem_gal A.hc0)⟩, mul_mem (inv_mem (cc_M A hcc)) (cc_M A A.hc0)⟩
  have h1 : (c⁻¹ * A.c0) x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx
  rw [← hc x]
  refine congrArg φ ?_
  conv_rhs => rw [← h1]
  rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]

theorem stab {L : Fld} (hL : L ≤ D.kF ⊔ A.M) {x : Qb} (hx : x ∈ L) : A.c0 x ∈ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro g hg
  obtain ⟨φ, hφ⟩ := A.hc0
  have hgx : g x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx
  apply φ.injective
  have h := act A (φ.comp (g : Qb →+* Qb)) x (hL hx)
  exact h.trans ((congrArg (fun y => star (φ y)) hgx).trans (hφ x).symm)

theorem mem_gal_sup_of_mem_gal_sup {g : AbsGaloisRat} (h : g ∈ Gal (D.K ⊔ A.Mt)) : g ∈ Gal (D.kF ⊔ A.M) := by
  have h2 := conj_G A (show g ∈ Gal A.TildeCompositumField from h) (one_mem (Gal D.K))
  rwa [inv_one, one_mul, mul_one] at h2

theorem fd_k : FiniteDimensional ℚ ↥(D.kF ⊔ A.M : Fld) := by
  have hM : A.M ≤ A.Mt := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup A.Mt, IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨hF, hcc, -⟩ := (A.hMt g).1 hg
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 ((A.hM g).2 ⟨hF, hcc⟩) x hx
  have := A.finiteDimensional_Mt
  have : FiniteDimensional ℚ A.M := FiniteDimensional.of_injective (IntermediateField.inclusion hM).toLinearMap
    (IntermediateField.inclusion hM).injective
  unfold Datum.kF
  infer_instance
end

theorem cm_of {k : Type} [Field k] [NumberField k] (σ : k ≃ₐ[ℚ] k) (hτ : ∀ (φ : k →+* ℂ) x, φ (σ x) = star (φ x))
    (x0 : k) (hx0 : σ x0 ≠ x0) : ∃ _ : IsCMField k, ∀ x, IsCMField.complexConj k x = σ x := by
  have : IsTotallyComplex k := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun hw => hx0 (w.embedding.injective (by
    rw [hτ]
    exact RingHom.congr_fun (InfinitePlace.isReal_iff.1 hw) x0))⟩
  have hσ : ∀ φ : k →+* ℂ, ComplexEmbedding.IsConj φ σ := fun φ => RingHom.ext fun x => (hτ φ x).symm
  let φ : k →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hσ' : Nat.card (Subgroup.zpowers σ) = 2 := by
    rw [Nat.card_zpowers, ComplexEmbedding.orderOf_isConj_two_of_ne_one (hσ φ)]
    exact (ComplexEmbedding.isConj_ne_one_iff (hσ φ)).2 (IsTotallyComplex.complexEmbedding_not_isReal φ)
  let L := IntermediateField.fixedField (Subgroup.zpowers σ)
  have : IsTotallyReal L := ⟨fun v => by
    obtain ⟨W, rfl⟩ := v.comap_surjective (K := k)
    dsimp only
    rw [← W.mk_embedding, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
    refine ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => ?_)
    show star (W.embedding (a : k)) = W.embedding (a : k)
    rw [← hτ]
    exact congrArg W.embedding (a.2 ⟨σ, Subgroup.mem_zpowers σ⟩)⟩
  have : Algebra.IsQuadraticExtension L k := { finrank_eq_two' := (IntermediateField.finrank_fixedField_eq_card _).trans hσ' }
  have cm : IsCMField k := IsCMField.ofCMExtension L k
  refine ⟨cm, fun x => φ.injective ?_⟩
  rw [hτ]
  exact IsCMField.complexEmbedding_complexConj k φ x

theorem exists_isCMField_complexConj_eq {B : Base} {D : Datum B} (A : F0 D) [NumberField (GaloisReciprocityTransfer.compositeField A)] :
    ∃ _ : IsCMField (GaloisReciprocityTransfer.compositeField A),
      ∀ x : GaloisReciprocityTransfer.compositeField A, ((IsCMField.complexConj (GaloisReciprocityTransfer.compositeField A) x : GaloisReciprocityTransfer.compositeField A) : Qb) = A.c0 (x : Qb) := by
  let f : GaloisReciprocityTransfer.compositeField A →ₐ[ℚ] GaloisReciprocityTransfer.compositeField A :=
    ((A.c0 : Qb →ₐ[ℚ] Qb).comp (GaloisReciprocityTransfer.compositeField A).val).codRestrict (GaloisReciprocityTransfer.compositeField A).toSubalgebra
      fun x => stab A le_rfl x.2
  have hf : ∀ x, ((f x : GaloisReciprocityTransfer.compositeField A) : Qb) = A.c0 (x : Qb) := fun _ => rfl
  have hff : ∀ x, f (f x) = x := fun x => Subtype.ext (by
    rw [hf, hf, ← AlgEquiv.mul_apply, cc_sq A.hc0]; rfl)
  let σ : GaloisReciprocityTransfer.compositeField A ≃ₐ[ℚ] GaloisReciprocityTransfer.compositeField A := AlgEquiv.ofAlgHom f f (AlgHom.ext hff) (AlgHom.ext hff)
  have hne : ∃ x0, σ x0 ≠ x0 := by
    by_contra h
    push Not at h
    refine complexConj_notMem_gal (B := B) A.hc0 ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
    have hxk : x ∈ GaloisReciprocityTransfer.compositeField A := (le_sup_left : B.E ≤ B.E ⊔ D.F).trans (le_sup_left : D.kF ≤ D.kF ⊔ A.M) hx
    exact congrArg Subtype.val (h ⟨x, hxk⟩)
  obtain ⟨x0, hx0⟩ := hne
  have hτ : ∀ (τ : GaloisReciprocityTransfer.compositeField A →+* ℂ) x, τ (σ x) = star (τ x) := fun τ x => by
    let _ : Algebra (GaloisReciprocityTransfer.compositeField A) ℂ := τ.toAlgebra
    let φ : Qb →ₐ[GaloisReciprocityTransfer.compositeField A] ℂ := IsAlgClosed.lift
    have e : ∀ y : GaloisReciprocityTransfer.compositeField A, φ (y : Qb) = τ y := fun y => φ.commutes y
    rw [← e, ← e]
    exact act A (φ : Qb →+* ℂ) (x : Qb) x.2
  obtain ⟨cm, hcm⟩ := cm_of σ hτ x0 hx0
  exact ⟨cm, fun x => by rw [hcm]; rfl⟩

theorem bridge {K : Fld} [NumberField K] (v : RamanujanSelberg.Pl K) (ar : LocalCorrespondence.ArtinMapFamily) (har : LocalCorrespondence.IsArt ar)
    (i : Qb →+* (LocalCorrespondence.lf v).Kb) (hi : RegularReciprocity.St.Over v i) (P : Ideal Zb)
    (hind : ∀ z : Zb, z ∈ P ↔ spectralNorm (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (i z) < 1) :
    ∃ (hP : P.IsMaximal) (ho : P.under (𝓞 K) = v.asIdeal), ∀ (w : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w g →
      ∃ hg : g ∈ WeilDeligneTheory.WW K P, ((ar (LocalCorrespondence.lf v) w : (LocalCorrespondence.lf v).Kˣ) : v.adicCompletion K) =
        ((WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ ⟨g, hg⟩ : (v.adicCompletion K)ˣ) : v.adicCompletion K) := by
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (RingEquiv.refl (LocalCorrespondence.lf v).K) := LocalCorrespondence.model_aux_statement_holds (LocalCorrespondence.lf v) (LocalCorrespondence.lf v) (RingEquiv.refl _) continuous_id
  obtain ⟨ι0, h0⟩ := LocalCorrespondence.dw4.1 (LocalCorrespondence.lf v) (WeilDeligneTheory.ptV K v) (RingEquiv.refl _) tp
  obtain ⟨s, hs⟩ := LocalCorrespondence.emb (LocalCorrespondence.lf v) i ι0
  have hsK : s ∈ Gal K := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    apply (ι0 : Qb →+* (LocalCorrespondence.lf v).Kb).injective
    rw [← hs]
    exact (hi ⟨x, hx⟩).trans (h0.alg ⟨x, hx⟩).symm
  have hz : ∀ z : Zb, z ∈ s⁻¹ • (WeilDeligneTheory.ptV K v).P ↔ spectralNorm (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (i z) < 1 := by
    intro z
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, h0.ind, hs]
    rfl
  have hPeq : P = s⁻¹ • (WeilDeligneTheory.ptV K v).P := Ideal.ext fun z => (hind z).trans (hz z).symm
  have hP : P.IsMaximal := hPeq ▸ ArtinGaloisProofs.F8k_fwd.max_smul' (WeilDeligneTheory.ptV K v).max s⁻¹
  have ho : P.under (𝓞 K) = v.asIdeal := by
    rw [hPeq]
    exact (ArtinGaloisProofs.F8k_fwd.under_smul' ((Gal K).inv_mem hsK)).trans (WeilDeligneTheory.ptV K v).ov
  refine ⟨hP, ho, fun w g himg => ?_⟩
  have pre : LocalCorrespondence.Pre (LocalCorrespondence.lf v) ⟨K, inferInstance, v, P, hP, ho⟩ (RingEquiv.refl _) i :=
    ⟨tp, fun a => hi a, fun z => hind z⟩
  have ag := LocalCorrespondence.Fin0.artin_reciprocity_aux_holds WeilDeligneDictionary.Fin1.ovFact ar har (LocalCorrespondence.lf v) (pre.toModel₂ LocalCorrespondence.Fin0.dw3)
  set M := pre.toModel₂ LocalCorrespondence.Fin0.dw3 with hM
  have eqθ : ((M.θ w : WeilDeligneTheory.WW K P) : AbsGaloisRat) = g := by
    apply AlgEquiv.ext; intro z
    apply (i : Qb →+* (LocalCorrespondence.lf v).Kb).injective
    exact (M.eq w z).trans (himg z).symm
  have hg : g ∈ WeilDeligneTheory.WW K P := eqθ ▸ (M.θ w).2
  refine ⟨hg, ?_⟩
  have e2 : M.θ w = ⟨g, hg⟩ := Subtype.ext eqθ
  rw [ag w, e2]
  rfl

end ArtinGaloisProofs.CMFieldArtinMap

open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine DecompositionGroupAt) in
open ArtinGalois.Fam ArtinGalois.Data ArtinGaloisProofs.F10_two ArtinGaloisProofs.CMFieldArtinMap in
theorem ArtinGalois.Fam.GaloisReciprocityTransfer.compositumCMStructure_holds : ArtinGalois.Fam.GaloisReciprocityTransfer.CompositumCMStructure := by
  unfold ArtinGalois.Fam.GaloisReciprocityTransfer.CompositumCMStructure
  intro B D A
  have : FiniteDimensional ℚ ↥(D.kF ⊔ A.M : Fld) := fd_k A
  have nf : NumberField (ArtinGalois.Fam.GaloisReciprocityTransfer.compositeField A) := ⟨⟩
  obtain ⟨cm, hcm⟩ := @exists_isCMField_complexConj_eq B D A nf
  refine ⟨nf, cm, hcm, fun x hx => stab A A.hGv.2 hx, fun x hx => cc_F (D := D) A.hc0 x hx, ArtinGaloisProofs.CMFieldArtinMap.cc_sq A.hc0,
    fun P hP hPv => over_p_of_lies_vv ⟨hP, (under_mono A.hGv.1 hPv).trans A.hPv.2⟩,
    fun P hP g hg => mem_gal_sup_of_mem_gal_sup A (A.spl P hP hg), fun P P' h h' e => ?_⟩
  have hEG : B.E ≤ A.Gv := A.hE.trans A.hGv.1
  have h1 : LieOverSamePlace A.Gv A.Pv (A.c0 • A.Pv) := (h.symm.trans (under_mono A.hGv.2 e)).trans h'
  exact cc_moves A.hc0 A.hPv.1 (over_p_of_lies_vv A.hPv).2 (under_mono hEG h1)

theorem ArtinGalois.Fam.GaloisReciprocityTransfer.artinMapEqReciprocityAlongEmbedding_holds : ArtinGalois.Fam.GaloisReciprocityTransfer.ArtinMapEqReciprocityAlongEmbedding := by
  unfold ArtinGalois.Fam.GaloisReciprocityTransfer.ArtinMapEqReciprocityAlongEmbedding
  intro _ F _ v ar ε r hL p _ i σ P u g hi hsame himg
  obtain ⟨hP, ho, h⟩ := ArtinGaloisProofs.CMFieldArtinMap.bridge v ar hL.1 i hi P hsame.2
  obtain ⟨hg, e⟩ := h u g himg
  exact ⟨hP, ho, hg, e.symm⟩
