import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTransfers
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TotallyRealExtensionSteps
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TotallyRealExtension
section
open NumberField Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace SolubleClosureModels
theorem solC {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] {k k' : Fld}
    [NumberField k] [NumberField k'] [Algebra k k'] (s : k ≃+* K) (σ : k' ≃+* K') (hle : k ≤ k') (hi : RamanujanSelberg.Inc k k')
    (hc : ∀ x, σ (algebraMap k k' x) = algebraMap K K' (s x)) (H : SolubleClosure K K') : N.HasSolubleGaloisClosure k k' := by
  obtain ⟨L, _, _, _, _, hs, ⟨e⟩⟩ := H
  let j : K' →+* Qb := (algebraMap k' Qb).comp (σ.symm : K' →+* k')
  let _ : Algebra K' Qb := j.toAlgebra
  let _ : Algebra K' L := e.toRingHom.toAlgebra
  have tw : IsScalarTower K K' L := .of_algebraMap_eq fun x => (e.commutes x).symm
  have : Algebra.IsAlgebraic K' L := Algebra.IsAlgebraic.tower_top (K := ℚ) K'
  let h' : L →ₐ[K'] Qb := IsAlgClosed.lift
  let h : L →ₐ[ℚ] Qb := h'.restrictScalars ℚ
  have hj : ∀ y : K', h (algebraMap K' L y) = ((σ.symm y : k') : Qb) := fun y => h'.commutes y
  have key : ∀ x : K, h (algebraMap K L x) = ((s.symm x : k) : Qb) := fun x => by
    rw [IsScalarTower.algebraMap_apply K K' L, hj]
    have e1 : algebraMap K K' x = σ (algebraMap k k' (s.symm x)) := by rw [hc, RingEquiv.apply_symm_apply]
    rw [e1, RingEquiv.symm_apply_apply]
    exact hi _
  have e1 : (h.comp (algebraMap K L).toRatAlgHom).fieldRange = k := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      show h (algebraMap K L x) ∈ k
      rw [key]
      exact (s.symm x).2
    · intro hy
      refine ⟨s ⟨y, hy⟩, ?_⟩
      show h (algebraMap K L _) = y
      rw [key, RingEquiv.symm_apply_apply]
  have st := RamanujanSelberg.ClauseTransportFieldIso.solStep (F := K) hs h
  rw [e1] at st
  refine ⟨hle, h.fieldRange, fun y hy => ⟨algebraMap K' L (σ ⟨y, hy⟩), ?_⟩, st⟩
  show h (algebraMap K' L _) = y
  rw [hj, RingEquiv.symm_apply_apply]
theorem self_closure (K : Type) [Field K] [NumberField K] : SolubleClosure K K :=
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨AlgHom.id K K⟩⟩
section
variable {k K : Fld} [NumberField k] [NumberField K]
theorem r1 [Algebra k K] (I : AutomorphicTensorProduct.In) (hW : WXa) (hP : PlaceDictionary₃) (h : k ≤ K) (hi : RamanujanSelberg.Inc k K)
    (hA : ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧
      ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ') : RamanujanSelberg.R1 k K := by
  intro π
  have hB := E1.unit_one π
  obtain ⟨A, uA, wA, iA⟩ := hA {TotallyRealFunctoriality.ofUnitaryCusp π} hB
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP k K h hi
  obtain ⟨S, -, hS, hSat⟩ := p5 A
  obtain ⟨uS, iS⟩ := hS uA
  refine ⟨S, uS, fun v hv => ?_, fun τ => ?_⟩
  · have hU := (p3 v (fun w hw => (hv w hw).1)).1
    have hsB : ∀ w, und h w = v → SphI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w := fun w hw =>
      (E1.sph_one π w).2 (hv w (by rw [← (p1 w).1]; exact hw)).2
    obtain ⟨sA, eA⟩ := hW k K h _ A v hB uA wA hU hsB
    have e2 := (p4 (satI A v) (fun w => satI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w) v
      (fun c => CMBaseChange.satake_ne_zero₂ I sA 0 c rfl) (fun w hw c => CMBaseChange.satake_ne_zero₂ I (hsB w hw) 0 c rfl)).1 eA
    have h3 := hSat v sA
    rw [e2] at h3
    simpa only [E1.satake_singleton_ofUnitaryCusp₂] using h3
  · rw [iS, iA]
    simp only [E1.infinityType_singleton_ofUnitaryCusp, p2]
theorem r6 [Algebra k K] (hP : PlaceDictionary₃) (h : k ≤ K) (hi : RamanujanSelberg.Inc k K)
    (hB : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧ rank A' = rank A ∧ (∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
      ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)) : RamanujanSelberg.R6 k K := by
  intro π
  obtain ⟨A, uA, -, iA, hX⟩ := hB {TotallyRealFunctoriality.ofUnitaryCusp π} (E1.unit_one π)
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP k K h hi
  obtain ⟨-, -, -, -, p5'⟩ := hP K K le_rfl (fun x => rfl)
  obtain ⟨S, -, hS, hSat⟩ := p5' A
  obtain ⟨uS, iS⟩ := hS uA
  refine ⟨S, uS, fun w hw => ?_, fun τ => ?_⟩
  · have hu := (p1 w).1
    obtain ⟨s1, s2⟩ := hX w ((E1.sph_one π _).2 (by rw [hu]; exact hw))
    have h3 := hSat w s1
    rw [s2, E1.satake_singleton_ofUnitaryCusp₂, (p1 w).1, (p1 w).2] at h3
    exact h3
  · rw [iS, iA, E1.infinityType_singleton_ofUnitaryCusp, p2]
end
theorem c16 (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (m : ModelsInAlgClosure) (hP : PlaceDictionary₃) (hE : N.WeakTransferSolubleClosure) (hW : WXa) {K K' : Type} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Algebra K K'] (ha : Admissible K) (H : SolubleClosure K K') : RamanujanSelberg.C1 K K' ∧ RamanujanSelberg.BaseChangeExists K K' := by
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, hAd, -, -⟩ := m K K'
  obtain ⟨-, hA, hB⟩ := hE k k' hle (hAd ha) (solC s σ hle hi hc H)
  obtain ⟨t1, t6⟩ := T.t16 T.tr k k' K K' s σ hc
  have e := (T.e2 T.dn T.up T.isobaricSumRealization₂ T.rkl T.rks K).2.2.2.2.2 K'
  exact ⟨e.1 (t1 (r1 I hW hP hle hi hA)), e.2 (t6 (r6 hP hle hi hB))⟩
end SolubleClosureModels
end SolubleTowers
end
end
section
open NumberField Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace ImaginaryQuadraticFields

theorem nfR {X : Type} [Field X] [NumberField X] (h : X →ₐ[ℚ] Qb) : NumberField h.fieldRange :=
  NumberField.of_ringEquiv X _ (AlgEquiv.ofInjectiveField h).toRingEquiv
theorem trR {X : Type} [Field X] [NumberField X] [IsTotallyReal X] (h : X →ₐ[ℚ] Qb) : IsTotallyReal h.fieldRange :=
  .ofRingEquiv (AlgEquiv.ofInjectiveField h).toRingEquiv

theorem solubleClosure_fieldRange {X Y : Type} [Field X] [NumberField X] [Field Y] [NumberField Y] [Algebra X Y] (f : Y →ₐ[ℚ] Qb)
    (H : SolubleClosure X Y) : N.HasSolubleGaloisClosure (f.comp (algebraMap X Y).toRatAlgHom).fieldRange f.fieldRange := by
  obtain ⟨L, _, _, _, _, hs, ⟨e⟩⟩ := H
  let _ : Algebra Y Qb := f.toRingHom.toAlgebra
  let _ : Algebra Y L := e.toRingHom.toAlgebra
  have tw : IsScalarTower X Y L := .of_algebraMap_eq fun x => (e.commutes x).symm
  have : Algebra.IsAlgebraic Y L := Algebra.IsAlgebraic.tower_top (K := ℚ) Y
  let h' : L →ₐ[Y] Qb := IsAlgClosed.lift
  let h : L →ₐ[ℚ] Qb := h'.restrictScalars ℚ
  have hj : ∀ y : Y, h (algebraMap Y L y) = f y := fun y => h'.commutes y
  have e1 : h.comp (algebraMap X L).toRatAlgHom = f.comp (algebraMap X Y).toRatAlgHom := AlgHom.ext fun x => by
    show h (algebraMap X L x) = f (algebraMap X Y x)
    rw [IsScalarTower.algebraMap_apply X Y L, hj]
  have st := RamanujanSelberg.ClauseTransportFieldIso.solStep (F := X) hs h
  rw [e1] at st
  refine ⟨?_, h.fieldRange, ?_, st⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap X Y x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨algebraMap Y L y, hj y⟩

theorem galOver {F L : Type} [Field F] [Field L] [CharZero F] [CharZero L] [Algebra F L] [IsGalois F L] (h : L →ₐ[ℚ] Qb) :
    GalOver (h.comp (algebraMap F L).toRatAlgHom).fieldRange h.fieldRange := by
  have key : ∀ g ∈ Gal (h.comp (algebraMap F L).toRatAlgHom).fieldRange, ∀ x : L, ∃ y : L, g (h x) = h y := fun g hg x => by
    let _ : Algebra L Qb := h.toRingHom.toAlgebra
    let _ : Algebra F Qb := (h.toRingHom.comp (algebraMap F L)).toAlgebra
    have : IsScalarTower F L Qb := .of_algebraMap_eq fun _ => rfl
    let a : Qb ≃ₐ[F] Qb := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => mem_Gal.1 hg _ ⟨x, rfl⟩
    exact ⟨a.restrictNormal L x, (AlgEquiv.restrictNormal_commutes a L x).symm⟩
  refine ⟨?_, fun g hg u hu => mem_Gal.2 ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F L x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := key g⁻¹ (inv_mem hg) x
    show g (u (g⁻¹ (h x))) = h x
    have e := mem_Gal.1 hu (h y) ⟨y, rfl⟩
    rw [hy, e, ← hy]
    exact AlgEquiv.apply_symm_apply g _

theorem conj_ex {F M : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
    (φ : M →+* ℂ) : ∃ c : Gal(M/F), ComplexEmbedding.IsConj φ c := by
  have r : ComplexEmbedding.IsReal (φ.comp (algebraMap F M)) := InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  have e : φ.comp (algebraMap F M) = (ComplexEmbedding.conjugate φ).comp (algebraMap F M) := by
    rw [ComplexEmbedding.isReal_iff] at r
    exact r.symm
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ (ComplexEmbedding.conjugate φ) e
  exact ⟨σ.symm, hσ.symm⟩

theorem ext_emb {E M : Type} [Field E] [Field M] [Algebra E M] [Algebra.IsAlgebraic E M] (φ : E →+* ℂ) :
    ∃ ψ : M →+* ℂ, ∀ x, ψ (algebraMap E M x) = φ x := by
  let _ : Algebra E ℂ := φ.toAlgebra
  let ψ : M →ₐ[E] ℂ := IsAlgClosed.lift
  exact ⟨ψ, fun x => ψ.commutes x⟩

theorem tr_fixed {F M : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
    (Nc : Subgroup Gal(M/F)) (hc : ∀ (c : Gal(M/F)) (φ : M →+* ℂ), ComplexEmbedding.IsConj φ c → c ∈ Nc) :
    IsTotallyReal (IntermediateField.fixedField Nc) := by
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := ext_emb (M := M) v.embedding
  obtain ⟨c, hcj⟩ := conj_ex (F := F) φ
  have cN := hc c _ hcj
  ext x
  have e : v.embedding x = φ (x : M) := (hφ x).symm
  have e2 := RingHom.congr_fun hcj (x : M)
  have e3 : c (x : M) = x := x.2 ⟨c, cN⟩
  rw [ComplexEmbedding.conjugate_coe_eq, e]
  simpa [ComplexEmbedding.conjugate_coe_eq, e3] using e2

theorem im_k {K : Type} [Field K] [NumberField K] {k : Fld} [NumberField k] (θ : AlgebraicClosure K ≃+* Qb)
    (Φ : Gal k ≃* Gal(AlgebraicClosure K/K)) (hΦ : ∀ (g : Gal k) z, θ (Φ g z) = (g : G) (θ z)) (t : K →ₐ[ℚ] Qb)
    (ht : ∀ x, t x = θ (algebraMap K _ x)) : t.fieldRange = k := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine mem_of_fixed fun g hg => ?_
    have := hΦ ⟨g, hg⟩ (algebraMap K _ x)
    rw [AlgEquiv.commutes] at this
    show g (t x) = t x
    rw [ht]
    exact this.symm
  · intro y hy
    have hm : θ.symm y ∈ Set.range (algebraMap K (AlgebraicClosure K)) := by
      refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun f => θ.injective ?_
      have := hΦ (Φ.symm f) (θ.symm y)
      rw [MulEquiv.apply_symm_apply] at this
      rw [this, RingEquiv.apply_symm_apply]
      exact mem_Gal.1 (Φ.symm f).2 y hy
    obtain ⟨x, hx⟩ := hm
    refine ⟨x, ?_⟩
    show t x = y
    rw [ht, hx, RingEquiv.apply_symm_apply]
end ImaginaryQuadraticFields
end SolubleTowers
end
end
section
open NumberField Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace ImaginaryQuadraticFields

theorem radK {F K M : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] [IsGalois F M] (m : M →ₐ[ℚ] Qb) {k : Fld} [NumberField k]
    (hk : (m.comp (algebraMap K M).toRatAlgHom).fieldRange = k) (H : SolubleClosure F K)
    (hs : Group.IsSolvable (Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c}))
    {n : ℕ} (r : Gal k →* Mat n ℂ) (hr : ∀ g : Gal k, (g : G) ∈ Gal m.fieldRange → r g = 1) : N.FactorsSolubleOverTotallyReal k r := by
  subst hk
  let Nc := Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c}
  let M₀ := IntermediateField.fixedField Nc
  let h₀ : M₀ →ₐ[ℚ] Qb := m.comp (algebraMap M₀ M).toRatAlgHom
  let mK : K →ₐ[ℚ] Qb := m.comp (algebraMap K M).toRatAlgHom
  have gM₀ : IsGalois F M₀ := inferInstance
  have e0 : h₀.comp (algebraMap F M₀).toRatAlgHom = mK.comp (algebraMap F K).toRatAlgHom := AlgHom.ext fun x => by
    show m (algebraMap M₀ M (algebraMap F M₀ x)) = m (algebraMap K M (algebraMap F K x))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have e1 : m.comp (algebraMap F M).toRatAlgHom = mK.comp (algebraMap F K).toRatAlgHom := AlgHom.ext fun x => by
    show m (algebraMap F M x) = m (algebraMap K M (algebraMap F K x))
    rw [← IsScalarTower.algebraMap_apply]
  have tr₀ : IsTotallyReal M₀ := tr_fixed Nc fun c φ hc => Subgroup.subset_normalClosure ⟨φ, hc⟩
  have sM : Group.IsSolvable (M ≃ₐ[M₀] M) := by
    have h1 : Group.IsSolvable M₀.fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_fixedField]
      exact hs
    exact Group.isSolvable_of_surjective (f := (IntermediateField.fixingSubgroupEquiv M₀).toMonoidHom) (MulEquiv.surjective _)
  have g1 := galOver (F := F) h₀
  have g2 := galOver (F := F) m
  rw [e0] at g1
  rw [e1] at g2
  refine ⟨(mK.comp (algebraMap F K).toRatAlgHom).fieldRange, h₀.fieldRange, m.fieldRange, nfR _, nfR _, trR _, trR _, g1,
    RamanujanSelberg.ClauseTransportFieldIso.solStep (F := M₀) sM m, g2, solubleClosure_fieldRange mK H, ?_, hr⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨algebraMap K M x, rfl⟩

theorem mixD {F F' K K' : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra F F'] [Algebra F K] [Algebra K K'] [Algebra F' K'] [Algebra F K']
    [IsScalarTower F K K'] [IsScalarTower F F' K'] (j : K' →ₐ[ℚ] Qb) (H1 : SolubleClosure F K)
    (H2 : SolubleClosure (IntermediateField.adjoin K (Set.range (algebraMap F' K'))) K') :
    N.IsSolubleTotallyRealCompositumPair (j.comp (algebraMap K K').toRatAlgHom).fieldRange j.fieldRange := by
  let jK : K →ₐ[ℚ] Qb := j.comp (algebraMap K K').toRatAlgHom
  let jF : F' →ₐ[ℚ] Qb := j.comp (algebraMap F' K').toRatAlgHom
  let E := IntermediateField.adjoin K (Set.range (algebraMap F' K'))
  have eE : (j.comp (algebraMap E K').toRatAlgHom).fieldRange = jK.fieldRange ⊔ jF.fieldRange := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      show j x ∈ jK.fieldRange ⊔ jF.fieldRange
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        obtain ⟨z, rfl⟩ := hy
        exact (le_sup_right : jF.fieldRange ≤ _) ⟨z, rfl⟩
      | algebraMap y => exact (le_sup_left : jK.fieldRange ≤ _) ⟨y, rfl⟩
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | inv a _ ha => rw [map_inv₀]; exact inv_mem ha
      | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨algebraMap K E x, rfl⟩
      · rintro _ ⟨y, rfl⟩
        exact ⟨⟨algebraMap F' K' y, IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩⟩, rfl⟩
  have s2 := solubleClosure_fieldRange j H2
  rw [show (j.comp (algebraMap (IntermediateField.adjoin K (Set.range (algebraMap F' K'))) K').toRatAlgHom).fieldRange =
    jK.fieldRange ⊔ jF.fieldRange from eE] at s2
  refine ⟨(jK.comp (algebraMap F K).toRatAlgHom).fieldRange, jF.fieldRange, nfR _, nfR _, trR _, trR _, ?_, solubleClosure_fieldRange jK H1, s2⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨algebraMap F F' x, ?_⟩
  show j (algebraMap F' K' (algebraMap F F' x)) = j (algebraMap K K' (algebraMap F K x))
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
end ImaginaryQuadraticFields
end SolubleTowers
end
end
section
open NumberField Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem N.mixedTransfers (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (hP : PlaceDictionary₃) (hM : N.WeakTransferTotallyRealCompositum) (hW : WXa) (m : ModelsInAlgClosure) : MixedTransfers := by
  intro F F' K K' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -⟩ := m K K'
  let j : K' →ₐ[ℚ] Qb := ((algebraMap k' Qb).comp (σ.symm : K' →+* k')).toRatAlgHom
  have e1 : j.fieldRange = k' := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (σ.symm x).2
    · intro hy
      refine ⟨σ ⟨y, hy⟩, ?_⟩
      show ((σ.symm (σ ⟨y, hy⟩) : k') : Qb) = y
      rw [RingEquiv.symm_apply_apply]
  have key : ∀ x : K, j (algebraMap K K' x) = ((s.symm x : k) : Qb) := fun x => by
    have e : algebraMap K K' x = σ (algebraMap k k' (s.symm x)) := by rw [hc, RingEquiv.apply_symm_apply]
    show ((σ.symm (algebraMap K K' x) : k') : Qb) = _
    rw [e, RingEquiv.symm_apply_apply]
    exact hi _
  have e2 : (j.comp (algebraMap K K').toRatAlgHom).fieldRange = k := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      show j (algebraMap K K' x) ∈ k
      rw [key]
      exact (s.symm x).2
    · intro hy
      refine ⟨s ⟨y, hy⟩, ?_⟩
      show j (algebraMap K K' _) = y
      rw [key, RingEquiv.symm_apply_apply]
  have D := ImaginaryQuadraticFields.mixD (F := F) (F' := F') j H1 H2
  rw [e2, e1] at D
  obtain ⟨hA, hB⟩ := hM k k' hle D
  obtain ⟨t1, t6⟩ := T.t16 T.tr k k' K K' s σ hc
  have e := (T.e2 T.dn T.up T.isobaricSumRealization₂ T.rkl T.rks K).2.2.2.2.2 K'
  exact ⟨e.1 (t1 (SolubleClosureModels.r1 I hW hP hle hi hA)), e.2 (t6 (SolubleClosureModels.r6 hP hle hi hB))⟩

theorem N.strongInside (hB : ContragredientTransport) (hA : N.StrongArtinRadical) (m : ModelsInAlgClosure) : StrongInside := by
  intro F K M _ _ _ _ _ _ _ _ _ _ _ _ H hs
  obtain ⟨k, k', _, _, _, s, σ, -⟩ := m K K
  refine hB K k s (fun n r => N.FactorsSolubleOverTotallyReal k r) _ ?_ (fun n r hf hi hR => hA k n r hi hR)
  intro Nn ρ θ Φ r hΦ hr hι
  obtain ⟨ι, hι⟩ := hι
  let m' : M →ₐ[ℚ] Qb := (θ.toRingHom.comp (ι : M →+* AlgebraicClosure K)).toRatAlgHom
  have hk : (m'.comp (algebraMap K M).toRatAlgHom).fieldRange = k := ImaginaryQuadraticFields.im_k θ Φ hΦ _ fun x => by
    show θ (ι (algebraMap K M x)) = _
    rw [ι.commutes]
  refine ImaginaryQuadraticFields.radK m' hk H hs r fun g hg => (E5.ker_iff ρ Φ r hr g).2 (hι _ fun x => θ.injective ?_)
  rw [hΦ]
  exact mem_Gal.1 hg _ ⟨x, rfl⟩
end SolubleTowers
end
end
