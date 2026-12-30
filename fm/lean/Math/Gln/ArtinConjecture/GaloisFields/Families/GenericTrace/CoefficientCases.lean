import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.AuxiliaryFamilyRings
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_gen
open ArtinGalois.Fam ArtinGalois.Fam.F8_trace ArtinGalois.Fam.F8t_gen
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem case_O (hBc : UnobstructedFieldExtensionCharZero) (hTr : TraceAtFieldPoint) (hLift : P_Lift) (hDesc : P_Desc) {H : Type} (C : Cx D c H) (hC0 : C.FamilyComplexHypotheses)
    (h62 : SimplePointLifting) (𝓕 : FamilyThroughAnchor C.loci φ0) (Λ : PB D c →+* SrW D c) (hΛ : IsLimitMapExtension Λ) (m : ℕ) (hβ : D.β = m + 1)
    (U : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n)) (hU : Scalar C.loci m U)
    (hnull : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → 𝓕.π t = 0) (hdom : IsDomain 𝓕.HeckeRingScalarExtension)
    (hext : ∀ χ x, 𝓕.Cl χ x → ∃! X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p, 𝓕.Ext x X)
    (lS : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hlS' : ∀ s, IsLimS D c s (lS s)) (hinj : Function.Injective 𝓕.toW)
    [CharZero (PadicComplexUltrapower B.p)]
    (hUnobx : ∀ χ x, 𝓕.Cl χ x → C.IsUnobstructed₂ (m + 1) ((cstQ B.p).comp (x.comp 𝓕.πT)))
    (hτ0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → (𝓕.toW.comp 𝓕.πT) t = 0) (hOO : IsDefinedOverCoefficientRing C.loci m U) :
    ∃ u v : 𝓕.HeckeRingScalarExtension, v ≠ 0 ∧ (IsDefinedOverCoefficientRing C.loci m U → u ∈ 𝓕.toW.range ∧ v ∈ 𝓕.toW.range) ∧
      ∀ (χ : Arith D) x X, 𝓕.Cl χ x → 𝓕.Ext x X → ∃ s t : 𝓕.HeckeRingScalarExtension, X s ≠ 0 ∧ s * u = t * v ∧
        ∀ w, ActsAt C.loci m (ptW 𝓕 X) (opAt 𝓕 Λ m U X) w → X t = w * X s := by
  have hex : ∀ n, ∃ u0 : Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (LevelWeightDiamondAlgebra D c n),
      (∃ u : Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (LevelWeightDiamondAlgebra D c n), U n = u.map (toBreveLevelRing D c n)) →
        U n = u0.map (toBreveLevelRing D c n) := by
    intro n
    by_cases h : ∃ u : Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (LevelWeightDiamondAlgebra D c n), U n = u.map (toBreveLevelRing D c n)
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose u0 hu0' using hex
  have hu0 : ∀ᶠ n in NatHyperfilter₂, U n = (u0 n).map (toBreveLevelRing D c n) := by
    filter_upwards [hOO] with n hn
    exact hu0' n hn
  let lT : (∀ n, LevelWeightDiamondAlgebra D c n) →+* 𝓕.TT :=
    (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT).comp (show (∀ n, LevelWeightDiamondAlgebra D c n) →+* WeightDiamondIwasawaAlgebra D c from lS)
  have hq := gen_fact hBc C 𝓕 𝓕.TT (RingHom.id 𝓕.TT) (fun a b h => h) m hβ
  have hcz := hq.1
  have hgen := hq.2
  haveI := hcz
  rw [RingHom.id_comp] at hgen
  have hgt := gen_transfer hBc C (m + 1) hdom 𝓕.toW hinj 𝓕.πT lT u0 (fun L _ Z =>
    chainAt_and_boundaries_of_wittPoint C 𝓕 hnull Λ hΛ lS hlS' m U hU u0 hu0 Z ((Z.comp 𝓕.toW).comp 𝓕.πT) (fun _ => rfl)
      ((Z.comp 𝓕.toW).comp lT) (fun _ => rfl))
  obtain ⟨u, v, hv, hpts⟩ := core hBc hTr hLift hDesc C hC0 h62 m hβ 𝓕.TT (𝓕.πT.comp (levelwiseAlgebraMap D c)) 𝓕.πT rfl
    (πT_null 𝓕 hnull) lT u0 hgen (fun L _ ι => (hgt L ι).1) (fun L _ ι => (hgt L ι).2) (PadicComplexUltrapower B.p)
    {Y | ∃ χ x, 𝓕.Cl χ x ∧ Y = (cstQ B.p).comp x} (by
      rintro Y ⟨χ, x, hc, rfl⟩
      obtain ⟨X, hX, -⟩ := hext χ x hc
      refine ⟨?_, chainAt_and_boundaries_of_wittPoint C 𝓕 hnull Λ hΛ lS hlS' m U hU u0 hu0 X (((cstQ B.p).comp x).comp 𝓕.πT)
        (fun t => (hX.1 (𝓕.πT t)).symm) (((cstQ B.p).comp x).comp lT) (fun s => (hX.1 _).symm)⟩
      rw [RingHom.comp_assoc]
      exact hUnobx χ x hc)
  refine ⟨𝓕.toW u, 𝓕.toW v, fun h => hv (hinj (h.trans (map_zero 𝓕.toW).symm)),
    fun _ => ⟨RingHom.mem_range.2 ⟨u, rfl⟩, RingHom.mem_range.2 ⟨v, rfl⟩⟩, ?_⟩
  intro χ x X hc he
  have hp := hpts ((cstQ B.p).comp x) ⟨χ, x, hc, rfl⟩
  refine hp.elim fun s hp => hp.elim fun t hp => ?_
  have hs := hp.1
  have hst := hp.2.1
  have hw := hp.2.2
  refine ⟨𝓕.toW s, 𝓕.toW t, fun h0 => hs ((he.1 s).symm.trans h0), (map_mul 𝓕.toW s u).symm.trans ((congrArg 𝓕.toW hst).trans (map_mul 𝓕.toW t v)), fun w hA => ?_⟩
  have eM : opAt 𝓕 Λ m U X = matrixFamilyImage (((cstQ B.p).comp x).comp lT) _ _ u0 :=
    (matrixFamilyImage_lim_eq_comp 𝓕 Λ hΛ lS hlS' m U u0 hu0 X (((cstQ B.p).comp x).comp lT) (fun s => (he.1 _).symm) _ _).symm
  have ey : ptW 𝓕 X = ((cstQ B.p).comp x).comp 𝓕.πT := RingHom.ext fun t => he.1 (𝓕.πT t)
  rw [eM] at hA
  rw [ey] at hA
  exact (he.1 t).trans ((hw w hA).trans (congrArg (w * ·) (he.1 s).symm))

theorem case_W (hBc : UnobstructedFieldExtensionCharZero) (hTr : TraceAtFieldPoint) (hLift : P_Lift) (hDesc : P_Desc) {H : Type} (C : Cx D c H) (hC0 : C.FamilyComplexHypotheses)
    (h62 : SimplePointLifting) (𝓕 : FamilyThroughAnchor C.loci φ0) (Λ : PB D c →+* SrW D c) (hΛ : IsLimitMapExtension Λ) (m : ℕ) (hβ : D.β = m + 1)
    (U : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n)) (hU : Scalar C.loci m U)
    (hnull : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → 𝓕.π t = 0) (hdom : IsDomain 𝓕.HeckeRingScalarExtension)
    (hext : ∀ χ x, 𝓕.Cl χ x → ∃! X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p, 𝓕.Ext x X)
    (lS : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hlS' : ∀ s, IsLimS D c s (lS s)) (hinj : Function.Injective 𝓕.toW)
    [CharZero (PadicComplexUltrapower B.p)]
    (hUnobx : ∀ χ x, 𝓕.Cl χ x → C.IsUnobstructed₂ (m + 1) ((cstQ B.p).comp (x.comp 𝓕.πT)))
    (hτ0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → (𝓕.toW.comp 𝓕.πT) t = 0) (hOO : ¬ IsDefinedOverCoefficientRing C.loci m U) :
    ∃ u v : 𝓕.HeckeRingScalarExtension, v ≠ 0 ∧ (IsDefinedOverCoefficientRing C.loci m U → u ∈ 𝓕.toW.range ∧ v ∈ 𝓕.toW.range) ∧
      ∀ (χ : Arith D) x X, 𝓕.Cl χ x → 𝓕.Ext x X → ∃ s t : 𝓕.HeckeRingScalarExtension, X s ≠ 0 ∧ s * u = t * v ∧
        ∀ w, ActsAt C.loci m (ptW 𝓕 X) (opAt 𝓕 Λ m U X) w → X t = w * X s := by
  haveI := hdom
  have hq := gen_fact hBc C 𝓕 𝓕.HeckeRingScalarExtension 𝓕.toW hinj m hβ
  have hcz := hq.1
  have hgen := hq.2
  haveI := hcz
  have hpt : ∀ X ∈ {X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p | 𝓕.ClW X}, C.IsUnobstructed₂ (m + 1) (X.comp (𝓕.toW.comp 𝓕.πT)) ∧
      ChainAt C (m + 1) (X.comp (𝓕.toW.comp 𝓕.πT)) (matrixFamilyImage (X.comp (𝓕.sW.comp Λ)) _ _ U) ∧
      ∀ x ∈ C.Bc (X.comp (𝓕.toW.comp 𝓕.πT)) (m + 1),
        matrixFamilyImage (X.comp (𝓕.sW.comp Λ)) _ _ U *ᵥ x ∈ C.Bc (X.comp (𝓕.toW.comp 𝓕.πT)) (m + 1) := by
    intro X hX
    obtain ⟨χ, x, hc, he⟩ := hX
    refine ⟨?_, chainAt_wittPoint C 𝓕 hnull Λ hΛ lS hlS' m U hU X (X.comp (𝓕.toW.comp 𝓕.πT)) (fun _ => rfl),
      mulVec_mem_boundaries_wittPoint C 𝓕 hnull Λ hΛ lS hlS' m U hU X (X.comp (𝓕.toW.comp 𝓕.πT)) (fun _ => rfl)⟩
    have e : (cstQ B.p).comp (x.comp 𝓕.πT) = X.comp (𝓕.toW.comp 𝓕.πT) :=
      RingHom.ext fun t => (he.1 (𝓕.πT t)).symm
    rw [← e]
    exact hUnobx χ x hc
  have k := core hBc hTr hLift hDesc C hC0 h62 m hβ 𝓕.HeckeRingScalarExtension ((𝓕.toW.comp 𝓕.πT).comp (levelwiseAlgebraMap D c))
    (𝓕.toW.comp 𝓕.πT) rfl hτ0 (𝓕.sW.comp Λ) U hgen
    (fun L _ ι => chainAt_wittPoint C 𝓕 hnull Λ hΛ lS hlS' m U hU (ι.comp (algebraMap 𝓕.HeckeRingScalarExtension _))
      ((ι.comp (algebraMap 𝓕.HeckeRingScalarExtension _)).comp (𝓕.toW.comp 𝓕.πT)) (fun _ => rfl))
    (fun L _ ι => mulVec_mem_boundaries_wittPoint C 𝓕 hnull Λ hΛ lS hlS' m U hU (ι.comp (algebraMap 𝓕.HeckeRingScalarExtension _))
      ((ι.comp (algebraMap 𝓕.HeckeRingScalarExtension _)).comp (𝓕.toW.comp 𝓕.πT)) (fun _ => rfl))
    (PadicComplexUltrapower B.p) {X | 𝓕.ClW X} hpt
  refine k.elim fun u k => k.elim fun v k => ⟨u, v, k.1, fun h => absurd h hOO, ?_⟩
  intro χ x X hc he
  have hp := k.2 X ⟨χ, x, hc, he⟩
  refine hp.elim fun s hp => hp.elim fun t hp => ?_
  exact ⟨s, t, hp.1, hp.2.1, fun w hA => hp.2.2 w hA⟩

end ArtinGaloisProofs.F8t_gen
