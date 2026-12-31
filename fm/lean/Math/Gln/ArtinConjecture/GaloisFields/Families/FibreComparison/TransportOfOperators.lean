import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.IsomorphicCoefficientRing
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.LevelDescent
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.Nilpotence
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelZeroFibreOpenness
open ArtinGalois.Fam ArtinGalois.Fam.UniformLevelHeckeOperators ArtinGaloisProofs.MatchesRestrictScalars
open DworkFamily.St (Ql)

section re
variable {R : Type} [CommRing R]

theorem matches_reindex {P X : CochainComplex (ModuleCat R) ℕ} {ι κ τ ι' κ' τ' : Type} [IsEmpty κ] [IsEmpty κ']
    {U : ι → (X ⟶ X)} {N : κ → (X ⟶ X)} {N' : κ' → (X ⟶ X)} {opP : τ → (P ⟶ P)} {opX : τ → (X ⟶ X)}
    (a : ι' → ι) (ha : Function.Surjective a) (b : τ' → τ) (h : Matches P X ι κ U N τ opP opX) :
    Matches P X ι' κ' (fun j => U (a j)) N' τ' (fun t => opP (b t)) (fun t => opX (b t)) := by
  obtain ⟨f, hf, hh⟩ := h
  refine ⟨f, fun i => ⟨(hf i).1, ?_⟩, fun t => hh (b t)⟩
  rw [(hf i).2]
  simp only [InvertibleNilpotentSummand, iInf_of_empty, inf_top_eq]
  exact (ha.iInf_comp fun j => fittingInvertiblePart (HomologicalComplex.homologyMap (U j) i).hom).symm

end re

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}
  {R : Type} [CommRing R] [Algebra c.O R] {σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ≃ₐ[c.O] R} {cc : ℕ} {φ : LevelWeightDiamondAlgebra D c n →+* R}

theorem conj_rep {S R' G : Type} [CommRing S] [CommRing R'] [Group G] (e : S ≃+* R') {A : Rep R' G} {M : Rep S G}
    (L : ArtinGaloisProofs.ResCorCochainOperators.SemilinearDown (e : S →+* R') M A) (hb : Function.Bijective L.f) (ψ0 : M ⟶ M) :
    ∃ ψ : A ⟶ A, ∀ x, ψ.hom.toLinearMap (L.f x) = L.f (ψ0.hom.toLinearMap x) := by
  let E := AddEquiv.ofBijective L.f hb
  have hE : ∀ x, E.symm (L.f x) = x := E.symm_apply_apply
  have hsm : ∀ (r : R') (y), E.symm (r • y) = e.symm r • E.symm y := fun r y => by
    obtain ⟨x, rfl⟩ := hb.2 y
    have : r • L.f x = L.f (e.symm r • x) := by
      rw [L.sm]; exact congrArg (· • L.f x) (e.apply_symm_apply r).symm
    rw [this, hE, hE]
  refine ⟨Rep.ofHom ⟨
    { toFun := fun y => L.f (ψ0.hom.toLinearMap (E.symm y))
      map_add' := fun x y => by rw [map_add E.symm, map_add ψ0.hom.toLinearMap, map_add L.f]
      map_smul' := fun r y => by
        rw [hsm, map_smul, L.sm]
        exact congrArg (· • _) (e.apply_symm_apply r) }, fun γ => LinearMap.ext fun y => ?_⟩, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hb.2 y
    show L.f (ψ0.hom.toLinearMap (E.symm (A.ρ γ (L.f x)))) = A.ρ γ (L.f (ψ0.hom.toLinearMap (E.symm (L.f x))))
    rw [← L.eq, hE, hE, ← L.eq]
    exact congrArg L.f (LinearMap.congr_fun (ψ0.hom.isIntertwining' γ) x)
  · exact congrArg (fun z => L.f (ψ0.hom.toLinearMap z)) (hE x)

theorem conj_exists (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) fun u => inverseNebentypus D c n 𝔞 u.1)
    (ψ0 : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc) :
    ∃ ψ : LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc, ∀ x, Rep.fn D ψ ((slD hφ H).f x) = (slD hφ H).f (Rep.fn D ψ0 x) :=
  conj_rep σ.toRingEquiv (slD hφ H) (semilinearComparison_bijective hφ H) ψ0

theorem conj_inter (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) fun u => inverseNebentypus D c n 𝔞 u.1)
    {ψ0 : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc} {ψ : LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc}
    (h : ∀ x, Rep.fn D ψ ((slD hφ H).f x) = (slD hφ H).f (Rep.fn D ψ0 x)) :
    InterR W0 (φ := Ideal.Quotient.mk 𝔞) (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R) ψ0 ψ := fun x y hxy g => by
  obtain rfl : y = (slD hφ H).f x := Subtype.ext (funext hxy)
  exact congrFun (congrArg Subtype.val (h x)) g

theorem isDoubleCosetOperator_transport (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) fun u => inverseNebentypus D c n 𝔞 u.1)
    {ψ0 : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc} {ψ : LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc}
    (h : ∀ x, Rep.fn D ψ ((slD hφ H).f x) = (slD hφ H).f (Rep.fn D ψ0 x))
    (A : LatticeCoefficientModule D c W0 n 𝔞 →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] LatticeCoefficientModule D c W0 n 𝔞) (A' : BasicLatticeBaseChange W0 (c := c) R →ₗ[R] BasicLatticeBaseChange W0 (c := c) R)
    (hA : ∀ v, jR W0 (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R) (A v) = A' (jR W0 (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R) v))
    (t : FiniteAdelicGL₁₁ D) (h0 : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) t A ψ0) :
    IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) t A' ψ := fun Rs h1 h2 f g => by
  obtain ⟨x, rfl⟩ := (semilinearComparison_bijective hφ H).2 f
  refine (congrFun (congrArg Subtype.val (h x)) g).trans ?_
  show jR W0 (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R) ((Rep.fn D ψ0 x).1 g) = _
  rw [h0 Rs h1 h2 x g, map_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [dif_pos (h2 z hz), dif_pos (h2 z hz)]
  show jR W0 _ (coefficientModuleRep D c W0 n 𝔞 cc _ (A (x.1 (g * z)))) = baseChangeTwistedRep W0 φ cc _ (A' (jR W0 _ (x.1 (g * z))))
  rw [rho_j hφ H, hA]

theorem at0_R {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {σ : (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) ≃ₐ[c.O] R} {φ : LevelWeightDiamondAlgebra D c 0 →+* R} (C : Cx D c (RamifiedHeckeFunction D c W0))
    {πU : ∀ w : PPl D, w.1.adicCompletion D.K} (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) fun u => inverseNebentypus D c 0 𝔞 u.1)
    (hM : MatchesHeckeOperators W0 C πU 𝔞 cc) :
    ∃ (ψT : PlaceOutsideLevel D 0 → Fin D.N → (LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc)) (ψU : PPl D → (LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc)),
      ((∀ w i, ArtinGalois.Fam.IsTop D (LevelSubgroup D 0 cc) (baseChangeTwistedRep W0 φ cc) w.1 (i.val + 1) (ψT w i)) ∧
        ∀ w, IsUpOperator D (LevelSubgroup D 0 cc) (baseChangeTwistedRep W0 φ cc) w.1 (πU w) (centralElementAction W0 R w.1 (πU w)) (ψU w)) ∧
      Matches (C.base 0 φ) (LevelCochainComplex₂ W0 φ cc) (PPl D) Empty (fun w => cochainMapOfHom D (ψU w)) (fun e => e.elim)
        (PlaceOutsideLevel D 0 × Fin D.N) (fun t => opC C φ (Sum.inl t)) (fun t => cochainMapOfHom D (ψT t.1 t.2)) := by
  obtain ⟨op, hop, hm⟩ := hM
  have hR0 : IsEmpty (RPl D 0) := ⟨fun ⟨w, v, hv, _⟩ => by simp [Datum.AuxiliaryPlaceSet₂] at hv⟩
  choose ψ hψ using fun x => conj_exists hφ H (op x)
  have hj : ∀ v, jR W0 (σ : (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) →ₐ[c.O] R) ((LinearMap.id : _ →ₗ[LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞] _) v) =
      (LinearMap.id : _ →ₗ[R] _) (jR W0 (σ : (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) →ₐ[c.O] R) v) := fun v => rfl
  refine ⟨fun w i => ψ (Sum.inr (Sum.inl (w, i))), fun w => ψ (Sum.inl (Sum.inl w)),
    ⟨fun w i π hπ t ht => isDoubleCosetOperator_transport hφ H (hψ _) _ _ hj t (hop (Sum.inr (Sum.inl (w, i))) π hπ t ht),
      fun w => ⟨(hop (Sum.inl (Sum.inl w))).1, fun t ht => isDoubleCosetOperator_transport hφ H (hψ _) _ _
        (ArtinGaloisProofs.CochainReductionModIdeal.normalizedAction_ringChange W0 _ w.1 (πU w)) t ((hop (Sum.inl (Sum.inl w))).2 t ht)⟩⟩, ?_⟩
  have hI : ∀ x, cochainMapOfHom D (op x) ≫ (xIso hφ H).hom = (xIso hφ H).hom ≫ (RestrictScalarsComplexes σ.toRingEquiv).map (cochainMapOfHom D (ψ x)) :=
    fun x => x_nat hφ H (conj_inter hφ H (hψ x))
  have hsur : Function.Surjective (Sum.inl : PPl D → InvertibleOperatorIndex₃ D 0) := by
    rintro (w | w)
    · exact ⟨w, rfl⟩
    · exact isEmptyElim w
  have hm' := matches_reindex (N' := fun e : Empty => e.elim) Sum.inl hsur
    (fun t : PlaceOutsideLevel D 0 × Fin D.N => (Sum.inl t : HeckeOperatorIndex₆ D c W0 0)) hm
  exact match_R C hφ H (fun t => tC C (Sum.inl t)) (fun t => isChain_tC C (Sum.inl t))
    (U := fun w => cochainMapOfHom D (ψ (Sum.inl (Sum.inl w)))) (N := fun e : Empty => e.elim)
    (opX := fun t => cochainMapOfHom D (ψ (Sum.inr (Sum.inl t)))) (fun j => hI _) (fun e => e.elim) (fun t => hI _) hm'

end ArtinGaloisProofs.LevelZeroFibreOpenness
