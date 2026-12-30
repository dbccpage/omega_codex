import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory ArtinGalois.ZCoh
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormDetTwistShift
variable {L : NumberFieldOddRank} {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₂ L)}

structure CharacterTwist (U : Subgroup (FiniteAdelicGL₁₂ L)) (σ σ' : Representation ℂ (GL (Fin L.N) L.K) V) (c : FiniteAdelicGL₁₂ L →* ℂˣ) : Prop where
  one : ∀ u ∈ U, c u = 1
  eq : ∀ γ v, σ' γ v = (c (iK L γ) : ℂ) • σ γ v

variable {σ σ' : Representation ℂ (GL (Fin L.N) L.K) V} {c : FiniteAdelicGL₁₂ L →* ℂˣ}

theorem CharacterTwist.symm (T : CharacterTwist U σ σ' c) : CharacterTwist U σ' σ c⁻¹ :=
  ⟨fun u hu => by rw [MonoidHom.inv_apply, T.one u hu, inv_one],
   fun γ v => by rw [T.eq, smul_smul, MonoidHom.inv_apply, Units.inv_mul, one_smul]⟩

def mulC (T : CharacterTwist U σ σ' c) : LevelFunctions₂ L (R := ℂ) (M := V) U →ₗ[ℂ] LevelFunctions₂ L (R := ℂ) (M := V) U where
  toFun f := ⟨fun g => (c g : ℂ) • f.1 g, fun u hu g => by
    show (c (g * u) : ℂ) • f.1 (g * u) = _
    rw [f.2 u hu g, map_mul, T.one u hu, mul_one]⟩
  map_add' f f' := Subtype.ext (funext fun g => smul_add _ _ _)
  map_smul' r f := Subtype.ext (funext fun g => smul_comm _ _ _)

def psi (T : CharacterTwist U σ σ' c) : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ') :=
  Rep.ofHom ⟨mulC T, fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show (c g : ℂ) • σ γ (f.1 ((iK L γ)⁻¹ * g)) = σ' γ ((c ((iK L γ)⁻¹ * g) : ℂ) • f.1 ((iK L γ)⁻¹ * g))
    rw [T.eq, map_smul, smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left])⟩

theorem psi_inv (T : CharacterTwist U σ σ' c) : psi T ≫ psi T.symm = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show ((c⁻¹ g : ℂˣ) : ℂ) • (c g : ℂ) • f.1 g = f.1 g
    rw [smul_smul, MonoidHom.inv_apply, Units.inv_mul, one_smul])))

theorem psi_inv' (T : CharacterTwist U σ σ' c) : psi T.symm ≫ psi T = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show (c g : ℂ) • ((c⁻¹ g : ℂˣ) : ℂ) • f.1 g = f.1 g
    rw [smul_smul, MonoidHom.inv_apply, Units.mul_inv, one_smul])))

def twistCohomologyEquiv (T : CharacterTwist U σ σ' c) (i : ℕ) : HcV L U σ i ≃ₗ[ℂ] HcV L U σ' i :=
  ((groupCohomology.functor ℂ (GL (Fin L.N) L.K) i).mapIso ⟨psi T, psi T.symm, psi_inv T, psi_inv' T⟩).toLinearEquiv

theorem cohomologyEnd_smul₄ (a : ℂ) (φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ)) (i : ℕ) :
    CohomologyEndomorphism₃ L U σ (a • φ) i = a • CohomologyEndomorphism₃ L U σ φ i := by
  let A : Rep ℂ (GL (Fin L.N) L.K) := Rep.of (LevelFunctionsRep L U σ)
  let G := GL (Fin L.N) L.K
  have e : groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) (a • φ) =
      a • groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) φ := by
    refine HomologicalComplex.Hom.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun f => funext fun x => ?_))
    rfl
  show (HomologicalComplex.homologyMap (groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) (a • φ)) i).hom = _
  have e2 : HomologicalComplex.homologyMap (a • groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) φ) i =
      a • HomologicalComplex.homologyMap (groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) φ) i := by
    have h := ShortComplex.homologyMap_smul (R := ℂ) ((HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) i).map
      (groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) φ)) a
    refine Eq.trans ?_ h
    unfold HomologicalComplex.homologyMap
    congr 1
  rw [e, e2]
  rfl

def conjOp (T : CharacterTwist U σ σ' c) (t : FiniteAdelicGL₁₂ L) (φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ)) :
    Rep.of (LevelFunctionsRep L U σ') ⟶ Rep.of (LevelFunctionsRep L U σ') := (c t : ℂ) • (psi T.symm ≫ φ ≫ psi T)

theorem isHk_conjOp (T : CharacterTwist U σ σ' c) (t : FiniteAdelicGL₁₂ L) (φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ))
    (h : IsHeckeOperator L U σ t φ) : IsHeckeOperator L U σ' t (conjOp T t φ) := by
  intro F g
  have e := h (mulC T.symm F) g
  show (c t : ℂ) • ((c g : ℂ) • ((φ.hom (mulC T.symm F) : LevelFunctions₂ L (R := ℂ) (M := V) U) : FiniteAdelicGL₁₂ L → V) g) = _
  rw [e, smul_smul, smul_finsum]
  refine finsum_congr fun q => ?_
  rw [smul_finsum]
  refine finsum_congr fun hq => ?_
  obtain ⟨u, rfl⟩ := hq
  obtain ⟨u', hu'⟩ := QuotientGroup.mk_out_eq_mul U ((u : FiniteAdelicGL₁₂ L) * t)
  have hq : (Quotient.out (u • (t : FiniteAdelicGL₁₂ L ⧸ U))) = (u : FiniteAdelicGL₁₂ L) * t * u' := hu'
  show ((c t : ℂ) * (c g : ℂ)) • (((c⁻¹) (g * Quotient.out (u • (t : FiniteAdelicGL₁₂ L ⧸ U))) : ℂˣ) : ℂ) •
    F.1 (g * Quotient.out (u • (t : FiniteAdelicGL₁₂ L ⧸ U))) = _
  have hcq : c (g * Quotient.out (u • (t : FiniteAdelicGL₁₂ L ⧸ U))) = c t * c g := by
    rw [hq, map_mul, map_mul, map_mul, T.one _ u.2, T.one _ u'.2, one_mul, mul_one, mul_comm]
  rw [smul_smul, MonoidHom.inv_apply, hcq, ← Units.val_mul, Units.mul_inv, one_smul]

theorem cohomologyEnd_conjOp_twistCohomologyEquiv (T : CharacterTwist U σ σ' c) (t : FiniteAdelicGL₁₂ L) (φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ)) (i : ℕ)
    (x : HcV L U σ i) : CohomologyEndomorphism₃ L U σ' (conjOp T t φ) i (twistCohomologyEquiv T i x) = (c t : ℂ) • twistCohomologyEquiv T i (CohomologyEndomorphism₃ L U σ φ i x) := by
  rw [conjOp, cohomologyEnd_smul₄, LinearMap.smul_apply]
  congr 1
  have e : psi T ≫ (psi T.symm ≫ φ ≫ psi T) = φ ≫ psi T := by rw [← Category.assoc, psi_inv, Category.id_comp]
  have e2 := congrArg (groupCohomology.functor ℂ (GL (Fin L.N) L.K) i).map e
  rw [(groupCohomology.functor ℂ (GL (Fin L.N) L.K) i).map_comp (psi T),
    (groupCohomology.functor ℂ (GL (Fin L.N) L.K) i).map_comp φ] at e2
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e2) x

theorem hpsi_symm_eq (T : CharacterTwist U σ σ' c) (i : ℕ) : (twistCohomologyEquiv T i).symm = twistCohomologyEquiv T.symm i :=
  LinearEquiv.ext fun _ => rfl

theorem GE_le (T : CharacterTwist U σ σ' c) (S : Set (RamanujanSelberg.Pl L.K)) (A A' : RamanujanSelberg.Pl L.K → Multiset ℂ) (i : ℕ)
    (hA : ∀ w ∉ S, ∀ j : Fin (L.N + 1), ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ t, IsLoc L w j ϖ t → ev L w j (A' w) = (c t : ℂ) * ev L w j (A w))
    (x : HcV L U σ i) (hx : x ∈ GeneralisedEigenspace L U σ S A i) : twistCohomologyEquiv T i x ∈ GeneralisedEigenspace L U σ' S A' i := by
  simp only [GeneralisedEigenspace, Submodule.mem_iInf] at hx ⊢
  intro w hw j ϖ hϖ t ht φ' hφ'
  have h1 := isHk_conjOp T.symm t φ' hφ'
  have h2 := hx w hw j ϖ hϖ t ht _ h1
  rw [Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun a b hab y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, (Commute.pow_pow_self _ a d).eq, Module.End.mul_apply, hy, map_zero])] at h2
  obtain ⟨k, hk⟩ := h2
  refine Submodule.mem_iSup_of_mem k ?_
  rw [LinearMap.mem_ker] at hk ⊢
  have key : ∀ y, (CohomologyEndomorphism₃ L U σ' φ' i - ev L w j (A' w) • 1) (twistCohomologyEquiv T i y) =
      twistCohomologyEquiv T i (((c t : ℂ) • (CohomologyEndomorphism₃ L U σ (conjOp T.symm t φ') i - ev L w j (A w) • 1)) y) := by
    intro y
    obtain ⟨z, rfl⟩ := (twistCohomologyEquiv T.symm i).surjective y
    have hz : twistCohomologyEquiv T i (twistCohomologyEquiv T.symm i z) = z := by rw [← hpsi_symm_eq T, LinearEquiv.apply_symm_apply]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
      cohomologyEnd_conjOp_twistCohomologyEquiv T.symm t φ' i z, hz]
    rw [← hpsi_symm_eq T, LinearEquiv.apply_symm_apply, MonoidHom.inv_apply, smul_sub, smul_smul, Units.mul_inv, one_smul,
      smul_smul, hA w hw j ϖ hϖ t ht]
  have key' : ∀ n y, ((CohomologyEndomorphism₃ L U σ' φ' i - ev L w j (A' w) • 1 : Module.End ℂ (HcV L U σ' i)) ^ n) (twistCohomologyEquiv T i y) =
      twistCohomologyEquiv T i ((((c t : ℂ) • (CohomologyEndomorphism₃ L U σ (conjOp T.symm t φ') i - ev L w j (A w) • 1) : Module.End ℂ (HcV L U σ i)) ^ n) y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, key, ih]
  rw [key', smul_pow, LinearMap.smul_apply, hk, smul_zero, map_zero]

end ArtinGaloisProofs.NormDetTwistShift
