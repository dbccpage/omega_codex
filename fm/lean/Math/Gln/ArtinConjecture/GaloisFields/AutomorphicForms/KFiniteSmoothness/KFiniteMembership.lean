import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.FrobeniusReciprocity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.Exponential
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Untwisting.ExponentialDerivative
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.ProductIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.KTypeSmoothness
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

def jAll (K : Type) [Field K] [NumberField K] (n : ℕ) : (AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ) →* AutomorphicRepresentationsGL.GA K (Fin n) :=
  (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)

def JSm {K : Type} [Field K] [NumberField K] {n : ℕ} (ψ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : Prop :=
  ∀ g, ∃ Φ : (AutomorphicRepresentationsGL.CP K → Fin n → Fin n → ℂ) → ℂ,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ {x | ∀ w, (Matrix.of (x w)).det ≠ 0} ∧
      ∀ h, ψ (g * jAll K n h) = Φ (fun w a b => (h w).val a b)

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def InfinitePlaceComponent (v : InfinitePlace D.K) (h : RamanujanSelberg.G D.K D.N) : GL (Fin D.N) ℂ :=
  Matrix.GeneralLinearGroup.map ((ArtinGaloisProofs.CochainHeckeDifferential.eV D j v).toRingHom.comp (RamanujanSelberg.evI v)) h

theorem twistedComponent_eq_ite (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j ι h =
    if Phi D j ι then InfinitePlaceComponent D j (InfinitePlace.mk ι) h
    else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (InfinitePlaceComponent D j (InfinitePlace.mk ι) h)) := by
  unfold twistedInfiniteCoordinate
  split_ifs with hp
  · refine Units.ext (Matrix.ext fun a b => ?_)
    simp only [Matrix.GeneralLinearGroup.map_apply, InfinitePlaceComponent, RingHom.comp_apply]
    rw [ArtinGaloisProofs.CochainHeckeDifferential.ext_rel, if_pos hp]; rfl
  · congr 1
    refine Units.ext (Matrix.ext fun a b => ?_)
    simp only [Matrix.GeneralLinearGroup.map_apply, InfinitePlaceComponent, RingHom.comp_apply]
    rw [ArtinGaloisProofs.CochainHeckeDifferential.ext_rel, if_neg hp]; rfl

theorem coe_Bv_eq_ite {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) (w : AutomorphicRepresentationsGL.CP D.K) (h : RamanujanSelberg.G D.K D.N) :
    (InfinitePlaceComponent D j w.1 h : Matrix (Fin D.N) (Fin D.N) ℂ) = if Phi D j w.1.embedding then ((e h).1.2 w : Matrix _ _ ℂ)
      else ((e h).1.2 w : Matrix _ _ ℂ).map (starRingEnd ℂ) := by
  rw [(he h).2.1 w]
  unfold InfinitePlaceComponent ArtinGaloisProofs.CochainHeckeDifferential.eV
  split_ifs with hp
  · ext a b; rfl
  · ext a b; rfl

theorem unit_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ * A = 1) : Aᵀ * A.map (starRingEnd ℂ) = 1 := by
  have : Aᵀ = Aᴴ.map (starRingEnd ℂ) := by ext a b; simp [Matrix.conjTranspose_apply]
  rw [this, ← Matrix.map_mul, hA, Matrix.map_one _ (map_zero _) (map_one _)]

theorem conjTranspose_Bv_mul_self {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) (w : AutomorphicRepresentationsGL.CP D.K) (h : RamanujanSelberg.G D.K D.N)
    (hu : (e h).1.2 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin D.N)) :
    (InfinitePlaceComponent D j w.1 h : Matrix (Fin D.N) (Fin D.N) ℂ)ᴴ * (InfinitePlaceComponent D j w.1 h : Matrix (Fin D.N) (Fin D.N) ℂ) = 1 := by
  have hA := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hu
  rw [coe_Bv_eq_ite D j he w h]
  split_ifs
  · exact hA
  · have : (((e h).1.2 w : Matrix (Fin D.N) (Fin D.N) ℂ).map (starRingEnd ℂ))ᴴ =
        ((e h).1.2 w : Matrix (Fin D.N) (Fin D.N) ℂ)ᵀ := by ext a b; simp [Matrix.conjTranspose_apply]
    rw [this]; exact unit_conj _ hA

theorem th_conj {n : ℕ} (X : GL (Fin n) ℂ) (hX : (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * X = 1) :
    inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) X) = X := by
  refine Units.ext ?_
  rw [ArtinGaloisProofs.CochainHeckeDifferential.inverseTranspose_val₆]
  have h1 : ((Matrix.GeneralLinearGroup.map (starRingEnd ℂ) X : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)⁻¹ =
      (X : Matrix (Fin n) (Fin n) ℂ)ᵀ := Matrix.inv_eq_left_inv (unit_conj _ hX)
  rw [h1, Matrix.transpose_transpose]

theorem twistedComponent_eq_of_unitary {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) (h : RamanujanSelberg.G D.K D.N)
    (hu : ∀ w, (e h).1.2 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin D.N)) (ι : D.K →+* ℂ) :
    twistedInfiniteCoordinate D j ι h = InfinitePlaceComponent D j (InfinitePlace.mk ι) h := by
  rw [twistedComponent_eq_ite]
  split_ifs
  · rfl
  · exact th_conj _ (conjTranspose_Bv_mul_self D j he ⟨_, ArtinGaloisProofs.CochainHeckeDifferential.isComplex_all D j _⟩ h (hu _))

theorem inUnitaryCompactSubgroup_twc {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) (h : RamanujanSelberg.G D.K D.N)
    (hu : ∀ w, (e h).1.2 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin D.N)) : InUnitaryCompactSubgroup D (fun ι => twistedInfiniteCoordinate D j ι h) := by
  intro ι
  refine ⟨?_, ?_⟩
  · show twistedInfiniteCoordinate D j (cj D ι) h = twistedInfiniteCoordinate D j ι h
    rw [twistedComponent_eq_of_unitary D j he h hu, twistedComponent_eq_of_unitary D j he h hu, ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_eq_conjugate, InfinitePlace.mk_conjugate_eq]
  · show ((twistedInfiniteCoordinate D j ι h : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) ∈ Matrix.unitaryGroup (Fin D.N) ℂ
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, twistedComponent_eq_of_unitary D j he h hu]
    exact conjTranspose_Bv_mul_self D j he ⟨_, ArtinGaloisProofs.CochainHeckeDifferential.isComplex_all D j _⟩ h (hu _)

theorem isInfK_CI {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) {c : AutomorphicRepresentationsGL.GA D.K (Fin D.N)}
    (hc : c ∈ UnitaryWhittaker.AdelicProductDensity.ArchimedeanMaximalCompact₅ D.K D.N) : IsInfK D j (fun ι => twistedInfiniteCoordinate D j ι (e.symm c)) (e.symm c) := by
  refine ⟨fun a b => ?_, fun ι => rfl⟩
  have h2 := (he (e.symm c)).2.2
  rw [e.apply_symm_apply] at h2
  have hc2 : c.2 = 1 := hc.2
  rw [hc2] at h2
  have := congrArg (fun g : GL (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) => (g : Matrix (Fin D.N) (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) a b) h2
  simp only [Units.val_one] at this
  rw [Matrix.one_apply] at this
  rw [this]; rfl

theorem complexComponent_mem_unitary {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} {c : AutomorphicRepresentationsGL.GA D.K (Fin D.N)}
    (hc : c ∈ UnitaryWhittaker.AdelicProductDensity.ArchimedeanMaximalCompact₅ D.K D.N) : ∀ w, (e (e.symm c)).1.2 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin D.N) := fun w => by
  rw [e.apply_symm_apply]; exact (AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 hc.1).2.1 w

include j in
theorem finPart {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) (k : FiniteAdelicGL₁₁ D) :
    IsFinPartA D k (e.symm ((1, k) : AutomorphicRepresentationsGL.GA D.K (Fin D.N))) := by
  set h := e.symm ((1, k) : AutomorphicRepresentationsGL.GA D.K (Fin D.N)) with hh
  have eh : e h = (1, k) := by rw [hh, e.apply_symm_apply]
  intro a b
  refine ⟨?_, ?_⟩
  · funext v
    have hc := ArtinGaloisProofs.CochainHeckeDifferential.isComplex_all D j v
    have h1 := (he h).2.1 ⟨v, hc⟩
    rw [eh] at h1
    have h1' : (1 : GL (Fin D.N) ℂ) = Matrix.GeneralLinearGroup.map
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).toRingHom.comp (RamanujanSelberg.evI v)) h := h1
    have key : (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc) ((h.val a b).1 v) =
        ((1 : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a b := by rw [h1']; rfl
    rw [Units.val_one, Matrix.one_apply] at key
    apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).injective
    rw [key]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab]
      exact (map_one (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc)).symm
    · rw [if_neg hab, if_neg hab]
      exact (map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc)).symm
  · have h2 := (he h).2.2
    rw [eh] at h2
    have h2' : k = Matrix.GeneralLinearGroup.map (RingHom.snd _ _) h := h2
    rw [h2']; rfl

theorem mem_U {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
    (hL : Lev D U Uw S) {m : (hL.2.1.toFinset : Set (RamanujanSelberg.Pl D.K)) → ℕ}
    (hm : ∀ v : (hL.2.1.toFinset : Set (RamanujanSelberg.Pl D.K)), ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v.1 (Fin D.N) (m v), k ∈ Uw v.1)
    {k : FiniteAdelicGL₁₁ D} (hk : k ∈ UnitaryWhittaker.AdelicProductDensity.FiniteAdelicLevelAtS hL.2.1.toFinset D.N m) : k ∈ U := by
  refine (hL.1.1 k).2 fun w => ⟨AutomorphicRepresentationsGL.Loc.cp w k, ?_, rfl⟩
  by_cases hw : w ∈ hL.2.1.toFinset
  · exact hm ⟨w, hw⟩ _ ((Subgroup.mem_iInf.1 hk.2) ⟨w, hw⟩)
  · rw [hL.2.2.1 w (by simpa using hw), (RamanujanSelberg.hkL D.K D.N w).1]
    exact AutomorphicRepresentationsGL.Loc.mem_Kf.1 hk.1 w

theorem fin_mem {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) {Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hR : ArtinGalois.AutomorphyLiftingGlobalData.Rel e φ Pi) {U Uw S} (hL : Lev D U Uw S) {M : Submodule ℂ (RamanujanSelberg.G D.K D.N → ℂ)}
    (hM : IsKFiniteLevelSubspace D j U φ M) {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : F ∈ M) : (fun g => F (e.symm g)) ∈ Pi.fin := by
  refine ⟨hR.1 F (hM.1 hF), ?_⟩
  have hm : ∀ v : (hL.2.1.toFinset : Set (RamanujanSelberg.Pl D.K)), ∃ m, ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v.1 (Fin D.N) m, k ∈ Uw v.1 := fun v =>
    SymplecticTransfer.exists_principalCongruenceSubgroupGL (((hL.2.2.2.1 v.1).1).mem_nhds (one_mem _))
  choose m hm using hm
  refine UnitaryWhittaker.AdelicProductDensity.finU_of_archimedean_of_level_invariant (S := hL.2.1.toFinset) (m := m) ?_ ?_
  · haveI : FiniteDimensional ℂ M := hM.2.1
    refine Submodule.finiteDimensional_of_le
      (S₂ := M.map (LinearMap.funLeft ℂ ℂ (fun g : AutomorphicRepresentationsGL.GA D.K (Fin D.N) => e.symm g))) (Submodule.span_le.2 ?_)
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨fun x => F (x * e.symm c), hM.2.2.2 F hF _ _ (inUnitaryCompactSubgroup_twc D j he _ (complexComponent_mem_unitary D hc)) (isInfK_CI D j he hc), ?_⟩
    funext g
    simp [SymplecticTransfer.rt, LinearMap.funLeft_apply, map_mul]
  · intro k hk
    funext g
    show F (e.symm (g * ((1, k) : AutomorphicRepresentationsGL.GA D.K (Fin D.N)))) = F (e.symm g)
    rw [map_mul]
    exact hM.2.2.1 F hF k (mem_U D hL hm hk) _ _ (finPart D j he k)
end ArtinGaloisProofs.KTypeSmoothness
