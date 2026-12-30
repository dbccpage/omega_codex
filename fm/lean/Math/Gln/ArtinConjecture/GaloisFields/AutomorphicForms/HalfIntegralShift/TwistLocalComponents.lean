import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.FixedVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix ArtinGalois.ZCoh InfinitePlace.Completion
open ArtinGalois.Fam.F8B_hk2 (uF uC IsUnitaryHeckeCharacter₆ toG)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
variable {L : NumberFieldOddRank} [IsTotallyComplex L.K] {ℓ : ℕ} {k : InfinitePlace L.K → ℤ} {ρ : (RamanujanSelberg.Ad L.K)ˣ →* Circle}

theorem character_localIdele_eq_one_of_congruent (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) {w : RamanujanSelberg.Pl L.K} {x : (w.adicCompletion L.K)ˣ} (hx : x ∈ UnitsCongruentOne₂ ℓ w) :
    ρ (uF w x) = 1 := by
  rw [hρ _ (mem_G0.2 fun v => ?_), infinityTypeCharacter_val]
  · refine Finset.prod_eq_one fun w' _ => ?_
    rw [show eu w' (uF w x) = 1 from Units.ext ?_, map_one, _root_.one_zpow]
    show ringEquivComplexOfIsComplex (cx w') (((uF w x : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).1 w') = 1
    rw [localIdele_infinite_eq_one]; exact map_one _
  · by_cases h : v = w
    · subst h
      have e : fv v (uF v x) = x := Units.ext (by
        show ((uF v x : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).2 v = _
        rw [localIdele_finite_component, dif_pos rfl])
      rw [e]; exact hx
    · have e : fv v (uF w x) = 1 := Units.ext (by
        show ((uF w x : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).2 v = _
        rw [localIdele_finite_component, dif_neg h]; rfl)
      rw [e]; exact one_mem _

def localCharacterComponent (ρ : (RamanujanSelberg.Ad L.K)ˣ →* Circle) (w : RamanujanSelberg.Pl L.K) : (LocalCorrespondence.lf w).Kˣ →* ℂˣ :=
  Circle.toUnits.comp (ρ.comp (ArtinGaloisProofs.F8B_hk2.localIdeleHom w))

theorem localCharacter_val (w : RamanujanSelberg.Pl L.K) (x : (w.adicCompletion L.K)ˣ) : (localCharacterComponent ρ w x : ℂ) = (ρ (uF w x) : ℂ) := rfl

theorem twRep_smooth' (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) (hℓ : ℓ ≠ 0) (w : RamanujanSelberg.Pl L.K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N) (a : σ.V) :
    IsOpen {g | ArtinGaloisProofs.FamilyCount.twRep σ (localCharacterComponent ρ w) g a = a} := by
  rw [isOpen_iff_mem_nhds]
  intro g0 hg0
  have hd : {h : GL' L w | GeneralLinearGroup.det h ∈ UnitsCongruentOne₂ ℓ w} ∈ nhds (1 : GL' L w) := by
    refine ((isOpen_unitsCongruentOne₂ ℓ hℓ w).preimage ?_).mem_nhds (by simp)
    refine Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, ?_⟩
    refine (Units.continuous_coe_inv.matrix_det).congr fun g => ?_
    rw [← map_inv]; rfl
  have hU : {h : GL' L w | σ.π h a = a} ∩ {h : GL' L w | GeneralLinearGroup.det h ∈ UnitsCongruentOne₂ ℓ w} ∈ nhds (1 : GL' L w) :=
    Filter.inter_mem ((σ.smooth a).mem_nhds (by simp)) hd
  rw [← map_mul_left_nhds_one g0]
  refine Filter.mem_map.2 (Filter.mem_of_superset hU ?_)
  rintro h ⟨h1, h2⟩
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hg0 ⊢
  rw [map_mul, Module.End.mul_apply]
  have h3 : ArtinGaloisProofs.FamilyCount.twRep σ (localCharacterComponent ρ w) h a = a := by
    rw [ArtinGaloisProofs.FamilyCount.twRep_apply, localCharacter_val]
    erw [character_localIdele_eq_one_of_congruent hρ h2]
    rw [Circle.coe_one, one_smul]
    exact h1
  rw [h3]
  exact hg0

def twI (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) (hℓ : ℓ ≠ 0) (w : RamanujanSelberg.Pl L.K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N) :
    LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N where
  V := σ.V
  π := ArtinGaloisProofs.FamilyCount.twRep σ (localCharacterComponent ρ w)
  smooth := twRep_smooth' hρ hℓ w σ
  irr := by
    haveI := σ.irr
    exact OrderIso.isSimpleOrder (ArtinGaloisProofs.FamilyCount.subIso σ (localCharacterComponent ρ w))

theorem localComponent_characterTwist (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) (hk : IsUnitaryHeckeCharacter₆ ρ) (hℓ : ℓ ≠ 0) (w : RamanujanSelberg.Pl L.K)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N) {φ : RamanujanSelberg.G L.K L.N → ℂ} (hφ : φ ≠ 0) (h : ArtinGalois.Aut.Loc w φ σ) :
    ArtinGalois.Aut.Loc w (twr ρ φ) (twI hρ hℓ w σ) := by
  obtain ⟨hs, T, hT, heq, hc⟩ := h
  let T' : σ.V →ₗ[ℂ] (RamanujanSelberg.G L.K L.N → ℂ) :=
    { toFun := fun y => twr ρ (T y)
      map_add' := fun a b => funext fun g => by
        show T (a + b) g * _ = _
        rw [map_add, Pi.add_apply, add_mul]; rfl
      map_smul' := fun c a => funext fun g => by
        show T (c • a) g * _ = _
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]; rfl }
  have zero : ∀ ψ : RamanujanSelberg.G L.K L.N → ℂ, twr ρ ψ = 0 → ψ = 0 := fun ψ e => funext fun g =>
    (mul_eq_zero.1 (congrFun e g)).resolve_right (Circle.coe_ne_zero _)
  refine ⟨spherical_characterTwist hρ hk hℓ hs, T', fun e => hT (LinearMap.ext fun y => zero _ (DFunLike.congr_fun e y)),
    fun g y x => ?_, fun y hy => ?_⟩
  · show twr ρ (T (((localCharacterComponent ρ w (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • σ.π g y)) x = twr ρ (T y) (x * RamanujanSelberg.finitePlaceEmbedding w g)
    rw [map_smul, twr, twr, Pi.smul_apply, smul_eq_mul, map_mul GeneralLinearGroup.det, map_mul ρ, Circle.coe_mul,
      ArtinGaloisProofs.e_tw.det_jFin, localCharacter_val]
    erw [heq g y x]
    show _ = T y _ * ((ρ (GeneralLinearGroup.det x) : ℂ) * (ρ (uF w (GeneralLinearGroup.det g)) : ℂ))
    ring
  · have hy' : T y ≠ 0 := fun e => hy (show twr ρ (T y) = 0 by rw [e]; funext g; simp [twr])
    obtain ⟨c1, c2⟩ := hc y hy'
    refine ⟨isCuspForm_characterTwist hk c1, ?_⟩
    filter_upwards [c2, hs, (above_finite (K := L.K) hℓ).compl_mem_cofinite] with u hu ⟨a, ha⟩ hul b hb
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif u
    have hne : twr ρ φ ≠ 0 := fun e => hφ (zero _ e)
    rw [ArtinGaloisProofs.e_tw.sat_unique hne hb (satake_characterTwist hρ hk hul ha hϖ)]
    exact satake_characterTwist hρ hk hul (hu a ha) hϖ

theorem finrank_fix_localTwist (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) (hℓ : ℓ ≠ 0) (w : RamanujanSelberg.Pl L.K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N)
    (U : Subgroup (GL' L w)) (h : ∀ u ∈ U, ρ (uF w (GeneralLinearGroup.det u)) = 1) :
    Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (twI hρ hℓ w σ) U) = Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ U) := by
  have e : (ArtinGalois.CohomologicalHeckeSystems.Fix (twI hρ hℓ w σ) U : Submodule ℂ σ.V) = ArtinGalois.CohomologicalHeckeSystems.Fix σ U := by
    ext v
    rw [mem_fix]
    refine Iff.trans ?_ mem_fix.symm
    refine forall₂_congr fun u hu => ?_
    show ((localCharacterComponent ρ w (GeneralLinearGroup.det u) : ℂˣ) : ℂ) • σ.π u v = v ↔ _
    rw [localCharacter_val]
    erw [h u hu]
    rw [Circle.coe_one, one_smul]
  exact congrArg (fun W : Submodule ℂ σ.V => Module.finrank ℂ W) e

end ArtinGaloisProofs.HalfIntegralShiftReduction
