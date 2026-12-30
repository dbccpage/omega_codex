import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.ComplexFibreLatticeLevel
import Gln.Functoriality.SmallRank.Adeles.UnitaryU22.AdelicLattice
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.AdaptedLatticeBasis
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HasseMatrixBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open CategoryTheory.Limits
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
namespace SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace SmoothSourceUnits
theorem unit_of_dvd {R : Type} [CommRing R] {n m e : ℕ} (hn : IsUnit (n : R)) (h : m ∣ n ^ e) : IsUnit (m : R) := by
  have h1 : (m : R) ∣ ((n ^ e : ℕ) : R) := Nat.cast_dvd_cast h
  rw [Nat.cast_pow] at h1
  exact isUnit_of_dvd_unit h1 (hn.pow e)
theorem smooth_src {X Y Z : SmallScheme₄} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Smooth g] : Smooth (f ≫ g) := by
  have : Smooth f := inferInstance
  infer_instance
end SmoothSourceUnits
open SmoothSourceUnits in
theorem famEx_of (hC : CorEx) (hA : MiddleDegreeVanishing.AdaptU) (hE : EtForR) : FamEx := by
  intro F _ _ _ c p q n hq hn R _ _ _ _ s₀ S ω o XC fC b u xj ε hU hp hqp hqne hqn hs₀ hψ hsC hok hnu hsm hpb hR hpt hΓ
    hφ hφ0 hLat
  have hm1 : IsUnit (((principalLevel₄ c.D n q (by omega) (by omega)).m : ℕ) : R) := by
    show IsUnit ((1 : ℕ) : R)
    simp
  have key : ∀ x : {x : u.J × GL (UnitaryLift.EvenUnitaryIndex 2) F × Bool × ℕ // UniformisedCompactification.IsUni x.2.1}, ∃ cor : UniformisedCompactification.Cor p S.f ω,
      (∃ (g' : GL (UnitaryLift.EvenUnitaryIndex 2) F) (T : ℕ), UniformisedCompactification.IsUni g' ∧ UniformisedCompactification.cuspSubspace₂ g' x.1.2.2.1 = UniformisedCompactification.cuspSubspace₂ x.1.2.1 x.1.2.2.1 ∧
        x.1.2.2.2 ≤ T ∧ cor.Adapted u x.1.1 g' x.1.2.2.1 T) ∧ ThetaHasseCompatible o cor := by
    rintro ⟨⟨j, g, one, T₀⟩, hg⟩
    obtain ⟨Λ, hΛ, hfg, hsp, huni, hb⟩ := hLat (xj j)
    obtain ⟨g', a, r, hg', ha, hcw, hT, hal, hmv, hct⟩ :=
      UniformisedCompactification.adaptBasis F Λ q g one T₀ hfg hsp hqp (by omega) huni hg
    obtain ⟨δ, M, M₁, M₂, e, h₁, h₂, hδ, hM, hdv, hmvδ, hK1, hK2, hn1, hn2, hc1, hc2, hcard⟩ := hb a r ha hmv
    have hu0 : IsUnit (M : R) := unit_of_dvd hnu ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdv))
    have hu1 : IsUnit (M₁ : R) := unit_of_dvd hnu ((Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdv))
    have hu2 : IsUnit (M₂ : R) := unit_of_dvd hnu ((Dvd.intro_left _ rfl).trans hdv)
    have hm1' : IsUnit ((((principalLevel₄ c.D n q (by omega) (by omega)).full M₁ h₁).m : ℕ) : R) := by
      show IsUnit (((1 * M₁ : ℕ)) : R)
      simpa using hu1
    have hm2' : IsUnit ((((principalLevel₄ c.D n q (by omega) (by omega)).full M₂ h₂).m : ℕ) : R) := by
      show IsUnit (((1 * M₂ : ℕ)) : R)
      simpa using hu2
    have hok' : ((principalLevel₄ c.D n q (by omega) (by omega)).full M₁ h₁).Ok s₀ := hok
    have hfullLevelValid : ((principalLevel₄ c.D n q (by omega) (by omega)).full M₂ h₂).Ok s₀ := hok
    obtain ⟨S'⟩ := (MiddleDegreeVanishing.SG.Done.shEx c.k c.D _ R s₀ hs₀ hok').1
    obtain ⟨S''⟩ := (MiddleDegreeVanishing.SG.Done.shEx c.k c.D _ R s₀ hs₀ hfullLevelValid).1
    have hsm' : Smooth S'.f := by
      obtain ⟨f, -, _, -, hf⟩ := hE c.k c.D _ M₁ h₁ R s₀ S S' hs₀ hok hm1 hu1 hsm
      rw [← hf.1]
      exact smooth_src f S.f
    have hsm'' : Smooth S''.f := by
      obtain ⟨f, -, _, -, hf⟩ := hE c.k c.D _ M₂ h₂ R s₀ S S'' hs₀ hok hm1 hu2 hsm
      rw [← hf.1]
      exact smooth_src f S.f
    obtain ⟨cor, e', π, hk1, hk2, hπ, hker, hσ, hΔ', hθ, hθr, hcomp⟩ := hC c.k c.D _ _ _ δ R s₀ S S' S'' ω o p hs₀ hok hok'
      hfullLevelValid hm1 hm1' hm2' hK1 hK2 hn1 hn2 hc1 hc2 ⟨M, hM, hu0, hmvδ⟩ hsm hsm' hsm'' hcard
    refine ⟨cor, ⟨g', q ^ r, hg', hcw, hT, ?_⟩, fun ℓ κ _ _ ρ Z h b' s => hcomp ℓ κ ρ Z h b' s⟩
    refine hA F c _ _ R s₀ S S' ω o p cor e' π δ XC fC b u xj j g' a one (q ^ r) ε hU hs₀ hψ hsC hok hok' hn hn rfl hpb hR
      hpt hΓ hφ hφ0 hK1 hc1 hk1 hk2 hπ hker hσ hΔ' hθ hθr ha hal hδ ?_
    intro γ hγ hst
    obtain ⟨hγq, k, hk, ek⟩ := (hΓ j γ).1 hγ
    have hγu : UniformisedCompactification.IsUni γ := AdelicLatticeRationalPoints.uni_core hγq hk ek
    have hcong : ∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v' := fun v hv => by
      obtain ⟨y', hy', e⟩ := AdelicLatticeRationalPoints.lev_core (i := principalLevel₄ c.D n q (by omega) (by omega)) rfl (by show 0 < n; omega) hk ek
        (show v ∈ MiddleDegreeVanishing.rationalAdelicLatticeSet c (xj j) by rw [← hΛ]; exact hv)
      exact ⟨y', by rw [← SetLike.mem_coe, hΛ]; exact hy', e⟩
    have hst' : ∀ v, γ.val *ᵥ v ∈ UniformisedCompactification.cuspSubspace₂ g one ↔ v ∈ UniformisedCompactification.cuspSubspace₂ g one := by rwa [← hcw]
    have hc := hct n γ hγu hst' hcong
    have hau : UniformisedCompactification.IsUni (a * γ * a⁻¹) := UniformisedCompactification.IntegersPrimeTo.uni_mul (UniformisedCompactification.IntegersPrimeTo.uni_mul ha hγu) (UniformisedCompactification.IntegersPrimeTo.uni_inv ha)
    obtain ⟨-, k', hk', e'⟩ := AdelicLatticeRationalPoints.cong_core (x := xj j) (i := principalLevel₄ c.D n q (by omega) (by omega)) rfl
      (by show 0 < n; omega) hau (fun y hy => by
        obtain ⟨v', hv', e⟩ := hc y (by rw [← SetLike.mem_coe, hΛ]; exact hy)
        exact ⟨v', by rw [← hΛ]; exact hv', e⟩)
    exact ⟨k', hk', e'⟩
  choose cf hcf using key
  refine ⟨_, cf, fun j g one T₀ hg => ?_, fun x => (hcf x).2⟩
  obtain ⟨g', T, h1, h2, h3, h4⟩ := (hcf ⟨⟨j, g, one, T₀⟩, hg⟩).1
  exact ⟨g', T, ⟨⟨j, g, one, T₀⟩, hg⟩, h1, h2, h3, h4⟩
end SG
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def UniformisationWithRepresentatives₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F) (i : Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : Sh i s₀) (ω : Coc S.X) (o : HodgeBundleLieFrames₂ S ω)
  (XC : SmallScheme₄) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ S.X), UnitaryLift.Unr F → Function.Injective s₀ →
  Function.Injective (algebraMap R ℂ) → (algebraMap R ℂ).comp s₀ = c.sC → i.Ok s₀ → 10 ≤ i.n → i.r = 0 →
  IsPullback b fC S.f (spm (algebraMap R ℂ)) →
  ∃ (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) (u : UniformisedCompactification.Unif F fC ω b) (xj : u.J → MiddleDegreeVanishing.GUa F), MiddleDegreeVanishing.IsReps c i xj ∧
    (∀ j Z, UniformisedCompactification.IsNeg Z → MiddleDegreeVanishing.IsUniformisedPointOver c S (algebraMap R ℂ) Z (xj j) (u.π j Z ≫ b)) ∧
    (∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F), γ ∈ u.Γ j ↔ γ ∈ MiddleDegreeVanishing.GUq F ∧ ∃ k ∈ MiddleDegreeVanishing.Kof c i, MiddleDegreeVanishing.rationalToAdelicGL₆ γ * (xj j).1 = (xj j).1 * k.1) ∧
    (∀ a j Z, UniformisedCompactification.IsNeg Z → MiddleDegreeVanishing.PhiAt c ε o a (u.π j Z ≫ b) Z (xj j) (u.φ a j Z)) ∧
    ∀ a j Z, UniformisedCompactification.IsNeg Z → ¬ (⊤ ≤ (u.π j Z ≫ b) ⁻¹ᵁ ω.U a) → u.φ a j Z = 0
namespace SmoothModelAtLevel
open LocalizationAwayDedekind ComplexFibreSmooth TorsionCardOrdinaryPoint SmoothStageTransfer
theorem smoothModelData_at (hMA : UniformisedCompactification.MainAbs)
    (hSA : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F → UniformisedCompactification.SiegAll F) (hSmU : MiddleDegreeVanishing.SmU)
    (hVT : UniformisationWithRepresentatives₂) (hFam : FamEx) (hOm : HodgeLineBundleExists) (hHV : HasseVal) (hHO : HasseOrd) (hF : ShField)
    {F : Type} [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F)
    (sQ : 𝓞 c.k →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ) (hσ : σ.comp sQ = c.sC) {p q n : ℕ}
    (hp : p.Prime) (hq : 5 ≤ q) (hn : 10 ≤ n) (hqP : q.Prime) (hqp : q ≠ p) (hqn : q ∣ n)
    (hLat : LatAt c p q n hq hn) :
    SmoothModelData (2 * Module.finrank ℚ F) p c.D (principalLevel₄ c.D n q (by omega) (by omega)) sQ σ := by
  obtain ⟨R, iR, iD, iZ, ψ, s₀, S, hψ, hψs, hft, hok, hs₀, hun, hsm, SC, jM, j, pj, cj, ptj⟩ :=
    stage hSmU hF hU c sQ σ hσ (principalLevel₄ c.D n q (by omega) (by omega)) hqn
  obtain ⟨ω, ⟨o⟩⟩ := hOm c.k c.D _ R s₀ S hs₀ hok
  letI : Algebra R ℂ := (σ.comp ψ).toAlgebra
  have hinj : Function.Injective (algebraMap R ℂ) := σ.injective.comp hψ
  have hcomp : (algebraMap R ℂ).comp s₀ = c.sC := by
    show (σ.comp ψ).comp s₀ = _
    rw [RingHom.comp_assoc, hψs, hσ]
  haveI : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).2 hinj
  have pj' : IsPullback j SC.f S.f (spm (algebraMap R ℂ)) := pj
  obtain ⟨ε, u, xj, hr, hpt, hΓ, hφ, hφ0⟩ := hVT F c _ R s₀ S ω o SC.X SC.f j hU hs₀ hinj hcomp hok hn rfl pj'
  haveI := hsm
  obtain ⟨𝒞, cf, hAd, hCH⟩ := hFam F c p q n hq hn R s₀ S ω o SC.X SC.f j u xj ε hU hp hqP hqp hqn hs₀ hinj hcomp
    hok hun (SmoothOfRelativeDimension.smooth (UniformisedCompactification.domainDim F) S.f) pj' hr hpt hΓ hφ hφ0 hLat
  obtain ⟨-, hqc, hse⟩ := sh_fin S
  haveI : EtaleCohomologyTheory.IsQuasiCompactSeparated S.X := ⟨QuasiCompact.compactSpace_of_compactSpace S.f, sep_of S.f⟩
  obtain ⟨r₂, hr₂, hmain⟩ := hMA F p R S.X SC.X S.f ω SC.f j u 𝒞 cf pj' (hSA F hU) hAd
  unfold SmoothModelData
  refine ⟨R, iR, iD, ψ, s₀, S, hψ, hψs, hft, hok, by rw [dim_eq]; exact hsm, ⟨SC, jM, j, pj, cj, ptj⟩,
    r₂ * (p : R), mul_ne_zero hr₂ (Nat.cast_ne_zero.2 hp.ne_zero), ?_⟩
  intro ℓ κ _ _ ρ hℓ hκ hρ Z h a ha
  rw [map_mul, map_natCast] at hρ
  have hρ₂ := left_ne_zero_of_mul hρ
  have hρp := right_ne_zero_of_mul hρ
  have hnd : ¬ ℓ ∣ p := fun hd => hρp (by rw [← (Nat.prime_dvd_prime_iff_eq hℓ hp).1 hd]; exact hκ)
  obtain ⟨s, hsec, hsv⟩ := hHV c.k c.D _ R s₀ S ω o ℓ κ ρ Z h a hs₀ hok hℓ hκ ha
  refine ⟨ω.nz a s, fun z v _ hv => ord_pt Done.object_baseChange_holds₂ hHO hok.2.2 o hℓ hκ ρ a s hsec hsv z v hv, ?_⟩
  rw [dim_eq]
  exact hmain κ ρ hρ₂ Z h a ha (ℓ - 1) s (by have := hℓ.two_le; omega) hsec
    (fun x => hCH x ℓ κ ρ Z h a s hℓ hκ hnd ha hsec hsv)
end SmoothModelAtLevel
theorem weakLefschetzData_of_correspondence_of_hasse (hMA : UniformisedCompactification.MainAbs)
    (hSA : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F → UniformisedCompactification.SiegAll F) (hSmU : MiddleDegreeVanishing.SmU)
    (hVT : UniformisationWithRepresentatives₂) (hC : CorEx) (hA : MiddleDegreeVanishing.AdaptU) (hE : EtForR) (hLL : LatLev) (hOm : HodgeLineBundleExists) (hHV : HasseVal)
    (hHO : HasseOrd) (hF : ShField) : WeakLefschetzDataAtPrincipalLevels := by
  intro F _ _ _ hU c sQ σ hσ p hp
  obtain ⟨q, hq, hqP, hqp, hLat⟩ := hLL F c p hU hp
  exact ⟨q, by omega, q, hqP.pos, fun n hn hqn =>
    SmoothModelAtLevel.smoothModelData_at hMA hSA hSmU hVT (famEx_of hC hA hE) hOm hHV hHO hF hU c sQ σ hσ hp hq hn hqP hqp hqn (hLat n hn hqn)⟩
end MiddleDegreeVanishing.SG
end
end
