import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
open scoped Classical
open NumberField Filter Matrix
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.NumberFieldModelTransfer
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem prod_one (π : Cusp K (Fin n)) {ω : Hecke K} (hω : π.IsCC ω) (v) (hs : (π.loc v).Sph) (h1 : ω.loc v = 1) :
    (RamanujanSelberg.satR π v).prod = 1 := by
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : IsLocalCentralCharacter (π.loc v) (ω.loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 ω hω
  rw [hM α hα]
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨hK, -, -, hH⟩ := RamanujanSelberg.hkL K n v
  have hy' : ∀ k ∈ RamanujanSelberg.KO v n, (π.loc v).π k y = y := fun k hk => hy k (hK ▸ hk)
  have key := (hH (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl).2 (π.loc v) α y hα hy'
  rw [CentralCharacterSatake.dia_eq_scalar] at key
  set T : GLv (Fin n) v := GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) with hT
  have orb : MulAction.orbit (RamanujanSelberg.KO v n) ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = {((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext h
    simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = _
      rw [show k.1 * T = T * k.1 from CentralCharacterSatake.sc_comm _ _]
      exact QuotientGroup.eq.2 (by rw [show (T * k.1)⁻¹ * T = k.1⁻¹ by group]; exact (RamanujanSelberg.KO v n).inv_mem k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [orb, finsum_mem_singleton] at key
  have hm := (RamanujanSelberg.KO v n).inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)))
  generalize hO : Quotient.out ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = O at key hm
  have e1 : O = T * (O⁻¹ * T)⁻¹ := by group
  rw [e1, map_mul, Module.End.mul_apply, hy' _ hm, hc (SymplecticTransfer.unif v)] at key
  rw [CentralCharacterSatake.esymm_card_eq_prod₂] at key
  rw [h1] at key
  exact (smul_left_injective ℂ y0 (by simpa using key)).symm
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
theorem formT0 : FormTOf := by
  intro tr inf cc up tw F _ _ _ k _ σ π hW
  have hk : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  obtain ⟨p, hp, h⟩ := tr F k σ.symm
  obtain ⟨⟨⟨n, ρ⟩, hn, hu⟩, e, hi, hv⟩ := h ⟨⟨2, π⟩, two_pos, hW.1.1⟩
  have e' : n = 2 := e
  subst e'
  have hW2 : QuaternionJacquetLanglands.IsWeightTwo ρ := by
    refine (inf F ρ hu).2 fun τ => ?_
    have h1 := hi (τ.comp (σ : k →+* F))
    have h2 : (τ.comp (σ : k →+* F)).comp (σ.symm : F →+* k) = τ := by ext; simp
    rw [h2] at h1
    exact h1.trans (((inf k π hW.1.1).1 hW.1) _)
  have hcc : ρ.IsCC (Hecke.one F) := by
    refine cc F 2 ρ two_pos hu ?_
    obtain ⟨α, hα⟩ := RankinSelbergTheory.C4.ae_hecke π
    filter_upwards [p.symm.injective.tendsto_cofinite.eventually hα] with v hvv
    obtain ⟨u, rfl⟩ := p.surjective v
    rw [Equiv.symm_apply_apply] at hvv
    have e2 : RamanujanSelberg.satR ρ (p u) = RamanujanSelberg.satR π u := (hv u).2.1 hvv.1
    rw [e2]
    exact NumberFieldModelTransfer.prod_one π hW.2 u hvv.1 (by ext x; simp [Hecke.loc_apply, Hecke.one])
  obtain ⟨φ, h0, hl, hs⟩ := up F ρ hW2 hcc
  obtain ⟨ψ, h1, hk', hw⟩ := tw F φ h0
  have hlev := ModularityStatementComparison.keep_open hk' hl
  refine ⟨ψ, ⟨h1.1, h1.2.1, hw, fun v => ?_⟩, fun v u hiff hS => ?_⟩
  · simp only [ModularityStatementComparison.jFin_eq]
    exact hlev.preimage (ModularityStatementComparison.continuous_kk v)
  · have hpu : p u = v := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
      rw [hp, hiff]
      have : RingOfIntegers.mapRingHom (σ : k →+* F) (RingOfIntegers.mapRingHom (σ.symm : F →+* k) y) = y := by
        ext; simp
      rw [this]
    subst hpu
    have hq : q u = q (p u) := (goodModelTransport_holds k F σ _ u hiff).1
    obtain ⟨h2, h3⟩ := hs (p u) ((hv u).1.2 hS)
    have e2 : RamanujanSelberg.satR ρ (p u) = RamanujanSelberg.satR π u := (hv u).2.1 hS
    refine ⟨ModularityStatementComparison.keep_unr hk' h2, ?_⟩
    have h4 := ModularityStatementComparison.keep_hecke hk' h3
    rw [e2, ← hq] at h4
    exact h4
theorem numberFieldModelExists_holds : NumberFieldModelExists := by
  intro F _ _
  let f : F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let k : Fld := f.fieldRange
  let σ : k ≃+* F := (AlgEquiv.ofInjectiveField f).symm.toRingEquiv
  have : IsAlgClosure k Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  let τ : Qb ≃+* AlgebraicClosure F := IsAlgClosure.equivOfEquiv Qb (AlgebraicClosure F) σ
  have hτ : ∀ x : k, τ x = algebraMap F _ (σ x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap Qb (AlgebraicClosure F) σ x
  let c : ∀ g ∈ Gal k, Γ F := fun g hg => AlgEquiv.ofRingEquiv (f := (τ.symm.trans g.toRingEquiv).trans τ) fun a => by
    obtain ⟨x, rfl⟩ := σ.surjective a
    have h1 : τ.symm (algebraMap F (AlgebraicClosure F) (σ x)) = x := by rw [← hτ, RingEquiv.symm_apply_apply]
    have h2 : g (x : Qb) = x := hg x
    show τ (g (τ.symm _)) = _
    rw [h1, h2, hτ]
  refine ⟨k, σ, τ, fun g => if h : g ∈ Gal k then c g h else 1, hτ, fun g hg z => ?_⟩
  rw [dif_pos hg]
  show τ (g (τ.symm (τ z))) = _
  rw [RingEquiv.symm_apply_apply]
end TotallyRealModularity.NumberFieldModelTransfer
