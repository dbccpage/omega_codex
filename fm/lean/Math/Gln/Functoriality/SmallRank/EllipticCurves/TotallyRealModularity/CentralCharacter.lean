import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.CentralCharacterSatake
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem esymm_card (s : Multiset ℂ) : s.esymm s.card = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]
theorem esymm_card_eq_prod₂ (α : Fin n → ℂ) : (ms α).esymm n = (ms α).prod := by
  have c : (ms α).card = n := by simp [ms]
  have := esymm_card (ms α)
  rwa [c] at this
theorem sc_val (t : (AdelicSymplecticBasics.Fv K v)ˣ) : (GeneralLinearGroup.scalar (Fin n) t : GLv (Fin n) v).val = diagonal fun _ => t.val := rfl
theorem sc_k (v) (u : (AdelicSymplecticBasics.Fv K v)ˣ) (hu : ‖u.val‖ = 1) :
    GeneralLinearGroup.scalar (Fin n) u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
  · rw [sc_val]
    by_cases h : i = j
    · subst h; rw [diagonal_apply_eq, hu]
    · rw [diagonal_apply_ne _ h]; simp
  · rw [sc_val, det_diagonal]; simp [hu]
theorem dia_eq_scalar (t : (AdelicSymplecticBasics.Fv K v)ˣ) : (RamanujanSelberg.blockScalarDiagonal n t : GLv (Fin n) v) = GeneralLinearGroup.scalar (Fin n) t := by
  refine Units.ext ?_
  rw [sc_val]
  show diagonal _ = diagonal _
  congr 1; funext a; simp
theorem sc_comm (t : (AdelicSymplecticBasics.Fv K v)ˣ) (k : GLv (Fin n) v) : k * GeneralLinearGroup.scalar (Fin n) t = GeneralLinearGroup.scalar (Fin n) t * k := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, sc_val]
  ext i j; rw [mul_diagonal, diagonal_mul]; exact mul_comm _ _
theorem loc_one (π : Cusp K (Fin n)) {ω : Hecke K} (hω : π.IsCC ω) (v) (hs : (π.loc v).Sph)
    (hp : (RamanujanSelberg.satR π v).prod = 1) : ω.loc v = 1 := by
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : IsLocalCentralCharacter (π.loc v) (ω.loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 ω hω
  have hpr : (ms α).prod = 1 := by rw [← hM α hα]; exact hp
  obtain ⟨y, y0, hy⟩ := hs
  have hu : ∀ u : (AdelicSymplecticBasics.Fv K v)ˣ, ‖u.val‖ = 1 → ω.loc v u = 1 := fun u h => Units.ext (smul_left_injective ℂ y0 (by
    have := hy _ (sc_k v u h)
    rw [hc u] at this
    simpa using this))
  obtain ⟨hK, -, -, hH⟩ := RamanujanSelberg.hkL K n v
  have hy' : ∀ k ∈ RamanujanSelberg.KO v n, (π.loc v).π k y = y := fun k hk => hy k (hK ▸ hk)
  have key := (hH (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl).2 (π.loc v) α y hα hy'
  rw [dia_eq_scalar] at key
  set T : GLv (Fin n) v := GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) with hT
  have orb : MulAction.orbit (RamanujanSelberg.KO v n) ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = {((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext h
    simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = _
      rw [show k.1 * T = T * k.1 from sc_comm _ _]
      exact QuotientGroup.eq.2 (by rw [show (T * k.1)⁻¹ * T = k.1⁻¹ by group]; exact (RamanujanSelberg.KO v n).inv_mem k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [orb, finsum_mem_singleton] at key
  have hm := (RamanujanSelberg.KO v n).inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)))
  generalize hO : Quotient.out ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = O at key hm
  have e1 : O = T * (O⁻¹ * T)⁻¹ := by group
  rw [e1, map_mul, Module.End.mul_apply, hy' _ hm, hc (SymplecticTransfer.unif v)] at key
  rw [esymm_card_eq_prod₂, hpr] at key
  have e2 : ω.loc v (SymplecticTransfer.unif v) = 1 := Units.ext (smul_left_injective ℂ y0 (by
    simpa using key))
  ext x
  obtain ⟨k, u, h1, rfl⟩ := SymplecticTransfer.exists_unif_zpow x
  simp [map_mul, map_zpow, e2, hu u h1]
theorem cc0 (π : Cusp K (Fin n)) (h : ∀ᶠ v in cofinite, (RamanujanSelberg.satR π v).prod = 1) : π.IsCC (Hecke.one K) := by
  obtain ⟨ω, hω⟩ := π.exists_cc
  obtain ⟨α, hα⟩ := RankinSelbergTheory.C4.ae_hecke π
  have e : ω = Hecke.one K := LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (by
    filter_upwards [h, hα] with v a b
    rw [loc_one π hω v b.1 a]
    ext x
    simp [Hecke.loc_apply, Hecke.one])
  exact e ▸ hω
end TotallyRealModularity.CentralCharacterSatake
