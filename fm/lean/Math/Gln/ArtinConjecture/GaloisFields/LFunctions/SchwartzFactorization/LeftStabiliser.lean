import Gln.ArtinConjecture.GaloisFields.LFunctions.SchwartzFactorization.IntegralVectorEquivariant
import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GrowthAndConvergence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.BlockWeight
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.LaurentPolynomialValue
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.FixedVectorProjection
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Polynomial LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.z6fact2

theorem norm_det_eq_one_of_mem_KO {x : LF} {n : ℕ} {k : x.G n} (hk : k ∈ RamanujanSelberg.KO x.v n) : ‖k.val.det‖ = 1 := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk; exact SymplecticTransfer.norm_det_integralGLSubgroup hk

theorem isOpen_integralGL₅ (x : LF) (n : ℕ) : IsOpen ((RamanujanSelberg.KO x.v n : Subgroup (x.G n)) : Set (x.G n)) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open

theorem isCompact_integralGL₆ (x : LF) (n : ℕ) : IsCompact ((RamanujanSelberg.KO x.v n : Subgroup (x.G n)) : Set (x.G n)) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact

theorem mc_cont {x : LF} {n : ℕ} {σ τ : Irr x n} (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (a : σ.V) (b : τ.V) :
    Continuous fun g : x.G n => B (σ.π g a) b :=
  ((SymplecticTransfer.LB.orb_lc (ArtinGaloisProofs.JacquetAdmissibility.smooth' σ) a).comp fun v => B v b).continuous

def leftStabilizer {x : LF} {n : ℕ} (φ : Fn x n) : Subgroup (x.G n) where
  carrier := {g | lt g φ = φ}
  one_mem' := by funext l; simp [lt]
  mul_mem' := fun {g h} hg hh => by
    show lt (g * h) φ = φ
    have e : lt (g * h) φ = lt g (lt h φ) := by
      funext l; simp only [lt, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [e, hh, hg]
  inv_mem' := fun {g} hg => by
    show lt g⁻¹ φ = φ
    funext l
    have := congrFun hg (g.val * l)
    simp only [lt, inv_inv] at this ⊢
    rw [← this, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem stab_nhds {x : LF} {n : ℕ} {φ : Fn x n} (hφ : φ ∈ MatrixSchwartzSpace x n) :
    IsOpen ((leftStabilizer φ ⊓ RamanujanSelberg.KO x.v n : Subgroup (x.G n)) : Set (x.G n)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hC : IsCompact (tsupport φ) := hφ.2
  obtain ⟨C', hC', hmem⟩ : ∃ C' : Set (Matrix (Fin n) (Fin n) x.K), IsCompact C' ∧
      ∀ k ∈ RamanujanSelberg.KO x.v n, ∀ l ∈ tsupport φ, k.val * l ∈ C' :=
    ⟨_, ((isCompact_integralGL₆ x n).prod hC).image
      ((Units.continuous_val.comp continuous_fst).matrix_mul continuous_snd), fun k hk l hl => ⟨(k, l), ⟨hk, hl⟩, rfl⟩⟩
  have hN : IsOpen {p : x.G n × Matrix (Fin n) (Fin n) x.K | φ (p.1⁻¹.val * p.2) = φ p.2} := by
    have h1 : IsLocallyConstant fun p : x.G n × Matrix (Fin n) (Fin n) x.K => φ (p.1⁻¹.val * p.2) :=
      hφ.1.comp_continuous ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_mul continuous_snd)
    have h2 : IsLocallyConstant fun p : x.G n × Matrix (Fin n) (Fin n) x.K => φ p.2 :=
      hφ.1.comp_continuous continuous_snd
    have := (IsLocallyConstant.comp₂ h1 h2 fun a b : ℂ => a - b).isOpen_fiber 0
    convert this using 1
    ext p; simp [sub_eq_zero]
  obtain ⟨U, V, hU, -, h1U, hCV, hUV⟩ := generalized_tube_lemma isCompact_singleton hC' hN
    (by
      rintro ⟨g, l⟩ ⟨hg, -⟩
      rw [Set.mem_singleton_iff] at hg
      subst hg
      show φ ((1 : x.G n)⁻¹.val * l) = φ l
      simp)
  have key : ∀ g ∈ U, g ∈ RamanujanSelberg.KO x.v n → ∀ l, φ (g⁻¹.val * l) = φ l := by
    intro g hgU hgK l
    by_cases hl : l ∈ C'
    · have := hUV (Set.mk_mem_prod hgU (hCV hl))
      exact this
    · have h0 : φ l = 0 := image_eq_zero_of_notMem_tsupport fun h => hl (by
        have := hmem 1 (RamanujanSelberg.KO x.v n).one_mem l h
        rwa [Units.val_one, Matrix.one_mul] at this)
      have h0' : φ (g⁻¹.val * l) = 0 := image_eq_zero_of_notMem_tsupport fun h => hl (by
        have := hmem g hgK _ h
        rwa [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at this)
      rw [h0, h0']
  refine Filter.mem_of_superset (Filter.inter_mem (hU.mem_nhds (h1U rfl))
    ((isOpen_integralGL₅ x n).mem_nhds (RamanujanSelberg.KO x.v n).one_mem)) ?_
  rintro g ⟨hgU, hgK⟩
  exact Subgroup.mem_inf.2 ⟨funext (key g hgU hgK), hgK⟩

end ArtinGaloisProofs.z6fact2
