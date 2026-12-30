import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralMeasure
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureMeasurability
open ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem orbit_finite (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) :
    (MulAction.orbit (RamanujanSelberg.KO v r) (t : _ ⧸ RamanujanSelberg.KO v r)).Finite := by
  have ho : IsOpen (RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k))) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
  have hc : IsCompact (RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k))) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
  exact CyclicBaseChange.A.DistinguishedPeriods.orbit_fin hc ho t

def Good (φ : RamanujanSelberg.G k r → ℂ) : Prop := Continuous φ ∧ ∀ (a : RationalGeneralLinear k r) g, φ (a.1 * g) = φ g

theorem hecke_eq (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) (φ : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.hecke v t φ g = ∑ h ∈ (orbit_finite v t).toFinset, φ (g * RamanujanSelberg.finitePlaceEmbedding v h.out) :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem hecke_good (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) {φ : RamanujanSelberg.G k r → ℂ} (hφ : Good φ) :
    Good (RamanujanSelberg.hecke v t φ) := by
  have e : RamanujanSelberg.hecke v t φ = fun g => ∑ h ∈ (orbit_finite v t).toFinset, φ (g * RamanujanSelberg.finitePlaceEmbedding v h.out) :=
    funext (hecke_eq v t φ)
  rw [e]
  refine ⟨continuous_finset_sum _ fun h _ => hφ.1.comp (continuous_id.mul continuous_const), fun a g => ?_⟩
  simp only [mul_assoc, hφ.2]

theorem hecke_lin (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) {ι : Type} (u : Finset ι) (a : ι → ℂ)
    (φ : ι → RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v t (fun g => ∑ i ∈ u, a i * φ i g) = fun g => ∑ i ∈ u, a i * RamanujanSelberg.hecke v t (φ i) g := by
  funext g
  rw [hecke_eq]
  simp only [hecke_eq, Finset.mul_sum]
  exact Finset.sum_comm

theorem word_good (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))) {φ : RamanujanSelberg.G k r → ℂ} (hφ : Good φ) :
    Good (l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) φ) := by
  induction l with
  | nil => exact hφ
  | cons p l ih => exact hecke_good p.1 p.2 ih

theorem word_lin (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))) {ι : Type} (u : Finset ι) (a : ι → ℂ)
    (φ : ι → RamanujanSelberg.G k r → ℂ) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun g => ∑ i ∈ u, a i * φ i g) =
      fun g => ∑ i ∈ u, a i * l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (φ i) g := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldr_cons]
    rw [ih, hecke_lin]

end ArtinGaloisProofs.SpectralMeasureMeasurability
