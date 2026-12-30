import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConductorOnSupport.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LocalEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConductorCarrier
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem isOpen_maximalCompact₃ (v : RamanujanSelberg.Pl k) : IsOpen ((RamanujanSelberg.KO v r : Subgroup _) : Set (GL (Fin r) (v.adicCompletion k))) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open

theorem isCompact_maximalCompact₆ (v : RamanujanSelberg.Pl k) : IsCompact ((RamanujanSelberg.KO v r : Subgroup _) : Set (GL (Fin r) (v.adicCompletion k))) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact

theorem valuation_entry_le_one_of_mem_maximalCompact {v : RamanujanSelberg.Pl k} {g : GL (Fin r) (v.adicCompletion k)} (hg : g ∈ RamanujanSelberg.KO v r) (i j : Fin r) :
    Valued.v (g.val i j) ≤ 1 := by
  obtain ⟨A, rfl⟩ := hg
  exact (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 k) (K := k) v).1 (A.val i j).2

theorem mul_entry_le {v : RamanujanSelberg.Pl k} (A B : Matrix (Fin r) (Fin r) (v.adicCompletion k)) (c : WithZero (Multiplicative ℤ))
    (hA : ∀ i j, Valued.v (A i j) ≤ 1) (hB : ∀ i j, Valued.v (B i j) ≤ c) (i j : Fin r) :
    Valued.v ((A * B) i j) ≤ c := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [Valuation.map_mul]
  exact le_trans (mul_le_mul' (hA i l) (hB l j)) (by rw [one_mul])

theorem mul_entry_le' {v : RamanujanSelberg.Pl k} (A B : Matrix (Fin r) (Fin r) (v.adicCompletion k)) (c : WithZero (Multiplicative ℤ))
    (hA : ∀ i j, Valued.v (A i j) ≤ c) (hB : ∀ i j, Valued.v (B i j) ≤ 1) (i j : Fin r) :
    Valued.v ((A * B) i j) ≤ c := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [Valuation.map_mul]
  exact le_trans (mul_le_mul' (hA i l) (hB l j)) (by rw [mul_one])

def LocalPrincipalCongruenceSubgroup (v : RamanujanSelberg.Pl k) (r L : ℕ) : Subgroup (GL (Fin r) (v.adicCompletion k)) where
  carrier := {g | g ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v ((g.val - 1) i j) ≤ Valued.v (L : v.adicCompletion k)}
  one_mem' := ⟨(RamanujanSelberg.KO v r).one_mem, fun i j => by simp⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨(RamanujanSelberg.KO v r).mul_mem hg hh, fun i j => ?_⟩
    have e : ((g * h : GL (Fin r) (v.adicCompletion k)).val - 1) = g.val * (h.val - 1) + (g.val - 1) := by
      simp only [Units.val_mul]; noncomm_ring
    rw [e, Matrix.add_apply]
    exact Valuation.map_add_le _ (mul_entry_le _ _ _ (valuation_entry_le_one_of_mem_maximalCompact hg) hh' i j) (hg' i j)
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨(RamanujanSelberg.KO v r).inv_mem hg, fun i j => ?_⟩
    have e : ((g⁻¹ : GL (Fin r) (v.adicCompletion k)).val - 1) = -((g⁻¹ : GL (Fin r) _).val * (g.val - 1)) := by
      rw [Matrix.mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [e, Matrix.neg_apply, Valuation.map_neg]
    exact mul_entry_le _ _ _ (valuation_entry_le_one_of_mem_maximalCompact ((RamanujanSelberg.KO v r).inv_mem hg)) hg' i j

theorem KL_le (v : RamanujanSelberg.Pl k) (L : ℕ) : LocalPrincipalCongruenceSubgroup v r L ≤ RamanujanSelberg.KO v r := fun g hg => hg.1

theorem ball_clopen (v : RamanujanSelberg.Pl k) (L : ℕ) (hL : 0 < L) :
    IsClopen {z : v.adicCompletion k | Valued.v z ≤ Valued.v (L : v.adicCompletion k)} := by
  have hL0 : (L : v.adicCompletion k) ≠ 0 := by exact_mod_cast hL.ne'
  have e : {z : v.adicCompletion k | Valued.v z ≤ Valued.v (L : v.adicCompletion k)} =
      (fun z => z * (L : v.adicCompletion k)⁻¹) ⁻¹' {z : v.adicCompletion k | Valued.v z ≤ 1} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_inv₀]
    have hv : Valued.v (L : v.adicCompletion k) ≠ 0 := (Valuation.ne_zero_iff _).2 hL0
    rw [mul_inv_le_iff₀ (zero_lt_iff.2 hv), one_mul]
  rw [e]
  have hc : IsClopen {z : v.adicCompletion k | Valued.v z ≤ 1} :=
    Valued.isClopen_integer (v.adicCompletion k)
  exact hc.preimage (continuous_id.mul continuous_const)

theorem KL_open (v : RamanujanSelberg.Pl k) (L : ℕ) (hL : 0 < L) : IsOpen (LocalPrincipalCongruenceSubgroup v r L : Set (GL (Fin r) (v.adicCompletion k))) := by
  have e : (LocalPrincipalCongruenceSubgroup v r L : Set (GL (Fin r) (v.adicCompletion k))) = (RamanujanSelberg.KO v r : Set _) ∩
      ⋂ i, ⋂ j, (fun g : GL (Fin r) (v.adicCompletion k) => (g.val - 1) i j) ⁻¹'
        {z | Valued.v z ≤ Valued.v (L : v.adicCompletion k)} := by
    ext g; simp [LocalPrincipalCongruenceSubgroup]
  rw [e]
  refine (isOpen_maximalCompact₃ v).inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  exact (ball_clopen v L hL).isOpen.preimage
    (((Units.continuous_val.matrix_elem i j).sub continuous_const))

theorem KL_cpt (v : RamanujanSelberg.Pl k) (L : ℕ) (hL : 0 < L) : IsCompact (LocalPrincipalCongruenceSubgroup v r L : Set (GL (Fin r) (v.adicCompletion k))) := by
  have e : (LocalPrincipalCongruenceSubgroup v r L : Set (GL (Fin r) (v.adicCompletion k))) = (RamanujanSelberg.KO v r : Set _) ∩
      ⋂ i, ⋂ j, (fun g : GL (Fin r) (v.adicCompletion k) => (g.val - 1) i j) ⁻¹'
        {z | Valued.v z ≤ Valued.v (L : v.adicCompletion k)} := by
    ext g; simp [LocalPrincipalCongruenceSubgroup]
  rw [e]
  refine (isCompact_maximalCompact₆ v).inter_right (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  exact (ball_clopen v L hL).isClosed.preimage
    (((Units.continuous_val.matrix_elem i j).sub continuous_const))

end ArtinGaloisProofs.ConductorCarrier
