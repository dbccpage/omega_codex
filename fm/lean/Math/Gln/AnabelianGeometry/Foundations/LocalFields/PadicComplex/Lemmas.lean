import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.CyclotomicAction
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

def isometryAlgHom₂ {l : ℕ} [Fact l.Prime] (σ : Au l) (h : Iso σ) : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l] :=
  { σ.toRingHom with commutes' := fun a => G0_A_fixQ σ h a }

def algHomFixedField {l : ℕ} [Fact l.Prime] (φ : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l]) : IntermediateField ℚ_[l] ℂ_[l] :=
  { AlgHom.equalizer φ (AlgHom.id _ _) with
    inv_mem' := fun x hx => by
      simp only [Subalgebra.mem_carrier, AlgHom.mem_equalizer, AlgHom.coe_id, id_eq] at hx ⊢
      rw [map_inv₀, hx] }

theorem mem_algHomFixedField_iff {l : ℕ} [Fact l.Prime] (φ : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l]) (x : ℂ_[l]) :
    x ∈ algHomFixedField φ ↔ φ x = x := AlgHom.mem_equalizer _ _ x

theorem G0_B_fin (l : ℕ) [Fact l.Prime] (N : ℕ) : FiniteDimensional ℚ_[l] (PadicCyclotomicLayer l N) := by
  have hpos : 0 < l ^ N := pow_pos (Fact.out : l.Prime).pos N
  have hS : {z : ℂ_[l] | z ^ l ^ N = 1} = ((Polynomial.nthRoots (l ^ N) (1 : ℂ_[l])).toFinset : Set ℂ_[l]) := by
    ext z; simp [Polynomial.mem_nthRoots hpos]
  have : Finite {z : ℂ_[l] | z ^ l ^ N = 1} := by rw [hS]; exact Finset.finite_toSet _
  apply IntermediateField.finiteDimensional_adjoin
  intro x hx
  refine ⟨Polynomial.X ^ (l ^ N) - 1, Polynomial.monic_X_pow_sub_C 1 hpos.ne', ?_⟩
  simp only [Set.mem_ofPred_eq] at hx
  simp [hx]

theorem isometry_fixes_of_norm_chi_sub_one_le {l : ℕ} [Fact l.Prime] (N : ℕ) (σ : Au l) (h : Iso σ)
    (hc : ‖chi σ - 1‖ ≤ ((l : ℝ) ^ N)⁻¹) : ∀ a ∈ PadicCyclotomicLayer l N, σ a = a := by
  have hle : PadicCyclotomicLayer l N ≤ algHomFixedField (isometryAlgHom₂ σ h) := by
    rw [PadicCyclotomicLayer, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [SetLike.mem_coe, mem_algHomFixedField_iff]
    have := G0_A_chi σ N 1 z hz (by simpa using hc)
    show σ z = z
    simpa using this
  intro a ha
  have := hle ha
  rw [mem_algHomFixedField_iff] at this
  exact this

theorem G0_B_ofFix {l : ℕ} [Fact l.Prime] (N : ℕ) (σ : Au l)
    (hf : ∀ a ∈ PadicCyclotomicLayer l N, σ a = a) : ‖chi σ - 1‖ ≤ ((l : ℝ) ^ N)⁻¹ := by
  set c : ℤ_[l] := ((cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ) : ℤ_[l]) with hcdef
  have e : chi σ - 1 = zc (c - 1) := by simp [chi, hcdef]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; rw [e, norm_padicInt_coe_padicComplex, pow_zero, inv_one]; exact PadicInt.norm_le_one _
  have key : PadicInt.toZModPow N c = 1 := by
    have h1 : 1 < l ^ N := Nat.one_lt_pow hN.ne' (Fact.out : l.Prime).one_lt
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] (l ^ N)
    have hz : ζ ^ l ^ N = 1 := hζ.pow_eq_one
    have hmem : ζ ∈ PadicCyclotomicLayer l N := IntermediateField.subset_adjoin _ _ hz
    have e1 := cyclotomicCharacter.spec l σ ζ hz
    rw [hf ζ hmem] at e1
    have e2 : (PadicInt.toZModPow N c).val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) h1 (by rw [← e1, pow_one])
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow N c), e2, Nat.cast_one]
  have hk : c - 1 ∈ RingHom.ker (PadicInt.toZModPow N : ℤ_[l] →+* ZMod (l ^ N)) := by
    rw [RingHom.mem_ker, map_sub, key, map_one, sub_self]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hk
  rw [e, norm_padicInt_coe_padicComplex]
  simpa [zpow_neg, zpow_natCast] using hk

end PadicSections.G.SectionDatumSenTheory
