import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.Lemmas
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.IsometricExtension
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_G_alg {l : ℕ} [Fact l.Prime] :
    Algebra.IsAlgebraic ℚ_[l] (⨆ N : ℕ, PadicCyclotomicLayer l (N + 1) : IntermediateField ℚ_[l] ℂ_[l]) := by
  have hmon : Monotone fun N : ℕ => PadicCyclotomicLayer l (N + 1) := fun i j h => G1_E_mono (Nat.succ_le_succ h)
  constructor
  intro x
  have hx : (x : ℂ_[l]) ∈ ((⨆ N : ℕ, PadicCyclotomicLayer l (N + 1) : IntermediateField ℚ_[l] ℂ_[l]) : Set ℂ_[l]) := x.2
  rw [IntermediateField.coe_iSup_of_directed hmon.directed_le, Set.mem_iUnion] at hx
  obtain ⟨N, hN⟩ := hx
  have := G0_B_fin l (N + 1)
  have h1 : IsAlgebraic ℚ_[l] (⟨x, hN⟩ : PadicCyclotomicLayer l (N + 1)) := Algebra.IsAlgebraic.isAlgebraic _
  have h2 : IsAlgebraic ℚ_[l] (x : ℂ_[l]) := (IntermediateField.isAlgebraic_iff (x := (⟨x, hN⟩ : PadicCyclotomicLayer l (N + 1)))).1 h1
  exact IntermediateField.isAlgebraic_iff.2 h2

theorem G1_G_sigma {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) : ∃ σ : Au l, Iso σ ∧
    ∀ (N : ℕ) (w : ℂ_[l]), w ^ l ^ (N + 1) = 1 → σ w = w ^ (PadicInt.toZModPow (N + 1) (u : ℤ_[l])).val := by
  obtain ⟨f, hfs, hf⟩ := G1_F_fam u
  have hmon : Monotone fun N : ℕ => PadicCyclotomicLayer l (N + 1) := fun i j h => G1_E_mono (Nat.succ_le_succ h)
  let K : ℕ → Subalgebra ℚ_[l] ℂ_[l] := fun N => (PadicCyclotomicLayer l (N + 1)).toSubalgebra
  have hmonK : Monotone K := fun i j h => (IntermediateField.toSubalgebra_le_toSubalgebra).2 (hmon h)
  have dirK : Directed (· ≤ ·) K := hmonK.directed_le
  let T : IntermediateField ℚ_[l] ℂ_[l] := ⨆ N : ℕ, PadicCyclotomicLayer l (N + 1)
  have hTs : T.toSubalgebra ≤ ⨆ N, K N := (IntermediateField.toSubalgebra_iSup_of_directed hmon.directed_le).le
  let F : T.toSubalgebra →ₐ[ℚ_[l]] ℂ_[l] := Subalgebra.iSupLift K dirK f hf T.toSubalgebra hTs
  obtain ⟨σ, hσ, hσF⟩ := exists_isometric_aut_extending T F G1_G_alg
  refine ⟨σ, hσ, fun N w hw => ?_⟩
  have hwN : w ∈ PadicCyclotomicLayer l (N + 1) := mem_cyclotomicLayer_of_pow_eq_one hw
  have hwT : w ∈ T := (le_iSup (fun N : ℕ => PadicCyclotomicLayer l (N + 1)) N) hwN
  have e1 : σ w = F ⟨w, hwT⟩ := hσF ⟨w, hwT⟩
  have e2 : F ⟨w, hwT⟩ = f N ⟨w, hwN⟩ := Subalgebra.iSupLift_of_mem (K := K) (dir := dirK) (f := f) (hf := hf)
    (T := T.toSubalgebra) (hT := hTs) (i := N) (⟨w, hwT⟩ : T.toSubalgebra) hwN
  rw [e1, e2]
  exact hfs N w hwN hw

end PadicSections.G.SectionDatumSenTheory
