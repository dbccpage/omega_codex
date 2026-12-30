import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.RootsOfUnity
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_F_fam {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) :
    ∃ f : ∀ N : ℕ, (PadicCyclotomicLayer l (N + 1)).toSubalgebra →ₐ[ℚ_[l]] ℂ_[l],
      (∀ (N : ℕ) (w : ℂ_[l]) (hw : w ∈ (PadicCyclotomicLayer l (N + 1)).toSubalgebra), w ^ l ^ (N + 1) = 1 →
        f N ⟨w, hw⟩ = w ^ (PadicInt.toZModPow (N + 1) (u : ℤ_[l])).val) ∧
      ∀ i j (h : (PadicCyclotomicLayer l (i + 1)).toSubalgebra ≤ (PadicCyclotomicLayer l (j + 1)).toSubalgebra),
        f i = (f j).comp (Subalgebra.inclusion h) := by
  have hex : ∀ N : ℕ, ∃ f : PadicCyclotomicLayer l (N + 1) →ₐ[ℚ_[l]] ℂ_[l], ∀ (w : ℂ_[l]) (hw : w ∈ PadicCyclotomicLayer l (N + 1)),
      w ^ l ^ (N + 1) = 1 → f ⟨w, hw⟩ = w ^ (PadicInt.toZModPow (N + 1) (u : ℤ_[l])).val := fun N =>
    exists_algHom_rootOfUnity_eq_pow N _ (G1_E_cop u (N + 1) N.succ_pos)
  choose f hfs using hex
  refine ⟨f, hfs, ?_⟩
  have hle : ∀ i j, i ≤ j → ∀ (x : ℂ_[l]) (hx : x ∈ PadicCyclotomicLayer l (i + 1)) (hx' : x ∈ PadicCyclotomicLayer l (j + 1)),
      f i ⟨x, hx⟩ = f j ⟨x, hx'⟩ := by
    intro i j h x hx hx'
    have key : ∀ (φ₁ φ₂ : PadicCyclotomicLayer l (i + 1) →ₐ[ℚ_[l]] ℂ_[l]),
        (∀ y (hy : y ^ l ^ (i + 1) = 1), φ₁ ⟨y, mem_cyclotomicLayer_of_pow_eq_one hy⟩ = φ₂ ⟨y, mem_cyclotomicLayer_of_pow_eq_one hy⟩) →
        φ₁ = φ₂ := fun φ₁ φ₂ hφ => IntermediateField.adjoin_algHom_ext ℚ_[l] (fun y hy => hφ y hy)
    have hincl : PadicCyclotomicLayer l (i + 1) ≤ PadicCyclotomicLayer l (j + 1) := G1_E_mono (Nat.succ_le_succ h)
    have e := key (f i) ((f j).comp (IntermediateField.inclusion hincl)) (fun y hy => by
      have hy2 : y ^ l ^ (j + 1) = 1 := by
        obtain ⟨k, hk⟩ := pow_dvd_pow l (Nat.succ_le_succ h)
        rw [hk, pow_mul, hy, one_pow]
      rw [AlgHom.comp_apply]
      exact (hfs i y _ hy).trans ((G1_E_pow (u : ℤ_[l]) (Nat.succ_le_succ h) hy).symm.trans
        (hfs j y (hincl (mem_cyclotomicLayer_of_pow_eq_one hy)) hy2).symm))
    exact congrArg (fun g => g ⟨x, hx⟩) e
  intro i j h
  ext x
  rcases le_total i j with hij | hji
  · exact hle i j hij x.1 x.2 (h x.2)
  · exact (hle j i hji x.1 (h x.2) x.2).symm

end PadicSections.G.SectionDatumSenTheory
