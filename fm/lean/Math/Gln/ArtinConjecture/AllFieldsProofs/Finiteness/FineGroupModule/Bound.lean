import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.AcyclicCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFields.Ch

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

omit [Fact p.Prime] [NumberField K] in
theorem allow_empty (X : Side p K) (T : Set (Pl K)) : X.allow T ⟨∅, ∅⟩ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, h, _⟩, _⟩ => h

theorem exists_bound_low (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (s : ℕ) : ∃ Bd, ∀ (R F : Type) [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup F] [Module R F] (S T : Set (Pl K)) (w : GA K n → Rˣ), (p : R) = 0 → IsLev p S → IsLev p T → S ⊆ T → T.ncard ≤ s →
    ExactAbove (Hyp.low (⟨F, pi p S T (piZero X 𝔫 S R F w), ∅, ∅⟩ : Hyp n R X T)).Ch Bd := by
  obtain ⟨Bd, hBd⟩ := bounded_smooth n s (deg K)
  refine ⟨Bd, fun R F _ _ _ _ S T w hp lS lT le hs => ?_⟩
  obtain ⟨v, hv⟩ := X.nonempty.1
  have nil : IsNilpotent (p : R) := ⟨1, by simp [hp]⟩
  have gf : GrpFree p {v} (coef T (cong p K n) (pi p S T (piZero X 𝔫 S R F w))) := by
    rw [coef_pi le]
    exact grpFree X 𝔫 lS (Set.singleton_subset_iff.2 (X.nonempty.2.1 hv)) w
  have := hBd p K R F X T lT nil hs le_rfl (cong p K n) (pi p S T (piZero X 𝔫 S R F w)) v isLv_congruence_group gf ∅ (Or.inl rfl)
  show ExactAbove (X.sys (coef T (cong p K n) (pi p S T (piZero X 𝔫 S R F w))) (X.allow T ⟨∅, ∅⟩)).Ch Bd
  rw [allow_empty]
  exact this

theorem exists_bound_high (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) (R F : Type) [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup F] [Module R F] (S T : Set (Pl K)) (w : GA K n → Rˣ) (hp : (p : R) = 0) (lS : IsLev p S) (lT : IsLev p T)
    (le : S ⊆ T) : ∃ b, ExactAbove ((⟨F, pi p S T (piZero X 𝔫 S R F w), ∅, ∅⟩ : Hyp n R X T).high 1 {true}).Ch b := by
  obtain ⟨b, hb⟩ := control_smooth n T.ncard (deg K)
  have nil : IsNilpotent (p : R) := ⟨1, by simp [hp]⟩
  have gf : GrpFree p X.P (coef T (cong p K n) (pi p S T (piZero X 𝔫 S R F w))) := by
    rw [coef_pi le]
    exact grpFree X 𝔫 lS X.nonempty.2.1 w
  exact ⟨b, hb p K R F X T lT nil le_rfl le_rfl (pi p S T (piZero X 𝔫 S R F w)) gf ⟨∅, ∅⟩ true pos (by simp [IsProper]) rfl⟩

end ArtinAllFieldsProofs.FineGroupModule
