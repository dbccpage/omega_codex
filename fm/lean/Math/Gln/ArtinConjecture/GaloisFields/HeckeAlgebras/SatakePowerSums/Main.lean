import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SatakeExpansions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakePowerSums.MinusculeEigenvalue
set_option autoImplicit false
open NumberField IsDedekindDomain Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakePowerSumExpansion
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx

theorem list_pow {X : Type} (L : List X) (f : X → ℕ) (q : ℝ) :
    (L.map fun x => q ^ ((f x : ℕ) : ℤ)).prod = q ^ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, zpow_natCast, pow_add] at ih ⊢
    rw [ih]

theorem locLen_eq (q : ℕ) (ν : (Bool × ℕ+) →₀ ℕ) :
    locLen q ν = q ^ (∑ p ∈ ν.support, (p.2 : ℕ) * ν p) := by
  unfold locLen Finsupp.prod
  rw [← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun p _ => (pow_mul _ _ _).symm

end ArtinGaloisProofs.SatakePowerSumExpansion

open ArtinGaloisProofs.SatakePowerSumExpansion ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx in
theorem ArtinGalois.AutomorphicHeckeAnalysis.SatM.kSat_holds : ArtinGalois.AutomorphicHeckeAnalysis.SatM.SatakeExpansionSymmetricMonomial := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SatM.SatakeExpansionSymmetricMonomial
  intro _ n
  refine ⟨2, fun k _ _ w ϖ hϖ sp ν => ?_⟩
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  set D := ∑ p ∈ ν.support, (p.2 : ℕ) * ν p with hD
  obtain ⟨-, J, c, l, h1, h2, h3⟩ := mono_rep (V := Vat w (N := 2 * n + 1) ϖ) (wt := fun x => x.2.val)
    (P := Pnz) selectComponent (fun b r => esymm_rep w hϖ b r) (fun p => if ¬ sp ∧ Odd (p.2 : ℕ) then 1 else 0)
    (fun p => by split_ifs <;> simp) ν
  have q2 : (2 : ℝ) ≤ ((LocalCorrespondence.lf w).q : ℝ) := SymplecticTransfer.two_le_residueCard₃ (LocalCorrespondence.lf w).v
  have hL : ((locLen (LocalCorrespondence.lf w).q ν : ℕ) : ℝ) = ((LocalCorrespondence.lf w).q : ℝ) ^ D := by
    rw [locLen_eq]; push_cast; rfl
  refine ⟨J, c, fun j => (l j).map fun x => (x.1, RamanujanSelberg.blockScalarDiagonal x.2.val ϖ), ⟨?_, minusculeExponent w ϖ, fun j => ⟨?_, ?_⟩⟩, ?_⟩
  · refine h1.trans ?_
    rw [hL, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith) D
  · intro p hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨a1, a2, a3, -⟩ := antitone_mexp_dia w hϖ (N := 2 * n + 1) x.2.val (Nat.lt_succ_iff.1 x.2.2)
    exact ⟨a1, a2, a3⟩
  · rw [List.map_map]
    have e : ∀ x ∈ l j, ((fun p : Bool × GL (Fin (2 * n + 1)) (w.adicCompletion k) =>
        ((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, minusculeExponent w ϖ p.2 i)) ∘ fun x : Bool × Fin (2 * n + 1 + 1) => (x.1, RamanujanSelberg.blockScalarDiagonal x.2.val ϖ)) x =
        ((LocalCorrespondence.lf w).q : ℝ) ^ ((x.2.val : ℕ) : ℤ) := fun x _ => by
      simp only [Function.comp]
      rw [(antitone_mexp_dia w hϖ x.2.val (Nat.lt_succ_iff.1 x.2.2)).2.2.2]
    rw [List.map_congr_left e, list_pow, hL]
    exact pow_le_pow_right₀ (by linarith) (h2 j)
  · intro a₁ a₂ h₁ h₂
    have := h3 (a₁, a₂) ⟨h₁, h₂⟩
    simp only [List.map_map]
    exact this
