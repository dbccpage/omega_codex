import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.TwistedExteriorPower
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.BreakOnComponent
open DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData

section
variable {p : ℕ} [Fact p.Prime]

theorem res1 {n : ℕ} {H H' : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} (X : GL (Fin n) (PadicAlgClosure p)) (o : IsOpen (H' : Set (Γ p)))
    (le : H' ≤ H) (e : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) :
    (IsCrystallineRep H ρ → IsCrystallineRep H' ρ') ∧ (IsDeRhamLocalRep H ρ → IsDeRhamLocalRep H' ρ') ∧
    (PadicHodge.IsHodgeTateLocal H ρ → PadicHodge.IsHodgeTateLocal H' ρ' ∧ ∀ γ M, HasHodgeTateWeightMultiset H ρ γ M ↔ HasHodgeTateWeightMultiset H' ρ' γ M) ∧
    ∀ r N, PadicHodge.IsWeilDeligneRepOf H ρ r N → PadicHodge.IsWeilDeligneRepOf H' ρ' r N := by
  have h := (PadicHodge.local_admissibility_laws p).res n H H' ρ ρ' X 1 o (fun g hg => by simpa using le hg) (fun g hg => by simpa using e g hg)
  simp only [inv_one, one_mul, mul_one] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem slopes_iff {m : ℕ} (hSU : SlopesUniq) {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p m} {r N} (h : PadicHodge.IsWeilDeligneRepOf H W r N)
    (s : Multiset ℝ) : Slopes H W s ↔ ∀ γ ∈ H, ∀ f : ℕ, 0 < f → PadicHodge.Deg γ 0 f →
      s = ((r γ).charpoly.roots).map fun α => Real.logb p ‖α‖ / f := by
  constructor
  · rintro ⟨r1, N1, h1, hs⟩ γ hγ f hf hd
    rw [hs γ hγ f hf hd, (hSU p m H W).1 r1 N1 r N h1 h γ hγ 0 f hd]
  · intro hs
    exact ⟨r, N, h, hs⟩

theorem slopes_tr {m : ℕ} (hSU : SlopesUniq) {H : Subgroup (Γ p)} {A B : LocalGaloisMatrixFunction p m} {rA rB NA NB}
    (hA : PadicHodge.IsWeilDeligneRepOf H A rA NA) (hB : PadicHodge.IsWeilDeligneRepOf H B rB NB) (e : ∀ γ ∈ H, ∀ f : ℕ, PadicHodge.Deg γ 0 f → rA γ = rB γ)
    (s : Multiset ℝ) : Slopes H A s → Slopes H B s := by
  rw [slopes_iff hSU hA, slopes_iff hSU hB]
  intro h γ hγ f hf hd
  rw [h γ hγ f hf hd, e γ hγ f hd]

theorem ht_unique {m : ℕ} {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p m} {γ : Γ p} {M M' : Multiset ℤ}
    (h : HasHodgeTateWeightMultiset H W γ M) (h' : HasHodgeTateWeightMultiset H W γ M') : M = M' :=
  Multiset.ext.mpr fun a => by rw [h a, h' a]

end
end ArtinGaloisProofs.BreakOnComponent
