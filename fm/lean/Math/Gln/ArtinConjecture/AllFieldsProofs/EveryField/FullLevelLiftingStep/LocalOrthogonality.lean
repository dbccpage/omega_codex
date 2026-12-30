import Gln.ArtinConjecture.AllFields.Selmer.Statements
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
  {ρ : Representation R (K : Subgroup (𝔾 p)) M}

open ArtinAllFields.Gal.Framed ArtinSoluble.R.ModelComparison₂ in
private theorem exists_cocycle_orth (hρ : IsFin p ρ) {q : Marked p} (hq : q.IsDeep K) (hu : TrivialOn ρ q.w.I)
    {τ φ : ↥(K : Subgroup (𝔾 p))} (hτ : (τ : 𝔾 p) = q.τ) (hφ : (φ : 𝔾 p) = q.φ) {e : M} (he : ρ φ e = e) :
    ∃ h ∈ Z1 ρ q.w.D, h τ = e := by
  obtain ⟨n, hn⟩ := hρ.torsion
  obtain ⟨ρ', hB⟩ := exists_dual hρ hn
  have := hρ.finite
  have := hB.right.finite
  have hw := hq.moving.not_mem_pPlaces
  obtain ⟨f, hf, e⟩ := exists_injective_singularFinite hq hτ hu
  obtain ⟨f', hf', -⟩ := exists_injective_singularFinite hq hτ (dual_unram hB hw hu)
  have a := Nat.card_le_card_of_injective f' hf'
  rw [card_loc_top hB.flip, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm] at a
  have b := hf.bijective_of_nat_card_le (by
    rw [card_loc_top hB, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right a Nat.card_pos))
  obtain ⟨c, hc⟩ := b.2 (⟨_, mem_Z0_deep hq.1 hφ hρ.smooth hu he⟩, 0)
  exact ⟨c.1, c.2.1.1, by rw [← e, hc]⟩

theorem of_orth_place (hρ : IsFin p ρ) {q : Marked p} (hq : q.IsDeep K) (hD : q.w.D ≤ K) (hu : TrivialOn ρ q.w.I)
    {τ φ : ↥(K : Subgroup (𝔾 p))} (hτ : (τ : 𝔾 p) = q.τ) (hφ : (φ : 𝔾 p) = q.φ) {a : ℕ}
    {ρ' : Representation ℤ (K : Subgroup (𝔾 p)) (M →+ ZMod (p ^ a))} (hB : IsDual ρ ρ' AddMonoidHom.eval)
    {y : ↥(K : Subgroup (𝔾 p)) → (M →+ ZMod (p ^ a))} (hy : y ∈ Z1 ρ' q.w.D) (N : Submodule R M)
    (o : ∀ h ∈ Z1 ρ q.w.D, h τ ∈ N → pair q.w AddMonoidHom.eval h y = 0) :
    y τ = 0 ∧ ∀ m ∈ N, ρ φ m = m → y φ m = 0 := by
  have hw := hq.moving.not_mem_pPlaces
  have hI : (τ : 𝔾 p) ∈ q.w.I := hτ ▸ hq.isTau.1.1
  have key : ∀ h ∈ Z1 ρ q.w.D, h τ ∈ N → y φ (h τ) = ρ' φ (y τ) (h φ) := by
    intro h hh hN
    have := pair_deep hB.1 hq (q.w.I_le_D.trans hD) hh hy hτ hφ
    rw [o h hh hN, map_zero, ArtinSoluble.R.ModelComparison₂.dual_unram hB hw hu _ hI] at this
    exact sub_eq_zero.1 this.symm
  have z : ρ' φ (y τ) = 0 := AddMonoidHom.ext fun m => by
    obtain ⟨n, hn⟩ := hρ.torsion
    obtain ⟨h, hh, h0, rfl⟩ := exists_unramified_cocycle_frobenius_eq (L := K) (H := q.w.D) (inf_comm _ _) (φ := φ) (hφ ▸ hq.isFrob)
      ⟨hρ.smooth, hn, fun g hg => hu g hg.2⟩ m
    have e := h0 τ ⟨q.w.I_le_D hI, hI⟩
    rw [← key h hh (e ▸ zero_mem _), e, map_zero]; rfl
  refine ⟨by simpa using congrArg (ρ' φ⁻¹) z, fun e hN he => ?_⟩
  obtain ⟨h, hh, rfl⟩ := exists_cocycle_orth hρ hq hu hτ hφ he
  rw [key h hh hN, z]; rfl

end ArtinAllFieldsProofs.OrderLiftingStep
