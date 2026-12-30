import Gln.ArtinConjecture.AllFields.Selmer.Statements
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
  {ρ : Representation R (K : Subgroup (𝔾 p)) M}

theorem exists_mul_tame {q : Marked p} (hq : q.IsDeep K) (hI : q.w.I ≤ (K : Subgroup (𝔾 p))) :
    ∃ v : ℤ_[p], v * q.w.tame q.τ = 1 := by
  obtain ⟨σ, hσ, e⟩ := Place.tame_surjOn hq.moving.not_mem_pPlaces (1 : ℤ_[p])
  obtain ⟨v, hv⟩ := hq.isTau.2 σ ⟨hσ, hI hσ⟩
  exact ⟨v, by rw [mul_comm, ← hv, e]⟩

theorem exists_cocycle_place (hρ : IsFin p ρ) {q : Marked p} (hq : q.IsDeep K) (hu : TrivialOn ρ q.w.I)
    {τ φ : ↥(K : Subgroup (𝔾 p))} (hτ : (τ : 𝔾 p) = q.τ) (hφ : (φ : 𝔾 p) = q.φ) {e : M} (he : ρ φ e = e) :
    ∃ h ∈ Z1 ρ q.w.D, h τ = e := by
  obtain ⟨n, hn⟩ := hρ.torsion
  obtain ⟨ρ', hB⟩ := exists_dual hρ hn
  have := hρ.finite
  have := hB.right.finite
  have hw := hq.moving.not_mem_pPlaces
  obtain ⟨f, hf, h1⟩ := ArtinSoluble.R.ModelComparison₂.exists_injective_singularFinite hq hτ hu
  obtain ⟨f', hf', -⟩ := ArtinSoluble.R.ModelComparison₂.exists_injective_singularFinite hq hτ (ArtinSoluble.R.ModelComparison₂.dual_unram hB hw hu)
  have a := Nat.card_le_card_of_injective f' hf'
  rw [ArtinSoluble.R.ModelComparison₂.card_loc_top hB.flip, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm] at a
  have b := hf.bijective_of_nat_card_le (by
    rw [ArtinSoluble.R.ModelComparison₂.card_loc_top hB, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right a Nat.card_pos))
  obtain ⟨c, hc⟩ := b.2 (⟨_, ArtinSoluble.R.ModelComparison₂.mem_Z0_deep hq.1 hφ hρ.smooth hu he⟩, 0)
  exact ⟨c.1, c.2.1.1, by rw [← h1, hc]⟩

theorem exists_triv_place (hρ : IsFin p ρ) {q : Marked p} (hq : q.IsDeep K) (hD : q.w.D ≤ K) (hu : TrivialOn ρ q.w.I)
    {τ φ : ↥(K : Subgroup (𝔾 p))} (hτ : (τ : 𝔾 p) = q.τ) (hφ : (φ : 𝔾 p) = q.φ)
    {c : ↥(K : Subgroup (𝔾 p)) → ↥(K : Subgroup (𝔾 p)) → M} (hc : c ∈ Z2 ρ q.w.D) {m : M} (he : c τ φ - c φ τ = m - ρ φ m) :
    ∃ u : ↥(K : Subgroup (𝔾 p)) → M, SmoothOn q.w.D u ∧ u τ = m ∧
      ∀ a b : ↥(K : Subgroup (𝔾 p)), ↑a ∈ q.w.D → ↑b ∈ q.w.D → c a b = ρ a (u b) - u (a * b) + u a := by
  have t : IsTorsionKilledByPow p M := hρ.torsion
  have hI : q.w.I ≤ (K : Subgroup (𝔾 p)) := q.w.I_le_D.trans hD
  have hτI : (τ : 𝔾 p) ∈ q.w.I := hτ ▸ hq.isTau.1.1
  have hτD : (τ : 𝔾 p) ∈ q.w.D := q.w.I_le_D hτI
  have hφD : (φ : 𝔾 p) ∈ q.w.D := hφ ▸ hq.isFrob.mem_D
  have comm : τ * φ = φ * τ := Subtype.ext (hq.deep.commute ⟨hτD, τ.2⟩ ⟨hφD, φ.2⟩)
  obtain ⟨v, hv⟩ := exists_mul_tame hq hI
  obtain ⟨u, su, h⟩ := (trace_eq_zero_iff hρ.smooth t hc).1 <| by
    have := inv_deep (isTwist_twist _ _) hq hI (PoitouTate₃.z2_mkQ t hc) hτ hφ
    rw [← map_sub, he, show (coinvRel ρ q.w).mkQ (m - ρ φ m) = 0 from ?_] at this
    · have := congrArg (pmul v) this
      rwa [← pmul_mul (t.quot _), hv, pmul_one (t.quot _), map_zero] at this
    · refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨φ, -m, hφD, ?_⟩)
      rw [mem_epsKer.1 (hq.deep.2 ⟨hφD, φ.2⟩), Units.val_one, pmul_one t, map_neg]; abel
  rw [h _ _ hτD hφD, h _ _ hφD hτD, comm, hu _ hτI] at he
  obtain ⟨k, hk, e⟩ := exists_cocycle_place hρ hq hu hτ hφ (e := m - u τ)
    (by rw [map_sub]; linear_combination (norm := abel) he)
  refine ⟨u + k, su.comp₂ hk.1 (· + ·), by simp [e], fun a b ha hb => ?_⟩
  simp only [h a b ha hb, Pi.add_apply, hk.2 a b ha hb, map_add]; abel

end ArtinAllFieldsProofs.OrderLiftingStep
