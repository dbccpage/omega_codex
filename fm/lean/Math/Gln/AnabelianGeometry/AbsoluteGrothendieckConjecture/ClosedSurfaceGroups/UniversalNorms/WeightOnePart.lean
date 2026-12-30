import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.FibreCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.StableSubspaceFixedVectors

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.UniversalNormsCuspSpan
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_smul_eq_chi_mul_rootOfUnity_tate (hp : 3 ≤ p) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {N : ℕ} (hN : N ≠ 0)
    {x : ℂ_[p]} (hx : ∀ σ ∈ H, ∃ ψ : ℂ_[p], ψ ^ N = 1 ∧ σ • x = chi p (σ : padicAbsGaloisGroup p) * ψ * x) : x = 0 := by
  by_contra h0
  refine inv_ne_zero (pow_ne_zero N h0) (tate_eq_zero_of_weight_ne_zero p hp hH (k := N) (Int.natCast_ne_zero.2 hN) fun σ hσ => ?_)
  obtain ⟨ψ, h1, h2⟩ := hx σ hσ
  have e : σ • (x ^ N)⁻¹ = ((σ • x) ^ N)⁻¹ := by
    have := map_inv₀ (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (x ^ N)
    rw [map_pow] at this
    exact this
  rw [e, h2, ← chi_pow_eq_cyclotomicCharPow, mul_pow, mul_pow, h1, mul_one, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ (chi_inertia_ne_zero₂ p σ))]

theorem weight_mul_mem_span_of_fixed_dotProduct (hp : 3 ≤ p) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {N : ℕ} (hN : N ≠ 0)
    {n q : ℕ} (w : Fin n → ℕ) (hw : ∀ l, w l ≤ 1) (x : Fin q → Fin n → ℂ_[p])
    (hx : ∀ σ ∈ H, ∀ f, ∃ ψ : ℂ_[p], ψ ^ N = 1 ∧
      ∀ l, chi p (σ : padicAbsGaloisGroup p) ^ w l * σ • x f l = chi p (σ : padicAbsGaloisGroup p) * ψ * x f l) (z : Fin n → ℂ_[p])
    (hz : ∀ a : Fin n → ℂ_[p], (∀ l, w l = 0 → a l = 0) → (∀ σ ∈ H, ∀ l, σ • a l = a l) → (∀ f, a ⬝ᵥ x f = 0) →
      a ⬝ᵥ z = 0) : (fun l => (w l : ℂ_[p]) * z l) ∈ Submodule.span ℂ_[p] (Set.range x) := by
  classical
  have hw' := fun l => Nat.le_one_iff_eq_zero_or_eq_one.1 (hw l)
  have h0 : ∀ f l, w l = 0 → x f l = 0 := fun f l hl => eq_zero_of_smul_eq_chi_mul_rootOfUnity_tate hp hH hN fun σ hσ => by
    obtain ⟨ψ, h1, h2⟩ := hx σ hσ f
    exact ⟨ψ, h1, by simpa [hl] using h2 l⟩
  let A : Submodule ℂ_[p] (Fin n → ℂ_[p]) :=
    { carrier := {a | (∀ l, w l = 0 → a l = 0) ∧ ∀ f, a ⬝ᵥ x f = 0}
      add_mem' := fun ha hb => ⟨fun l hl => by simp [ha.1 l hl, hb.1 l hl], fun f => by
        rw [add_dotProduct, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun f => zero_dotProduct _⟩
      smul_mem' := fun c a ha => ⟨fun l hl => by simp [ha.1 l hl], fun f => by
        rw [smul_dotProduct, ha.2, smul_zero]⟩ }
  have hA : ∀ σ ∈ H, ∀ a ∈ A, (fun l => σ • a l) ∈ A := by
    intro σ hσ a ha
    refine ⟨fun l hl => by simp only [ha.1 l hl, inertia_smul_zero₄], fun f => ?_⟩
    obtain ⟨ψ, h1, h2⟩ := hx σ hσ f
    have hψ : ψ ≠ 0 := fun h => by simp [h, hN] at h1
    have e := RingHom.map_dotProduct (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) a (x f)
    rw [ha.2, map_zero] at e
    refine mul_left_cancel₀ hψ ?_
    rw [mul_zero, e, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ψ * (σ • a l * x f l) = σ • a l * σ • x f l
    rcases hw' l with hl | hl
    · simp [ha.1 l hl, inertia_smul_zero₄]
    · have h3 := h2 l
      rw [hl, pow_one, mul_assoc] at h3
      rw [mul_left_cancel₀ (chi_inertia_ne_zero₂ p σ) h3]
      ring
  have hk : ∀ a ∈ A, a ⬝ᵥ z = 0 := fun a ha => by
    refine Submodule.span_induction (p := fun a _ => a ⬝ᵥ z = 0) (fun b hb => hz b hb.1.1 hb.2 hb.1.2)
      (zero_dotProduct _) (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
      (fun c a _ ha => by rw [smul_dotProduct, ha, smul_zero]) (le_span_fixed_vectors_of_stable₂ p H A hA ha)
  by_contra hn
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hn
  have e : ∀ u : Fin n → ℂ_[p], (fun l => (w l : ℂ_[p]) * φ (Pi.single l 1)) ⬝ᵥ u =
      φ fun l => (w l : ℂ_[p]) * u l := fun u => by
    rw [← Finset.univ_sum_single fun l => (w l : ℂ_[p]) * u l, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (Pi.single l ((w l : ℂ_[p]) * u l) : Fin n → ℂ_[p]) = ((w l : ℂ_[p]) * u l) • Pi.single l 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    ring
  refine h1 ((e z).symm.trans (hk _ ⟨fun l hl => by simp [hl], fun f => ?_⟩))
  rw [e, show (fun l => (w l : ℂ_[p]) * x f l) = x f from funext fun l => by
    rcases hw' l with hl | hl
    · rw [h0 f l hl, mul_zero]
    · simp [hl]]
  exact h2 (Submodule.subset_span ⟨f, rfl⟩)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.UniversalNormsCuspSpan
