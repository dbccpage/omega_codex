import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Varieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Filter Topology Matrix ProP.Family ProP.Family.Varieties ProP.Count ProP.Index ProP.Index.Specialise

def VarietiesSpecialise : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (G : Finset ℂ) (ψ : ℂ → ℂ), IsPeriodMatrix Ω → moduli Ω ⊆ G →
    IsSpecialisation G ψ → ∃ (Ω' : Mat g ℂ) (f : Mat (g + g) ℤ → Mat (g + g) ℤ), IsPeriodMatrix Ω' ∧
      (∀ β β', null Ω' β / null Ω' β' = ψ (null Ω β / null Ω β')) ∧
      (∀ φ, IsHom Ω Ω φ → IsHom Ω' Ω' (f φ)) ∧
      ∀ (l : ℕ) [Fact l.Prime], ∃ γ : Mat (g + g) ℤ_[l], IsUnit γ ∧
        (∀ φ, IsHom Ω Ω φ →
          γ * φ.map (Int.cast : ℤ → ℤ_[l]) = (f φ).map (Int.cast : ℤ → ℤ_[l]) * γ) ∧
        ∀ σ σ', Lifts G ψ σ σ' → (∀ ζ : ℂ, ζ ^ 32 = 1 → σ ζ = ζ) →
          γ * tate l Ω σ = tate l Ω' σ' * γ

theorem exists_tendsto_tate (l : ℕ) [Fact l.Prime] {g U u} {Ω Ω' : Mat g ℂ} (C : Converges U Ω u Ω') :
    ∃ (δ : ℂ ≃+* ℂ → Mat (g + g) ℤ_[l]) (γ : Mat (g + g) ℤ_[l]), IsUnit γ ∧ Tendsto δ U (𝓝 γ) ∧
      ∀ᶠ σ in U, IsTateMatrix σ Ω (u σ) (δ σ) := by
  obtain ⟨δ, hδ⟩ := (C.conjugate.mono fun σ => exists_isTateMatrix l C.source (C.period σ)).choice
  have : CompactSpace (Mat (g + g) ℤ_[l]) := inferInstanceAs (CompactSpace (_ → _ → ℤ_[l]))
  have lim : Tendsto δ U (𝓝 _) := (U.map δ).le_nhds_lim
  have closed : IsClosed {γ : Mat (g + g) ℤ_[l] | IsUnit γ} := by
    simp only [isUnit_iff_isUnit_det, PadicInt.isUnit_iff]
    exact isClosed_eq continuous_id.matrix_det.norm continuous_const
  exact ⟨δ, _, closed.mem_of_tendsto lim ((C.conjugate.and hδ).mono fun σ k =>
    isUnit_of_isTateMatrix C.source (C.period σ) k.1 k.2), lim, hδ⟩

theorem varietiesSpecialise : VarietiesSpecialise := by
  intro g Ω G ψ h hG hψ
  obtain ⟨U, hU⟩ := exists_ultrafilter G.finite_toSet hψ
  obtain ⟨u, Ω', C, ratio⟩ := exists_converges h hG hψ hU
  choose! f hom hf using fun φ =>
    exists_eventually_isConjugateHom (φ := φ) h C.target C.period C.tendsto C.conjugate
  refine ⟨Ω', f, C.target, ratio, hom, fun l _ => ?_⟩
  obtain ⟨δ, _, ⟨γ, rfl⟩, lim, hδ⟩ := exists_tendsto_tate l C
  refine ⟨γ, γ.isUnit, fun φ hφ => tendsto_nhds_unique_of_eventuallyEq (lim.mul_const _) (lim.const_mul _) <|
    ((hf φ hφ).and hδ).mono fun σ k => mul_hom k.1 h (C.period σ) k.2 k.2, fun σ σ' L roots => ?_⟩
  obtain ⟨β₀, h₀⟩ : ∃ β, null Ω β ≠ 0 := Function.ne_iff.1 (null_ne_zero h)
  have h₀' : null Ω' β₀ ≠ 0 := fun e => by simpa [e, h₀, hψ.1 _ isAlgebraic_one] using ratio β₀ β₀
  have points (a : ℕ) (m m' : Fin (g + g) → ℤ) (e : (fun i => (m' i : ZMod (l ^ a))) =
      γ.val.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a))) :
      Specialises G ψ (torsionPoint Ω (l ^ a) m) (torsionPoint Ω' (l ^ a) m') := by
    obtain ⟨c, hc, H⟩ := C.exists_tendsto_torsionPoint h₀' (NeZero.ne (l ^ a)) <|
      (hδ.and (lim.eventually (eventually_map_toZModPow_eq _ a))).mono fun σ k => k.1 a m m' (k.2 ▸ e)
    have mem := torsionPoint_div_mem_hull h hG (NeZero.ne (l ^ a)) h₀ m
    exact ⟨_, c, hc, fun β => ⟨mem β, tendsto_nhds_unique (hU _ (mem β)) (H β)⟩⟩
  have hσ := isTateMatrix_tate l h
    ⟨roots, proportional_of_map_ratio (null_ne_zero h) fun β β' => L.1 _ (hG ⟨β, β', rfl⟩)⟩
  refine (Units.mul_inv_eq_iff_eq_mul _).1 (tate_eq C.target fun a m' n' e => ?_).symm
  obtain ⟨m, hm⟩ := exists_intCast_eq (γ⁻¹.val.map (PadicInt.toZModPow a) *ᵥ fun i => (m' i : ZMod (l ^ a)))
  obtain ⟨n, hn⟩ := exists_intCast_eq ((tate l Ω σ).map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a)))
  refine (points a m m' ?_).proportional (points a n n' ?_) (coord_ne_zero C.target _) hψ L (hσ a m n hn)
  · rw [hm, mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv]
    simp
  · simp only [e, hn, hm, Matrix.map_mul, ← mulVec_mulVec]

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
