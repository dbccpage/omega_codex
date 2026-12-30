import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Statements

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

open PadicSections.G.FiniteLevelTraceDefs PadicSections.G.ConjugationTraceFormula

variable {l : ℕ} [Fact l.Prime] {D : Type} [Group D] [TopologicalSpace D] {U : Subgroup D} [U.Normal]
  {d : ℕ} {x : Fin d → D} {Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])}
  {α : D ≃* D} {hS : Stable α U}
  {s : ((D ⧸ U) × Fin d → ℤ_[l]) ≃ₗ[ℤ_[l]] ((D ⧸ U) × Fin d → ℤ_[l])}
  {hs : Semi (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s}
  {k M : Type} [CommRing k] [Algebra ℤ_[l] k] [AddCommGroup M] [Module k M] [Module ℤ_[l] M]
  [IsScalarTower ℤ_[l] k M]
  {ρ : Representation k D M} {Φ : M ≃ₗ[k] M} {hU : ∀ u ∈ U, ρ u = 1}
  {hΦ : ∀ g v, Φ (ρ g v) = ρ (α g) (Φ v)}

local notation "PP" => ((D ⧸ U) × Fin d → ℤ_[l])
local notation "HS" => homSub (sGam (D ⧸ U) (qAut α U hS))
  (mkRep (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s hs)
  (mkRep (qAut α U hS) (rhoBar ρ U hU) Φ (semi_rhoBar ρ U hU α hS Φ hΦ))

lemma equivariantHom_leftTranslationProdRep (φ : HS) (q : D ⧸ U) (p : PP) :
    φ.1 (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d) q p) = rhoBar ρ U hU q (φ.1 p) := by
  have h := φ.2 ⟨SemidirectProduct.inl q, ⟨q, rfl⟩⟩
  have h2 := LinearMap.congr_fun h p
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, mkRep_inl] at h2
  exact h2

lemma torsion_exists_open_subgroup_map_cocycle_eq_zero (hk : ∃ c : ℕ, (l : k) ^ c = 0) (hDc : IsUniversalCocycle l U x Dc) (φ : PP →ₗ[ℤ_[l]] M) :
    ∃ V : Subgroup D, IsOpen (V : Set D) ∧ ∀ v ∈ V, φ (Dc v) = 0 := by
  obtain ⟨c, hc⟩ := hk
  obtain ⟨V, hV, hV'⟩ := hDc.2.2 c
  refine ⟨V, hV, fun v hv => ?_⟩
  have hmem : ∀ c', ∃ y : ℤ_[l], (l : ℤ_[l]) ^ c * y = Dc v c' := by
    intro c'
    have h1 : Dc v c' ∈ RingHom.ker (PadicInt.toZModPow (p := l) c) := hV' v hv c'
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, by rw [mul_comm]; exact hy⟩
  choose w hw using hmem
  have h2 : Dc v = (l : ℤ_[l]) ^ c • w := by
    funext c'; simp [hw]
  rw [h2, map_smul, ← IsScalarTower.algebraMap_smul k, map_pow, map_natCast, hc, zero_smul]

lemma comp_universalCocycle_cocycle (hDc : IsUniversalCocycle l U x Dc) (φ : HS) (g h : D) :
    φ.1 (Dc (g * h)) = φ.1 (Dc g) + ρ g (φ.1 (Dc h)) := by
  rw [hDc.1 g h, map_add]
  congr 1
  exact equivariantHom_leftTranslationProdRep (hΦ := hΦ) φ (g : D ⧸ U) (Dc h)

def stE (hk : ∃ c : ℕ, (l : k) ^ c = 0) (hDc : IsUniversalCocycle l U x Dc) : HS →ₗ[k] ContinuousOneCocycles ρ where
  toFun φ := ⟨fun g => φ.1 (Dc g), comp_universalCocycle_cocycle (hΦ := hΦ) hDc φ, torsion_exists_open_subgroup_map_cocycle_eq_zero hk hDc φ.1⟩
  map_add' a b := by apply Subtype.ext; funext g; simp
  map_smul' c a := by apply Subtype.ext; funext g; simp

lemma precompUniversalCocycle_apply (hk : ∃ c : ℕ, (l : k) ^ c = 0) (hDc : IsUniversalCocycle l U x Dc) (φ : HS) (g : D) :
    (stE (hs := hs) (hΦ := hΦ) hk hDc φ).1 g = φ.1 (Dc g) := rfl

end SemidirectIntRepresentation
end G
end PadicSections
