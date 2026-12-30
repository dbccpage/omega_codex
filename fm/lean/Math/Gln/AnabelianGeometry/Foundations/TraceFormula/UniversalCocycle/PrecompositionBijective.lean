import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.ValuesOnGenerators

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

lemma precompUniversalCocycle_bijective [IsTopologicalGroup D] [Finite (D ⧸ U)]
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (hk : ∃ c : ℕ, (l : k) ^ c = 0) (hDc : IsUniversalCocycle l U x Dc) :
    Function.Bijective (stE (α := α) (hS := hS) (s := s) (hs := hs) (ρ := ρ) (Φ := Φ) (hU := hU) (hΦ := hΦ) hk hDc) := by
  classical
  refine ⟨fun φ ψ h => equivariantHom_ext_generators (α := α) (hS := hS) (s := s) (hs := hs) (hU := hU) (hΦ := hΦ) hDc.2.1 φ ψ (fun i => ?_), fun z => ?_⟩
  · exact congrArg (fun w : ContinuousOneCocycles ρ => w.1 (x i)) h
  · let _ := Fintype.ofFinite (D ⧸ U)
    refine ⟨⟨stPhi (l := l) (hU := hU) x z, stPhi_mem (α := α) (hS := hS) (s := s) (hs := hs) (hΦ := hΦ) z⟩, ?_⟩
    apply Subtype.ext
    obtain ⟨V1, hV1, hV1'⟩ := torsion_exists_open_subgroup_map_cocycle_eq_zero hk hDc (stPhi (l := l) (hU := hU) x z)
    obtain ⟨V2, hV2, hV2'⟩ := z.2.2
    exact cocycle_eq_of_dense_generators ρ hx _ z.1
      (comp_universalCocycle_cocycle (α := α) (hS := hS) (s := s) (hs := hs) (hU := hU) (hΦ := hΦ) hDc ⟨_, stPhi_mem (α := α) (hS := hS) (s := s) (hs := hs) (hΦ := hΦ) z⟩) z.2.1 (V1 ⊓ V2)
      (hV1.inter hV2) (fun v hv => by rw [hV2' v hv.2]; exact hV1' v hv.1)
      (fun i => by
        show stPhi (l := l) (hU := hU) x z (Dc (x i)) = _
        rw [hDc.2.1 i]; exact stPhi_x z i)

lemma precompUniversalCocycle_conj (hk : ∃ c : ℕ, (l : k) ^ c = 0) (hDc : IsUniversalCocycle l U x Dc)
    (hsD : ∀ g, s (Dc g) = Dc (α g)) (T : ContinuousOneCocycles ρ →ₗ[k] ContinuousOneCocycles ρ)
    (hT : ∀ z g, (T z).1 (α g) = Φ (z.1 g)) (φ : HS) :
    stE (α := α) (hS := hS) (s := s) (hs := hs) (ρ := ρ) (Φ := Φ) (hU := hU) (hΦ := hΦ) hk hDc (conjHom (sGam_normal (D ⧸ U) (qAut α U hS))
      (mkRep (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s hs)
      (mkRep (qAut α U hS) (rhoBar ρ U hU) Φ (semi_rhoBar ρ U hU α hS Φ hΦ))
      (sSig (D ⧸ U) (qAut α U hS)) φ) = T (stE (α := α) (hS := hS) (s := s) (hs := hs) (ρ := ρ) (Φ := Φ) (hU := hU) (hΦ := hΦ) hk hDc φ) := by
  have hP : ∀ y, mkRep (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s hs
      (sSig (D ⧸ U) (qAut α U hS))⁻¹ (s y) = y := by
    intro y
    have e : s y = mkRep (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s hs
        (sSig (D ⧸ U) (qAut α U hS)) y := by rw [sSig, mkRep_one]; rfl
    rw [e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hM : ∀ m, mkRep (qAut α U hS) (rhoBar ρ U hU) Φ (semi_rhoBar ρ U hU α hS Φ hΦ)
      (sSig (D ⧸ U) (qAut α U hS)) m = Φ m := by
    intro m; rw [sSig, mkRep_one]; rfl
  apply Subtype.ext; funext g
  obtain ⟨g', rfl⟩ := α.surjective g
  rw [hT]
  show mkRep (qAut α U hS) (rhoBar ρ U hU) Φ (semi_rhoBar ρ U hU α hS Φ hΦ)
      (sSig (D ⧸ U) (qAut α U hS)) (φ.1 (mkRep (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s hs
      (sSig (D ⧸ U) (qAut α U hS))⁻¹ (Dc (α g')))) = Φ (φ.1 (Dc g'))
  rw [hM, ← hsD, hP]

end SemidirectIntRepresentation
end G
end PadicSections
