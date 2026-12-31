import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Precomposition

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

open PadicSections.G.FiniteLevelTraceDefs PadicSections.G.ConjugationTraceFormula Classical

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

lemma single_eq_leftTranslationProdRep_single (q : D ⧸ U) (i : Fin d) :
    (Pi.single (q, i) 1 : PP) = leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d) q (Pi.single ((1 : D ⧸ U), i) 1) := by
  funext c
  obtain ⟨c1, c2⟩ := c
  simp only [leftTranslationProdRep_apply, Pi.single_apply, Prod.mk.injEq, inv_mul_eq_one]
  by_cases h1 : c1 = q
  · subst h1; by_cases h2 : c2 = i <;> simp [h2]
  · have h1' : q ≠ c1 := Ne.symm h1
    simp [h1, h1']

lemma equivariantHom_ext_generators [Finite (D ⧸ U)] (hxD : ∀ i, Dc (x i) = Pi.single ((1 : D ⧸ U), i) 1) (φ ψ : HS)
    (h : ∀ i, φ.1 (Dc (x i)) = ψ.1 (Dc (x i))) : φ = ψ := by
  have hb : ∀ q i, φ.1 (Pi.single (q, i) 1) = ψ.1 (Pi.single (q, i) 1) := by
    intro q i
    rw [single_eq_leftTranslationProdRep_single, equivariantHom_leftTranslationProdRep (hΦ := hΦ), equivariantHom_leftTranslationProdRep (hΦ := hΦ), ← hxD i, h i]
  apply Subtype.ext
  apply LinearMap.pi_ext'
  intro c
  apply LinearMap.ext_ring
  simpa using hb c.1 c.2

def stPhi [Fintype (D ⧸ U)] (x : Fin d → D) (z : ContinuousOneCocycles ρ) : PP →ₗ[ℤ_[l]] M where
  toFun p := ∑ c, p c • rhoBar ρ U hU c.1 (z.1 (x c.2))
  map_add' p p' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r p := by simp [Finset.smul_sum, mul_smul]

lemma stPhi_mem [Fintype (D ⧸ U)] (z : ContinuousOneCocycles ρ) : stPhi (l := l) (hU := hU) x z ∈ HS := by
  intro γ
  obtain ⟨q, hq⟩ := γ.2
  apply LinearMap.ext; intro p
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← hq, mkRep_inl]
  have e := Fintype.sum_equiv ((Equiv.mulLeft q).prodCongr (Equiv.refl (Fin d)))
    (fun c' => p c' • rhoBar ρ U hU (q * c'.1) (z.1 (x c'.2)))
    (fun c => (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d) q p) c • rhoBar ρ U hU c.1 (z.1 (x c.2)))
    (fun c' => by simp)
  show (∑ c, _) = rhoBar ρ U hU q (∑ c, _)
  rw [← e, map_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [LinearMap.map_smul_of_tower, map_mul, Module.End.mul_apply]

lemma stPhi_x [Fintype (D ⧸ U)] (z : ContinuousOneCocycles ρ) (i : Fin d) :
    stPhi (l := l) (hU := hU) x z (Pi.single ((1 : D ⧸ U), i) 1) = z.1 (x i) := by
  show (∑ c, _) = _
  simp [Pi.single_apply, ite_smul]

end SemidirectIntRepresentation
end G
end PadicSections
