import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.SplitPlaces
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.B3low

theorem absNorm_conj {K : Type} [Field K] [NumberField K] [IsCMField K] {w w' : RamanujanSelberg.Pl K} (h : UnitaryTraceFormula.IsConjugatePlace w w') :
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal := by
  let e := (IsCMField.ringOfIntegersComplexConj K).toRingEquiv
  have hmap : w'.asIdeal = w.asIdeal.map e := by
    ext y
    rw [Ideal.mem_map_of_equiv]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, by simp⟩
      refine (h (e.symm y) y ?_).2 hy
      show ((y : 𝓞 K) : K) = ((e (e.symm y) : 𝓞 K) : K)
      rw [RingEquiv.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact (h x (e x) rfl).1 hx
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply, hmap]
  exact Nat.card_congr (Ideal.quotientEquiv w.asIdeal (w.asIdeal.map e) e rfl).toEquiv.symm

theorem absNorm_eq_residueCard {K : Fld} [NumberField K] {w : RamanujanSelberg.Pl K} {P : Ideal Zb} (h : w.asIdeal = P.under (𝓞 K)) :
    Ideal.absNorm w.asIdeal = qN K P := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h]; rfl

theorem ell_of_mult {x : LocalCorrespondence.LF} {n e : ℕ} {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ}
    {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} {σ : LocalCorrespondence.Irr x n} (he : 2 ≤ e) (hϖ : RamanujanSelberg.Unif x.v ϖ) (hψ : ψ₀ ≠ 1)
    (hβ : Irreducible β.charpoly) (hm : ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β σ ≠ 0) : ArtinGalois.EllipticPrimeRank.Ell e σ := by
  have hne : Submodule.span ℂ {a | ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β σ a} ≠ ⊥ := fun h => hm (by
    unfold ArtinGalois.EllipticPrimeRank.mult; rw [h, finrank_bot])
  rw [Ne, Submodule.span_eq_bot] at hne
  push Not at hne
  obtain ⟨a, ha, ha0⟩ := hne
  exact ⟨he, ϖ, ψ₀, β, a, hϖ, hψ, hβ, ha0, ha⟩

end ArtinGaloisProofs.B3low
