import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain RamanujanSelberg MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConjugateCuspForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.TwistsAndConjugates

theorem esymm_conj (a : Multiset ℂ) (i : ℕ) : (a.map conj).esymm i = conj (a.esymm i) := by
  simp [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
    map_multiset_sum, map_multiset_prod]

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cusp_conj (φ : G k n → ℂ) (h : IsCuspForm φ) : IsCuspForm (fun x => conj (φ x)) where
  cont := Complex.continuous_conj.comp h.cont
  inv γ g := by simp only [h.inv γ g]
  cen z := by
    obtain ⟨c, hc⟩ := h.cen z
    exact ⟨conj c, fun g => by simp [hc g]⟩
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => by simpa using hC g⟩
  cusp := by
    intro i hi hin μ _ D hD g
    rw [integral_conj, h.cusp i hi hin μ D hD g, map_zero]
  ne := by
    intro h0
    apply h.ne
    funext x
    have := congrFun h0 x
    simpa using this

theorem hecke_conj (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) (φ : G k n → ℂ) (g : G k n) :
    hecke v t (fun x => conj (φ x)) g = conj (hecke v t φ g) := by
  simp only [hecke]
  change _ = (starAddEquiv : ℂ ≃+ ℂ) _
  rw [AddEquiv.map_finsum]
  congr 1
  ext h
  rw [AddEquiv.map_finsum]
  rfl

theorem sat_conj (v : Pl k) (φ : G k n → ℂ) (a : Multiset ℂ) (h : Sat v φ a) :
    Sat v (fun x => conj (φ x)) (a.map conj) := by
  obtain ⟨hc, hK, hT⟩ := h
  refine ⟨by simpa using hc, fun κ hκ g => by simp only [hK κ hκ g], fun ϖ hϖ i hi g => ?_⟩
  rw [hecke_conj, hT ϖ hϖ i hi g, esymm_conj]
  simp [Complex.conj_ofReal]

theorem main : ConjugateFormExists := by
  intro k _ _ f
  exact ⟨⟨f.n, f.pos, fun x => conj (f.φ x), cusp_conj f.φ f.cusp⟩, fun v a h => sat_conj v f.φ a h⟩

end GeneralLinearForms.Proofs₂.ConjugateCuspForms
