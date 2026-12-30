import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.FiniteLevel

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

open PadicSections.G.FiniteLevelTraceDefs

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

open Classical in
theorem exists_isUniversalCocycle_of_levels (l : ℕ) [hl : Fact l.Prime] {d : ℕ} (x : Fin d → D)
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (U : Subgroup D) [U.Normal]
    (zm : ∀ m : ℕ, D → ((D ⧸ U) × Fin d → ZMod (l ^ m)))
    (hc : ∀ m g h, zm m (g * h) = zm m g + quotientTranslationRep (ZMod (l ^ m)) U d g (zm m h))
    (hxi : ∀ m i, zm m (x i) = Pi.single ((1 : D ⧸ U), i) 1)
    (hV : ∀ m, ∃ V : Subgroup D, IsOpen (V : Set D) ∧ ∀ v ∈ V, zm m v = 0) :
    ∃ Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]), IsUniversalCocycle l U x Dc := by
  have hcomp : ∀ (m m' : ℕ) (hm : m ≤ m') g c,
      ZMod.castHom (pow_dvd_pow l hm) (ZMod (l ^ m)) (zm m' g c) = zm m g c := by
    intro m m' hm
    obtain ⟨V, hVo, hVz⟩ := hV m
    obtain ⟨V', hVo', hVz'⟩ := hV m'
    have := cocycle_eq_of_dense_generators (quotientTranslationRep (ZMod (l ^ m)) U d) hx
      (fun g c => ZMod.castHom (pow_dvd_pow l hm) (ZMod (l ^ m)) (zm m' g c)) (zm m)
      (by intro g h; funext c; simp only [hc, Pi.add_apply, quotientTranslationRep_apply, map_add]) (hc m) (V ⊓ V') (hVo.inter hVo')
      (by intro v hv; funext c; simp [hVz v hv.1, hVz' v hv.2])
      (by
        intro i; funext c; simp only [hxi]
        by_cases h : c = ((1 : D ⧸ U), i)
        · rw [h]; simp only [Pi.single_eq_same, map_one]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero])
    intro g c
    exact congrFun (congrFun this g) c
  let f : ∀ m : ℕ, MvPolynomial (D × ((D ⧸ U) × Fin d)) ℤ →+* ZMod (l ^ m) := fun m =>
    MvPolynomial.eval₂Hom (Int.castRingHom (ZMod (l ^ m))) (fun p => zm m p.1 p.2)
  have f_compat : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow l hk) _).comp (f k2) = f k1 := by
    intro k1 k2 hk
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f]
    · intro p
      simp only [f, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact hcomp _ _ hk _ _
  have hspec : ∀ m g c, PadicInt.toZModPow m (PadicInt.lift f_compat (MvPolynomial.X (g, c))) =
      zm m g c := by
    intro m g c
    have := congrArg (fun φ => φ (MvPolynomial.X (g, c))) (PadicInt.lift_spec f_compat m)
    simpa [f] using this
  refine ⟨fun g c => PadicInt.lift f_compat (MvPolynomial.X (g, c)), ?_, ?_, ?_⟩
  · intro g h; funext c
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    simp only [Pi.add_apply, quotientTranslationRep_apply, map_add, hspec]
    have := congrFun (hc n g h) c
    simpa using this
  · intro i; funext c
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [hspec, hxi]
    by_cases h : c = ((1 : D ⧸ U), i) <;> simp [h]
  · intro m
    obtain ⟨V, hVo, hVz⟩ := hV m
    exact ⟨V, hVo, fun v hv c => by rw [hspec, hVz v hv]; rfl⟩

theorem universalCocycleExists_holds : UniversalCocycleExists := by
  intro l _ D _ _ _ _ d x hP hF U _ hU
  have : Finite (D ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  choose zm hc hxi hV using fun m => lvl_exists l (Fact.out) x hP hF U hU m
  exact exists_isUniversalCocycle_of_levels l x hF.1 U zm hc hxi hV

end SemidirectIntRepresentation
end G
end PadicSections
