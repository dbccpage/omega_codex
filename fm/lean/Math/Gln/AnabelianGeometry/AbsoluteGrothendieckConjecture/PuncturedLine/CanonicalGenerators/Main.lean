import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CanonicalGenerators.PrimitiveRootSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CanonicalGenerators.TupleLimit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CanonicalGenerators.FiniteLevels

namespace AbsoluteGrothendieck.PuncturedLineGroup.CanonicalGenerators
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.PuncturedLineGroup.In
noncomputable section

theorem complexCanonicalGeneratorTuple_of_actOnRoots (hA : GeneratorsActOnRootsByExp) : ComplexCanonicalGeneratorTuple := by
  intro Ω _ _ _ _ _ m y hy
  have : IsGalois (RatFunc ℂ) Ω := isGalois_ratFunc_closure
  have : CompactSpace (Geo ℂ Ω) := isCompact_iff_compactSpace.1 (ge_geo_closed (K := ℂ) (Ω := Ω)).isCompact
  have hcv : ∀ i : Fin (m + 1), Continuous fun δ : Fin (m + 1) → Geo ℂ Ω => (δ i : Ω ≃ₐ[RatFunc ℂ] Ω) :=
    fun i => continuous_subtype_val.comp (continuous_apply i)
  have hT : Adm ℂ y (⊤ : Subgroup (Geo ℂ Ω)) := ⟨inferInstance, isOpen_univ, fun _ _ => trivial⟩
  obtain ⟨δ, h⟩ := exists_limit_generating_tuple (H := Geo ℂ Ω) (n := m + 1) (fun V =>
      {δ | ∀ c : Fin m, ∃ O : ValuationSubring Ω, IsPlaceOverPoint ℂ O (algebraMap ℂ Ω (y c)) ∧
        Ine ℂ O (δ c.castSucc : Ω ≃ₐ[RatFunc ℂ] Ω)} ∩
      ({δ | ∃ O : ValuationSubring Ω, AtI ℂ O ∧ Ine ℂ O (δ (Fin.last m) : Ω ≃ₐ[RatFunc ℂ] Ω)} ∩
      {δ | ∀ (c : Fin m) (M : ℕ+) (r : Ω),
        r ^ (M : ℕ) = algebraMap (RatFunc ℂ) Ω RatFunc.X - algebraMap ℂ Ω (y c) →
        (∀ γ ∈ V, (γ : Ω ≃ₐ[RatFunc ℂ] Ω) r = r) →
        (δ c.castSucc : Ω ≃ₐ[RatFunc ℂ] Ω) r = algebraMap ℂ Ω (eC M) * r}))
    (fun V => by
      refine IsClosed.inter ?_ (IsClosed.inter (isClosed_inertia_elements_at_infinity.preimage (hcv _)) ?_)
      · rw [Set.ofPred_forall]
        exact isClosed_iInter fun c => (isClosed_inertia_elements_at_point (y c)).preimage (hcv _)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun c => isClosed_iInter fun M => isClosed_iInter fun r =>
          isClosed_iInter fun _ => isClosed_iInter fun _ =>
            ((ge_ev_lc (F := RatFunc ℂ) r).isClosed_fiber _).preimage (hcv _))
    (fun V W hVW δ hδ => ⟨hδ.1, hδ.2.1, fun c M r hr hf => hδ.2.2 c M r hr fun γ hγ => hf γ (hVW hγ)⟩)
    (Adm ℂ y) hT
    (fun V W hV hW => ⟨by have := hV.1; have := hW.1; infer_instance, hV.2.1.inter hW.2.1,
      fun δ h => ⟨hV.2.2 δ h, hW.2.2 δ h⟩⟩)
    (fun V hV => hV.2.1) fun V hV => exists_finite_level_canonical_generators hA hy V hV
  have ht : IsInertiaGeneratingTuple ℂ y δ := ⟨(h ⊤ hT).1.1, (h ⊤ hT).1.2.1, fun V hV => (h V hV).2⟩
  have hc : ∀ (c : Fin m) (M : ℕ+) (r : Ω),
      r ^ (M : ℕ) = algebraMap (RatFunc ℂ) Ω RatFunc.X - algebraMap ℂ Ω (y c) →
      (δ c.castSucc : Ω ≃ₐ[RatFunc ℂ] Ω) r = algebraMap ℂ Ω (eC M) * r := fun c M r hr => by
    obtain ⟨V, hV, hf⟩ := exists_admissible_fixes_root y c M.pos hr
    exact (h V hV).1.2.2 c M r hr hf
  cases m with
  | zero =>
    obtain ⟨O, ν, hO, hI, -, hr⟩ := exists_canonical_inertia_generator_at_infinity (K := ℂ) (Ω := Ω) (ε := fun M : ℕ+ => algebraMap ℂ Ω (eC M))
      (fun M => (primitiveRootSystem_complex_exp.1 M).map_of_injective (algebraMap ℂ Ω).injective)
      fun M N => by rw [← map_pow, primitiveRootSystem_complex_exp.2]
    refine ⟨fun _ => ⟨ν, hI.1⟩, ⟨fun c => c.elim0, ⟨O, hO, hI⟩, fun V hV => ?_⟩, fun c => c.elim0,
      O, hO.1, hO.2, hI, hr⟩
    obtain ⟨h1, h2⟩ := ht.2.2 V hV
    have h3 : V = ⊤ := by
      rw [← h2, eq_comm, sup_eq_right, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      simpa using h1
    rw [h3]
    exact ⟨Subgroup.mem_top _, sup_top_eq _⟩
  | succ m =>
    refine ⟨δ, ht, fun c => ?_, last_generator_canonical_at_infinity hy ht 0 (hc 0)⟩
    obtain ⟨O, hO, hI⟩ := ht.1 c
    exact ⟨O, hO, hI, hc c⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.CanonicalGenerators
