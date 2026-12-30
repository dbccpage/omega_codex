import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.RestrictionField.PlaceStabilizerGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.Main

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.RestrictionField
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem restrictionField_places_trivial_stabilizer {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
    [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {ρ : GaM M →* F} {n : ℕ}
    {x : Fin n → F} {b : Fin n → Place (Qb p) M} {S : Finset (Place (Qb p) M)} {ε : ℕ+ → Qb p}
    {ac : F →* RingAut (KernelFixedField₃ ρ)} (hc : Continuous ρ) (hs : Function.Surjective ρ) (ha : Acts ρ ac)
    (hS : ∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V) (hA : ∀ γ : GaM M, ProfiniteSurfaceGroupLocal.InAll S γ → ρ γ = 1)
    (hε : ProfiniteSurfaceGroupLocal.IsCompatiblePrimitiveRootSystem₃ ε) (hν : ∀ c : Fin n, ∃ γ : GaM M, ProfiniteSurfaceGroupLocal.NuA ε (b c) γ ∧ IsConj (ρ γ) (x c)) :
    ∃ O : Fin n → Place (Qb p) (KernelFixedField₃ ρ), (∀ c : Fin n, (O c).1.comap (algebraMap M (KernelFixedField₃ ρ)) = (b c).1) ∧
      ProfiniteSurfaceGroupLocal.HasCuspStabilisers ac ⊥ x O ∧ ∀ O' : Place (Qb p) (KernelFixedField₃ ρ), (∀ c : Fin n, O'.1.comap (algebraMap M (KernelFixedField₃ ρ)) ≠ (b c).1) →
        ∀ f : F, ProfiniteSurfaceGroupLocal.MapsPlaceTo ac f O' O' → f = 1 := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have hq : ∀ c : Qb p, algebraMap (Qb p) (KernelFixedField₃ ρ) c = algebraMap M (KernelFixedField₃ ρ) (algebraMap (Qb p) M c) :=
    fun c => Subtype.ext (IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M) c)
  have ex : ∀ c : Fin n, ∃ O : Place (Qb p) (KernelFixedField₃ ρ), O.1.comap (algebraMap M (KernelFixedField₃ ρ)) = (b c).1 ∧
      ∀ f : F, ProfiniteSurfaceGroupLocal.MapsPlaceTo ac f O O ↔ f ∈ Cyc (x c) ⊔ ⊥ := by
    intro c
    obtain ⟨γ, ⟨O0, o1, o2⟩, h1⟩ := hν c
    obtain ⟨u, hu⟩ := isConj_iff.1 h1
    let O1 := O0.comap (algebraMap (KernelFixedField₃ ρ) (AlgebraicClosure M))
    let O2 := O1.comap (ac u⁻¹).toRingHom
    have e2 : ∀ z : KernelFixedField₃ ρ, z ∈ O2 ↔ ac u⁻¹ z ∈ O1 := fun _ => Iff.rfl
    have e3 : O2.comap (algebraMap M (KernelFixedField₃ ρ)) = (b c).1 := by
      rw [← o1.1]
      ext m
      rw [ValuationSubring.mem_comap, e2, (fixed_iff_mem_range_algebraMap_kernelField hs ha _).2 ⟨m, rfl⟩]
      rfl
    refine ⟨⟨O2, fun s => by rw [hq, ← ValuationSubring.mem_comap, e3]; exact (b c).2.1 s, fun e => (b c).2.2 (by
      rw [← e3, e]; exact eq_top_iff.2 fun z _ => ValuationSubring.mem_top _)⟩, e3, fun f => ?_⟩
    rw [sup_bot_eq, ← hu, mem_cyc_conj_iff₄, ← qc_img hc hε o1 o2, ← stabilises_iff_exists_lift_stabilises hc hs ha (O := O1) rfl]
    have e4 : ∀ z : KernelFixedField₃ ρ, ac (u⁻¹ * f * u) (ac u⁻¹ z) = ac u⁻¹ (ac f z) := fun z => by
      rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_right]
    refine ⟨fun h z => ?_, fun h z => ?_⟩
    · obtain ⟨w, rfl⟩ := (ac u⁻¹).surjective z
      rw [e4]; exact h w
    · show ac u⁻¹ z ∈ O1 ↔ ac u⁻¹ (ac f z) ∈ O1
      rw [← e4]; exact h _
  choose O h1 h2 using ex
  have fr : ∀ O' : Place (Qb p) (KernelFixedField₃ ρ), (∀ c : Fin n, O'.1.comap (algebraMap M (KernelFixedField₃ ρ)) ≠ (b c).1) →
      ∀ f : F, ProfiniteSurfaceGroupLocal.MapsPlaceTo ac f O' O' → f = 1 := by
    intro O' hO f hf
    let V : Place (Qb p) M := ⟨O'.1.comap (algebraMap M (KernelFixedField₃ ρ)), fun c => by
      rw [ValuationSubring.mem_comap, ← hq]; exact O'.2.1 c, valuationSubring_comap_ne_top O'.2.2⟩
    obtain ⟨O1, g1⟩ := LN.exists_valuationSubring_comap_eq₁₇ (algebraMap (KernelFixedField₃ ρ) (AlgebraicClosure M)) O'.1
    have g2 : O1.comap (algebraMap M (AlgebraicClosure M)) = V.1 := by
      ext m
      exact SetLike.ext_iff.1 g1 (algebraMap M (KernelFixedField₃ ρ) m)
    obtain ⟨δ, h3, rfl⟩ := (stabilises_iff_exists_lift_stabilises hc hs ha g1 f).1 hf
    exact hA δ fun N _ _ hN => hN V O1 δ (fun hV => by
      obtain ⟨c, hc'⟩ := (hS V).1 hV
      exact hO c (congrArg Subtype.val hc').symm) ⟨g2, h3⟩
  refine ⟨O, h1, ⟨h2, fun O' => ?_⟩, fr⟩
  by_cases h : ∃ c : Fin n, O'.1.comap (algebraMap M (KernelFixedField₃ ρ)) = (b c).1
  · obtain ⟨c, hc'⟩ := h
    exact Or.inl ⟨c, exists_conj_valuationSubring_of_comap_eq hc ha (O c).1 O'.1 ((h1 c).trans hc'.symm)⟩
  · exact Or.inr fun f hf => Subgroup.mem_bot.2 (fr O' (fun c e => h ⟨c, e⟩) f hf)

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.RestrictionField
