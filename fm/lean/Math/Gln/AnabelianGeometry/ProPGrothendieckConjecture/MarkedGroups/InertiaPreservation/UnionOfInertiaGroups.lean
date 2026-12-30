import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedProPGroupDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenSubgroupIntegralElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
theorem no_keep {p : ℕ} {P : Set ℕ} {Q E k κ : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Field k] [Field κ] [Algebra k κ] {𝓘 : Set (Set Q)} {j : Q →* E}
    {π : E →* (κ ≃ₐ[k] κ)} (G : SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π) (e : E) : ∀ z ∈ ⋃₀ 𝓘, e * j z * e⁻¹ ∈ j '' ⋃₀ 𝓘 := by
  obtain ⟨Ω, _, _, _, M, C, θ, h, i, ⟨-, -, -, -, -, rfl⟩, -, i2, i3, -⟩ := G
  obtain ⟨s, rfl⟩ := i2 e
  rintro _ ⟨_, ⟨V, v, rfl⟩, t, ht, rfl⟩
  let W := V.comap (s.symm : Ω →+* Ω)
  have q : W.valuation.IsEquiv (V.valuation.comap (s.symm : Ω →+* Ω)) := Valuation.isEquiv_iff_val_le_one.2 fun {x} => by
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    rfl
  refine ⟨h ⟨s * t.1 * s⁻¹, (Ge_normal₃ M).conj_mem _ t.2 s⟩, ⟨_, ⟨W, ⟨fun o => v.1 (eq_top_iff.2 fun z _ => ?_), fun x a => v.2 _ (a.algHom (s.symm.restrictScalars k).toAlgHom)⟩, rfl⟩, _, fun x a => ?_, rfl⟩, by simp [i3]⟩
  · simpa [W] using o.ge (ValuationSubring.mem_top (s z))
  · rw [q.lt_one_iff_lt_one]
    simpa using ht _ a
theorem sUnion_inertia_eq_cusp {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {n : ℕ} (x : Fin (n + 1) → Q) : ⋃₀ In x = Cusp x := by
  refine Set.ext fun y => ⟨?_, fun ⟨c, q, k⟩ => ⟨_, .inr ⟨c, q, rfl⟩, k⟩⟩
  rintro ⟨_, rfl | ⟨c, q, rfl⟩, k⟩
  exacts [⟨0, 1, by rw [show y = 1 from k]; exact one_mem _⟩, ⟨c, q, k⟩]
theorem no_of (nq : ProPGrothendieck.MarkedSurfaceGroups.BaseNormalForm) (kr : ProPGrothendieck.MarkedSurfaceGroups.MarkedProPFibreCriterion) (rv : ProPGrothendieck.MarkedSurfaceGroups.LocalConverseWeights) (yf : ProPGrothendieck.MarkedSurfaceGroups.ClosedFibresAreCurves) : ProPGrothendieck.MarkedSurfaceGroups.MarkedProPCriterion := by
  intro p _ K _ _ _ p2 Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 c1 c2 c3 c4 c5 c6 g n a b x ms ix
  have sK : IsSubPadic p K := ⟨K, _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id K⟩⟩
  have : T2Space Q := .of_injective_continuous c2 c1
  have hP : ProP p Q := fun U o _ => ix ⟨U, o⟩
  obtain ⟨Y, Z, W, φ, κ, ρ, ι, D, u, -, d1, d2, d⟩ := nq p K p2 Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6
  have c := u.2.2.2.2.2.2.1
  refine ⟨fun G => ⟨fun e i => ?_, ?_⟩, fun ⟨k, ⟨m, mm, w, w'⟩, f⟩ => ?_⟩
  · rw [← sUnion_inertia_eq_cusp]
    exact no_keep G e _ ((sUnion_inertia_eq_cusp x).ge ⟨i, 1, by simpa using self_mem_cyc₇ (x i)⟩)
  · obtain ⟨m, mm⟩ := Ideal.exists_maximal (integralClosure R Ω)
    obtain ⟨z, hz⟩ := d1 m mm
    obtain ⟨e1, e2, e3⟩ := d m z _ _ hz rfl rfl
    obtain ⟨r1, r2, r3⟩ := apply_pointGroup_of_AA u z rv _ ((Fc_subtype_iff κ _ (BxS W _ z) _ _).2 ((e3 {p} _ rfl).1 (yf p {p} K p2 rfl sK Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 _ G m mm)))
    refine ⟨⟨m, mm, e1.2 ((Wg_subtype_iff κ _ (BxS W _ z)).1 r1), e2.2 ((weightOne_comp_subtype_iff κ _ (BxS W _ z)).1 r2)⟩, Nc_of_codRestrict (BxS W _ z) (incl_mem_decompositionSubgroup u z) fun y o l => ?_⟩
    exact (forall_openSubgroup_conj_notMem_iff_not_finiteOrbit (κ := κ.comp (BxS W _ z).subtype) (fun _ _ e => c2 (congrArg Subtype.val e)) (fun e q => Subtype.ext (c e q)) y).2 (r3 y o (sUnion_inertia_eq_cusp x ▸ l))
  · replace k : ∀ e i, κ e (x i) ∈ Cusp x := fun e i => by
      obtain ⟨y, o, l⟩ := k e i
      rwa [← c2 (l.trans (c e _).symm)]
    obtain ⟨y, hy⟩ := d1 m mm
    obtain ⟨e1, e2, -⟩ := d m y _ _ hy rfl rfl
    obtain ⟨z, hz⟩ := kr p Y Z W Q E j _ κ ρ u g n a b x hP ms k ⟨y, e1.1 w, e2.1 w'⟩ f
    obtain ⟨l, ml, hl⟩ := d2 z
    obtain ⟨k₀, k1, k2⟩ := ((d l z _ _ hl rfl rfl).2.2 {p} _ rfl).2 hz
    refine TowerLevels₃.fy_holds p {p} K p2 rfl sK Ω Q E F A R _ j π l k₀ h1 h2 c1 c2 c3 c4 c5 c6 (fun e => ?_) ml k1 k2
    rw [sUnion_inertia_eq_cusp]
    rintro v ⟨i, q, o⟩
    obtain ⟨i', t, o'⟩ := k e i
    have kc : Continuous (κ e) := (c1.isClosedEmbedding c2).isInducing.continuous_iff.2 (by
      simp only [Function.comp_def, c]
      fun_prop)
    refine ⟨κ e v, ⟨i', κ e q * t, cyc_le_cyc_of_mem₄ ?_ (map_mem_cyc_map₄ (κ e) kc o)⟩, c _ _⟩
    simpa [mul_assoc] using map_mem_cyc_map₄ (MulAut.conj (κ e q)) (continuous_mulAut_conj₅ _) o'
end ProPGrothendieck.MarkedSurfaceGroups
