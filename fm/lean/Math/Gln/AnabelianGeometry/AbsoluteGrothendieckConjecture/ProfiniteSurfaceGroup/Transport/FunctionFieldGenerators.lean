import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.SurfaceGroupCusps

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

theorem tr_card {n : ℕ} {b : Fin n → Place (Qb p) M} {S : Finset (Place (Qb p) M)} (hb : Function.Injective b)
    (hS : ∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V) : S.card = n := by
  classical
  have : S = Finset.univ.image b := by
    ext V
    simp [hS]
  rw [this, Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]

theorem curveGroupKernel_iff_fixesMaxProPUnramifiedOutside (S : Finset (Place (Qb p) M)) (γ : GaM M) : CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ ↔ FixesMaxProPUnramifiedOutside p S γ :=
  ⟨fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O δ hV hδ => h4 V O hV hδ.1 δ hδ.2,
    fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O hV hO δ hδ => h4 V O δ hV ⟨hO, hδ⟩⟩

theorem tr_ker (hGen : ClassGroupPTorsion.QuotientBoundByGenus p (Qb p) M) {F1 : Type} [Group F1] [TopologicalSpace F1]
    [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] {g n : ℕ}
    {α β : Fin g → F1} {y : Fin n → F1} (hP : ProP p F1) (hM : MarkSys p α β y) {b : Fin n → Place (Qb p) M}
    {S : Finset (Place (Qb p) M)} {ρ : GaM M →* F1} (hg : FunctionFieldAdelesRiemannRoch.gen (Qb p) M = g) (hb : Function.Injective b)
    (hS : ∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V) (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (hA : ∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S →
      CurveSurfaceGroup.Ine V O δ → ρ δ = 1) : ∀ γ : GaM M, ρ γ = 1 ↔ FixesMaxProPUnramifiedOutside p S γ := by
  have h1 : ∀ γ : GaM M, FixesMaxProPUnramifiedOutside p S γ → ρ γ = 1 := fun γ hγ => tr_one (ρ γ) fun N hN hNn => by
    obtain ⟨e, he⟩ := hP N hN hNn
    exact hγ (N.comap ρ) (Subgroup.Normal.comap hNn ρ) (hN.preimage hc)
      ⟨e, (N.index_comap_of_surjective hs).trans he⟩ fun V O hV hO δ hδ => by
        show ρ δ ∈ N
        rw [hA V O δ hV ⟨hO, hδ⟩]
        exact N.one_mem
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  obtain ⟨a, ha⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.alpha_free p α β y hM
  have hcard := tr_card hb hS
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have h2 := (hGen S (2 * g + m) F1 a ρ hne hP ha hc hs h1).2 (by rw [hg, hcard]; omega)
  exact fun γ => ⟨h2 γ, h1 γ⟩

theorem tr_gens : ∃ B0 : Finset M, ∀ (L : Type) [Field L] (g1 g2 : M →+* L),
    (∀ s : Qb p, g1 (algebraMap (Qb p) M s) = g2 (algebraMap (Qb p) M s)) → (∀ z ∈ B0, g1 z = g2 z) →
    ∀ z : M, g1 z = g2 z := by
  classical
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule (RatFunc (Qb p)) M).FG)
  refine ⟨insert (algebraMap (RatFunc (Qb p)) M RatFunc.X) T, fun L _ g1 g2 h0 hB => ?_⟩
  have hX := hB _ (Finset.mem_insert_self _ _)
  have hP : (g1.comp (algebraMap (RatFunc (Qb p)) M)).comp (algebraMap (Polynomial (Qb p)) (RatFunc (Qb p))) =
      (g2.comp (algebraMap (RatFunc (Qb p)) M)).comp (algebraMap (Polynomial (Qb p)) (RatFunc (Qb p))) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply]
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply, h0]
    · simp only [RingHom.comp_apply]
      rw [RatFunc.algebraMap_X, hX]
  have hR : ∀ r : RatFunc (Qb p), g1 (algebraMap (RatFunc (Qb p)) M r) = g2 (algebraMap (RatFunc (Qb p)) M r) := by
    intro r
    rw [← RatFunc.num_div_denom r]
    simp only [map_div₀]
    have e1 := RingHom.congr_fun hP r.num
    have e2 := RingHom.congr_fun hP r.denom
    simp only [RingHom.comp_apply] at e1 e2
    rw [e1, e2]
  intro z
  have hz : z ∈ Submodule.span (RatFunc (Qb p)) (T : Set M) := by rw [hT]; trivial
  induction hz using Submodule.span_induction with
  | mem w hw => exact hB w (Finset.mem_insert_of_mem hw)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | smul r u _ hu => rw [Algebra.smul_def, map_mul, map_mul, hu, hR]

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
