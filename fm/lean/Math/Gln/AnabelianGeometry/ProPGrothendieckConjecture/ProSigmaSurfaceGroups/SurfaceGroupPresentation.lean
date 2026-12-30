import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ClosedSurfaceTowers.Cv IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)

def proPSurfacePresentation (P : Set ℕ) {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q) : Prop :=
  ProPGrothendieck.rel a b = 1 ∧ ∀ (G : Type) [Group G] [Finite G], (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) →
    ∀ α β : Fin g → G, ProPGrothendieck.rel α β = 1 → ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ a = α ∧ t ∘ b = β

theorem rel_comp_map {G G' : Type} [Group G] [Group G'] (t : G →* G') {g : ℕ} (a b : Fin g → G) :
    ProPGrothendieck.rel (t ∘ a) (t ∘ b) = t (ProPGrothendieck.rel a b) := by
  simp [ProPGrothendieck.rel, map_list_prod, List.map_ofFn, Function.comp_def]

theorem exists_surface_presentation_unramified {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] {p : ℕ} [Fact p.Prime] (hι : Nonempty (k →+* PadicAlgCl p)) {n : ℕ} (hn : IsFunctionFieldOfGenus k M n) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : T2Space E) (ρ : (Ω ≃ₐ[M] Ω) →* E) (α β : Fin n → E),
      Continuous ρ ∧ Function.Surjective ρ ∧ proPSurfacePresentation Set.univ α β ∧ (∀ γ, ρ γ = 1 → CurveFundamentalGroupGenerators.InAll (∅ : Finset (Place k M)) γ) ∧
      ∀ (V : Place k M) O δ, Ine V O δ → ρ δ = 1 := by
  obtain ⟨_, _, _, rfl⟩ := hn
  obtain ⟨ι⟩ := hι
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) ∅
  have hcard : Cardinal.mk k ≤ Cardinal.continuum := CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective
  obtain ⟨α, β, x, -, hE, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E 0 Fin.elim0 ∅ ρ hcard
    ⟨fun c => c.elim0, fun V => by simp⟩ ⟨hc, hs, hk⟩
  let e := IsAlgClosure.equiv M Ω (AlgebraicClosure M)
  refine ⟨E, _, _, inferInstance, ρ.comp (AlgEquiv.autCongr e).toMonoidHom, α, β, hc.comp (continuous_autCongr₂ e),
    hs.comp (AlgEquiv.autCongr e).surjective, ⟨?_, fun G _ _ _ a b hr => ?_⟩, fun γ hγ N hN hO hI => ?_,
    fun V O δ hδ => (hk _).2 fun N _ _ h4 => h4 V _ _ (by simp) (ine_autCongr e hδ)⟩
  · have := hE.1
    rwa [rel_nil_eq_prod_commutators] at this
  · obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := hE.2 G a b Fin.elim0 (by rw [rel_nil_eq_prod_commutators]; exact hr)
    exact ⟨t, ⟨h0, funext ha, funext hb⟩, fun t1 ⟨k0, ka, kb⟩ => hu t1 ⟨k0, congrFun ka, congrFun kb, fun c => c.elim0⟩⟩
  · have h2 := (hk _).1 hγ (N.comap (AlgEquiv.autCongr e.symm).toMonoidHom) (hN.comap _) (hO.preimage (continuous_autCongr₂ e.symm))
      fun V O δ hV hδ => hI V _ _ hV (ine_autCongr e.symm hδ)
    rw [← AlgEquiv.autCongr_symm] at h2
    exact (AlgEquiv.autCongr e).symm_apply_apply γ ▸ h2

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) (P : Set ℕ)
theorem NuS_normal : (NuS L C P).Normal := ⟨fun _ hn s => Subgroup.mem_sInf.2 fun U hU => hU.1.conj_mem _ (Subgroup.mem_sInf.1 hn U hU) s⟩
theorem isClosed_NuS : IsClosed (NuS L C P : Set (Ge L)) := by
  rw [NuS, Subgroup.coe_sInf]
  exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.2.1
variable [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
variable {L C} in
theorem exists_surface_presentation_geometric (hC : Cv L C) {p : ℕ} [Fact p.Prime] (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {n : ℕ}
    (hn : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : T2Space E) (ρ : Ge L →* E) (α β : Fin n → E),
      Continuous ρ ∧ Function.Surjective ρ ∧ proPSurfacePresentation Set.univ α β ∧ (∀ s, ρ s = 1 → s ∈ NuS L ∅ P) ∧
      ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge L, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → ρ s = 1 := by
  obtain ⟨-, hA, -, hin, ψ, -, hc, hc', hψ, -⟩ := geometricGroup_comparison p K Ω L C hC
  obtain ⟨E, _, _, _, ρ, α, β, h1, h2, h3, h4, h5⟩ := exists_surface_presentation_unramified (Ω := Ω) hι hn
  refine ⟨E, _, _, inferInstance, ρ.comp ψ.symm.toMonoidHom, α, β, h1.comp hc', h2.comp ψ.symm.surjective, h3, fun s hs => ?_,
    fun V hV s hs => ?_⟩
  · obtain ⟨γ, rfl⟩ := ψ.surjective s
    refine Subgroup.mem_sInf.2 fun U ⟨k1, k2, _, k4⟩ => h4 γ (by simpa using hs) (U.comap ψ.toMonoidHom) (k1.comap _) (k2.preimage hc)
      fun V O δ _ ⟨e, hδ⟩ => ?_
    have hO : IsPlaceTrivialOnConstants K O := ⟨fun e' => V.2.2 (by rw [← e, e']; rfl), fun z hz => by
      have := V.2.1 ⟨z, mem_algebraicClosure_iff.2 hz⟩
      rw [← e] at this
      exact this⟩
    exact k4 O hO (fun hm => hm) (ψ δ) ((hin O hO _).1 fun z => by rw [hψ]; exact hδ z)
  · obtain ⟨γ, rfl⟩ := ψ.surjective s
    have := h5 ⟨V.comap (algebraMap (GeometricFunctionField L) Ω), fun c => hV.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => hV.1
        (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField L) V fun a => (show a ∈ V.comap (algebraMap (GeometricFunctionField L) Ω) from e ▸ trivial))⟩ V γ
        ⟨rfl, fun z => by rw [← hψ]; exact (hin V hV _).2 hs z⟩
    simpa using this

variable {L C} in
theorem exists_proP_surface_quotient_ker_NuS (hC : Cv L C) {p : ℕ} [Fact p.Prime] (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {n : ℕ}
    (hn : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G)
      (a b : Fin n → G) (h : Ge L →* G), proPSurfacePresentation P a b ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = NuS L ∅ P := by
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  have := NuS_normal L ∅ P
  have := isClosed_NuS L ∅ P
  obtain ⟨E, _, _, _, ρ, α, β, hc, hs, hE, hk, hI⟩ := exists_surface_presentation_geometric P hC hι hn
  let π := QuotientGroup.mk' (NuS L ∅ P)
  have hπc : Continuous π := QuotientGroup.continuous_mk
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hπk : π.ker = NuS L ∅ P := QuotientGroup.ker_mk' _
  obtain ⟨q, hq, hqπ⟩ := as_lift ρ π hc hs hπc fun γ h => (QuotientGroup.eq_one_iff γ).2 (hk γ h)
  refine ⟨_, _, _, inferInstance, inferInstance, q ∘ α, q ∘ β, π, ⟨by rw [rel_comp_map, hE.1, map_one], ?_⟩, hπc, hπs, hπk⟩
  intro G _ _ hP a b hr
  obtain ⟨t, ⟨h1, h2, h3⟩, hu⟩ := hE.2 G (fun _ _ _ => trivial) a b hr
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hl : IsLocallyConstant (t.comp ρ) := h1.comp_continuous hc
  obtain ⟨s, hsc, hsπ⟩ := as_lift π (t.comp ρ) hπc hπs hl.continuous fun γ h =>
    Subgroup.mem_sInf.1 (hπk.le h) (t.comp ρ).ker ⟨inferInstance, hl.isOpen_fiber 1,
      fun q hq hd => hP q hq (hd.trans (by rw [Subgroup.index_ker]; exact Subgroup.card_subgroup_dvd_card _)),
      fun V hV _ s hs => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hI V hV s hs, map_one]⟩
  have hst : ∀ y, s (q y) = t y := fun y => by
    obtain ⟨γ, rfl⟩ := hs y
    rw [hqπ, hsπ]; rfl
  refine ⟨s, ⟨(IsLocallyConstant.iff_continuous _).2 hsc, funext fun i => (hst _).trans (congrFun h2 i),
    funext fun i => (hst _).trans (congrFun h3 i)⟩, ?_⟩
  rintro s' ⟨k1, k2, k3⟩
  have e := hu (s'.comp q) ⟨k1.comp_continuous hq, k2, k3⟩
  refine MonoidHom.ext fun y => ?_
  obtain ⟨γ, rfl⟩ := hπs y
  rw [← hqπ, hst, ← e]; rfl
end

theorem completeCurveProPGroup_holds : CompleteCurveProPGroup := by
  intro K Ω _ _ _ _ _ _ _ L C hC p _ P g hι hn hg
  obtain ⟨G, _, _, _, _, a, b, h, h1, h2⟩ := exists_proP_surface_quotient_ker_NuS P hC hι hn
  exact ⟨G, _, _, inferInstance, inferInstance, a, b, h, ⟨hg, h1⟩, h2⟩
end ProPGrothendieck.ProSigmaSurfaceGroups
