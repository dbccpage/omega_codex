import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField CurvesBelowTowersStatements ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck.L0 (Qb)

example : (∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) (p : ℕ) [Fact p.Prime]
    (_ : algebraicClosure K Ω →+* PadicAlgCl p) (P : Set ℕ) (n : ℕ) (S : Finset (Place (algebraicClosure K Ω) (GeometricFunctionField L))),
    Cv L C → IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n →
    (S : Set (Place (algebraicClosure K Ω) (GeometricFunctionField L))) = {V | V.1.comap (geometricFunctionFieldInclusion L) ∈ C} → S ≠ ∅ →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G) (h : Ge L →* G),
      Continuous h ∧ Function.Surjective h ∧ (∀ s, h s = 1 ↔ s ∈ NuS L C P) ∧ ∃ a : Fin (2 * n + S.card - 1) → G,
        ∀ (H : Type) [Group H] [Finite H], (∀ q, q.Prime → q ∣ Nat.card H → q ∈ P) →
          ∀ α, ∃! t : G →* H, IsLocallyConstant t ∧ t ∘ a = α) ↔ OpenCurveProPFree := by
  constructor
  · intro H K Ω _ _ _ _ _ _ _ L C hC p _ P n r S ⟨ι⟩ hn hS h0 hr
    obtain rfl : r = 2 * n + S.card - 1 := by omega
    obtain ⟨G, _, _, _, _, h, h1, h2, h3, a, h4⟩ := H K Ω L C p ι P n S hC hn (Set.ext hS) h0.ne_empty
    exact ⟨G, _, _, ‹_›, ‹_›, a, h, h4, h1, h2, Subgroup.ext h3⟩
  · intro H K Ω _ _ _ _ _ _ _ L C p _ ι P n S hC hn hS h0
    have h0 := Finset.nonempty_iff_ne_empty.2 h0
    have := h0.card_pos
    obtain ⟨G, _, _, _, _, a, h, h4, h1, h2, h3⟩ := H K Ω L C hC p P n (2 * n + S.card - 1) S ⟨ι⟩ hn (Set.ext_iff.1 hS) h0 (by omega)
    exact ⟨G, _, _, ‹_›, ‹_›, h, h1, h2, fun s => by rw [← h3]; rfl, a, h4⟩

theorem exists_free_quotient_unramified_off {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] {p : ℕ} [Fact p.Prime] (hι : Nonempty (k →+* PadicAlgCl p)) {n r : ℕ} (hn : IsFunctionFieldOfGenus k M n)
    (S : Finset (Place k M)) (h0 : S.Nonempty) (hr : 2 * n + S.card = r + 1) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : T2Space E) (ρ : (Ω ≃ₐ[M] Ω) →* E) (α : Fin r → E),
      Continuous ρ ∧ Function.Surjective ρ ∧ FeP Set.univ α ∧ (∀ γ, ρ γ = 1 → CurveFundamentalGroupGenerators.InAll S γ) ∧
      ∀ (V : Place k M) O δ, V ∉ S → Ine V O δ → ρ δ = 1 := by
  obtain ⟨_, _, _, rfl⟩ := hn
  obtain ⟨ι⟩ := hι
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  have hcard : Cardinal.mk k ≤ Cardinal.continuum := CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective
  obtain ⟨α, β, x, -, hE, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E S.card (fun i => S.equivFin.symm i) S ρ hcard
    ⟨Subtype.val_injective.comp S.equivFin.symm.injective, fun V => ⟨fun h => ⟨S.equivFin ⟨V, h⟩, by simp⟩,
      by rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2⟩⟩ ⟨hc, hs, hk⟩
  obtain ⟨a, ha⟩ := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr E _ _ α β x h0.card_pos hE
  obtain rfl : r = _ := (Nat.sub_eq_of_eq_add hr).symm
  let e := IsAlgClosure.equiv M Ω (AlgebraicClosure M)
  refine ⟨E, _, _, inferInstance, ρ.comp (AlgEquiv.autCongr e).toMonoidHom, a, hc.comp (continuous_autCongr₂ e),
    hs.comp (AlgEquiv.autCongr e).surjective, fun G _ _ _ b => ?_, fun γ hγ N hN hO hI => ?_,
    fun V O δ hV hδ => (hk _).2 fun N _ _ h4 => h4 V _ _ hV (ine_autCongr e hδ)⟩
  · obtain ⟨t, ⟨h0, hb⟩, hu⟩ := ha G b
    exact ⟨t, ⟨h0, funext hb⟩, fun t1 ⟨k0, kb⟩ => hu t1 ⟨k0, congrFun kb⟩⟩
  · have h2 := (hk _).1 hγ (N.comap (AlgEquiv.autCongr e.symm).toMonoidHom) (hN.comap _) (hO.preimage (continuous_autCongr₂ e.symm))
      fun V O δ hV hδ => hI V _ _ hV (ine_autCongr e.symm hδ)
    rw [← AlgEquiv.autCongr_symm] at h2
    exact (AlgEquiv.autCongr e).symm_apply_apply γ ▸ h2

theorem exists_hom_trivial_on_inertia_outside {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} (P : Set ℕ)
    [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
    (hC : Cv L C) {p : ℕ} [Fact p.Prime] (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {n r : ℕ}
    (hn : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n) (S : Finset (Place (algebraicClosure K Ω) (GeometricFunctionField L)))
    (hS : ∀ V, V ∈ S ↔ V.1.comap (geometricFunctionFieldInclusion L) ∈ C) (h0 : S.Nonempty) (hr : 2 * n + S.card = r + 1) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : T2Space E) (ρ : Ge L →* E) (α : Fin r → E),
      Continuous ρ ∧ Function.Surjective ρ ∧ FeP Set.univ α ∧ (∀ s, ρ s = 1 → s ∈ NuS L C P) ∧
      ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → ∀ s : Ge L, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → ρ s = 1 := by
  obtain ⟨-, hA, -, hin, ψ, -, hc, hc', hψ, -⟩ := geometricGroup_comparison p K Ω L C hC
  obtain ⟨E, _, _, _, ρ, α, h1, h2, h3, h4, h5⟩ := exists_free_quotient_unramified_off (Ω := Ω) hι hn S h0 hr
  have hcm : ∀ O : ValuationSubring Ω, (O.comap (algebraMap (GeometricFunctionField L) Ω)).comap (geometricFunctionFieldInclusion L) = O.comap (algebraMap L Ω) := fun _ => rfl
  refine ⟨E, _, _, inferInstance, ρ.comp ψ.symm.toMonoidHom, α, h1.comp hc', h2.comp ψ.symm.surjective, h3, fun s hs => ?_,
    fun V hV hVC s hs => ?_⟩
  · obtain ⟨γ, rfl⟩ := ψ.surjective s
    refine Subgroup.mem_sInf.2 fun U ⟨k1, k2, _, k4⟩ => h4 γ (by simpa using hs) (U.comap ψ.toMonoidHom) (k1.comap _) (k2.preimage hc)
      fun V O δ hV ⟨e, hδ⟩ => ?_
    have hO : IsPlaceTrivialOnConstants K O := ⟨fun e' => V.2.2 (by rw [← e, e']; rfl), fun z hz => by
      have := V.2.1 ⟨z, mem_algebraicClosure_iff.2 hz⟩
      rw [← e] at this
      exact this⟩
    exact k4 O hO (fun hm => hV ((hS V).2 (by rwa [← e, hcm]))) (ψ δ) ((hin O hO _).1 fun z => by rw [hψ]; exact hδ z)
  · obtain ⟨γ, rfl⟩ := ψ.surjective s
    have := h5 ⟨V.comap (algebraMap (GeometricFunctionField L) Ω), fun c => hV.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => hV.1
        (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField L) V fun a => (show a ∈ V.comap (algebraMap (GeometricFunctionField L) Ω) from e ▸ trivial))⟩ V γ
        (fun hm => hVC (hcm V ▸ (hS _).1 hm)) ⟨rfl, fun z => by rw [← hψ]; exact (hin V hV _).2 hs z⟩
    simpa using this

theorem openCurveProPFree_holds : OpenCurveProPFree := by
  intro K Ω _ _ _ _ _ _ _ L C hC p _ P n r S hι hn hS h0 hr
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  have := NuS_normal L C P
  have := isClosed_NuS L C P
  obtain ⟨E, _, _, _, ρ, α, hc, hs, hE, hk, hI⟩ := exists_hom_trivial_on_inertia_outside P hC hι hn S hS h0 hr
  let π := QuotientGroup.mk' (NuS L C P)
  have hπc : Continuous π := QuotientGroup.continuous_mk
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hπk : π.ker = NuS L C P := QuotientGroup.ker_mk' _
  obtain ⟨q, hq, hqπ⟩ := as_lift ρ π hc hs hπc fun γ h => (QuotientGroup.eq_one_iff γ).2 (hk γ h)
  refine ⟨_, _, _, inferInstance, inferInstance, q ∘ α, π, ?_, hπc, hπs, hπk⟩
  intro G _ _ hP a
  obtain ⟨t, ⟨h1, h2⟩, hu⟩ := hE G (fun _ _ _ => trivial) a
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hl : IsLocallyConstant (t.comp ρ) := h1.comp_continuous hc
  obtain ⟨s, hsc, hsπ⟩ := as_lift π (t.comp ρ) hπc hπs hl.continuous fun γ h =>
    Subgroup.mem_sInf.1 (hπk.le h) (t.comp ρ).ker ⟨inferInstance, hl.isOpen_fiber 1,
      fun q hq hd => hP q hq (hd.trans (by rw [Subgroup.index_ker]; exact Subgroup.card_subgroup_dvd_card _)),
      fun V hV hVC s hs => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hI V hV hVC s hs, map_one]⟩
  have hst : ∀ y, s (q y) = t y := fun y => by
    obtain ⟨γ, rfl⟩ := hs y
    rw [hqπ, hsπ]; rfl
  refine ⟨s, ⟨(IsLocallyConstant.iff_continuous _).2 hsc, funext fun i => (hst _).trans (congrFun h2 i)⟩, ?_⟩
  rintro s' ⟨k1, k2⟩
  have e := hu (s'.comp q) ⟨k1.comp_continuous hq, k2⟩
  refine MonoidHom.ext fun y => ?_
  obtain ⟨γ, rfl⟩ := hπs y
  rw [← hqπ, hst, ← e]; rfl
end ProPGrothendieck.ProSigmaFreeGroups
