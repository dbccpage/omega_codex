import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField Cardinal
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
theorem unramified_quotients_determined_by_generators (k M Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (S : Finset (Place k M)) (hk : #k ≤ 𝔠) :
    ∃ (α β : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → Ω ≃ₐ[M] Ω) (x : Fin S.card → Ω ≃ₐ[M] Ω), ∀ (P : Type) [Group P] [Finite P] (t t' : (Ω ≃ₐ[M] Ω) →* P),
      IsLocallyConstant t → IsLocallyConstant t' → (∀ V O δ, V ∉ S → Ine V O δ → t δ = 1) → (∀ V O δ, V ∉ S → Ine V O δ → t' δ = 1) →
      CuspedSurfaceGroupWeights.rel (t ∘ α) (t ∘ β) (t ∘ x) = 1 ∧ (t' ∘ α = t ∘ α → t' ∘ β = t ∘ β → t' ∘ x = t ∘ x → t' = t) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : Algebra.IsAlgebraic M Ω := IsAlgClosure.isAlgebraic
  let e := IsAlgClosure.equiv M (AlgebraicClosure M) Ω
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hr⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  obtain ⟨α, β, x, -, hE, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E S.card (fun c => (S.equivFin.symm c : Place k M)) S ρ hk
    ⟨Subtype.val_injective.comp S.equivFin.symm.injective, fun V =>
      ⟨fun hV => ⟨S.equivFin ⟨V, hV⟩, by simp⟩, fun ⟨c, hc⟩ => hc ▸ (S.equivFin.symm c).2⟩⟩ ⟨hc, hs, hr⟩
  choose σ hσ using hs
  refine ⟨fun i => e.autCongr (σ (α i)), fun i => e.autCongr (σ (β i)), fun i => e.autCongr (σ (x i)), fun P _ _ => ?_⟩
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have key : ∀ t : (Ω ≃ₐ[M] Ω) →* P, IsLocallyConstant t → (∀ V O δ, V ∉ S → Ine V O δ → t δ = 1) →
      ∃ s : E →* P, IsLocallyConstant s ∧ (∀ γ, s (ρ γ) = t (e.autCongr γ)) ∧ ∀ y, s y = t (e.autCongr (σ y)) := fun t a b => by
    have hl : IsLocallyConstant (t.comp e.autCongr.toMonoidHom) := a.comp_continuous (continuous_autCongr₂ e)
    obtain ⟨s, c, d⟩ := as_lift ρ (t.comp e.autCongr.toMonoidHom) hc (fun y => ⟨_, hσ y⟩) hl.continuous fun γ h =>
      (hr γ).1 h (t.comp e.autCongr.toMonoidHom).ker inferInstance (hl.isOpen_fiber 1) fun V O δ hV hδ => b V _ _ hV (ine_autCongr e hδ)
    exact ⟨s, (IsLocallyConstant.iff_continuous _).2 c, d, fun y => (congrArg s (hσ y).symm).trans (d _)⟩
  intro t t' a a' b b'
  obtain ⟨s, c, d, f⟩ := key t a b
  obtain ⟨s', c', d', f'⟩ := key t' a' b'
  have r : CuspedSurfaceGroupWeights.rel (fun i => s (α i)) (fun i => s (β i)) (fun i => s (x i)) = 1 := by rw [← as_rel_map, hE.1, map_one]
  refine ⟨by simp only [f] at r; exact r, fun h1 h2 h3 => MonoidHom.ext fun γ => ?_⟩
  obtain ⟨γ, rfl⟩ := e.autCongr.surjective γ
  rw [← d, ← d', (hE.2 P _ _ _ r).unique ⟨c', fun i => by rw [f, f']; exact congrFun h1 i, fun i => by rw [f, f']; exact congrFun h2 i,
    fun i => by rw [f, f']; exact congrFun h3 i⟩ ⟨c, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]
theorem Pl_Ie_residue_of_Ine {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (x : Ω) (hx : Algebra.IsAlgebraic k⟮x⟯ Ω) {M : IntermediateField k Ω}
    {V : Place k M} {O : ValuationSubring Ω} {δ : Ω ≃ₐ[M] Ω} (h : Ine V O δ) :
    IsPlaceTrivialOnConstants k O ∧ IsInertiaMap O δ ∧ (∀ z : M, z ∈ V.1 → z.1 ∈ O) ∧ ∀ z ∈ O, ∃ c : k, O.valuation (z - algebraMap k Ω c) < 1 := by
  have a : ∀ z : M, z ∈ V.1 → z.1 ∈ O := fun z m => h.1.ge m
  have b : ∀ c, algebraMap k Ω c ∈ O := fun c => a _ (V.2.1 c)
  have c : O ≠ ⊤ := fun e => V.2.2 (by rw [← h.1, e]; rfl)
  have d := rational_residue_of_isAlgebraic k Ω x hx ⟨O, b, c⟩
  refine ⟨⟨c, fun z o => ?_⟩, (mem_iff_map_mem_iff_valuation_sub_lt_one O δ.toRingEquiv (fun c => δ.commutes (algebraMap k M c)) d).1 h.2, a, d⟩
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral))
  exact e ▸ b c
theorem sc_rel {P : Type} [Group P] {g n : ℕ} (hg : g = 0) (hn : n ≤ 1) (a b : Fin g → P) (x : Fin n → P) (h : CuspedSurfaceGroupWeights.rel a b x = 1) (c : Fin n) : x c = 1 := by
  subst hg
  obtain rfl : n = 1 := le_antisymm hn c.pos
  rw [Subsingleton.elim c 0]
  simpa [CuspedSurfaceGroupWeights.rel] using h
theorem sc_holds : LineHasNoCover := by
  intro k Ω _ _ _ _ _ v al _ N hk cl hN
  refine eq_top_iff.2 fun s _ => ?_
  by_cases hv : IsAlgebraic k v
  · have := (isAlgebraic_adjoin_simple hv.isIntegral).trans k k⟮v⟯ Ω
    rw [show s = 1 from AlgEquiv.ext fun z => by
      obtain ⟨c, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2 z
      exact s.commutes (algebraMap k _ c)]
    exact one_mem _
  obtain ⟨n, _, _, _, -⟩ := exists_genus_of_adjoin_finset v hv {v} k⟮v⟯ (by simp) (mem_adjoin_simple_self k v)
  have : CharZero k⟮v⟯ := algebraRat.charZero _
  have : IsAlgClosure k⟮v⟯ Ω := ⟨inferInstance, al⟩
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed k⟮v⟯ Ω
  have top : k⟮AdjoinSimple.gen k v⟯ = ⊤ := lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)
  have fin := FunctionFieldAdelesRiemannRoch.finite_setOf_poles₂ (k := k) (AdjoinSimple.gen k v)
  have one : fin.toFinset.card ≤ 1 := Finset.card_le_one.2 fun V a W b => by_contra fun o => by
    obtain ⟨_, e⟩ := FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds₂ _ (FunctionFieldAdelesRiemannRoch.cl_trans_of_top top)
    rw [finrank_eq_one_iff_eq_top.2 top] at e
    have := FunctionFieldAdelesRiemannRoch.in_two_le_finsum (FunctionFieldAdelesRiemannRoch.finite_support_pole_order₂ (k := k) (AdjoinSimple.gen k v)) (fun _ => le_max_left _ _) o
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, FunctionFieldAdelesRiemannRoch.mem_iff_ord] at a b
    omega
  obtain ⟨α, β, x, h⟩ := unramified_quotients_determined_by_generators k k⟮v⟯ Ω fin.toFinset hk
  have g0 := FunctionFieldAdelesRiemannRoch.cl_gen_of_top top
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨N, cl⟩).ge (Subgroup.mem_sInf.2 fun U ⟨o, l⟩ => U.normalCore_le ?_)
  have := U.quotient_finite_of_isOpen o
  have := U.finiteIndex_of_finite_quotient
  have o' : IsOpen (U.normalCore : Set (Ω ≃ₐ[k⟮v⟯] Ω)) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen o))
  have := QuotientGroup.discreteTopology o'
  obtain ⟨r, q⟩ := h _ (QuotientGroup.mk' U.normalCore) 1 ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (IsLocallyConstant.const 1)
    (fun V O δ a b => (QuotientGroup.eq_one_iff _).2 fun g => by
      obtain ⟨c, d, e, -⟩ := Pl_Ie_residue_of_Ine v al (ine_autCongr g b)
      exact l (hN _ c (e (AdjoinSimple.gen k v) (by simpa using a)) _ d)) fun _ _ _ _ _ => rfl
  exact (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun (q (funext fun i => (g0 ▸ i).elim0) (funext fun i => (g0 ▸ i).elim0)
    (funext fun i => (sc_rel g0 one _ _ _ r i).symm)) s).symm
end ProPGrothendieck.IR.SingleIrreducibleLayer
