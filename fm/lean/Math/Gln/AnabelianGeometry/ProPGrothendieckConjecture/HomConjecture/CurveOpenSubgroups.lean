import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.LevelCompletedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.KernelField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Cofinality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal

section
variable {p : ℕ} [Fact p.Prime] {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ']

theorem curveProP_normalCore_index_primePow (ρ : Γ' →* Γ) (hc : Continuous ρ) (hi : Function.Injective ρ) (W : Subgroup Γ) [hn : W.Normal] (hW : W ≤ ρ.range)
    {a b : ℕ} (ha : W.index = p ^ a) (N : Subgroup Γ') [N.Normal] (hN : IsOpen (N : Set Γ')) (hb : N.index = p ^ b) :
    IsOpen ((N.map ρ).normalCore : Set Γ) ∧ ∃ e, (N.map ρ).normalCore.index = p ^ e := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : (N.map ρ).FiniteIndex := ⟨by
    rw [Subgroup.index_map_of_injective N hi, hb]
    exact mul_ne_zero (pow_ne_zero _ hp) (ne_zero_of_dvd_ne_zero (ha ▸ pow_ne_zero _ hp) (Subgroup.index_dvd_of_le hW))⟩
  have hcl : IsClosed (N.map ρ : Set Γ) := hc.isClosedMap _ (N.isClosed_of_isOpen hN)
  refine ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((N.map ρ).normalCore_isClosed hcl), IsPGroup.iff_card.1 fun x => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨a + b, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  intro c
  obtain ⟨y, hy⟩ := hW (hn.conj_mem _ (W.pow_index_mem x) c)
  refine ⟨y ^ N.index, N.pow_index_mem y, ?_⟩
  rw [map_pow, hy, conj_pow, ← pow_mul, ha, hb, pow_add]

theorem mem_normal_of_largest_quotient_subgroup (ρ : Γ' →* Γ) (hc : Continuous ρ) (hi : Function.Injective ρ) (W : Subgroup Γ) [W.Normal] (hW : W ≤ ρ.range)
    {a : ℕ} (ha : W.index = p ^ a) (J : Set Γ) (hJ : ∀ δ ∈ J, ∀ c, c * δ * c⁻¹ ∈ J) (hr : ∀ δ ∈ J, δ ∈ W) (γ : Γ') :
    (∀ N : Subgroup Γ, N.Normal → IsOpen (N : Set Γ) → (∃ e, N.index = p ^ e) → (∀ δ ∈ J, δ ∈ N) → ρ γ ∈ N) ↔
      ∀ N : Subgroup Γ', N.Normal → IsOpen (N : Set Γ') → (∃ e, N.index = p ^ e) → (∀ δ, ρ δ ∈ J → δ ∈ N) → γ ∈ N := by
  constructor
  · rintro h N hN hNo ⟨b, hb⟩ hI
    obtain ⟨h1, h2⟩ := curveProP_normalCore_index_primePow ρ hc hi W hW ha N hNo hb
    obtain ⟨y, hy, e⟩ := (N.map ρ).normalCore_le (h _ inferInstance h1 h2 fun δ hδ c => by
      obtain ⟨y, hy⟩ := hW (hr _ (hJ δ hδ c))
      exact ⟨y, hI y (hy ▸ hJ δ hδ c), hy⟩)
    exact hi e ▸ hy
  · rintro h N hN hNo ⟨b, hb⟩ hI
    refine h (N.comap ρ) inferInstance (hNo.preimage hc) (exists_eq_pow_of_dvd_prime_pow (e := b) Fact.out ?_) fun δ hδ => hI _ hδ
    rw [Subgroup.index_comap, ← hb]
    exact Subgroup.relIndex_dvd_index_of_normal _ _

omit [IsTopologicalGroup Γ] [T2Space Γ] in
theorem two_mul_genus_add_le_one_of_subsingleton [Subsingleton Γ] {g n : ℕ} {α β : Fin g → Γ} {x : Fin n → Γ} (h : CurveSurfaceGroup.Pre p α β x) : 2 * g + n ≤ 1 := by
  by_contra hc
  have h1 : ∀ (t : Γ →* Multiplicative (ZMod p)) y, t y ≠ Multiplicative.ofAdd 1 := fun t y e => by
    rw [Subsingleton.elim y 1, map_one] at e
    exact zero_ne_one (Multiplicative.ofAdd.injective e)
  rcases g with _ | g
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨t, ⟨-, -, -, ht⟩, -⟩ := h.2 _ CurveSurfaceGroup.as_zmodp 1 1
      (Fin.cons (Multiplicative.ofAdd 1) (Fin.cons (Multiplicative.ofAdd 1)⁻¹ 1)) (by simp [CuspedSurfaceGroupWeights.rel, List.ofFn_succ])
    exact h1 t _ (ht 0)
  · obtain ⟨t, ⟨-, ht, -, -⟩, -⟩ := h.2 _ CurveSurfaceGroup.as_zmodp (fun _ => Multiplicative.ofAdd 1) 1 1 (by simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn])
    exact h1 t _ (ht 0)
end

theorem nonempty_place_of_ratFunc_algebra (k M : Type) [Field k] [Field M] [Algebra (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    Nonempty (Place k M) := by
  classical
  obtain ⟨V, hV⟩ := rep_ext (algebraMap (RatFunc k) M) (RatFunc.inftyValuation k).valuationSubring
  refine ⟨V, fun c => ?_, fun e => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k (RatFunc k) M, hV, Valuation.mem_valuationSubring_iff]
    by_cases hc : c = 0
    · simp [hc]
    · exact (RatFunc.inftyValuation.C k hc).le
  · have h := (hV RatFunc.X).1 (e ▸ ValuationSubring.mem_top _)
    rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    omega

section
variable {p : ℕ} [Fact p.Prime] {k M Ω G : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]

omit [Fact p.Prime] in
theorem inG_open_normal_criterion (S : Finset (Place k M)) (γ : Ω ≃ₐ[M] Ω) : CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ ↔ ∀ N : Subgroup (Ω ≃ₐ[M] Ω), N.Normal →
    IsOpen (N : Set (Ω ≃ₐ[M] Ω)) → (∃ e, N.index = p ^ e) → (∀ δ, (∃ V O, V ∉ S ∧ CurveSurfaceGroup.Ine V O δ) → δ ∈ N) → γ ∈ N :=
  forall₄_congr fun _ _ _ _ => imp_congr_left ⟨fun h δ ⟨V, O, a, b⟩ => h V O δ a b, fun h V O δ a b => h δ ⟨V, O, a, b⟩⟩

theorem exists_place_comap_eq_iff [Algebra k Ω] [IsScalarTower k M Ω] [Algebra.IsAlgebraic M Ω] (O : ValuationSubring Ω) :
    (∃ P : Place k M, O.comap (algebraMap M Ω) = P.1) ↔ (∀ c, algebraMap k Ω c ∈ O) ∧ O ≠ ⊤ := by
  constructor
  · rintro ⟨P, h1⟩
    refine ⟨fun c => ?_, fun e => P.2.2 (top_unique fun z _ => ?_)⟩
    · rw [IsScalarTower.algebraMap_apply k M Ω]
      exact (h1 ▸ P.2.1 c : algebraMap k M c ∈ O.comap (algebraMap M Ω))
    · rw [← h1, e]; trivial
  · rintro ⟨h1, h2⟩
    have h3 : ∀ c, algebraMap k M c ∈ O.comap (algebraMap M Ω) := fun c => by
      simpa [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] using h1 c
    have h4 : O.comap (algebraMap M Ω) ≠ ⊤ := mt (fun e => rep_top O fun y => (SetLike.ext_iff.1 e y).2 trivial) h2
    exact ⟨⟨_, h3, h4⟩, rfl⟩

variable [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M]
  [IsAlgClosure M Ω] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_finset_topologicalClosure_eq_top₂ (S : Finset (Place k M)) (π : (Ω ≃ₐ[M] Ω) →* G) (hc : Continuous π) (hs : Function.Surjective π)
    (hin : ∀ γ, CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ → π γ = 1) : ∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤ := by
  classical
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨P⟩ := nonempty_place_of_ratFunc_algebra k M
  obtain ⟨-, ⟨E, _, _, _, _, _, _, π0, hπ⟩, hG⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M Ω (insert P S)
  obtain ⟨m, e, he, -⟩ := CurveSurfaceGroup.curveGroup_freeness_holds p k M Ω E π0 _ hπ (Finset.insert_nonempty _ _)
  obtain ⟨s, hs0⟩ := CurveSurfaceGroup.as_fg E (hG E π0 hπ).1 ⟨m, e, he⟩
  obtain ⟨q, hq, hqπ⟩ := CurveSurfaceGroup.as_lift π0 π hπ.1 hπ.2.1 hc fun γ h => hin γ fun N a b c d =>
    (hπ.2.2 γ).1 h N a b c fun V O δ hV => d V O δ fun h' => hV (Finset.mem_insert_of_mem h')
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := hs y
    exact ⟨π0 δ, hqπ δ⟩
  refine ⟨s.image q, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure]
  exact DenseRange.topologicalClosure_map_subgroup hq hqs.denseRange hs0

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Algebra k Ω] [IsScalarTower k M Ω]

theorem big_of_exists_mul_ne_mul {S : Finset (Place k M)} {π : (Ω ≃ₐ[M] Ω) →* G} (hι : Nonempty (k →+* PadicAlgCl p)) (hπ : CurveSurfaceGroup.Grp p S π)
    (hx : ∃ x y : G, x * y ≠ y * x) : Big p G := by
  intro U hU
  obtain ⟨u, v, huv⟩ := hx
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M Ω := {}
  have hP := ((CurveSurfaceGroup.curveGroupExists_holds p k M Ω S).2.2 G π hπ).1
  obtain ⟨α, β, x, hpre⟩ := pk p k M Ω G π S hι hπ
  have hd : 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen k M + S.card := by
    by_contra hc
    by_cases h0 : FunctionFieldAdelesRiemannRoch.gen k M = 0
    · exact huv (comm_of_genus_zero_of_punctures_le_two hP hpre h0 (by omega) u v)
    · exact huv (comm_of_genus_le_one_of_punctures_trivial hP hpre (by omega) (fun c => by have := c.2; omega) u v)
  obtain ⟨hc, hs, hI⟩ := hπ
  have h1 : ∀ δ, (∃ V O, V ∉ S ∧ CurveSurfaceGroup.Ine V O δ) → π δ = 1 := fun δ ⟨V, O, a, b⟩ => (hI δ).2 fun _ _ _ _ h => h V O δ a b
  obtain ⟨M', _, _, _, _, _, j, i, S', hj, hi, hS', hRH⟩ :=
    RiemannHurwitz₂.riemannHurwitzOpenSubgroup_of_place_orbits CompactGroupGalois.compact_group_place_orbits k M (Ω ≃ₐ[M] Ω) Ω (MulSemiringAction.toRingAut (Ω ≃ₐ[M] Ω) Ω) (IsScalarTower.toAlgHom k M Ω) (U.comap π) π.ker S
      galois_toRingAut_linear_over_constants (fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) z).symm) (hU.preimage hc) inferInstance
      (fun s hs => show π s ∈ U from hs ▸ U.one_mem)
      (fun f hf => (show f = 1 from AlgEquiv.ext fun z => DFunLike.congr_fun hf z) ▸ one_mem _)
      (fun O V hO hV f hf => h1 f ⟨V, O.1, hV, hO, hf⟩)
  let _ : Algebra M' Ω := j.toRingHom.toAlgebra
  have : IsScalarTower k M' Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have : CharZero M' := charZero_of_injective_algebraMap (algebraMap k M').injective
  obtain ⟨hA, ρ, hρ, hr⟩ := exists_galois_monoidHom_range_eq_closedSubgroup (M' := M') (U.comap π) ((U.isClosed_of_isOpen hU).preimage hc)
    fun z => (hj z).symm.trans ⟨fun h s hs => h ⟨s, hs⟩, fun h s => h s.1 s.2⟩
  have hC : IsAlgClosure M' Ω := ⟨IsAlgClosure.isAlgClosed M, hA⟩
  have : IsGalois M' Ω := {}
  have hρc := continuous_galois_monoidHom_of_apply_eq ρ hρ
  have hm : ∀ γ, (π.comp ρ) γ ∈ U := fun γ => hr.le ⟨γ, rfl⟩
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨a, ha⟩ := hP U.normalCore (Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (U.normalCore_isClosed (U.isClosed_of_isOpen hU))) inferInstance
  have hb : ∀ (O : ValuationSubring Ω) (V : Place k M) (V' : Place k M'), O.comap (algebraMap M Ω) = V.1 →
      O.comap (algebraMap M' Ω) = V'.1 → (V' ∈ S' ↔ V ∈ S) := fun O V V' e e' => by
    have e2 : V'.1.comap (i : M →+* M') = V.1 := by
      rw [← e, ← e']
      ext m
      exact (show j (i m) ∈ O ↔ _ by rw [hi]; rfl)
    rw [hS', e2]
    exact ⟨fun ⟨W, hW, e3⟩ => (Subtype.ext e3 : V = W) ▸ hW, fun h => ⟨V, h, rfl⟩⟩
  have hJ : ∀ δ, (∃ V O, V ∉ S ∧ CurveSurfaceGroup.Ine V O (ρ δ)) ↔ ∃ V O, V ∉ S' ∧ CurveSurfaceGroup.Ine V O δ := fun δ => by
    constructor
    · rintro ⟨V, O, hV, e, h⟩
      obtain ⟨V', e'⟩ := (exists_place_comap_eq_iff (M := M') O).2 ((exists_place_comap_eq_iff O).1 ⟨V, e⟩)
      exact ⟨V', O, mt (hb O V V' e e').1 hV, e', fun z => hρ δ z ▸ h z⟩
    · rintro ⟨V', O, hV, e', h⟩
      obtain ⟨V, e⟩ := (exists_place_comap_eq_iff (M := M) O).2 ((exists_place_comap_eq_iff O).1 ⟨V', e'⟩)
      exact ⟨V, O, mt (hb O V V' e e').2 hV, e, fun z => (hρ δ z).symm ▸ h z⟩
  obtain ⟨α', β', x', h'⟩ := pk p k M' Ω U ((π.comp ρ).codRestrict U hm) S' hι ⟨(hc.comp hρc).subtype_mk _, fun v => by
    obtain ⟨s, e⟩ := hs v.1
    obtain ⟨γ, rfl⟩ := hr.ge (show π s ∈ U from e ▸ v.2)
    exact ⟨γ, Subtype.ext e⟩, fun γ => by
      refine Subtype.ext_iff.trans ((hI (ρ γ)).trans ?_)
      rw [inG_open_normal_criterion, inG_open_normal_criterion]
      simp only [← hJ]
      exact mem_normal_of_largest_quotient_subgroup ρ hρc (fun a b e => AlgEquiv.ext fun z => by rw [← hρ, e, hρ]) (U.normalCore.comap π)
        (hr ▸ Subgroup.comap_mono U.normalCore_le) ((Subgroup.index_comap_of_surjective _ hs).trans ha)
        {δ | ∃ V O, V ∉ S ∧ CurveSurfaceGroup.Ine V O δ} (fun δ ⟨V, O, a, b⟩ c => ⟨V, _, a, ine_autCongr c b⟩)
        (fun δ hδ => show π δ ∈ U.normalCore from h1 δ hδ ▸ one_mem _) γ⟩
  refine ⟨_, _, α', β', x', h', ?_⟩
  rw [Subgroup.index_comap_of_surjective _ hs] at hRH
  have h2 : (U.index : ℤ) * 1 ≤ U.index * (2 * (FunctionFieldAdelesRiemannRoch.gen k M : ℤ) - 2 + S.card) :=
    mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  omega
end

theorem curveProP_openSubgroups_holds (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] : LevelGenusAndFiniteGeneration p G := by
  intro K Ω _ _ _ _ _ L C h hC hQ
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨n, _, _, _, -⟩, ha, -, -, ψ, S, c1, -, -, -, hS⟩ := geometricGroup_comparison p K Ω L C hC
  have := cof_cl _ Ω ha
  refine ⟨((prp_holds p K Ω L C hC).2 G h hQ).2.2, exists_finset_topologicalClosure_eq_top₂ (p := p) S (h.comp ψ.toMonoidHom) (hQ.1.comp c1) (hQ.2.1.comp ψ.surjective)
    fun γ hγ => hQ.2.2.1 ((hS γ).2 hγ), fun hι hk hx => ?_⟩
  have hB : Big p G := big_of_exists_mul_ne_mul (π := h.comp ψ.toMonoidHom) hι
    ⟨hQ.1.comp c1, hQ.2.1.comp ψ.surjective, fun γ => by rw [← hS, ← hk]; rfl⟩ hx
  refine ⟨hB, not_finite_iff_infinite.1 fun _ => ?_⟩
  obtain ⟨g, m, α, β, x, h1, h2⟩ := hB ⊥ (isOpen_discrete _)
  have := two_mul_genus_add_le_one_of_subsingleton h1
  omega
end ProPGrothendieck
