import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.MarkedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.DeepLevelGenus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalFunctionFieldGenus

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedSurfaceGroups IntermediateField
open scoped Classical
theorem exists_presentation_with_inertia {p : ℕ} [Fact p.Prime] {k Q M : Type} [Field k] [Group Q] [TopologicalSpace Q] [T2Space Q] [Field M] [Algebra k M] [CharZero k]
    {S : Finset (Place k M)} {π : GaM M →* Q} [IsTopologicalGroup Q] [IsAlgClosed k] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M]
    (ι : k →+* PadicAlgCl p) (hπ : Grp p S π) {n g : ℕ} {V : Fin (n + 1) → Place k M} (hL : CurveGroupType.Lists V S) (hg : FunctionFieldAdelesRiemannRoch.gen k M = g) :
    ∃ (a b : Fin g → Q) (x : _), Pre p a b x ∧ CurveGroupType.GeneratesInertiaImages V π x := by
  subst hg
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  obtain ⟨α, β, x, -, hE, hI, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E _ V S ρ (CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective) hL ⟨hc, hs, hk⟩
  obtain ⟨q, hq, hqπ⟩ := as_lift ρ π hc hs hπ.1 fun γ h => (hπ.2.2 γ).2 fun N h1 h2 _ h4 => (hk γ).1 h N h1 h2 h4
  refine ⟨q ∘ α, q ∘ β, q ∘ x, ⟨?_, fun P _ _ hP a b ξ hr => ?_⟩, fun c => (hI c).imp fun O h => ⟨h.1, inertia_image_iff_mem_cyc_map hq hqπ h.2⟩⟩
  · exact (as_rel_map q α β x).symm.trans (by rw [hE.1, map_one])
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, hu⟩ := hE.2 P a b ξ hr
  obtain ⟨s, k1, k2, k3⟩ := finite_pGroup_hom_descends_of_kills_inertia hπ hc hs hqπ hP t h1 fun V O δ hV hδ => by rw [(hk δ).2 fun N _ _ h4 => h4 V O δ hV hδ, map_one]
  exact ⟨s, ⟨k1, fun i => (k2 _).trans (h2 i), fun i => (k2 _).trans (h3 i), fun i => (k2 _).trans (h4 i)⟩,
    fun s' ⟨l1, l2, l3, l4⟩ => k3 _ (hu _ ⟨l1.comp_continuous hq, l2, l3, l4⟩)⟩
theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₅ {F : Type} [Field F] (V : ValuationSubring F) (f : F) : V.valuation f < 1 ↔ f = 0 ∨ f⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, not_le]
  by_cases h : f = 0
  · simp [h]
  · have : 0 < V.valuation f := (Valuation.pos_iff _).2 h
    rw [one_lt_inv₀ this, or_iff_right h]
theorem four_cusps_distinct {k F : Type} [Field k] [Field F] [Algebra k F] {u : F} {x : k} (h0 : x ≠ 0) (h1 : x ≠ 1) (hu : u ≠ 0) (W : Place k F) {i j : Fin 4}
    (hi : W.1.valuation (cu u (algebraMap k F x) i) < 1) (hj : W.1.valuation (cu u (algebraMap k F x) j) < 1) : i = j := by
  have A : ∀ a b : k, W.1.valuation (u - algebraMap k F a) < 1 → W.1.valuation (u - algebraMap k F b) < 1 → a = b := fun a b ha hb => by
    have := W.1.valuation.map_sub_lt hb ha
    rw [sub_sub_sub_cancel_left, ← map_sub, valuation_lt_one_iff_eq_zero_or_inv_not_mem₅, ← map_inv₀, map_eq_zero] at this
    exact sub_eq_zero.1 (this.resolve_right fun h => h (W.2.1 _))
  have B : ∀ a : k, W.1.valuation (u - algebraMap k F a) < 1 → ¬ W.1.valuation u⁻¹ < 1 := fun a ha hb => by
    rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₅, inv_inv, inv_eq_zero] at hb
    have := W.1.add_mem _ _ ((W.1.valuation_le_one_iff _).1 ha.le) (W.2.1 a)
    rw [sub_add_cancel] at this
    exact hb.elim hu fun h => h this
  have C : ∀ l : Fin 4, l ≠ 2 → cu u (algebraMap k F x) l = u - algebraMap k F (![0, 1, 0, x] l) := fun l hl => by
    fin_cases l <;> simp [cu] at hl ⊢
  by_cases a : i = 2 <;> by_cases b : j = 2
  · rw [a, b]
  · rw [C j b] at hj
    subst a
    exact absurd hi (B _ hj)
  · rw [C i a] at hi
    subst b
    exact absurd hj (B _ hi)
  · rw [C j b] at hj
    rw [C i a] at hi
    have := A _ _ hi hj
    clear hi hj A B C
    revert this a b
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h0.symm, h1.symm]
theorem fourPuncturedTowerExistence_holds : FourPuncturedTowerExistence := by
  rintro p _ k _ _ _ x - ⟨ι₀⟩ h0 h1
  have ex : ∀ i : Fin 4, ∃ V : Place k (RatFunc k), V.1.valuation (cu RatFunc.X (algebraMap k _ x) i) < 1 := fun i => by
    have z : ∀ c : k, ∃ V : Place k (RatFunc k), V.1.valuation (RatFunc.X - algebraMap k _ c) < 1 := fun c =>
      (FunctionFieldAdelesRiemannRoch.in_exists_zero c).imp fun V h => (FunctionFieldAdelesRiemannRoch.val_lt_one_iff V _).2 (.inr h)
    fin_cases i
    · simpa [cu] using z 0
    · simpa [cu] using z 1
    · exact FunctionFieldAdelesRiemannRoch.in_pole_exists.imp fun V h => (FunctionFieldAdelesRiemannRoch.val_lt_one_iff V _).2 (.inr (by
        show 1 ≤ FunctionFieldAdelesRiemannRoch.ord V RatFunc.X⁻¹
        rw [FunctionFieldAdelesRiemannRoch.ord_inv]; omega))
    · exact z x
  choose V hV using ex
  have hi : V.Injective := fun i j e => four_cusps_distinct h0 h1 RatFunc.X_ne_zero (V j) (e ▸ hV i) (hV j)
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, ρ, hρ⟩, h4⟩ := curveGroupExists_holds p k (RatFunc k) (AlgebraicClosure (RatFunc k)) (Finset.univ.image V)
  have hL : CurveGroupType.Lists V (Finset.univ.image V) := ⟨hi, fun W => by simp⟩
  have pro := (h4 Q ρ hρ).1
  obtain ⟨a, b, y, hM, hI⟩ := exists_presentation_with_inertia ι₀ hρ hL FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero
  obtain ⟨T, ι, μ, -, -, f3, f4⟩ := exists_tower_isRamifiedOnlyAtMarks hρ
  choose O hO using hI
  obtain ⟨P, p1, p2, -⟩ := f4 _ _ O y hL.2 hO
  have : ∀ c, ∃ u : Multiplicative ℤ_[p] →ₜ* Q, u (.ofAdd 1) = y c := fun c => by
    obtain ⟨-, u, hu, h1, -⟩ := MarkedGraphOfGroups.exists_padicPower pro (y c) 0
    exact ⟨⟨u, hu⟩, h1⟩
  choose c hc using this
  obtain rfl : (fun i => c i (.ofAdd 1)) = y := funext hc
  let φ : RatFunc k →ₐ[k] T.KK := (fx k T.af ⊤).val.comp μ.toAlgHom
  have hφ : ∀ z i, φ z ∈ (P i).1 ↔ z ∈ (V i).1 := fun z i => by
    rw [p2, show ι (φ z) = _ from f3 z]
    exact SetLike.ext_iff.1 (hO i).1 z
  refine ⟨Q, _, _, {}, ⟨a, b, c, TowerLevels₃.exists_index_eq_pow_of_proP pro, hM.1, hM.2⟩, T, φ RatFunc.X, P, h0, h1, fun h => RatFunc.transcendental_X (K := k) ((isAlgebraic_algHom_iff φ φ.injective).1 h), ?_, p1, fun i => ?_⟩
  · rw [← Set.image_singleton, ← adjoin_map, RatFunc.adjoin_X]
    exact IntermediateField.ext fun z => ⟨fun ⟨w, _, e⟩ => e ▸ (μ w).2, fun hz => ⟨μ.symm ⟨z, hz⟩, trivial, congrArg Subtype.val (μ.apply_symm_apply _)⟩⟩
  · have : cu (φ RatFunc.X) (algebraMap k _ x) i = φ (cu RatFunc.X (algebraMap k _ x) i) := by
      rw [← φ.commutes]
      generalize algebraMap k (RatFunc k) x = w
      fin_cases i <;> simp only [cu] <;> simp
    rw [this, valuation_lt_one_iff_eq_zero_or_inv_not_mem₅, ← map_inv₀, hφ, map_eq_zero, ← valuation_lt_one_iff_eq_zero_or_inv_not_mem₅]
    exact hV i
end ProPGrothendieck.FourPuncturedLine.G
