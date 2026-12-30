import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CommonInertia.ConjugatePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.ImageOfPlace

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Polynomial AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {O O' : Place k L} {u w z : L} {x : k}
theorem place_valuation_algebraMap_eq_one₂₈ (O : Place k L) (h : x ≠ 0) : O.1.valuation (algebraMap k L x) = 1 := le_antisymm ((O.1.valuation_le_one_iff _).2 (O.2.1 x)) (by
  have := (O.1.valuation_le_one_iff _).2 (O.2.1 x⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h))] at this)
theorem valuation_add_algebraMap_eq_one₂ (h : x ≠ 0) (a : O.1.valuation w < 1) : O.1.valuation (w + algebraMap k L x) = 1 :=
  (Valuation.map_add_eq_of_lt_right _ (a.trans_eq (place_valuation_algebraMap_eq_one₂₈ O h).symm)).trans (place_valuation_algebraMap_eq_one₂₈ O h)
theorem valuation_cu_involution_lt_one (h : x ≠ 0) (u0 : u ≠ 0) (i : Fin 4) (a : O.1.valuation (cu u (algebraMap k L x) (i + 2)) < 1) : O.1.valuation (cu (algebraMap k L x / u) (algebraMap k L x) i) < 1 := by
  have c := place_valuation_algebraMap_eq_one₂₈ O h
  fin_cases i
  · simpa [cu, c] using a
  · have := valuation_add_algebraMap_eq_one₂ h a
    simp only [cu, Fin.mk_one, Fin.reduceAdd, Matrix.cons_val, sub_add_cancel] at a this ⊢
    rw [show algebraMap k L x / u - 1 = -(u - algebraMap k L x) / u by field, map_div₀, this, Valuation.map_neg]
    simpa using a
  · simpa [cu, c] using a
  · have := valuation_add_algebraMap_eq_one₂ one_ne_zero a
    simp only [cu, Fin.reduceFinMk, Fin.reduceAdd, Matrix.cons_val, map_one, sub_add_cancel] at a this ⊢
    rw [show algebraMap k L x / u - algebraMap k L x = -(u - 1) * algebraMap k L x / u by field, map_div₀, this, map_mul, c, Valuation.map_neg]
    simpa using a
theorem map_cuspCoordinate {L' F : Type} [Field L'] [FunLike F L L'] [RingHomClass F L L'] (f : F) (u w : L) (i : Fin 4) : f (cu u w i) = cu (f u) (f w) i := by
  fin_cases i <;> simp [cu]
theorem cuspCoordinate_ne_zero (t : Transcendental k u) (i : Fin 4) : cu u (algebraMap k L x) i ≠ 0 := by
  have : ∀ a, u - algebraMap k L a ≠ 0 := fun a e => t (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  fin_cases i
  · simpa [cu] using this 0
  · simpa [cu] using this 1
  · simpa [cu] using this 0
  · simpa [cu] using this x
theorem adjoin_le_adjoin_cuspCoordinate (i : Fin 4) : k⟮u⟯ ≤ k⟮cu u (algebraMap k L x) i⟯ := by
  have m := mem_adjoin_simple_self k (cu u (algebraMap k L x) i)
  refine adjoin_simple_le_iff.2 ?_
  fin_cases i
  · exact m
  · simpa [cu] using add_mem m (one_mem _)
  · simpa [cu] using inv_mem m
  · simpa [cu] using add_mem m (IntermediateField.algebraMap_mem _ x)
variable [IsAlgClosed k]
theorem exists_algebraMap_eq_of_pow_eq₂ {n : ℕ} (n0 : n ≠ 0) (h : z ^ n = algebraMap k L x) : ∃ b, algebraMap k L b = z :=
  minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (IsAlgebraic.of_pow n0.bot_lt (h ▸ isAlgebraic_algebraMap x)).isIntegral))
theorem mem_place_iff_of_coordinate_vanishes (w0 : w ≠ 0) (a : O.1.valuation w < 1) (b : O'.1.valuation w < 1) (m : z ∈ k⟮w⟯) : z ∈ O.1 ↔ z ∈ O'.1 := by
  have v : O.1.valuation w ≠ 0 ∧ O'.1.valuation w ≠ 0 := by simpa using w0
  have key : ∀ f : k[X], f.Splits → aeval w f = 0 ∨ ∃ n : ℤ, O.1.valuation (aeval w f) = O.1.valuation w ^ n ∧ O'.1.valuation (aeval w f) = O'.1.valuation w ^ n := fun f hf => by
    induction hf using Submonoid.closure_induction with
    | mem f hf =>
      obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hf <;> by_cases c0 : c = 0
      · simp [c0]
      · exact .inr ⟨0, by simp [place_valuation_algebraMap_eq_one₂₈ _ c0]⟩
      · exact .inr ⟨1, by simp [c0]⟩
      · exact .inr ⟨0, by simp [valuation_add_algebraMap_eq_one₂ c0 a, valuation_add_algebraMap_eq_one₂ c0 b]⟩
    | one => exact .inr ⟨0, by simp⟩
    | mul f g _ _ i j =>
      obtain i | ⟨m, i⟩ := i
      · simp [i]
      obtain j | ⟨n, j⟩ := j
      · simp [j]
      exact .inr ⟨m + n, by simp [i, j, zpow_add₀, v]⟩
  obtain ⟨f, g, rfl⟩ := (mem_adjoin_simple_iff _ _).1 m
  obtain i | ⟨m, i⟩ := key f (IsAlgClosed.splits _)
  · simp [i]
  obtain j | ⟨n, j⟩ := key g (IsAlgClosed.splits _)
  · simp [j]
  rw [← O.1.valuation_le_one_iff, ← O'.1.valuation_le_one_iff, map_div₀, map_div₀, i.1, i.2, j.1, j.2, ← zpow_sub₀ v.1, ← zpow_sub₀ v.2,
    zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 v.1) a, zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 v.2) b]
omit [IsAlgClosed k] in
theorem exists_ratFunc_algEquiv_X_eq (t : Transcendental k u) (g : k⟮u⟯ = ⊤) : ∃ e : RatFunc k ≃ₐ[k] L, e RatFunc.X = u :=
  ⟨((RatFunc.algEquivOfTranscendental u t).trans (equivOfEq g)).trans topEquiv, by simp⟩
omit [IsAlgClosed k] in
theorem exists_semilinear_ringAut_of_generators (t : Transcendental k u) (g : k⟮u⟯ = ⊤) (t' : Transcendental k w) (g' : k⟮w⟯ = ⊤) (σ : k ≃+* k) :
    ∃ a : RingAut L, (∀ c, a (algebraMap k L c) = algebraMap k L (σ c)) ∧ a u = w := by
  obtain ⟨e, rfl⟩ := exists_ratFunc_algEquiv_X_eq t g
  obtain ⟨e', rfl⟩ := exists_ratFunc_algEquiv_X_eq t' g'
  let ψ : RatFunc k ≃+* RatFunc k := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ)
  have h : ∀ f, ψ (algebraMap k[X] _ f) = algebraMap k[X] _ (f.map (σ : k →+* k)) := fun f => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f
  refine ⟨(e.symm.toRingEquiv.trans ψ).trans e'.toRingEquiv, fun c => ?_, ?_⟩
  · show e' (ψ (e.symm _)) = _
    rw [e.symm.commutes, ← e'.commutes, IsScalarTower.algebraMap_apply k k[X], h, IsScalarTower.algebraMap_apply k k[X] (RatFunc k)]
    simp
  · show e' (ψ (e.symm _)) = _
    rw [e.symm_apply_apply, ← RatFunc.algebraMap_X, h, map_X]
end
section
variable {p : ℕ} {k Q M : Type} [Field k] [Group Q] [TopologicalSpace Q] [Field M] [Algebra k M] {S : Finset (Place k M)} {π : GaM M →* Q}
theorem kernel_field_stable_of_permutes_points (hπ : Grp p S π) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M) (a : M ≃+* M) (ha : ∀ m, Ψ (algebraMap M _ m) = algebraMap M (AlgebraicClosure M) (a m))
    (hc : ∀ c : k, ∃ c' : k, a (algebraMap k M c') = algebraMap k M c) (hV : ∀ U W : Place k M, W.1.comap (a : M →+* M) = U.1 → W ∈ S → U ∈ S) (w : _)
    (hw : ∀ γ, π γ = 1 → γ (Ψ w) = Ψ w) (γ : GaM M) (hγ : π γ = 1) : γ w = w := by
  choose c0 hc0 using as_conj (M := M) Ψ fun z => ⟨a.symm z, by rw [ha]; simp⟩
  let c : GaM M →* GaM M := MonoidHom.mk' c0 fun γ δ => AlgEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := Ψ.surjective z
    rw [hc0, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc0, hc0]
  have hs : Function.Surjective c := fun δ => by
    obtain ⟨δ', h⟩ := as_conj (M := M) Ψ.symm (fun z => ⟨a z, by rw [← ha]; simp⟩) δ
    refine ⟨δ', AlgEquiv.ext fun z => ?_⟩
    have := hc0 δ' (Ψ.symm z)
    rw [h] at this
    show c0 δ' z = δ z
    simpa using this
  have hk : Continuous c := continuous_algEquiv_of_eventually_eq _ fun x z => by
    obtain ⟨w, rfl⟩ := Ψ.surjective z
    refine Filter.mem_of_superset ((isOpen_setOf_algEquiv_apply_eq w (x w)).mem_nhds rfl) fun y hy => ?_
    show c0 y (Ψ w) = c0 x (Ψ w)
    rw [hc0, hc0, show y w = x w from hy]
  refine Ψ.injective ((hc0 γ w).symm.trans (hw (c γ) ((hπ.2.2 _).2 fun N hN hNo hi hU => ?_)))
  refine (hπ.2.2 γ).1 hγ (N.comap c) (hN.comap _) (hNo.preimage hk) (by rwa [Subgroup.index_comap_of_surjective _ hs]) fun U O δ hU' ⟨hO, hδ⟩ => ?_
  let W : Place k M := ⟨U.1.comap a.symm.toRingHom, fun r => by
    obtain ⟨r', hr⟩ := hc r
    show a.symm _ ∈ U.1
    rw [← hr, a.symm_apply_apply]
    exact U.2.1 _, fun h => U.2.2 (eq_top_iff.2 fun z _ => by
      obtain ⟨z, rfl⟩ := a.symm.surjective z
      exact h.ge (ValuationSubring.mem_top z))⟩
  refine hU W (O.comap Ψ.symm.toRingHom) (c δ) (fun h => hU' (hV U W (ValuationSubring.ext _ _ fun z => ?_) h)) ⟨ValuationSubring.ext _ _ fun z => ?_, fun z => ?_⟩
  · show a.symm (a z) ∈ U.1 ↔ _
    rw [a.symm_apply_apply]
  · obtain ⟨z, rfl⟩ := a.surjective z
    show Ψ.symm (algebraMap M _ (a z)) ∈ O ↔ a.symm (a z) ∈ U.1
    rw [← ha, Ψ.symm_apply_apply, a.symm_apply_apply, ← hO]
    rfl
  · obtain ⟨z, rfl⟩ := Ψ.surjective z
    show Ψ.symm (Ψ z) ∈ O ↔ Ψ.symm (c0 δ (Ψ z)) ∈ O
    rw [hc0, Ψ.symm_apply_apply, Ψ.symm_apply_apply]
    exact hδ z
end
end ProPGrothendieck.FourPuncturedLine.G
