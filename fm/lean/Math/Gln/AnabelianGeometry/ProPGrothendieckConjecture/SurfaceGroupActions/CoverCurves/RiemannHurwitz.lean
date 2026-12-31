import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise IntermediateField Classical
theorem riemann_hurwitz_unramified_outside₂ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (M N : CoordinatisedFunctionField k) [Algebra M.F N.F] [FiniteDimensional M.F N.F] [IsScalarTower k M.F N.F]
    (T : Finset M.FunctionFieldPlace) (T' : Set N.FunctionFieldPlace) (hT : ∀ P' : N.FunctionFieldPlace, P' ∈ T' ↔ ∃ P ∈ T, P'.1.comap (algebraMap M.F N.F) = P.1)
    (hu : ∀ P' ∉ T', ∀ (P : M.FunctionFieldPlace) t, P'.1.comap (algebraMap M.F N.F) = P.1 → IsUnif P t → ord P' (algebraMap M.F N.F t) = 1) :
    2 * (gen k N.F : ℤ) - 2 + T'.ncard = Module.finrank M.F N.F * (2 * gen k M.F - 2 + T.card) := by
  obtain ⟨h1, h2⟩ := fund (k := k) (F := M.F) N.F
  choose q hq using h1
  choose u hu' using fun P : M.FunctionFieldPlace => exists_isUnif_thm P
  have hq' : ∀ (P' : N.FunctionFieldPlace) (P : M.FunctionFieldPlace), P'.1.comap (algebraMap M.F N.F) = P.1 ↔ q P' = P := fun P' P => by
    rw [hq]
    exact Subtype.ext_iff.symm
  let e : N.FunctionFieldPlace → ℤ := fun P' => ord P' (algebraMap M.F N.F (u (q P')))
  have h3 := (rh (k := k) (F := M.F) N.F e fun P' P t h ht => by
    obtain rfl := (hq' _ _).1 h
    rw [ord_algebraMap_eq_ramification_mul h (hu' _) t, ord_unif _ ht, mul_one]).2
  have hf : T'.Finite := (T.finite_toSet.biUnion fun P _ => (h2 P _ (hu' P)).1).subset fun P' m => by
    obtain ⟨P, a, b⟩ := (hT _).1 m
    exact Set.mem_biUnion a b
  obtain ⟨T', rfl⟩ := hf.exists_finset_coe
  have hm : ∀ P', P' ∈ T' ↔ q P' ∈ T := fun P' => by simpa [hq'] using hT P'
  have h4 : ∑ P' ∈ T', e P' = ∑ _P ∈ T, (Module.finrank M.F N.F : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := q) fun P' m => (hm P').1 m]
    refine Finset.sum_congr rfl fun P m => ?_
    have e1 : {P' : N.FunctionFieldPlace | P'.1.comap (algebraMap M.F N.F) = P.1} = ↑(T'.filter (q · = P)) := Set.ext fun P' => by
      simp only [Set.mem_ofPred_eq, hq', Finset.coe_filter, hm]
      exact ⟨fun h => ⟨h ▸ m, h⟩, fun h => h.2⟩
    rw [← (h2 P _ (hu' P)).2.2, e1, finsum_mem_coe_finset]
    exact Finset.sum_congr rfl fun P' m' => by rw [← (Finset.mem_filter.1 m').2]
  rw [finsum_eq_sum_of_support_subset (s := T') _ fun P' m => by_contra fun n => m (sub_eq_zero.2 (hu P' n _ _ (hq P') (hu' _))),
    Finset.sum_sub_distrib, h4] at h3
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  rw [Set.ncard_coe_finset]
  linarith

theorem exists_algebra_finrank_eq_relfinrank {k A B Ω : Type} [Field k] [Field A] [Field B] [Field Ω] [Algebra k A] [Algebra k B] [Algebra k Ω] (e : A →ₐ[k] Ω) (em : B →ₐ[k] Ω)
    (M : IntermediateField k Ω) (h : Set.range e = M) (h' : ∀ z, e z ∈ em.range) : ∃ (_ : Algebra A B) (_ : IsScalarTower k A B),
      (∀ z, em (algebraMap A B z) = e z) ∧ Module.finrank A B = IntermediateField.relfinrank M em.fieldRange := by
  let φ := AlgEquiv.ofInjectiveField em
  let i : A →ₐ[k] B := φ.symm.toAlgHom.comp (e.codRestrict _ h')
  have hi : ∀ z, em (i z) = e z := fun z => congrArg Subtype.val (φ.apply_symm_apply ⟨_, h' z⟩)
  let _ := i.toRingHom.toAlgebra
  refine ⟨_, IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm, hi, ?_⟩
  have h1 : M.comap em = i.fieldRange := SetLike.ext fun z => by
    change em z ∈ (M : Set Ω) ↔ _
    rw [← h]
    exact exists_congr fun y => by
      rw [← hi]
      exact em.injective.eq_iff
  rw [← IntermediateField.finrank_comap, h1]
  exact Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField i).toRingEquiv (RingEquiv.refl B) (RingHom.ext fun _ => rfl)

theorem coverComponentDegrees_of_ramificationIndex : FunctionAndNormValues₂ → EmbeddedFunctionFieldPlaces → VertexFunctionFields → RamificationIndexEqStabilizerIndex → NodalLayerPointsFunctions → CoverComponentDegrees := by
  intro _ ka kb kc d1 p _ _ Q G _ _ _ _ _ _ _ g h r x hp ly S L f v
  obtain ⟨⟨M, e, -, he, hg⟩, -, hf, -, N0, e0, H, -, -, r0, hH, -, hn⟩ := kb p Q G g h r x hp ly S v
  obtain ⟨-, -, -, d⟩ := d1 p Q G g h r x hp ly S L
  obtain ⟨a1, -, -, -, -, -, a2⟩ := ka p S.X M e
  obtain ⟨-, b1, -, -, -, -, b2⟩ := ka p S.X _ (L.em f v)
  have hs : (S.M v : Set S.X.Ω) ⊆ Set.range (L.em f v) := fun z m => (L.rng f v z).2 fun s hs => mem_Fx_iff_forall_apply_eq.1 hs.1 z m
  obtain ⟨_, _, hi, hr⟩ := exists_algebra_finrank_eq_relfinrank e (L.em f v) _ he fun z => hs (he ▸ Set.mem_range_self z)
  have e1 : (L.em f v).fieldRange = e0.fieldRange := SetLike.ext fun z => (L.rng f v z).trans (r0 z).symm
  rw [e1, hn] at hr
  have : FiniteDimensional M.F (L.X.C (L.cm f v)).F := Module.finite_of_finrank_pos (hr ▸ Nat.card_pos)
  choose W w1 w2 using b1
  have hpt : ∀ P', L.pt f v (W P') = ⟨L.cm f v, P'⟩ := fun P' => by
    obtain ⟨P, o, e2⟩ := L.exists_place_over_layer_point (w1 P') (d f v _ (w1 P')).1
    rw [e2, show P = P' from Subtype.ext (SetLike.ext fun z => (o z).trans (w2 P' z).symm)]
  have hst : {γ | L.A.V γ (L.cm f v) = L.cm f v} = MulAut.conj (r f) '' (H : Set G) := Set.ext fun γ => by
    obtain ⟨q, rfl⟩ := ly.1 γ
    obtain ⟨P'⟩ := exists_place (k := Qb p) (F := (L.X.C (L.cm f v)).F)
    have e2 := L.A.pv (r q) (L.pt f v (W P'))
    rw [(d f v _ (w1 P')).2.1, (d _ v _ (w1 P')).1, (d f v _ (w1 P')).1] at e2
    rw [Set.mem_ofPred_eq, ← e2]
    refine (L.eq _ _ _ _).trans ?_
    simp only [true_and, map_mul, Set.mem_image, SetLike.mem_coe, hH, MulAut.conj_apply]
    exact ⟨fun ⟨s, m, e3⟩ => ⟨_, ⟨s, m, rfl⟩, by rw [← e3, mul_inv_cancel_right]⟩,
      fun ⟨_, ⟨s, m, rfl⟩, e3⟩ => ⟨s, m, by rw [← e3, inv_mul_cancel_right]⟩⟩
  choose m hm using fun b : {b // S.vx b = v} => (a1 _ (S.marking₂ b).1.1).exists
  have mi : m.Injective := fun b b' e2 => by
    obtain ⟨s, s1, s2⟩ := (a2 _ _ (S.marking₂ b).1.1 (hm b)).1 _ (e2 ▸ hm b')
    exact Subtype.ext (S.sep _ _ (b.2.trans b'.2.symm) s (by rwa [b.2, ← he]) s2)
  have ov : ∀ P' (P : M.FunctionFieldPlace), P'.1.comap (algebraMap M.F _) = P.1 ↔ Ovp e (W P') P := fun P' P => by
    rw [SetLike.ext_iff]
    exact forall_congr' fun z => by rw [ValuationSubring.mem_comap, w2, hi]; exact iff_comm
  have mk : ∀ P', (⟨L.cm f v, P'⟩ : L.X.Pt) ∈ Set.range L.X.nd ↔ S.IsMarkedPlaceAtVertex v (W P') := fun P' => hpt P' ▸ (d f v _ (w1 P')).2.2.2.1
  have key := riemann_hurwitz_unramified_outside₂ M (L.X.C (L.cm f v)) (Finset.univ.image m) {P' | (⟨L.cm f v, P'⟩ : L.X.Pt) ∈ Set.range L.X.nd} (fun P' => by
    rw [Set.mem_ofPred_eq, mk]
    simp only [ov, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    refine ⟨fun ⟨b, b1, s, s1, s2⟩ => ⟨⟨b, b1⟩, fun z => ?_⟩, fun ⟨b, o⟩ => ⟨b, b.2, he ▸ (a2 _ _ (S.marking₂ b).1.1 (hm b)).1 _ o⟩⟩
    rw [hm, ← s2, ← apply_mem_smul_valuationSubring_iff (s := s), mem_Fx_iff_forall_apply_eq.1 s1 _ (he ▸ Set.mem_range_self z)]) fun P' n P t o ht => by
    obtain ⟨-, -, c1, ⟨w, hw⟩, c2⟩ := b2 _ _ (w1 P') (w2 P')
    have c3 := (kc p S.X _ (L.em f v) (S.M v) _ _ _ (L.tx f v ▸ (S.curveCondition v).1) hs (w1 P')
      (he ▸ ((a2 _ _ (w1 P') ((ov _ _).1 o)).2.2.2.2 t).1.1 ht) ((c2 w).1.1 hw)).2
    rw [Subgroup.relIndex_eq_one.2 fun s (s1 : s ∈ S.X.PointwiseFixingSubgroup (S.M v) ⊓ MulAction.stabilizer _ (W P')) => (mem_Fx_iff_forall_apply_eq (S := Set.range (L.em f v))).2 fun z hz => (L.rng f v z).1 hz s
      ⟨s1.1, by rw [hf _ (w1 P') (mt (mk P').2 n) s s1.1 s1.2]; exact one_mem _⟩, pow_one, ← hi] at c3
    exact ord_eq_of_val P' hw (by rw [zpow_one]; exact le_antisymm ((c1 _ _).2 c3.le) ((c1 _ _).2 c3.ge))
  have hc : {η : L.X.H | (L.X.nd η).1 = L.cm f v}.ncard = {P' | (⟨L.cm f v, P'⟩ : L.X.Pt) ∈ Set.range L.X.nd}.ncard := by
    rw [← Set.ncard_image_of_injective _ L.X.inj, ← Set.ncard_image_of_injective _ (sigma_mk_injective (β := fun w => (L.X.C w).FunctionFieldPlace) (i := L.cm f v))]
    refine congrArg _ (Set.ext fun ⟨w, P'⟩ => ⟨fun ⟨η, n, e2⟩ => ?_, fun ⟨P, ⟨η, n⟩, e2⟩ => ⟨η, congrArg Sigma.fst n, n.trans e2⟩⟩)
    obtain rfl : w = L.cm f v := (congrArg Sigma.fst e2).symm.trans n
    exact ⟨P', ⟨η, e2⟩, rfl⟩
  have h1 : {γ | L.A.V γ (L.cm f v) = L.cm f v}.ncard = Nat.card H := by
    rw [hst, Set.ncard_image_of_injective _ (MulAut.conj _).injective]
    rfl
  rw [hr, ← h1, ← hc, hg, Finset.card_image_of_injective _ mi, Finset.card_univ, ← Nat.card_eq_fintype_card] at key
  exact key
end ProPGrothendieck.NodalCurveReduction
