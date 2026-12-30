import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem exists_valuationSubring_extension {F E : Type} [Field F] [Field E] (i : F →+* E) (V : ValuationSubring F) : ∃ O : ValuationSubring E, O.comap i = V := by
  obtain ⟨O, h, l⟩ := IsLocalRing.exists_factor_valuationRing (i.comp V.subtype)
  refine ⟨O, SetLike.ext fun x => ⟨fun m => ?_, fun m => h ⟨x, m⟩⟩⟩
  rcases V.mem_or_inv_mem x with k | k
  · exact k
  rcases eq_or_ne x 0 with rfl | o
  · exact zero_mem _
  have u : IsUnit (((i.comp V.subtype).codRestrict O.toSubring h) ⟨x⁻¹, k⟩) :=
    IsUnit.of_mul_eq_one ⟨i x, m⟩ (Subtype.ext (by simp [o]))
  obtain ⟨y, e⟩ := (l.map_nonunit _ u).exists_right_inv
  have : x⁻¹ * y.1 = 1 := congrArg Subtype.val e
  have : x = y.1 := by field_simp at this; exact this.symm
  exact this ▸ y.2
theorem exists_spanning_family_of_finrank_le {k E : Type} [Field k] [AddCommGroup E] [Module k E] (T : Submodule k E) [FiniteDimensional k T] {N : ℕ} (h : Module.finrank k T ≤ N) :
    ∃ G : Fin N → E, (∀ i, G i ∈ T) ∧ T ≤ Submodule.span k (Set.range G) := by
  let b := Module.finBasis k T
  refine ⟨fun i => if e : i.1 < Module.finrank k T then b ⟨i, e⟩ else 0, fun i => by dsimp only; split_ifs <;> simp, fun x m => ?_⟩
  have e : x = ∑ j, b.repr ⟨x, m⟩ j • (b j : E) := by
    have := congrArg T.subtype (b.sum_repr ⟨x, m⟩).symm
    rwa [map_sum] at this
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, j.2.trans_le h⟩, by simp⟩)
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem deg_sum_single_one_eq_card {ι : Type} (s : Finset ι) (b : ι → Place k F) : deg (∑ i ∈ s, Finsupp.single (b i) (1 : ℤ)) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using deg_zero
  | insert a s h ih => rw [Finset.sum_insert h, deg_add, deg_single, ih, Finset.card_insert_of_notMem h]; push_cast; ring
theorem finrank_simple_pole_forms {n : ℕ} (hn : n ≠ 0) (b : Fin n → Place k F) : Module.finrank k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (-∑ i, Finsupp.single (b i) (1 : ℤ))) = gen k F + n - 1 := by
  have d : deg (-∑ i, Finsupp.single (b i) (1 : ℤ)) = -n := by rw [deg_neg, deg_sum_single_one_eq_card]; simp
  have := riemann_roch₂ (-∑ i, Finsupp.single (b i) (1 : ℤ))
  rw [dim_riemannRoch_eq_zero_of_deg_neg (by omega), d, dm_WW_eq_finrank_WS] at this
  omega
theorem mul_dx_mem_simple_pole_forms {n : ℕ} (b : Fin n → Place k F) {t f : F} (ht : dx k F t ≠ 0)
    (h : ∀ P : Place k F, (t ∈ P.1 ∧ f ∈ P.1) ∨ (P ∈ Set.range b ∧ ∃ w, dx k F w = dx k F t ∧ ord P w ≠ 0 ∧ w * f ∈ P.1)) :
    f * dx k F t ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (-∑ i, Finsupp.single (b i) (1 : ℤ)) := by
  classical
  rcases eq_or_ne f 0 with rfl | o
  · simp
  refine (mem_formSubspaceOfDivisor_iff _ _).2 (.inr fun P => ?_)
  have n0 : ∀ i ∈ Finset.univ, 0 ≤ Finsupp.single (b i) (1 : ℤ) P := fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> simp
  rw [ordw_mul_eq_ord_add_ordw P o ht, Finsupp.neg_apply, Finsupp.finset_sum_apply]
  rcases h P with ⟨x, y⟩ | ⟨⟨i, rfl⟩, w, e, x, y⟩
  · have := Finset.sum_nonneg n0
    have := ordw_dx_nonneg_of_mem P x
    have := (mem_iff_ord P f).1 y
    omega
  · have := Finset.single_le_sum n0 (Finset.mem_univ i)
    have w0 : w ≠ 0 := fun z => x (z ▸ ord_zero _)
    rw [mem_iff_ord, ord_mul _ w0 o] at y
    rw [← e, (ordw_dx_eq_ord_sub_one _ x).2]
    rw [Finsupp.single_eq_same] at this
    omega
end
theorem logarithmicFormsExist_of_hypotheses : W0 → SurfaceActionWeightCriterion.CurveGroupComparison → LogarithmicFormsExist := by
  intro w0 kt p _ X hp t B M g tM hB gn rc n V rp
  obtain ⟨alg, ψ, hψ, -, pl⟩ := kt p X hp M g gn
  obtain ⟨_, _, _, rfl⟩ := gn
  have pm : ∀ {W : X.ValuationRings} {w w'}, IsParameterWithDlog t B W w w' → IsPlaceTrivialOnConstants ℚ_[p] W := fun h => h.elim (·.1.1) (·.1)
  choose b hb using fun i => ((pl (V i)).1).1 (pm (rp.1 i).choose_spec.choose_spec)
  have hn : n ≠ 0 := by
    obtain ⟨z, hz⟩ := hB
    obtain ⟨W, hW⟩ := (((w0.ev p X hp).2 t rc.1).2.1 z).1
    obtain ⟨i, -⟩ := rp.2 W _ _ (.inl ⟨PP_mono (by simpa using hz) hW, rfl, rfl⟩)
    exact i.pos.ne'
  have cz : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have gal := isGalois_of_isAlgClosed_charZero M X.Ω
  have fx : ∀ f, (∀ s ∈ X.PointwiseFixingSubgroup M, s f = f) → f ∈ M := fun f h => by
    obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) f).2 fun γ => hψ γ f ▸ h _ (ψ γ).2
    exact y.2
  let T : Submodule (Qb p) M :=
    { carrier := {f | ChartFunctionCondition t B (X.PointwiseFixingSubgroup M) f.1}
      add_mem' := fun {f g} x y => ⟨fun s m => mem_Fx_iff_forall_apply_eq.1 m _ (f + g).2, fun W m => add_mem (x.2.1 W m) (y.2.1 W m), fun W w w' m => by
        simpa [mul_add] using add_mem (x.2.2 W w w' m) (y.2.2 W w w' m)⟩
      zero_mem' := ⟨fun s m => map_zero s, fun W m => zero_mem W, fun W w w' m => by simp⟩
      smul_mem' := fun a f x => ⟨fun s m => mem_Fx_iff_forall_apply_eq.1 m _ (a • f).2, fun W m => by
        simpa [Algebra.smul_def, c_eq_algebraMap₂] using mul_mem (c_mem_valuationSubring m.1 a) (x.2.1 W m), fun W w w' m => by
        simpa [Algebra.smul_def, c_eq_algebraMap₂, mul_left_comm] using mul_mem (c_mem_valuationSubring (pm m) a) (x.2.2 W w w' m)⟩ }
  let τ : M := ⟨t, tM⟩
  have nc : ∀ a, τ ≠ algebraMap (Qb p) M a := fun a e => rc.1 (by rw [show t = algebraMap (Qb p) X.Ω a from congrArg Subtype.val e]; exact isAlgebraic_algebraMap a)
  have ht : dx (Qb p) M τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim nc
  have key : ∀ f ∈ T, LinearMap.mulRight (Qb p) (dx (Qb p) M τ) f ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (-∑ i, Finsupp.single (b i) (1 : ℤ)) := fun f hf => mul_dx_mem_simple_pole_forms b ht fun P => by
    obtain ⟨W, hW⟩ := exists_valuationSubring_extension (algebraMap M X.Ω) P.1
    have v : IsPlaceTrivialOnConstants ℚ_[p] W := (pl W).1.2 ⟨P, hW⟩
    have me : ∀ x : M, x ∈ P.1 ↔ x.1 ∈ W := fun x => by rw [← hW]; rfl
    have rg : ∀ w w', IsParameterWithDlog t B W w w' → P ∈ Set.range b := fun w w' h => by
      obtain ⟨i, hi, -⟩ := rp.2 W w w' h
      exact ⟨i, Subtype.ext (((((pl (V i)).2 _ (hb i)).2.2.2.1 W).2 hi).symm.trans hW)⟩
    by_cases tW : t ∈ W
    · by_cases eB : X.ev W t ∈ B
      · have h : IsParameterWithDlog t B W _ _ := .inl ⟨⟨v, tW, eB⟩, rfl, rfl⟩
        refine .inr ⟨rg _ _ h, τ - algebraMap (Qb p) M (X.ev W t), by simp, fun e => ?_, (me _).2 (hf.2.2 W _ _ h)⟩
        rcases Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 (valuation_sub_placeValue_lt_one v tW) with z | z
        · exact nc _ (Subtype.ext (sub_eq_zero.1 z))
        · exact z ((me (τ - algebraMap (Qb p) M (X.ev W t))⁻¹).1 (by rw [mem_iff_ord, ord_inv, e]; rfl))
      · exact .inl ⟨(me _).2 tW, (me _).2 (hf.2.1 W ⟨v, tW, eB⟩)⟩
    · have h : IsParameterWithDlog t B W _ _ := .inr ⟨v, tW, rfl, rfl⟩
      refine .inr ⟨rg _ _ h, τ, rfl, fun e => tW ((me τ).1 (by rw [mem_iff_ord, e])), (me _).2 ?_⟩
      simpa using neg_mem (hf.2.2 W _ _ h)
  have := finiteDimensional_WS (-∑ i, Finsupp.single (b i) (1 : ℤ))
  have inj : Function.Injective ((LinearMap.mulRight (Qb p) (dx (Qb p) M τ)).restrict key) := fun x y e =>
    Subtype.ext (mul_right_cancel₀ ht (congrArg Subtype.val e))
  have := FiniteDimensional.of_injective _ inj
  obtain ⟨G, h1, h2⟩ := exists_spanning_family_of_finrank_le T ((LinearMap.finrank_le_finrank_of_injective inj).trans (finrank_simple_pole_forms hn b).le)
  refine ⟨fun i => G i, h1, fun f hf => ?_⟩
  have := Submodule.mem_map_of_mem (f := M.val.toLinearMap) (h2 (show (⟨f, fx f hf.1⟩ : M) ∈ T from hf))
  rwa [Submodule.map_span, ← Set.range_comp] at this
end ProPGrothendieck.PadicSimpsonCocycles
