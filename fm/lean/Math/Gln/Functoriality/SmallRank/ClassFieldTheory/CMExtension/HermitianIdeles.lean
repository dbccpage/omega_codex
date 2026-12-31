import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdeleInclusion
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A Filter WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.CMClassFieldTheory
section
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
def fu (u : Pl K) : FinitePlaceCompletion (und (algebraMap E K) u) →+* FinitePlaceCompletion u := (liesOver_placeBelow₂ _ u).ex.choose
lemma ex_algebraMap_fu (u : Pl K) : Ex (algebraMap E K) (fu (E := E) u) := (liesOver_placeBelow₂ _ u).ex.choose_spec
lemma ex_le {c : E →+* K} {v u} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion u} (hf : Ex c f) (h : PlaceLiesOverAlong₂ c v u) {a} (ha : Valued.v a ≤ 1) :
    Valued.v (f a) ≤ 1 := by
  obtain ⟨e, -, he⟩ := hf.val h
  rw [he]; exact pow_le_one' ha e
lemma tendsto_placeUnder_cofinite (c : E →+* K) : Tendsto (und c) cofinite cofinite :=
  Tendsto.cofinite_of_finite_preimage_singleton fun v => ((PlacesOverHom c v).finite_toSet.subset fun w hw => by
    obtain rfl : und c w = v := hw
    exact mem_placesOverHom.2 (liesOver_placeBelow₂ c w))
variable (E K) in
def FiniteAdeleInclusion₃ : Ad E →+* Ad K where
  toFun x := ⟨fun u => fu u (x _), ((tendsto_placeUnder_cofinite _).eventually x.2).mono fun u hu => ex_le (ex_algebraMap_fu u) (liesOver_placeBelow₂ _ u) hu⟩
  map_one' := FiniteAdeleRing.ext _ fun w => map_one (fu w)
  map_zero' := FiniteAdeleRing.ext _ fun w => map_zero (fu w)
  map_mul' x y := FiniteAdeleRing.ext _ fun w => map_mul (fu w) _ _
  map_add' x y := FiniteAdeleRing.ext _ fun w => map_add (fu w) _ _
lemma Ph_apply_place {v u} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion u} (hf : Ex (algebraMap E K) f) (h : PlaceLiesOverAlong₂ (algebraMap E K) v u) (x : Ad E) :
    FiniteAdeleInclusion₃ E K x u = f (x v) := by
  obtain rfl := placeUnder_eq_of_liesOver₂ h
  rw [hf.uniq (ex_algebraMap_fu u)]; rfl
variable (E K) in
def AdeleTensorHom : Ad E ⊗[E] K →+* Ad K :=
  letI : Algebra E (Ad K) := ((algebraMap K _).comp (algebraMap E K)).toAlgebra
  (Algebra.TensorProduct.productMap (⟨FiniteAdeleInclusion₃ E K, fun a => FiniteAdeleRing.ext _ fun u => (ex_algebraMap_fu u).2 a⟩ : Ad E →ₐ[E] Ad K)
    (⟨algebraMap K _, fun _ => rfl⟩ : K →ₐ[E] Ad K)).toRingHom
lemma Ps_tmul (a : Ad E) (b : K) : AdeleTensorHom E K (a ⊗ₜ b) = FiniteAdeleInclusion₃ E K a * algebraMap K _ b := rfl
lemma ad_sum {I : Type} (s : Finset I) (f : I → Ad K) (u) : (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u :=
  map_sum (RestrictedProduct.evalRingHom (fun w : Pl K => w.adicCompletion K) u) f s
lemma Ps_bij : Function.Bijective (AdeleTensorHom E K) := by
  have : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  let c := algebraMap E K
  let b := Module.finBasis E K
  let b' := (Algebra.traceForm E K).dualBasis (traceForm_nondegenerate E K) b
  let _ := fun v (w : PlacesOverHom c v) => (exT w).toAlgebra
  choose β hβ using fun v => AutomorphicRepresentationsGL.exists_basis (PlacesOverHom c v) (fun _ => mem_placesOverHom) (fun w => (isContinuousExtension_placesOverHom w).1)
    (fun w => (isContinuousExtension_placesOverHom w).2) b
  have key : ∀ (z : _ → Ad E) v (w : PlacesOverHom c v), AdeleTensorHom E K ((b.baseChange (Ad E)).equivFun.symm z) w =
      (β v).equivFun.symm (fun i => z i v) w := fun z v w => by
    rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum, ad_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Ps_tmul, ad_mul,
      Ph_apply_place (isContinuousExtension_placesOverHom w) (mem_placesOverHom.1 w.2), Pi.smul_apply, hβ]
    rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (b.baseChange (Ad E)).equivFun.symm.surjective x
    have : z = 0 := funext fun i => FiniteAdeleRing.ext _ fun v => congrFun
      ((β v).equivFun.symm.map_eq_zero_iff.1 (funext fun w => (key z v w).symm.trans (by rw [hx]; rfl))) i
    rw [this, map_zero]
  · have tr : ∀ v i (y : ∀ w : PlacesOverHom c v, FinitePlaceCompletion w.1), (β v).equivFun y i =
        ∑ w : PlacesOverHom c v, Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w.1) (algebraMap K _ (b' i) * y w) := fun v i y => by
      let l : (∀ w : PlacesOverHom c v, FinitePlaceCompletion w.1) →ₗ[FinitePlaceCompletion v] FinitePlaceCompletion v := ∑ w : PlacesOverHom c v, Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w.1) ∘ₗ
        LinearMap.mulLeft _ (algebraMap K _ (b' i)) ∘ₗ LinearMap.proj w
      have hl : ∀ y, l y = ∑ w : PlacesOverHom c v, Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w.1) (algebraMap K _ (b' i) * y w) :=
        fun y => by simp [l]
      rw [← hl]
      refine LinearMap.congr_fun (f := (β v).coord i) ((β v).ext fun j => ?_) y
      have := AutomorphicRepresentationsGL.trace_eq_sum_loc (PlacesOverHom c v) (fun _ => mem_placesOverHom) (fun w => (isContinuousExtension_placesOverHom w).1) (fun w => (isContinuousExtension_placesOverHom w).2)
        (b' i * b j)
      rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left] at this
      rw [hl]
      simp only [hβ, map_mul] at this ⊢
      refine Eq.trans ?_ this
      by_cases h : j = i <;> simp [h]
    have ae : ∀ i, {v | ¬ Valued.v ((β v).equivFun (fun w => y w.1) i) ≤ 1}.Finite := fun i =>
      ((ad_ae (algebraMap K _ (b' i) * y)).image (und c)).subset fun v hv => by
        by_contra h
        refine hv ?_
        rw [tr]
        refine Valuation.map_sum_le _ fun w _ => (isContinuousExtension_placesOverHom w).tr_int ?_
        by_contra h'
        exact h ⟨w, h', placeUnder_eq_of_liesOver₂ (mem_placesOverHom.1 w.2)⟩
    refine ⟨(b.baseChange (Ad E)).equivFun.symm fun i => mkAd _ (ae i), FiniteAdeleRing.ext _ fun u => ?_⟩
    refine (key _ _ ⟨u, mem_placesOverHom.2 (liesOver_placeBelow₂ c u)⟩).trans ?_
    simp only [mkAd_apply]
    exact congrFun ((β _).equivFun.symm_apply_apply _) _
variable [IsCMField E] [IsCMField K] [StarModule E K]
lemma star_alg (a : E) : star (algebraMap E K a) = algebraMap E K (star a) := by
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, Algebra.algebraMap_eq_smul_one]
lemma liesOver_conjugate_places {v u} (h : PlaceLiesOverAlong₂ (algebraMap E K) v u) : PlaceLiesOverAlong₂ (algebraMap E K) (conjPlace E v) (conjPlace K u) := by
  ext a
  change IsCMField.ringOfIntegersComplexConj K (RingOfIntegers.mapRingHom _ a) ∈ u.asIdeal ↔
    IsCMField.ringOfIntegersComplexConj E a ∈ v.asIdeal
  rw [← h, Ideal.mem_comap]
  exact iff_of_eq (congrArg _ (RingOfIntegers.ext (star_alg (a : E))))
lemma Ps_dag_eq_conj_Ps (C : AdConj E) (C' : AdConj K) (x : Ad E ⊗[E] K) :
    AdeleTensorHom E K (dag K (adc C) x) = C'.c (AdeleTensorHom E K x) := by
  induction x with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b =>
    rw [dagger_tmul₂, Ps_tmul, Ps_tmul, map_mul, C'.ext]
    congr 1
    refine FiniteAdeleRing.ext _ fun u => ?_
    obtain ⟨u, rfl⟩ : ∃ t, conjPlace K t = u := ⟨_, cPl_cPl u⟩
    obtain ⟨g, hg⟩ := (liesOver_conjugate_places (liesOver_placeBelow₂ (algebraMap E K) u)).ex
    rw [Ph_apply_place hg (liesOver_conjugate_places (liesOver_placeBelow₂ _ u)), c_apply C' rfl]
    change g (C.c a _) = _
    rw [c_apply C rfl]
    have e1 : Ex (starRingEnd E) (cw C (rfl : conjPlace E (und (algebraMap E K) u) = _)) := ⟨continuous_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _⟩
    have e2 : Ex (starRingEnd K) (cw C' (rfl : conjPlace K u = _)) := ⟨continuous_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _⟩
    have e3 := e2.comp (ex_algebraMap_fu (E := E) u)
    rw [show (starRingEnd K).comp (algebraMap E K) = (algebraMap E K).comp (starRingEnd E) from
      RingHom.ext star_alg] at e3
    exact RingHom.congr_fun ((hg.comp e1).uniq e3) _
end

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (K) in
def Unr : Prop := ∀ u : Pl K, conjPlace K u = u → ∃ b : 𝓞 K, u.valuation K (star (b : K) - b) = 1
lemma loc_norm (C : AdConj K) (hU : Unr K) {u : Pl K} (hu : conjPlace K u = u) (s : FinitePlaceCompletion u) (h0 : s ≠ 0)
    (hs : cw C hu s = s) (he : Even (log (Valued.v s))) : ∃ t, cw C hu t * t = s := by
  let _ := placeCompletionStarRing C hu
  obtain ⟨b, hb⟩ := hU u hu
  have hv : ∀ x : Ew K u, Valued.v (star x) = Valued.v x := valuation_localConj C hu
  have hf : Finite (IsLocalRing.ResidueField (u.adicCompletionIntegers K)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)
  have hN := norm_onto hv hf (int_cpt u) (cont_val u) (continuous_localConj C hu) (b := algebraMap K _ (b : K))
    ((v_alg _ _).trans_le (u.valuation_le_one b)) (by
      rw [← hb, ← v_alg, map_sub (algebraMap K _), ← cw_algebraMap_eq_algebraMap_star C hu]; rfl)
  obtain ⟨m, hm⟩ := he
  obtain ⟨x, hx⟩ := u.valuedAdicCompletion_surjective K (exp m)
  have x0 : x ≠ 0 := by rintro rfl; exact exp_ne_zero (hx.symm.trans (map_zero _))
  have x1 : star x ≠ 0 := star_ne_zero.2 x0
  obtain ⟨t, ht⟩ := hN (s / (star x * x)) (by
    rw [star_div₀, star_mul, star_star, show star s = s from hs]) (by
    rw [map_div₀, map_mul, hv, hx, ← exp_add, ← hm, exp_log (by simpa), div_self (by simpa)])
  refine ⟨t * x, ?_⟩
  change star (t * x) * (t * x) = s
  rw [star_mul', mul_mul_mul_comm, ht]; field_simp
lemma ad_norm (C : AdConj K) (hU : Unr K) (s : (Ad K)ˣ) (hs : C.c s = s)
    (he : ∀ u, conjPlace K u = u → Even (log (Valued.v (s.val u)))) : ∃ k : (Ad K)ˣ, s.val = C.c k * k := by
  obtain ⟨T, -, h1, h2⟩ := ex_half (conjPlace K) cPl_cPl {u | conjPlace K u ≠ u} ∅
    (fun x h => ⟨h, fun e => h (cPl_inj e)⟩) (by simp) (by simp)
  obtain ⟨s0, s1⟩ := FiniteAdeleRing.isUnit_iff.1 s.isUnit
  choose t ht using fun u hu => loc_norm C hU hu (s.val u) (s0 u)
    ((c_apply C hu _).symm.trans (by rw [hs])) (he u hu)
  obtain ⟨k, hk⟩ := exists_unit (E := K) (fun u => if h : conjPlace K u = u then t u h else if u ∈ T then s.val u else 1)
    (fun u => by
      split_ifs with h h'
      · intro e; exact s0 u (by rw [← ht u h, e, mul_zero])
      · exact s0 u
      · exact one_ne_zero) (s1.mono fun u hu => by
      split_ifs with h h'
      · rw [← ht u h, map_mul, valuation_localConj, ← sq] at hu
        exact (pow_eq_one_iff_left two_ne_zero).1 hu
      · exact hu
      · exact map_one _)
  refine ⟨k, FiniteAdeleRing.ext _ fun u => ?_⟩
  rw [ad_mul]
  by_cases h : conjPlace K u = u
  · rw [c_apply C h, hk, dif_pos h, ht]
  have h' : conjPlace K (conjPlace K u) ≠ conjPlace K u := fun e => h (cPl_inj e)
  rw [c_apply C (cPl_cPl u), hk, hk, dif_neg h, dif_neg h']
  by_cases a : u ∈ T
  · rw [if_pos a, if_neg (h2 u a), map_one, one_mul]
  · rw [if_neg a, if_pos (((h1 u).1 h).resolve_left a), mul_one, ← c_apply, hs]
end UnitaryTraceComparison.CMClassFieldTheory
