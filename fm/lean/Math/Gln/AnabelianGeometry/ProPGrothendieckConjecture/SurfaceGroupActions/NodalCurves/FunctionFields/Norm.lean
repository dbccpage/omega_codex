import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ExactForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalPointResidues

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}

theorem nrm_lt_iff {F : Type*} [Field F] (V : ValuationSubring F) (f : F) : V.valuation f < 1 ↔ f = 0 ∨ f⁻¹ ∉ V := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [← V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ (by simpa [zero_lt_iff] using hf)]
    simp [hf]

theorem nrm_exists (M : CoordinatisedFunctionField k) (x : Option k) : ∃ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x := by
  cases x with
  | some a =>
    simp only [xp_eq_some_iff_liesOver]
    exact exists_place_liesOver (Polynomial.monic_X_sub_C a) (Polynomial.irreducible_X_sub_C a)
  | none =>
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := const_of_regular (k := k) (f := M.x) fun P => by
      rw [← mem_iff_ord]; exact by_contra fun hn => h P ((xp_eq_none_iff_x_not_mem P).mpr hn)
    exact x_sub_const_ne_zero c (sub_eq_zero.mpr hc)

theorem nrm_ev_poly {P : M.FunctionFieldPlace} {a : k} (h : CoordinatisedFunctionField.xp P = some a) (p : Polynomial k) :
    algebraMap (RatFunc k) M.F (algebraMap _ _ p) ∈ P.1 ∧ CoordinatisedFunctionField.ev P (algebraMap (RatFunc k) M.F (algebraMap _ _ p)) = p.eval a := by
  rw [← valuation_sub_const_lt_one_iff_ev, ← algebraMap_ratFunc_C_eq_const₂, ← RatFunc.algebraMap_C, ← map_sub, ← map_sub,
    places_lt_iff_dvd P (Polynomial.irreducible_X_sub_C a) ((xp_eq_some_iff_liesOver P a).mp h)
      (by rw [← xp_eq_none_iff_liesOverInfty, h]; simp)]
  exact Polynomial.X_sub_C_dvd_sub_C_eval

theorem ratFuncHasValueAt_iff_ev_place {P : M.FunctionFieldPlace} {x : Option k} (h : CoordinatisedFunctionField.xp P = x) (u : RatFunc k) (a : k) :
    RatFuncHasValueAt u x a ↔ algebraMap (RatFunc k) M.F u ∈ P.1 ∧ CoordinatisedFunctionField.ev P (algebraMap (RatFunc k) M.F u) = a := by
  cases x with
  | some c =>
    rw [places_mem_iff_liesOver (Polynomial.monic_X_sub_C c) (Polynomial.irreducible_X_sub_C c) ((xp_eq_some_iff_liesOver P c).mp h),
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    refine and_congr_right fun hd => ?_
    have : CoordinatisedFunctionField.ev P (algebraMap (RatFunc k) M.F u) = u.eval (RingHom.id k) c := by
      conv_lhs => rw [← RatFunc.num_div_denom u, map_div₀]
      rw [place_ev_div P (nrm_ev_poly h _).1 (by rw [(nrm_ev_poly h _).2]; exact hd), (nrm_ev_poly h _).2, (nrm_ev_poly h _).2]
      rfl
    rw [this, eq_comm]
  | none =>
    rw [← valuation_sub_const_lt_one_iff_ev, ← algebraMap_ratFunc_C_eq_const₂, ← map_sub, nrm_lt_iff, ← map_inv₀, places_mem_iff_infty ((xp_eq_none_iff_liesOverInfty P).mp h),
      map_eq_zero, sub_eq_zero]
    refine or_congr_right ?_
    have := RatFunc.intDegree_inv (u - RatFunc.C a)
    rw [RatFunc.intDegree] at this
    omega

theorem nrm_pull {L : CoordinatisedFunctionField k} (σ : M.F →ₐ[RatFunc k] L.F) (Q : L.FunctionFieldPlace) :
    ∃ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = CoordinatisedFunctionField.xp Q ∧ ∀ f, (f ∈ P.1 ↔ σ f ∈ Q.1) ∧ CoordinatisedFunctionField.ev P f = CoordinatisedFunctionField.ev Q (σ f) := by
  have hκ : ∀ a, σ (M.κ a) = L.κ a := fun a => by rw [← algebraMap_ratFunc_C_eq_const₂, ← algebraMap_ratFunc_C_eq_const₂, σ.commutes]
  let P : M.FunctionFieldPlace := ⟨Q.1.comap σ.toRingHom, fun c => by
    change σ (M.κ c) ∈ Q.1
    rw [hκ]; exact const_mem_place₂ Q c, fun h => place_comap_ne_top Q (by
      rw [eq_top_iff]
      intro u _
      have : algebraMap _ M.F u ∈ Q.1.comap σ.toRingHom := h ▸ ValuationSubring.mem_top _
      change σ _ ∈ Q.1 at this
      rwa [σ.commutes] at this)⟩
  have hm : ∀ f, f ∈ P.1 ↔ σ f ∈ Q.1 := fun f => Iff.rfl
  have he : ∀ f, CoordinatisedFunctionField.ev P f = CoordinatisedFunctionField.ev Q (σ f) := fun f => by
    by_cases hf : f ∈ P.1
    · symm
      apply ev_eq_of_valuation_sub_lt_one
      have := valuation_sub_ev_lt_one P hf
      rw [nrm_lt_iff] at this ⊢
      rwa [← hκ, ← map_sub, ← map_inv₀, map_eq_zero, ← hm]
    · rw [place_ev_of_not_mem P hf, place_ev_of_not_mem Q (mt (hm f).mpr hf)]
  have hx : σ M.x = L.x := σ.commutes _
  refine ⟨P, ?_, fun f => ⟨hm f, he f⟩⟩
  unfold CoordinatisedFunctionField.xp
  rw [he, hx]
  simp only [hm, hx]

omit [IsAlgClosed k] in
theorem nrm_split (M : CoordinatisedFunctionField k) : ∃ (L : CoordinatisedFunctionField k) (ι : Type) (_ : Fintype ι) (σ : ι → M.F →ₐ[RatFunc k] L.F), ∀ f,
    algebraMap _ L.F (Algebra.norm (RatFunc k) f) = ∏ i, σ i f ∧ algebraMap _ L.F (Algebra.trace (RatFunc k) _ f) = ∑ i, σ i f := by
  have : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  let Ω := AlgebraicClosure (RatFunc k)
  let N := IntermediateField.normalClosure (RatFunc k) M.F Ω
  refine ⟨{ F := N }, M.F →ₐ[RatFunc k] Ω, inferInstance, (normalClosure.algHomEquiv (RatFunc k) M.F Ω).symm, fun f => ⟨?_, ?_⟩⟩
  · apply N.val.injective
    have := Algebra.norm_eq_prod_embeddings (RatFunc k) Ω f
    change N.val _ = N.val _
    rw [map_prod, N.val.commutes, this]
    rfl
  · apply N.val.injective
    have := trace_eq_sum_embeddings (K := RatFunc k) Ω (x := f)
    change N.val _ = N.val _
    rw [map_sum, N.val.commutes, this]
    rfl

theorem nrm_res (x : Option k) (f : M.F) :
    rs (Algebra.trace (RatFunc k) _ f) x = ∑ P ∈ (finite_places_over_point (M := M) x).toFinset, placeResidue P f := by
  cases x with
  | some a =>
    rw [rs, ← sum_placeResidue_liesOver (Polynomial.monic_X_sub_C a) (Polynomial.irreducible_X_sub_C a)]
    congr 1
    ext P; simp [xp_eq_some_iff_liesOver]
  | none =>
    rw [rs, ← sum_placeResidue_liesOverInfty]
    congr 1
    ext P; simp [xp_eq_none_iff_liesOverInfty]

omit [IsAlgClosed k] in
theorem residue_C_mul (x : Option k) (c : k) (u : RatFunc k) : rs (RatFunc.C c * u) x = c * rs u x := by
  rw [← RatFunc.smul_eq_C_mul]
  cases x with
  | some a => exact principal_res_smul (Polynomial.monic_X_sub_C a) (Polynomial.irreducible_X_sub_C a) c u
  | none => exact principal_resInfty_smul c u

theorem nrm_w (M : CoordinatisedFunctionField k) (x : Option k) : ∃ w : RatFunc k, rs w x = 1 ∧ ∀ (P : M.FunctionFieldPlace) (f : M.F), CoordinatisedFunctionField.xp P = x → f ∈ P.1 →
    placeResidue P (w • f) = CoordinatisedFunctionField.ev P f * CoordinatisedFunctionField.e P := by
  cases x with
  | some a =>
    refine ⟨_, res_X_sub_C_inv_thm a, fun P f h hf => ?_⟩
    rw [e_some h, ← res_mul_dlog_eq_ev_mul_ord P hf (x_sub_const_ne_zero a), Algebra.smul_def, map_inv₀, algebraMap_X_sub_C_eq_x_sub_const, map_sub, dx_coordinate_eq_one, dx_const_eq_zero]
    congr 1; ring
  | none =>
    refine ⟨RatFunc.C (-1) * (ratDeriv RatFunc.X / RatFunc.X), ?_, fun P f h hf => ?_⟩
    · rw [residue_C_mul, rs, resInfty_dlog_thm RatFunc.X_ne_zero]; simp
    · have := res_mul_dlog_eq_ev_mul_ord P (P.1.neg_mem _ hf) coordinate_x_ne_zero
      rw [place_ev_neg₂] at this
      rw [e_none h, Int.cast_neg, mul_neg, ← neg_mul, ← this, Algebra.smul_def, map_mul, map_div₀, ← extendsRatFuncDeriv_dx, algebraMap_ratFunc_C_eq_const₂]
      congr 1
      simp only [map_neg, map_one, CoordinatisedFunctionField.x]; ring

theorem nrm_trace (M : CoordinatisedFunctionField k) (x : Option k) : ∑ P ∈ (finite_places_over_point (M := M) x).toFinset, CoordinatisedFunctionField.e P = M.deg ∧
    ∀ (f : M.F) (a : k), (∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → f ∈ P.1) → RatFuncHasValueAt (Algebra.trace (RatFunc k) _ f) x a →
      a = ∑ P ∈ (finite_places_over_point (M := M) x).toFinset, CoordinatisedFunctionField.ev P f * CoordinatisedFunctionField.e P := by
  obtain ⟨w, hw, hr⟩ := nrm_w M x
  have hB : ∀ f : M.F, (∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → f ∈ P.1) → rs (w * Algebra.trace (RatFunc k) _ f) x =
      ∑ P ∈ (finite_places_over_point (M := M) x).toFinset, CoordinatisedFunctionField.ev P f * CoordinatisedFunctionField.e P := fun f hf => by
    rw [← smul_eq_mul, ← map_smul, nrm_res]
    exact Finset.sum_congr rfl fun P hP => hr P f (by simpa using hP) (hf P (by simpa using hP))
  have hT : ∀ u, rs (w * Algebra.trace (RatFunc k) M.F (algebraMap _ _ u)) x = (M.deg : k) * rs (w * u) x := fun u => by
    rw [← residue_C_mul, Algebra.trace_algebraMap, map_natCast, nsmul_eq_mul, CoordinatisedFunctionField.deg]
    congr 1; ring
  have hC : ∑ P ∈ (finite_places_over_point (M := M) x).toFinset, (CoordinatisedFunctionField.e P : k) = M.deg := by
    have h1 := hB 1 fun P _ => P.1.one_mem
    have h2 := hT 1
    rw [map_one, h1, mul_one, hw, mul_one] at h2
    simpa [place_ev_one] using h2
  refine ⟨by exact_mod_cast hC, fun f a hf ha => ?_⟩
  rw [← hB f hf]
  generalize Algebra.trace (RatFunc k) _ f = u at ha
  have h1 := hB (algebraMap _ _ u) fun P hP => ((ratFuncHasValueAt_iff_ev_place hP u a).mp ha).1
  rw [hT, Finset.sum_congr rfl (g := fun P => a * (CoordinatisedFunctionField.e P : k)) fun P hP => by
    rw [((ratFuncHasValueAt_iff_ev_place (by simpa using hP) u a).mp ha).2], ← Finset.mul_sum, hC, mul_comm] at h1
  have : (M.deg : k) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := RatFunc k) (M := M.F)).ne'
  exact (mul_right_cancel₀ this h1).symm

theorem nrm_norm (M : CoordinatisedFunctionField k) (x : Option k) (f : M.F) :
    ((∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → f ∈ P.1) → RatFuncHasValueAt (Algebra.norm (RatFunc k) f) x (∏ P ∈ (finite_places_over_point (M := M) x).toFinset, CoordinatisedFunctionField.ev P f ^ CoordinatisedFunctionField.e P)) ∧
    ((∀ a, ∃ b, RatFuncHasValueAt (Algebra.norm (RatFunc k) (f - M.κ a)) x b) → ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → f ∈ P.1) := by
  obtain ⟨L, ι, _, σ, hσ⟩ := nrm_split M
  obtain ⟨Q, hQ⟩ := nrm_exists L x
  choose p hp hv using fun i => nrm_pull (σ i) Q
  set S := (finite_places_over_point (M := M) x).toFinset with hS
  have hmem : ∀ P, P ∈ S ↔ CoordinatisedFunctionField.xp P = x := fun P => by simp [hS]
  have hpS : ∀ i, p i ∈ S := fun i => (hmem _).mpr ((hp i).trans hQ)
  have hc : ∀ P ∈ S, ((Finset.univ.filter fun i => p i = P).card : ℤ) = CoordinatisedFunctionField.e P := fun P₀ hP₀ => by
    obtain ⟨g, hg⟩ := approx S (fun P => M.κ (if P = P₀ then 1 else 0)) fun _ => 1
    have hg' : ∀ P ∈ S, g ∈ P.1 ∧ CoordinatisedFunctionField.ev P g = if P = P₀ then 1 else 0 := fun P hP =>
      (valuation_sub_const_lt_one_iff_ev P g _).mp ((val_lt_one_iff P _).mpr (Or.inr (hg P hP).2.ge))
    have hm : ∀ i ∈ Finset.univ, σ i g ∈ Q.1 := fun i _ => (hv i g).1.mp (hg' _ (hpS i)).1
    have h1 := (nrm_trace M x).2 g (∑ i, if p i = P₀ then 1 else 0) (fun P hP => (hg' P ((hmem P).mpr hP)).1) (by
      rw [ratFuncHasValueAt_iff_ev_place hQ, (hσ g).2, place_ev_sum₂ Q _ hm]
      exact ⟨sum_mem hm, Finset.sum_congr rfl fun i _ => by rw [← (hv i g).2, (hg' _ (hpS i)).2]⟩)
    rw [← hS, Finset.sum_congr rfl (s₂ := S) (g := fun P => if P = P₀ then (CoordinatisedFunctionField.e P : k) else 0) fun P hP => by
      rw [(hg' P hP).2]; split_ifs <;> simp, Finset.sum_ite_eq' , if_pos hP₀, Finset.sum_boole] at h1
    exact_mod_cast h1
  refine ⟨fun hf => ?_, fun hf P hP => ?_⟩
  · have hm : ∀ i ∈ Finset.univ, σ i f ∈ Q.1 := fun i _ => (hv i f).1.mp (hf _ ((hmem _).mp (hpS i)))
    rw [ratFuncHasValueAt_iff_ev_place hQ, (hσ f).1, place_ev_prod₂ Q _ hm]
    refine ⟨prod_mem hm, ?_⟩
    rw [← Finset.prod_fiberwise_of_maps_to (fun i _ => hpS i)]
    refine Finset.prod_congr rfl fun P hP => ?_
    rw [← hc P hP, zpow_natCast, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← (hv i f).2, (Finset.mem_filter.mp hi).2]
  · by_contra hn
    have h1 := hc P ((hmem P).mpr hP)
    have h2 := one_le_ramificationIndex P
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i => p i = P).card)
    obtain rfl := (Finset.mem_filter.mp hi).2
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun j => CoordinatisedFunctionField.ev (p j) f)
    obtain ⟨b, hb⟩ := hf a
    have h3 := ((ratFuncHasValueAt_iff_ev_place hQ _ _).mp hb).1
    have h4 : ∀ j, f - M.κ a ≠ 0 ∧ (σ j (f - M.κ a))⁻¹ ∈ Q.1 := fun j => by
      have : ¬ (p j).1.valuation (f - M.κ a) < 1 := fun h => ha (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ev_eq_of_valuation_sub_lt_one _ h⟩)
      rw [nrm_lt_iff] at this
      push Not at this
      exact ⟨this.1, by rw [← map_inv₀]; exact (hv j _).1.mp this.2⟩
    rw [(hσ _).1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h3
    have h5 := Q.1.mul_mem _ _ h3 (prod_mem (t := Finset.univ.erase i) fun j _ => (h4 j).2)
    rw [Finset.prod_inv_distrib, mul_inv_cancel_right₀ (Finset.prod_ne_zero_iff.mpr fun j _ => (map_ne_zero _).mpr (h4 j).1),
      ← (hv i _).1] at h5
    exact hn (by simpa using (p i).1.add_mem _ _ h5 (const_mem_place₂ _ a))

theorem functionAndNormValues : FunctionAndNormValues₂ := by
  intro k _ _ _ M
  refine ⟨fun P => ⟨isResidueMap_place_ev P, one_le_ramificationIndex P, place_ev_const P⟩, fun x => ⟨finite_places_over_point x, ?_, fun f => ⟨fun hf => ?_, (nrm_norm M x f).2, ?_⟩⟩⟩
  · rw [← (nrm_trace M x).1]
    exact finsum_mem_eq_finite_toFinset_sum _ (finite_places_over_point x)
  · convert (nrm_norm M x f).1 hf using 1
    exact finprod_mem_eq_finite_toFinset_prod _ (finite_places_over_point x)
  · rw [nrm_res]
    exact (finsum_mem_eq_finite_toFinset_sum _ (finite_places_over_point x)).symm

end ProPGrothendieck.NodalCurveReduction
