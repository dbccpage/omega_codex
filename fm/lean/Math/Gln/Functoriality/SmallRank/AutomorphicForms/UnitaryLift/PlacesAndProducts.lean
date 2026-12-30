import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EmbeddingInGeneralLinear
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG)
section sig
variable {ι : Type} {κ : ι → Type} [∀ i, Fintype (κ i)]
theorem ev_sigma {P : (Σ i, κ i) → Prop} (h : ∀ᶠ x in cofinite, P x) : ∀ᶠ i in cofinite, ∀ k, P ⟨i, k⟩ :=
  (Set.Finite.image Sigma.fst h).subset fun i hi => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hi
    obtain ⟨k, hk⟩ := hi
    exact ⟨⟨i, k⟩, hk, rfl⟩
theorem ev_sigma' {P : (Σ i, κ i) → Prop} (h : ∀ᶠ i in cofinite, ∀ k, P ⟨i, k⟩) : ∀ᶠ x in cofinite, P x :=
  ((Set.Finite.toFinset h).sigma fun _ => Finset.univ).finite_toSet.subset fun x hx =>
    Finset.mem_sigma.2 ⟨(Set.Finite.mem_toFinset _).2 fun e => hx (e x.2), Finset.mem_univ _⟩
theorem finprod_sigma' {M : Type*} [CommMonoid M] (f : (Σ i, κ i) → M) (h : ∀ᶠ x in cofinite, f x = 1) :
    ∏ᶠ x, f x = ∏ᶠ i, ∏ k, f ⟨i, k⟩ := by
  have h1 := ev_sigma h
  rw [finprod_eq_prod_of_mulSupport_subset f (s := (Set.Finite.toFinset h1).sigma fun _ => Finset.univ)
    fun x hx => Finset.mem_sigma.2 ⟨(Set.Finite.mem_toFinset _).2 fun e => hx (e x.2), Finset.mem_univ _⟩,
    Finset.prod_sigma,
    finprod_eq_prod_of_mulSupport_subset _ (s := Set.Finite.toFinset h1) fun i hi =>
      (Set.Finite.mem_toFinset h1).2 fun e => hi (Finset.prod_eq_one fun k _ => e k)]
theorem hasProd_sigma' {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M] [RegularSpace M]
    {f : (Σ i, κ i) → M} {a : M} (h : HasProd f a) : HasProd (fun i => ∏ k, f ⟨i, k⟩) a :=
  h.sigma fun i => hasProd_fintype _
end sig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {S : Finset (Pl E)}
theorem orb_surj : Function.Surjective (orb : Pl E → V E) := fun v => ⟨_, orb_val (chosenPlaceAbove₂ v)⟩
theorem chosenPlaceAbove_injective₂ : Function.Injective fun v : V E => (chosenPlaceAbove₂ v).1 := fun v v' e => by
  rw [← orb_val (chosenPlaceAbove₂ v), ← orb_val (chosenPlaceAbove₂ v')]; exact congrArg orb e
instance : Countable (V E) := chosenPlaceAbove_injective₂.countable
theorem placeAbove_ne_of_ne {v v' : V E} (h : v' ≠ v) (w : Ov v) (w' : Ov v') : w'.1 ≠ w.1 := fun e =>
  h (by rw [← orb_val w, ← orb_val w', e])
theorem split_orb (w : Pl E) : Split (orb w) ↔ cP w ≠ w := split_iff (atO w)
theorem qE_orb_eq_qv (w : Pl E) : residueCardAbove (orb w) = qv w := (qv_placeOver_eq_qE (atO w)).symm
def plE (E : Type) [Field E] [NumberField E] [IsCMField E] : (Σ v : V E, Ov v) ≃ Pl E where
  toFun x := x.2.1
  invFun w := ⟨orb w, atO w⟩
  left_inv := by rintro ⟨v, w, h⟩; obtain rfl := mem_iff_orb.1 h; rfl
  right_inv w := rfl
theorem not_mem_orb (hS : ∀ w ∈ S, cP w ∈ S) {w : Pl E} (h : w ∉ S) : ∀ u ∈ (orb w).1, u ∉ S := fun u hu hs => by
  rcases placeOver_eq_or_eq_conj (atO w) ⟨u, hu⟩ with e | e
  · have e' : u = w := Subtype.ext_iff.1 e
    exact h (e' ▸ hs)
  · have e' : u = cP w := Subtype.ext_iff.1 e
    exact h (conjPlace_conjPlace₆ w ▸ hS _ (e' ▸ hs))
def realSubfieldPlaceBelow (hS : ∀ w ∈ S, cP w ∈ S) (w : Pf E S) : RealSubfieldPlacesOutside S := ⟨orb w.1, not_mem_orb hS w.2⟩
def pfE (hS : ∀ w ∈ S, cP w ∈ S) : (Σ v : RealSubfieldPlacesOutside S, Ov v.1) ≃ Pf E S where
  toFun x := x.1.pf x.2
  invFun w := ⟨realSubfieldPlaceBelow hS w, atO w.1⟩
  left_inv := by rintro ⟨⟨v, hv⟩, w, h⟩; obtain rfl := mem_iff_orb.1 h; rfl
  right_inv w := rfl
theorem sigma_placeAbove_injective : Function.Injective fun x : Σ v : RealSubfieldPlacesOutside S, Ov v.1 => x.1.pf x.2 := by
  rintro ⟨⟨v, hv⟩, w, h⟩ ⟨⟨v', hv'⟩, w', h'⟩ e
  obtain rfl : w = w' := Subtype.ext_iff.1 e
  obtain rfl := mem_iff_orb.1 h
  obtain rfl := mem_iff_orb.1 h'
  rfl
theorem Sigma0.S_stable {κ : ℝ} {ψ : UnramifiedTraceCharacter E} (σ0 : Sigma0 ψ n κ) : ∀ w ∈ σ0.S, cP w ∈ σ0.S := by
  classical
  intro w hw
  simp only [Sigma0.S, Finset.mem_union, Finset.mem_image] at hw ⊢
  rcases hw with h | ⟨u, h, rfl⟩
  exacts [.inr ⟨w, h, rfl⟩, .inl (by rwa [conjPlace_conjPlace₆])]
theorem ev_V {P : Pl E → Prop} : (∀ᶠ w in cofinite, P w) ↔ ∀ᶠ v : V E in cofinite, ∀ w : Ov v, P w.1 :=
  ⟨fun h => ev_sigma (P := fun x : Σ v : V E, Ov v => P x.2.1) ((plE E).injective.tendsto_cofinite.eventually h),
    fun h => (plE E).symm.injective.tendsto_cofinite.eventually
      (ev_sigma' (P := fun x : Σ v : V E, Ov v => P x.2.1) h)⟩
theorem eventually_forall_placeAbove_of_eventually {P : Pf E S → Prop} (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ v : RealSubfieldPlacesOutside S in cofinite, ∀ w, P (v.pf w) :=
  ev_sigma (P := fun x : Σ v : RealSubfieldPlacesOutside S, Ov v.1 => P (x.1.pf x.2)) (sigma_placeAbove_injective.tendsto_cofinite.eventually h)
theorem eventually_of_eventually_forall_placeAbove (hS : ∀ w ∈ S, cP w ∈ S) {P : Pf E S → Prop} (h : ∀ᶠ v : RealSubfieldPlacesOutside S in cofinite, ∀ w, P (v.pf w)) :
    ∀ᶠ w in cofinite, P w := (pfE hS).symm.injective.tendsto_cofinite.eventually
      (ev_sigma' (P := fun x : Σ v : RealSubfieldPlacesOutside S, Ov v.1 => P (x.1.pf x.2)) h)
theorem eventually_placesOutside_of_eventually {P : V E → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ v : RealSubfieldPlacesOutside S in cofinite, P v.1 :=
  Subtype.val_injective.tendsto_cofinite.eventually h
theorem ev_off (S : Finset (Pl E)) : ∀ᶠ v : V E in cofinite, ∀ w ∈ v.1, w ∉ S :=
  (ev_V.1 S.eventually_cofinite_notMem).mono fun v h w hw => h ⟨w, hw⟩
theorem eventually_of_eventually_placesOutside {P : V E → Prop} (h : ∀ᶠ v : RealSubfieldPlacesOutside S in cofinite, P v.1) : ∀ᶠ v in cofinite, P v :=
  ((Set.Finite.image Subtype.val h).union (ev_off S)).subset fun v hv => by
    by_cases e : ∀ w ∈ v.1, w ∉ S
    exacts [.inl ⟨⟨v, e⟩, hv, rfl⟩, .inr e]
theorem tendsto_orb : Tendsto (orb : Pl E → V E) cofinite cofinite := fun s hs =>
  (ev_V (P := fun w => orb w ∈ s)).2 (Eventually.mono hs fun v h w => by rwa [orb_val])
instance : Infinite (V E) := by
  by_contra h
  have := tendsto_orb (E := E).neBot
  rw [not_infinite_iff_finite] at h
  exact this.ne (cofinite_eq_bot_iff.2 h)
instance : Infinite (RealSubfieldPlacesOutside S) := Set.infinite_coe_iff.2 (Set.infinite_of_finite_compl (ev_off S))
theorem tendsto_placeAboveCard_atTop : Tendsto (residueCardAbove : V E → ℝ) cofinite atTop := tendsto_residueCard_cofinite_atTop.comp chosenPlaceAbove_injective₂.tendsto_cofinite
theorem summable_placeAboveCard_rpow_neg {σ : ℝ} (hσ : 1 < σ) : Summable fun v : V E => residueCardAbove v ^ (-σ) :=
  (summable_residueCard_rpow_neg₂ hσ).comp_injective chosenPlaceAbove_injective₂
theorem summable_subtype_placeAboveCard_rpow_neg (p : V E → Prop) {σ : ℝ} (hσ : 1 < σ) : Summable fun v : Subtype p => residueCardAbove v.1 ^ (-σ) :=
  (summable_placeAboveCard_rpow_neg hσ).subtype _
theorem finprod_V {M : Type*} [CommMonoid M] (f : Pl E → M) (h : ∀ᶠ w in cofinite, f w = 1) :
    ∏ᶠ w, f w = ∏ᶠ v : V E, ∏ w : Ov v, f w.1 := by
  rw [← finprod_comp_equiv (plE E)]
  exact finprod_sigma' _ ((plE E).injective.tendsto_cofinite.eventually h)
theorem finprod_eq_finprod_prod_placeAbove (hS : ∀ w ∈ S, cP w ∈ S) {M : Type*} [CommMonoid M] (f : Pf E S → M)
    (h : ∀ᶠ w in cofinite, f w = 1) : ∏ᶠ w, f w = ∏ᶠ v : RealSubfieldPlacesOutside S, ∏ w, f (v.pf w) := by
  rw [← finprod_comp_equiv (pfE hS)]
  exact finprod_sigma' _ ((pfE hS).injective.tendsto_cofinite.eventually h)
section
variable {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M] [T3Space M]
theorem hasProd_V {f : Pl E → M} {a : M} (h : HasProd f a) : HasProd (fun v : V E => ∏ w : Ov v, f w.1) a :=
  hasProd_sigma' (f := f ∘ plE E) ((plE E).hasProd_iff.2 h)
theorem hasProd_prod_placeAbove (hS : ∀ w ∈ S, cP w ∈ S) {f : Pf E S → M} {a : M} (h : HasProd f a) :
    HasProd (fun v : RealSubfieldPlacesOutside S => ∏ w, f (v.pf w)) a := 
  hasProd_sigma' (f := f ∘ pfE hS) ((pfE hS).hasProd_iff.2 h)
theorem tprod_V {f : Pl E → M} (h : Multipliable f) : ∏' w, f w = ∏' v : V E, ∏ w : Ov v, f w.1 :=
  (hasProd_V h.hasProd).tprod_eq.symm
theorem tprod_eq_tprod_prod_placeAbove (hS : ∀ w ∈ S, cP w ∈ S) {f : Pf E S → M} (h : Multipliable f) :
    ∏' w, f w = ∏' v : RealSubfieldPlacesOutside S, ∏ w, f (v.pf w) := (hasProd_prod_placeAbove hS h.hasProd).tprod_eq.symm
end
instance : ContinuousStar (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨DefiniteUnitaryGroup.cont_c (cA E)⟩
example : ContinuousStar (AdeleRingProduct E) := inferInstance
theorem evalAt_semilocalProj (w : Ov v) (x : AdeleRingProduct E) : evO w (prA v x) = AutomorphicRepresentationsGL.ev w.1 x.2 := rfl
theorem continuous_semilocalProj (v : V E) : Continuous (prA v) := continuous_semilocalCompletion_of_eval fun w => (DefiniteUnitaryGroup.cont_eval w.1).comp continuous_snd
theorem adele_ext_semilocal {x y : AdeleRingProduct E} (h : ∀ v, prA v x = prA v y) (h' : ∀ w, eC w x = eC w y) : x = y :=
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))) h'
    (AutomorphicRepresentationsGL.ext_ev fun w => congrArg (evO (atO w)) (h (orb w)))
theorem eventually_norm_semilocalProj_le_one (x : AdeleRingProduct E) : ∀ᶠ v in cofinite, ‖prA v x‖ ≤ 1 :=
  (ev_V.1 (x.2.2.mono fun w h => (mem_int_iff _).1 h)).mono fun v h => semilocalCompletion_norm_le_iff.2 h
def sA (v : V E) (x : SemilocalCompletion v) : AdeleRingProduct E := (0, ∑ w : Ov v, DefiniteUnitaryGroup.singleTerm₂ w.1 (evO w x))
theorem semilocalProj_semilocalIncl (x : SemilocalCompletion v) : prA v (sA v x) = x := localAlgebra_ext fun w => by
  rw [evalAt_semilocalProj, sA, map_sum]
  exact (Finset.sum_eq_single w (fun u _ e => DefiniteUnitaryGroup.singleAdele_apply_of_ne (fun e' => e (Subtype.ext e'.symm)) _)
    (by simp)).trans (DefiniteUnitaryGroup.singleAdele_apply_self _ _)
theorem semilocalProj_semilocalIncl_of_ne {v' : V E} (h : v' ≠ v) (x : SemilocalCompletion v) : prA v' (sA v x) = 0 := localAlgebra_ext fun w => by
  rw [evalAt_semilocalProj, sA, map_sum]
  exact Finset.sum_eq_zero fun u _ => DefiniteUnitaryGroup.singleAdele_apply_of_ne (placeAbove_ne_of_ne h u w) _
theorem eC_sA_eq_zero (w) (x : SemilocalCompletion v) : eC w (sA v x) = 0 := rfl
theorem sA_cont : Continuous (sA v) := continuous_const.prodMk
  (continuous_finsetSum _ fun w _ => (DefiniteUnitaryGroup.continuous_singleAdele w.1).comp (continuous_semilocalEval w))
theorem adeleSingle_eq_update_zero (w : Pl E) (x : Fv E w) : DefiniteUnitaryGroup.singleTerm₂ w x = AutomorphicRepresentationsGL.upd w 0 x := AutomorphicRepresentationsGL.ext_ev fun u => by
  by_cases h : u = w
  · subst h; rw [AutomorphicRepresentationsGL.ev_update_self]; exact DefiniteUnitaryGroup.singleAdele_apply_self _ _
  · rw [AutomorphicRepresentationsGL.ev_update_ne h]; exact DefiniteUnitaryGroup.singleAdele_apply_of_ne h _
theorem UnramifiedTraceCharacter.χ_sA (ψ : UnramifiedTraceCharacter E) (x : SemilocalCompletion v) : ψ.χ (sA v x) = semilocalAddChar₂ (ψ.at v) x := by
  have : sA v x = ∑ w : Ov v, ((0, AutomorphicRepresentationsGL.upd w.1 0 (evO w x)) : AdeleRingProduct E) :=
    Prod.ext (by simp [sA, Prod.fst_sum]) (by simp [sA, Prod.snd_sum, adeleSingle_eq_update_zero])
  rw [this, semilocalAddChar₂]
  simp only [← ψ.loc_eq]
  induction (Finset.univ : Finset (Ov v)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, AddChar.map_add_eq_mul, ih]
open Classical in
def sC (w : AutomorphicRepresentationsGL.CP E) (z : ℂ) : AdeleRingProduct E := ((0, Pi.single w z), 0)
theorem eC_sC_self (w : AutomorphicRepresentationsGL.CP E) (z : ℂ) : eC w (sC w z) = z := by
  classical exact Pi.single_eq_same (M := fun _ => ℂ) w z
theorem eC_sC_of_ne {w w' : AutomorphicRepresentationsGL.CP E} (h : w' ≠ w) (z : ℂ) : eC w' (sC w z) = 0 := by
  classical exact Pi.single_eq_of_ne (M := fun _ => ℂ) h z
theorem semilocalProj_complexIncl (w : AutomorphicRepresentationsGL.CP E) (z : ℂ) : prA v (sC w z) = 0 := map_zero (prf v)
theorem sC_cont (w : AutomorphicRepresentationsGL.CP E) : Continuous (sC w) := by
  classical exact (continuous_const.prodMk (continuous_single (A := fun _ => ℂ) w)).prodMk continuous_const
theorem UnramifiedTraceCharacter.loc_cont (ψ : UnramifiedTraceCharacter E) (w : Pl E) : Continuous (ψ.loc w) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  rw [← sub_add_cancel y x, AddChar.map_add_eq_mul, ψ.triv w _ (by simpa [dist_eq_norm] using hy), one_mul]
theorem UnramifiedTraceCharacter.loc_ne (ψ : UnramifiedTraceCharacter E) (w : Pl E) : ψ.loc w ≠ 1 := fun h => by
  have := ψ.ps.nd (0, AutomorphicRepresentationsGL.upd w 0 1) fun y => by
    have : y * (0, AutomorphicRepresentationsGL.upd w 0 1) = (0, AutomorphicRepresentationsGL.upd w 0 (AutomorphicRepresentationsGL.ev w y.2)) := Prod.ext (mul_zero _) (AutomorphicRepresentationsGL.ext_ev fun u => by
      by_cases e : u = w
      · subst e; simp [AutomorphicRepresentationsGL.ev_update_self]
      · simp [AutomorphicRepresentationsGL.ev_update_ne e])
    rw [this, ψ.loc_eq, h]; rfl
  simpa [AutomorphicRepresentationsGL.ev_update_self] using congrArg (fun x : AdeleRingProduct E => AutomorphicRepresentationsGL.ev w x.2) this
theorem UnramifiedTraceCharacter.localChar_conjPlace (ψ : UnramifiedTraceCharacter E) (w : Pl E) (x) : ψ.loc (cP w) (cL rfl x) = ψ.loc w x := Circle.ext (by
  rw [← ψ.loc_eq, ← ψ.loc_eq, ← ψ.cj (0, AutomorphicRepresentationsGL.upd w 0 x)]
  congr 1
  refine Prod.ext (star_zero _).symm (AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  have e : AutomorphicRepresentationsGL.ev u (star (AutomorphicRepresentationsGL.upd w 0 x)) = cL (conjPlace_conjPlace₆ u) (AutomorphicRepresentationsGL.ev (cP u) (AutomorphicRepresentationsGL.upd w 0 x)) := DefiniteUnitaryGroup.c_apply (cA E) (conjPlace_conjPlace₆ u) _
  by_cases h : u = cP w
  · subst h
    rw [AutomorphicRepresentationsGL.ev_update_self]
    exact ((DefiniteUnitaryGroup.c_apply (cA E) rfl (AutomorphicRepresentationsGL.upd w 0 x)).trans (congrArg _ (AutomorphicRepresentationsGL.ev_update_self w 0 x))).symm
  · refine (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (e.trans ?_).symm
    rw [AutomorphicRepresentationsGL.ev_update_ne fun e' => h (by rw [← e', conjPlace_conjPlace₆]), map_zero, map_zero, map_zero])
theorem evalAt_semilocalProj_principal (w : Ov v) (x : E) : evO w (prA v (φK E x)) = toV w.1 x := rfl
theorem tOK : UnramifiedAdditiveDatumAll := fun E _ _ _ ψ hE v => ⟨fun w => ψ.loc_cont _, fun w => ψ.loc_ne _, fun w => ψ.localChar_conjPlace _, by
  by_cases hs : Split v
  · exact ⟨0, by simp, fun w h => absurd h (hs w)⟩
  · obtain ⟨b, hb⟩ := hE _ ((not_split_iff (chosenPlaceAbove₂ v)).1 hs)
    refine ⟨prA v (φK E b), semilocalCompletion_norm_le_iff.2 fun w => norm_toCompletion_integer_le_one b, fun w _ => ?_⟩
    obtain rfl := placeOver_eq_of_not_split hs (chosenPlaceAbove₂ v) w
    rw [← adeleProjection_star, ← φK_star, ← map_sub, ← map_sub, evalAt_semilocalProj_principal]
    exact (norm_of_val _ (k := 0) ((DefiniteUnitaryGroup.v_alg _ _).trans hb)).trans (zpow_zero _)⟩
theorem ev_norm_nat {N : ℕ} (hN : N ≠ 0) : ∀ᶠ w : Pl E in cofinite, ‖(N : Fv E w)‖ = 1 := by
  have := eventually_norm_semilocalProj_le_one (φK E (N : E)⁻¹)
  refine ev_V.2 (this.mono fun v h w => ?_)
  have h1 := (norm_semilocalEval_le w _).trans h
  have h2 := norm_toCompletion_integer_le_one (v := w.1) (N : 𝓞 E)
  rw [evalAt_semilocalProj_principal, map_inv₀, map_natCast, norm_inv] at h1
  rw [show ((N : 𝓞 E) : E) = N from map_natCast (algebraMap _ E) N, map_natCast] at h2
  exact le_antisymm h2 ((inv_le_one₀ (by simpa using hN)).1 h1)
theorem UnramifiedTraceCharacter.ev_odd (ψ : UnramifiedTraceCharacter E) : ∀ᶠ v in cofinite, Odd (ψ.at v) :=
  (ev_V (P := fun w => OddUnram w (ψ.loc w))).1 (((ev_norm_nat two_ne_zero).and ψ.unram).mono fun w h => ⟨by simpa using h.1, h.2⟩)
end UnitaryLift
