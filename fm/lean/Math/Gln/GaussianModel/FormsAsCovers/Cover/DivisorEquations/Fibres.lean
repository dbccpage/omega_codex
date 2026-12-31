import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.FlowStability
import Gln.GaussianModel.FormsAsCovers.Period.Cover
import Gln.GaussianModel.FormsAsCovers.Period.Places.OrdinaryPrimes

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings FormsAsCovers.Period FormsAsCovers.Close LanglandsGroupTheory Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place DegOne)
open Grand (thetaCode HasField Fld legField)

variable {L L' : Lin} [World L] [Grand.Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] {V J : L'.Place → ℝ} {z : Z} {B C : Z → ℝ}

variable (R) in
def crossings : L'.Place → ℝ := (exists_crossings R).choose

variable (R n) in
structure Fibre where
  prime : Place (Fld n)
  whole : L'.Place → ℝ
  depth : ℝ
  stable : Stable R whole
  le : whole ≤ᵐ[volume] Places.order (R.ext.div (Fast.ordinary L n prime))
  depth_pos : 0 < depth
  pos : 0 < ∫ v, (whole - whole ⊓ depth • crossings R) v

abbrev Fibre.div (J : Fibre R n) : L'.Place → ℝ := J.whole - J.whole ⊓ J.depth • crossings R

variable (R) in
def boxes (Γ : LanglandsGroupTheory.Labels N (Fld n)) : Period.Boxes (Fld n) (flow Γ) (Fibre R n) where
  prime J := J.prime
  Divides J φ ψ := Fast.Divides R.curve J.whole (Fast.extendedProfile Γ φ) (Fast.extendedProfile Γ ψ)
  of_le _ _ _ a b l := .of_le (Fast.within_band_of_profile a).profile (Fast.within_band_of_profile b).profile (Fast.band_le_band_iff.2 l)

namespace Eqns
open Fast (Catches IsRestriction ordinary)

theorem exists_divides (s : Stable R V) (r : Catches R.curve V z V) (b : Zeros.Within univ B) (q : Zeros.Within univ C) {j : ℤ} (l : ∀ x ∈ tsupport B, B x < C (x * z ^ j)) :
    ∃ J, (Stable R J ∧ Catches R.curve V z J) ∧ Fast.Divides R.curve J B C := by
  have le {C : Z → ℝ} (n : 0 ≤ C) (l : ∀ x ∈ tsupport B, B x < C x) : B ≤ C := fun x =>
    (em _).elim (l x · |>.le) fun m => (image_eq_zero_of_notMem_tsupport m).trans_le (n x)
  obtain e | ne := eq_or_ne (z ^ j) 1
  · exact ⟨V, ⟨s, r⟩, .of_le b.profile q.profile (le q.nonneg (by simpa [e] using l))⟩
  have := b.continuous; have := q.continuous
  have near : ∀ᶠ y : Z × ℝ in 𝓝 (z ^ j, 0), ∀ x ∈ tsupport B, R.curve.Below (C (x * y.1)) (B x) (y.2 / Z.exp x) :=
    b.compact.eventually_forall_of_forall_eventually fun x m => (Curve.Below.of_lt (b.nonneg x) (l x m)).eventually
      (fun _ l => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) l) (Continuous.tendsto' (by fun_prop) _ _ rfl)
      (Continuous.tendsto' (Continuous.div_exp (by fun_prop) (by fun_prop)) _ _ (by simp))
  obtain ⟨U, n, W, w, near⟩ := mem_nhds_prod_iff.1 near
  obtain ⟨h, pos, w⟩ := Eventually.exists_gt w
  obtain ⟨S, n, sub, k⟩ := local_compact_nhds (inter_mem n (compl_singleton_mem_nhds ne))
  have one := sub.trans inter_subset_right
  obtain ⟨A, tame, lt, van⟩ := Crossings.Inside.vanishes (c := R.curve) (C := fun _ => h) ⟨q.isOpen, ⟨b.compact, b.continuous, b.nonneg⟩,
    ⟨k, continuous_const, fun _ => pos.le⟩, fun x m y s => near (a := (y, h)) ⟨(sub s).1, w⟩ x m⟩ (one · rfl)
  have stable : Stable R fun v => (R.curve.κ v).real S := (stable_integral (P := S.indicator 1) (indicator_nonneg (by simp))
    ((integrableOn_const (R.curve.crosses_total.radon.finite k one).ne).integrable_indicator k.measurableSet)).congr (.of_forall fun _ => integral_indicator_one k.measurableSet)
  refine ⟨_, ⟨stable, fun t l => (stable.smul l).regular, _, (continuous_zpow j).tendsto z (interior_mem_nhds.2 n), ?_⟩, h, pos, fun w => integral_eq_zero_of_ae ?_⟩
  · filter_upwards [R.curve.isLocal] with v h _ u m i
    exact ENNReal.toReal_pos (h.pos (zpow_mem m j) (one (interior_subset i)) (mem_of_superset (mem_interior_iff_mem_nhds.1 i) fun _ s _ => s)).ne' (h.radon.finite k one).ne
  filter_upwards [R.curve.isLocal] with v h
  exact Fast.excTo_of_vanishes (((van v _ h.1).mono tame.fin.profile q.profile b.profile q.profile (le tame.nonneg lt) le_rfl).of_le (by simp [mul_comm]))
    b.profile q.profile w

theorem isChebotarev_onto {F : Type} [Field F] [NumberField F] {Y : GaussianFoundations.Flow} {Fr : DegOne F → Z} (h : IsChebotarev Fr) (q : Motives.Onto Z Y) :
    IsChebotarev (q.hom ∘ Fr) := by
  refine ⟨by simp [q.pos_hom, h.pos], fun φ c k => (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => Metric.tendsto_nhds.2 fun ε e => ?_⟩
  have mp : MeasurePreserving q.hom := q.measurePreserving
  obtain ⟨g, z, lim⟩ := Y.isCompact_ker.ultrafilter_le_nhds (𝒰.map fun x => Y.real x * (q.hom (Z.real x))⁻¹) (le_principal_iff.2 (mem_map.2 (by simp [q.pos_hom])))
  obtain ⟨r, bound⟩ := k.isCompact.exists_bound_of_continuousOn Y.continuous_pos.continuousOn
  have slab {g} (z : Y.pos g = 0) : SupportedInSlab r (Y.shift g φ ∘ q.hom) := fun x l => not_not.1 fun n => l.not_ge (by simpa [z, q.pos_hom] using bound _ (subset_closure n))
  have co (g) : Continuous (Y.shift g φ) := c.comp (by fun_prop)
  obtain ⟨δ, p, near⟩ := (mean_near h.pos (b := 1) (B := 1) (by simp) r (half_pos e)).exists_gt
  obtain ⟨η, p, unif⟩ := Metric.uniformContinuous_iff.1 (k.uniformContinuous_of_continuous c) δ p
  have t := h.spreads ((co g).comp (map_continuous q.hom)) (.intro (Z.isProperMap_pos.isCompact_preimage (isCompact_Icc (a := -r) (b := r)))
    fun x m => slab z x (not_le.1 (mt abs_le.1 m)))
  rw [Function.comp_def, ← integral_map mp.aemeasurable (co g).aestronglyMeasurable, mp.map_eq, show ∫ y, Y.shift g φ y = _ from integral_mul_right_eq_self φ _] at t
  filter_upwards [le near, le (Metric.tendsto_nhds.1 t _ (half_pos e)), Metric.tendsto_nhds.1 lim η p] with x a b d
  replace a := a ((co _).comp (map_continuous q.hom)) ((co g).comp (map_continuous q.hom)) (slab (g := Y.real x * (q.hom (Z.real x))⁻¹) (by simp [q.pos_hom])) (slab z)
    fun y => (unif (by rwa [dist_mul_left, dist_inv_inv])).le
  refine (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt (a.trans_eq' ?_) b).trans_eq (add_halves ε))
  refine congrArg (|· - _|) (tsum_congr fun v => congrArg _ (.symm ?_))
  have := co (Y.real x)
  rw [classMean, ← mp.map_eq, setIntegral_map (Y.measurable_pos measurableSet_Icc) (by fun_prop) mp.aemeasurable]
  simp [classMean, preimage_preimage, q.pos_hom, Flow.shift, mul_assoc]

theorem exists_onto {Y : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y} {Λ : Labels N (Fld n)} {Γ : Labels M (Fld n)} {q : flow Λ →ₜ* flow Γ} (h : IsRestriction q) :
    ∃ p : Motives.Onto (flow Λ) (flow Γ), p.hom = q := by
  refine ⟨⟨q, fun y => ?_, h.pos⟩, rfl⟩
  obtain ⟨f, r, e⟩ := h
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  have le : Λ.group ≤ Γ.group.comap f.1 := fun z m => show f (Fast.incl Λ ⟨z, m⟩) ∈ Γ.group from e _ ▸ (q _).2
  have eq := le.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).ne ((Subgroup.index_comap_of_surjective _ r.surjective).trans (Γ.index.trans Λ.index.symm))
  obtain ⟨z, k⟩ := r.surjective (Fast.incl Γ y)
  exact ⟨⟨z, eq.ge (show f z ∈ Γ.group from k ▸ y.2)⟩, Subtype.ext ((e _).trans k)⟩

theorem exists_fibre {𝔭 : Place (Fld n)} (s : Stable R J) (le : J ≤ order (R.ext.div (ordinary L n 𝔭))) (pos : 0 < ∫ v, J v) : ∃ F : Fibre R n, F.prime = 𝔭 ∧ F.whole = J := by
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt pos (∫ v, crossings R v)
  have b : Integrable (ε • crossings R) := (exists_crossings R).choose_spec.stable.integrable.smul ε
  refine ⟨⟨𝔭, J, ε, s, .of_forall le, p, ?_⟩, rfl, rfl⟩
  rw [integral_sub' s.integrable (s.integrable.inf b), sub_pos]
  exact (integral_mono (s.integrable.inf b) b inf_le_right).trans_lt (by simpa [integral_const_mul, mul_comm] using l)

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

variable (R) in
theorem _root_.FormsAsCovers.Cover.stable_ordinary (le : legField L n ≤ N.field) (𝔭) : Stable R (order (R.ext.div (ordinary L n 𝔭))) := by
  obtain ⟨a, c, p, e⟩ := Fast.exists_number L 𝔭
  refine (((stable_number R le (Graph.Base.isRound a.1)).1.smul (inv_pos.2 p).le).congr
    ((order_smul (R.ext.div_nonneg le_sup_right) (inv_pos.2 p).le).mono fun v h => h.symm.trans ?_))
  rw [← map_smul, e, inv_smul_smul₀ p.ne']

variable [Sheaves L] [Places L] {Λ : Labels N (Fld n)} {𝔭 : Place (Fld n)}

theorem isPeriod_of_mem (R : Realisation N L') (le : legField L n ≤ N.field) (f : Maass.Legs.Factors (thetaCode L).primes (ordinary L n))
    (r : Fast.IsRational Λ (ordinary L n 𝔭)) {w θ : flow Λ} (m : Fast.incl Λ w ∈ Fast.periods N (ordinary L n 𝔭)) (c : IsConj w θ) : (boxes R Λ).IsPeriod 𝔭 θ := by
  obtain ⟨g, k⟩ := isConj_iff.1 c
  have many := r.frequently_stab R (f.nonneg 𝔭) (by simp [f.divisorDegree_div, Module.finrank_pos]) m (g := Fast.incl Λ g⁻¹) g⁻¹.2
  rw [← map_inv, ← map_mul, ← map_mul, inv_inv, ← mul_assoc, k] at many
  have s := stable_ordinary R le 𝔭
  let I := {J // Stable R J ∧ Catches R.curve (order (R.ext.div (ordinary L n 𝔭))) (Fast.incl Λ θ) J}
  let top : I := ⟨_, s, fun _ p => (s.smul p).regular, _, univ_mem, .of_forall fun _ p _ _ _ => p⟩
  have : Nonempty I := ⟨top⟩
  let : SemilatticeInf I := Subtype.semilatticeInf fun _ _ a b => ⟨a.1.inf b.1, a.2.inf b.2⟩
  choose F prime whole using fun J : I => exists_fibre (J ⊓ top).2.1 inf_le_right (Fast.Regular.integral_pos (J ⊓ top).2.1.regular ((J ⊓ top).2.2.pos.elim fun U h =>
    ((many U h.1).and_eventually h.2).mono fun _ ⟨⟨p, u, s, m⟩, h⟩ => h p u s m))
  refine ⟨atBot.map F, inferInstance, eventually_map.2 (.of_forall prime), fun j φ ψ a b h => ?_⟩
  obtain ⟨J, c, d⟩ := exists_divides s top.2.2 (Fast.within_band_of_profile a) (Fast.within_band_of_profile b) (j := -j) (by simpa using Fast.band_lt_band_mul_on_tsupport a h)
  exact (eventually_le_atBot (α := I) ⟨J, c⟩).mono fun i l => d.mono c.1.integrable (.of_forall ((whole i).trans_le (inf_le_left.trans l)))

end Eqns

variable [Subsingleton (NumberField.InfinitePlace (Fld n))] [Sheaves L] [Places L] {Λ : LanglandsGroupTheory.Labels N (Fld n)} {Fr : DegOne (Fld n) → flow Λ}

theorem exists_solution (h : Fast.IsOrdinary Λ (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) : ∀ᶠ S : Finset (Place (Fld n)) in atTop,
    ∀ ⦃Y : GaussianFoundations.Flow⦄ ⦃M : Integers.Cover (thetaCode L) Y⦄ ⦃Γ : LanglandsGroupTheory.Labels M (Fld n)⦄ ⦃q : flow Λ →ₜ* flow Γ⦄, Fast.IsRestriction q → Y.Lie → legField L n ≤ M.field →
    ∀ ⦃L' : Lin⦄ [World L'] [Sheaves L'] [Places L'] (R : Realisation M L') (ρ : Recurrence (Fld n)) ⦃A 𝒯 r t⦄, (boxes R Γ).IsLocal S A 𝒯 r t →
      (∀ᶠ v : DegOne (Fld n) in cofinite, (boxes R Γ).SatisfiesHeckeRecurrence A 𝒯 r t v.1 (ρ.h v)) → A.Nonempty ∧ ∃ f, HasDensity A 𝒯 r t f ∧ IsSolution ρ Fr S (f ∘ q) := by
  let Good (𝔭 : Place (Fld n)) (w : flow Λ) := Fast.incl Λ w ∈ Fast.periods N (Fast.ordinary L n 𝔭)
  have many : ∀ᶠ 𝔭 in cofinite, (∃ u, Λ.IsFrob 𝔭 (flowEquiv Λ u) ∧ Good 𝔭 u) ∧
      ∀ U : Subgroup (flow Λ), (∀ w, (flow Λ).pos w = 0 → Good 𝔭 w → w ∈ U) → Hermite.Unramified 𝔭 U := by
    refine Maass.Legs.eventually_primesAbove.1 ?_
    filter_upwards [h.factors.exists_selects ((LanglandsGroupTheory.likely_hasLength N).and h.isTrue)] with p k 𝔭 m
    obtain ⟨v, k, s, l, t⟩ := k 𝔭 m _ ((withDensity_absolutelyContinuous _ _ (ae_iff.1 (Fast.ae_periods N (Fast.ordinary L n 𝔭)))).trans_le bot_le)
    obtain ⟨θ, a, pos⟩ := l.mem
    obtain ⟨u, e, fr⟩ := t 𝔭 s θ a pos
    replace a := e ▸ pow_mem a (primeDegree 𝔭)
    exact ⟨⟨u, fr, not_not.1 k s.pos a⟩, fun U k' => ⟨p, _, _, .place N v, m, l, ⟨u, a, fr⟩, fun w a z => k' w z (not_not.1 k s.pos a)⟩⟩
  replace many := many.and h.rational
  filter_upwards [eventually_ge_atTop (eventually_cofinite.1 many).toFinset] with S large Y M Γ q res lie le L' _ _ _ R ρ A 𝒯 r t loc hecke
  have per {𝔭 w θ} (r : Fast.IsRational Λ (Fast.ordinary L n 𝔭)) (g : Good 𝔭 w) : IsConj (q w) θ → (boxes R Γ).IsPeriod 𝔭 θ :=
    Eqns.isPeriod_of_mem R le h.factors (r.restrict res) fun U n => by
      obtain ⟨f, res, e⟩ := res
      exact (g _ (f.continuous.tendsto _ (e w ▸ n))).mono fun _ => .imp_right fun ⟨u, a, b⟩ => ⟨f u, res.periods a, b⟩
  replace lie := lie_flow Γ lie
  have all : ∀ᶠ v : DegOne (Fld n) in cofinite, ∀ θ, IsConj (q (Fr v)) θ → (boxes R Γ).IsPeriod v.1 θ := by
    filter_upwards [frob.large, Subtype.val_injective.tendsto_cofinite.eventually (many.and (Λ.eventually_conj (H := flow Γ) q lie))] with v fr ⟨⟨⟨⟨u, fu, g⟩, _⟩, r⟩, conj⟩ θ c
    obtain ⟨x, e⟩ : ∃ x, q (Fr v) = q (x * u * x⁻¹) := conj _ _ fu fr
    exact per r g ((isConj_iff.2 ⟨q x, by simp [e]⟩).trans c)
  obtain ⟨p, e⟩ := Eqns.exists_onto res
  obtain ⟨f, d, k⟩ := loc.exists_density ρ (e ▸ Eqns.isChebotarev_onto frob.isChebotarev p) lie all hecke
  refine ⟨?_, f, d, ⟨k.1.comp q.2, k.2.mono fun v e θ c σ => by simpa using e _ (q.1.map_isConj c) (q σ)⟩, fun 𝔭 out => ?_⟩
  · have : Infinite (Place (Fld n)) := ⟨fun _ => by
      obtain ⟨p, e, k⟩ := (h.factors.sum_logb.and (Maass.Legs.eventually_primesAbove.2 (show ∀ᶠ _ : Place (Fld n) in cofinite, False by simp))).exists
      exact Module.finrank_pos.ne' (Nat.cast_eq_zero.1 (e.symm.trans (Finset.sum_eq_zero fun _ m => (k _ m).elim)))⟩
    obtain ⟨𝔭, ⟨⟨⟨_, -, g⟩, -⟩, r⟩, out⟩ := (many.and S.eventually_cofinite_notMem).exists
    obtain ⟨l, _, p, -⟩ := per r g (.refl _)
    obtain ⟨J, rfl⟩ := p.exists
    exact (loc.enough J ∅ out (by simp)).imp fun _ => And.left
  obtain ⟨⟨-, inertia⟩, r⟩ := not_not.1 fun m => out (large (Set.Finite.mem_toFinset _ |>.2 m))
  exact inertia _ fun w z g a b => by simpa [mul_assoc] using loc.inertia d out (per r g (isConj_iff.2 ⟨q a, rfl⟩)) (by simpa [res.pos]) (q a * q b)

end FormsAsCovers.Cover
