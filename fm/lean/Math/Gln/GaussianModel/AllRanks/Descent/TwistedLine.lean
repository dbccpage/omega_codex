import Gln.GaussianModel.AllRanks.Descent.GenericSolutionCount
import Gln.GaussianModel.AllRanks.Descent.Frames
import Gln.GaussianModel.AllRanks.Line.TwistedLine
import Gln.GaussianModel.AllRanks.AmbientModel.MixtureInvarianceVote

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Far Descent HaarGroup
open Maass.Line (Problem)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {j : SitedFieldEmbedding (Const L) Ω} {T : FarModel Ω n} {I : Type} {𝒰 : Ultrafilter I}
  {ξ : I → Fin n → 𝔸}

variable (L n) in
abbrev TwistFormula := Formula (Const L) Pos (Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) Unit

abbrev FarModel.kernelsAtFrequency (T : FarModel Ω n) (ξ : Fin n → 𝔸) (w : Pos) (E : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) : Ω.Sub Unit := T.kernels w (E.divisorAtFrequency ξ)

namespace Descent

variable (n) in
def shear : ((Fin n → 𝔸) × 𝕋) ≃ₜ+ (Fin n → 𝔸) × 𝕋 where
  toFun x := (x.1, x.2 + phase (x.1 0))
  invFun x := (x.1, x.2 - phase (x.1 0))
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp [add_add_add_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shear_apply (x) : shear n x = (x.1, x.2 + phase (x.1 0)) := rfl

theorem scale_shear : (Level.ofEquiv (shiftEquiv (shear n)) 1 one_pos).scale = 1 := Level.scale_ofEquiv _ _ _ <|
  (MeasurePreserving.id volume).skew_product (g := fun (u : Fin n → 𝔸) (x : 𝕋) => x + phase (u 0)) (Continuous.measurable (by fun_prop))
    (.of_forall fun _ => map_add_right_eq_self volume _)

theorem frequently_shear (x : 𝕋) : ∃ᶠ y in far (TwistGroup n) ((Fin n → 𝔸) × 𝕋), shear n y = (0, x) + y := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_phase.surjective x
  rw [PointTopology.far_eq_cocompact]
  intro h
  obtain ⟨K, c, h⟩ := mem_cocompact'.1 h
  simpa using congrFun (eq_zero_of_bounded (c.image (f := fun y => y.1 - fun _ => x) (by fun_prop)) (u := 1) fun q =>
    ⟨(q • 1 + fun _ => x, 0), h (by simp [shear_apply, phase_eq_zero (x := 1) |>.2 ⟨1, map_one _⟩]), by simp⟩) 0

theorem hasSlabs_twisted {K : Submodule ℚ ((Fin n → 𝔸) × 𝕋)} (c : IsCompact (K : Set ((Fin n → 𝔸) × 𝕋))) (ne : K ≠ ⊥) :
    HasSlabs (unitBox n ×ˢ .univ) (K : Set ((Fin n → 𝔸) × 𝕋)) := fun m p => by
  obtain ⟨⟨u, x⟩, i, z⟩ := K.ne_bot_iff.1 ne
  obtain rfl : u = 0 := eq_zero_of_bounded (c.image continuous_fst) fun q => ⟨_, K.smul_mem q i, rfl⟩
  obtain ⟨⟨_, γ⟩, ⟨rfl, k⟩, h⟩ := hasSlabs_phases (n := n) (K := K.comap (.inr ..)) (c.isClosed.preimage (.prodMk_right 0))
    ((Submodule.ne_bot_iff _).2 ⟨x, i, by simpa using z⟩) m p
  exact ⟨_, k, h⟩

end Descent

namespace IsGeneric
variable [Countable I] (h : IsGeneric W j T)
include h

variable (𝒰 ξ) in
theorem hasMany_twisted {c : ℝ} (p : 0 < c) :
    ∃ R, HasMany (.ulim 𝒰 fun _ => j) (fun w E => ulim 𝒰 fun i => T.kernelsAtFrequency (ξ i) w E) (unitBox n ×ˢ .univ) n R c :=
  (exists_hasMany W n p).imp fun R many J _ E X Y finite neutral tilt marks => by
    have t (t : RankTest (Const L) Pos _) := t.tendsto_value 𝒰 (fun _ => j) fun i => T.kernelsAtFrequency (ξ i)
    refine ge_of_tendsto' (((t _).sub (t _)).add_const _) fun i => ?_
    let f : (Fin n → 𝔸) →+ (Fin n → 𝔸) × 𝕋 := .mk' (fun u => (u, phase (ξ i ⬝ᵥ u))) (by simp)
    exact many h J (fun a => (E a).divisorAtFrequency (ξ i)) X (fun u => Y (f u)) (finite.subset (Set.range_comp_subset_range f Y)) (fun _ => neutral _) (tilt.comp f)
      fun a u p => (marks a (f u) p).imp_right (.imp_left And.left)

variable [Complete Ω] [IsRich Ω] [IsRich L] (t : Tendsto ξ 𝒰 (cocompact _))

omit [Countable I] in
theorem isModel_twisted : IsModel (h.line.twisted t) fun w E => ulim 𝒰 fun i => T.kernelsAtFrequency (ξ i) w E := fun w => by
  refine ⟨_, Curve.twisted_mem t (h.frame_mem w), by simp, rk_eq_card.1 ?_, by ext1; simp [h.frame_K]⟩
  rw [Frame.rk_K]; simp [w.2.le, w.2.ne']

variable [Motives.HasReadings L]

theorem exists_twisted_frame [HasCopies L] {F : SubField (FieldUltrapower 𝒰 Ω)}
    (votes : ∀ (e : TwistFormula L n) u S R, IsUniformDisjointLabel u S R → On S e.rel → F (ulim 𝒰 fun i => e.formulaMixtureVote u S j (T.kernelsAtFrequency (ξ i)))) {w : ℝ} (p : 0 < w) :
    ∃ U ∈ (h.line.twisted t).frames, U.width = w ∧ U.Over F 0 := by
  refine ((h.isModel_twisted t).exists_frame_over (Curve.isFull_twisted t _) (fun s r => ?_) (fun _ => h.hasMany_twisted 𝒰 ξ)
    (fun m p => (hasSlabs_phases (K := ⊤) isClosed_univ top_ne_bot m p).imp fun _ => .imp_left fun _ => trivial) (fun _ => hasSlabs_twisted) p).imp
    fun U ⟨m, w, o⟩ => ⟨m, w, fun ψ => F.closed.of_dist fun ε p => ?_⟩
  · refine tendsto_nhds_unique (r.tendsto_value 𝒰 (fun _ => j) fun i w E => T.kernelsAtFrequency (ξ i) (s * w) (s.1 • E))
      ((r.tendsto_value 𝒰 (fun _ => j) fun i => T.kernelsAtFrequency (ξ i)).congr fun i => ?_)
    exact ((h.sameCounts_kernels s).relabel id (fun _ (E : Divisor (TwistGroup n) _) => E.divisorAtFrequency (ξ i)) r).symm
  obtain ⟨e, near⟩ := o ψ ε p
  obtain ⟨S, c, r, x⟩ := Site.exists_large ((eventually_on e.rel).and (eventually_on (U.K (ψ.about 0))))
  obtain ⟨u, R, b, -⟩ := exists_isUniformDisjointLabel (Integers.rich (L := L) le_rfl).isRich_lin.out.packings c
  refine ⟨_, votes e u S R b r, ?_⟩
  rw [Formula.vote_ulim_mixture b r]; exact (Formula.vote_dist_mixture_le_gap b r _ _ x).trans_lt near

include t in
theorem vote_exists_coordInvariant_moves [HasCopies L] : ∃ (e : TwistFormula L n) (u : _) (S R : _), IsUniformDisjointLabel u S R ∧ On S e.rel ∧
    ¬Tendsto (fun i => dist (e.formulaMixtureVote u S j (T.kernelsAtFrequency (ξ i))) (e.formulaMixtureVote u S j (T.kernelsAtFrequency (ξ i + Pi.single 0 1)))) 𝒰 (𝓝 0) := by
  obtain ⟨Ω', _, _, _, P, _, _, C', e, v, -, -, above⟩ := exists_over _ (Curve.isFull_twisted t h.line)
  obtain ⟨⟨_, γ⟩, ⟨rfl, -⟩, M, _, moves⟩ := (h.isModel_twisted t).exists_moving above (fun _ => h.hasMany_twisted 𝒰 ξ) (hasSlabs_phases (K := ⊤) isClosed_univ top_ne_bot)
  have := Fintype.ofFinite M
  by_contra! votes
  let q := relabel (shear n) 1 one_pos
  let J : SitedFieldEmbedding (Const L) (FieldUltrapower 𝒰 Ω) := .ulim 𝒰 fun _ => j
  have key : ∀ᶠ y in far (TwistGroup n) _, v.val (e.pt (shear n y)) (v.markedStep (pushed e (Prod.map id (J ·) '' M)) ⊤ (5 / 8)) =
      v.val (e.pt y) (v.markedStep (pushed e (Prod.map q.pull (J ·) '' M)) ⊤ (5 / 8)) := by
    have far : Tendsto (shear n) (far (TwistGroup n) _) (far (TwistGroup n) _) := by rw [PointTopology.far_eq_cocompact]; exact (shear n).toHomeomorph.map_cocompact.le
    filter_upwards [far.eventually (Maass.Line.eventually_unmarked (Prod.map id (J ·) '' M)), Maass.Line.eventually_unmarked (Prod.map q.pull (J ·) '' M)] with y a b
    rw [above.val_step a, above.val_step b]
    have a := isValue_stepValue (C := h.line.twisted t) (w := 5 / 8) a
    have b := isValue_stepValue (C := h.line.twisted t) (w := 5 / 8) b
    generalize stepValue _ (Prod.map id (J ·) '' M) _ _ = X at a
    generalize stepValue (h.line.twisted t) _ _ y = X' at b
    refine congrArg _ (eq_of_forall_dist_le fun ε p => ?_)
    obtain ⟨η, pη, k⟩ := (h.isModel_twisted t).exists_copies (j := J) (I := M) (Λ := Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) (half_pos p)
    obtain ⟨α, a, b, mass⟩ := ((a η pη).and (((tendsto_profile_thin (shiftEquiv (shear n)) one_pos).eventually (b η pη)).and
      (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const (show (0 : ℝ) < 5 / 8 by norm_num))))).exists
    obtain ⟨m, k⟩ := k ⟨5 / 8, by norm_num⟩ _ mass
    rw [Set.image_eq_range] at a b
    rw [← q.pull_about, Level.mass_profile, scale_shear, one_mul] at b
    have a := k id (·.1.1) (·.1.2) (α.about (shear n y)) X (by simp) a
    have b := k q.pull (·.1.1) (·.1.2) (α.about (shear n y)) X' (by simp [scale_shear]) b
    generalize copies _ m = f at a b
    obtain ⟨S, c, r, x, x'⟩ := Site.exists_large ((eventually_on f.rel).and ((eventually_on X).and (eventually_on X')))
    obtain ⟨u, R, ballot, -⟩ := exists_isUniformDisjointLabel (Integers.rich (L := L) le_rfl).isRich_lin.out.packings c
    have a := (Formula.vote_dist_mixture_le_gap ballot r _ _ x).trans_lt a
    have b := (Formula.vote_dist_mixture_le_gap ballot r _ _ x').trans_lt b
    have shift E ξ : (q.pull E).divisorAtFrequency ξ = E.divisorAtFrequency (ξ + Pi.single 0 1) := by ext; simp [q, shear_apply]
    simp only [FarModel.kernelsAtFrequency, shift] at b
    rw [← Formula.vote_ulim_mixture ballot r] at a b
    rw [← ultralimit_eq_iff.2 (votes f u S R ballot r)] at b
    exact (dist_triangle_right ..).trans ((add_le_add a.le b.le).trans (add_halves ε).le)
  have a := (v.bdl_stepm_of_field (above.isMarking (Prod.map id (J ·) '' M)) (Class.top _) (5 / 8)).1
  have all (x : 𝕋) := eq_of_frequently (v.field_tr (shift (0, x)) a) (v.bdl_stepm_of_field (above.isMarking (Prod.map q.pull (J ·) '' M)) (Class.top _) (5 / 8)).1
    fun ε p => (tendsto_far_of_injective e.pt e.injective).frequently (((frequently_shear x).and_eventually key).mono fun y z => by
      rw [v.val_tr _ _ a, ← map_smul, shift_smul, ← z.1, z.2, dist_self]; exact p.le)
  exact moves ((mem_periods a).2 ((all γ).trans ((all 0).symm.trans (v.tr_one a))))

omit [Countable I] in
theorem vote_exists_coordInvariant_not_tendsto [HasCopies L] : ∃ (e : TwistFormula L n) (u : _) (S R : _), IsUniformDisjointLabel u S R ∧ On S e.rel ∧
    ∀ X, ¬Tendsto (fun ξ => e.formulaMixtureVote u S j (T.kernelsAtFrequency ξ)) (cocompact _) (𝓝 X) := by
  have t : Tendsto (fun (m : ℕ) (_ : Fin n) => ((m, 0) : 𝔸)) (hyperfilter ℕ) (cocompact _) := .mono_right (tendsto_comap_iff.2
    ((tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop).mono_right atTop_le_cocompact)) (comap_cocompact_le (f := fun u => (u 0).1) (by fun_prop))
  obtain ⟨e, u, S, R, b, r, moves⟩ := h.vote_exists_coordInvariant_moves t
  exact ⟨e, u, S, R, b, r, fun X l => moves (dist_self X ▸ (l.comp t).dist (l.comp (.comp (Homeomorph.addRight _).map_cocompact.le t)))⟩

end IsGeneric
end Grand
