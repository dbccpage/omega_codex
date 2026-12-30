import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.BasePointFree
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y₀ Y : ClosedProPSurfaceGroup p} {A₀ : Cu X Y₀.Q} {A : Cu X Y.Q}
theorem eventually_places_over_mem_compl_finite (hp : p ≠ 2) {t w : X.Ω} {B : Set (Qb p)} (ht : Transcendental (Qb p) t) (hw : Transcendental (Qb p) w) (hB : B.Finite) : ∀ᶠ z in cofinite, ∀ V ∈ X.PP w {z}, V ∈ X.PP t Bᶜ := by
  have k := fun b => ((ev_holds₂ p X hp).2 w hw).2.2 (t - X.c b) (sub_ne_zero.2 fun e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨b, e.symm⟩))
  filter_upwards [eventually_cofinite_mem_of_mem_PP hw t, (eventually_all_finite hB).2 fun b _ => k b] with z m h V v
  exact ⟨v.1, m V v, fun o => (valuation_sub_placeValue_lt_one v.1 (m V v)).ne (h _ o V v)⟩
theorem transcendental_map_of_fix_constants {σ : X.Au} (c : ∀ a, σ (X.c a) = X.c a) {t : X.Ω} (ht : Transcendental (Qb p) t) : Transcendental (Qb p) (σ t) := fun o =>
  let ⟨a, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 o; ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, σ.injective ((c a).trans e)⟩)
theorem mem_PP_of_smul_mem_PP {σ : X.Au} (c : ∀ a, σ (X.c a) = X.c a) {t : X.Ω} {Z} {V : X.ValuationRings} (v : σ • V ∈ X.PP (σ t) Z) : V ∈ X.PP t Z := by
  have a : IsPlaceTrivialOnConstants ℚ_[p] V := by simpa using Pl_smul_valuationSubring v.1 σ⁻¹
  have b := apply_mem_smul_valuationSubring_iff.1 v.2.1
  exact ⟨a, b, ev_smul_apply_of_fixes_c a c b ▸ v.2.2⟩
theorem fixes_fibreSums_of_scalar_on_forms (nh : A.NonhyperellipticSeparation) {σ : X.Au} (c : ∀ a, σ (X.c a) = X.c a) {ρ : X.Ω} (h : ∀ G, A.Lw ⊤ G → σ G = ρ * G) : ∀ z ∈ A.LayerFunctionSet ⊤, σ z = z := fun z m => sub_eq_zero.1 (by_contra fun n => by
  have hp := Y.odd
  have ht := A.mp.rc.1
  obtain ⟨a, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ((((eventually_places_over_mem_compl_finite hp ht ht A.mp.rc.2.1).and (eventually_places_over_mem_compl_finite hp (transcendental_map_of_fix_constants c ht) ht A.mp.rc.2.1)).and ((eventually_cofinite_mem_of_mem_PP ht ρ).and (eventually_cofinite_mem_of_mem_PP ht z))).and
    (((ev_holds₂ p X hp).2 _ ht).2.2 _ n)).exists
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 _ ht).2.1 a).1
  obtain ⟨W, rfl⟩ := MulAction.surjective σ V
  have w := mem_PP_of_smul_mem_PP c (h2 _ v)
  obtain ⟨s, s1, s2⟩ := nh ⟨_, h1 _ v⟩ ⟨W, w⟩ fun G l o => by
    have := ev_smul_apply_of_fixes_c w.1 c (l.2.1 ⟨W, w⟩)
    rw [h G l, place_ev_mul v.1 (h3 _ v) (l.2.1 ⟨_, h1 _ v⟩), show X.ev (σ • W) G = 0 from o, mul_zero] at this
    exact this.symm
  replace s2 : s • σ • W = W := s2
  have e := ev_smul_apply_of_fixes_c v.1 (mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_and_constants s1.1)).2 (h4 _ v)
  have zW := (apply_mem_smul_valuationSubring_iff (s := s)).2 (h4 _ v)
  rw [s2, m s s1] at e zW
  refine ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (h5 _ v)).2 ?_
  rw [place_ev_sub v.1 (apply_mem_smul_valuationSubring_iff.2 zW) (h4 _ v), ev_smul_apply_of_fixes_c w.1 c zW, e, sub_self])
theorem bz_comp_eq_bz_of_smul {σ : X.Au} (c : ∀ a, σ (X.c a) = X.c a) (e : A₀.t = σ A.t) {ψ : Y₀.Q → Y.Q} (cj : ∀ g ∈ A₀.J, A.π (σ⁻¹ * g * σ) = ψ (A₀.π g)) {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l)
    (V : A₀.P) (W : A.P) (v : V.1 = σ • W.1) : A₀.bz 1 (l ∘ ψ) V = A.bz 1 l W := by
  have b : σ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := mem_Fx_iff_forall_apply_eq.2 (by rintro _ ⟨a, rfl⟩; exact c a)
  have := (fieldNaturality_holds p X Y.odd _ _ _ _ _ (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ z) W W.2).2.1 σ
  simp only [chi_eq_one_of_mem_Fx_Cs b, res_eq_one_iff_fixes_Cs.2 b, one_smul, Units.val_one, map_one, matrix_map_one_smul_galois] at this
  rw [← e, ← v] at this
  exact (cr_congr_germ (gm_mono_germ (gm_mem_of_rc A₀.mp.rc) fun g m => ⟨rfl, congrArg l (cj g m).symm⟩)).trans (congrFun (congrFun this 0) 1)
variable {M M' : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Y₀.Q} {k' : ProPGrothendieck.Ge M' →* Y.Q} (G : IsProPCurveGroup p ∅ k) (G' : IsProPCurveGroup p ∅ k') (J₀ : A₀.J = X.PointwiseFixingSubgroup M) (i₀ : InducesGroupMap A₀.J A₀.π .refl k)
  (J : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl k') {f : M' →ₐ[Qb p] M} {θ : X.Ω ≃ₐ[Qb p] X.Ω} {ψ : Y₀.Q →* Y.Q} (e : ∀ z : M', θ z = f z)
  (r : ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ x) = θ (v'.1 x)) → ψ (k v) = k' v')
include G G' e r
theorem continuous_induced_map : Continuous ψ := by
  obtain ⟨Γ, w, c, h⟩ := exists_continuous_group_map_of_field_map G G' (θ.restrictScalars ℚ_[p]) fun x m => (show θ x = _ from e ⟨x, m⟩) ▸ (f _).2
  obtain rfl : ψ = w := MonoidHom.ext (G.2.2.1.forall.2 fun v => (r v _ (h v).1).trans (h v).2.symm)
  exact c
include J₀ i₀ J i
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_factor_forms_pullback : ∃ w : X.Ω, w ≠ 0 ∧ ∀ l F H, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.Lw ⊤ F → (∀ V, A.bz 1 l V = X.ev V F) → A₀.Lw ⊤ H → (∀ V, A₀.bz 1 (l ∘ ψ) V = X.ev V H) → θ F = w * H := by
  have hp := Y.odd
  have := G.1.2.2.2.1
  have nc := dualBasis_not_Cs A₀ G J₀ i₀
  have hL := coe_field_eq_fibreSums_openTop A₀ G J₀
  obtain ⟨_, _, _, _, -⟩ := exists_genus_of_curve G.1
  let τ : X.Au := θ.restrictScalars ℚ_[p]
  have c : ∀ a, τ (X.c a) = X.c a := θ.commutes
  have hu := transcendental_map_of_fix_constants c A.mp.rc.1
  have tL : A₀.t ∈ M := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A₀.mp.ft hs.1)
  have uL : τ A.t ∈ M := (show τ A.t = _ from e ⟨_, (coe_field_eq_fibreSums_openTop A G' J).ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)⟩) ▸ (f _).2
  obtain ⟨S, fS, hS⟩ := gm_mem_of_rc A₀.mp.rc
  have ev := ((eventually_all_finite fS).2 fun f _ => eventually_cofinite_stabilizer_fixes₂ ev_holds₂ hp hu f).and A.mp.rc.2.1.compl_mem_cofinite
  let U : Cu X Y₀.Q := ⟨τ A.t, _, A₀.J, A₀.π, mp_of_stabilizers_mem nc hu ev (A.mp.ne.imp fun _ a b => b.2 a) (hL.le uL) fun W w s a b => hS _ (mem_fixing_union_iff₂.2
    ⟨mem_Fx_iff_forall_apply_eq.2 fun f l => (not_not.1 w.2.2).1 f l W ⟨w.1, w.2.1, rfl⟩ s a b, Fx_le_Fx_of_subset (Set.subset_insert _ _) a⟩)⟩
  obtain ⟨a, a0, ha⟩ := forms_independent_of_parameter_up_to_const (A := A₀) (A' := U) rfl rfl nc hL tL uL ⟨M, ∅, k, G, J₀, i₀⟩
  have id' : InducesGroupMap A₀.J (ψ ∘ A₀.π) θ k' := J₀ ▸ (th_geo (J₀ ▸ i₀) ψ θ).2 ⟨f, e, r⟩
  refine ⟨_, fun o => div_ne_zero (smul_ne_zero a0 (dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL).1) (dx_ne_zero_and_lw_iff_mem_ws (A := U) hp nc hL uL).1 (Subtype.ext o), fun l F H z lf bf lh bh =>
    sub_eq_zero.1 (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp hu ev fun V v => ?_)⟩
  obtain ⟨W, rfl⟩ := MulAction.surjective τ V
  have w : W ∈ X.PP A.t A.Bᶜ := mem_PP_of_smul_mem_PP c ⟨v.1, v.2.1, (not_not.1 v.2.2).2⟩
  have m := lf.2.1 ⟨W, w⟩
  rw [show θ F = τ F from rfl, place_ev_sub v.1 (apply_mem_smul_valuationSubring_iff.2 m) ((lw_dx_div_mul_of_lw (A := A₀) (A' := U) rfl rfl nc hL tL uL a lh).2.1 ⟨_, v⟩), ev_smul_apply_of_fixes_c w.1 c m, sub_eq_zero]
  refine (algebraMap (Qb p) ℂ_[p]).injective ((bf ⟨W, w⟩).symm.trans (.trans (bz_comp_eq_bz_of_smul (A₀ := U) c rfl (fun g o => ?_) z ⟨_, v⟩ ⟨W, w⟩ rfl).symm (ha _ H (Zc_comp_continuous_mulHom ψ (continuous_induced_map G G' e r) z) lh bh _)))
  obtain ⟨v, a, b⟩ := id' g o
  exact (mk_pi J i (u := v) fun x => θ.symm_apply_eq.2 (a x)).2.trans b
theorem curve_map_eq_of_forms_action_eq (nh : A.NonhyperellipticSeparation) {u} (q : IsInjectiveLinearOnHoms A₀ A u) {f' : M' →ₐ[Qb p] M} {θ' : X.Ω ≃ₐ[Qb p] X.Ω} {ψ' : Y₀.Q →* Y.Q} (e' : ∀ z : M', θ' z = f' z)
    (r' : ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ' x) = θ' (v'.1 x)) → ψ' (k v) = k' v') (b : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A₀.bz 1 (l ∘ ψ) = A₀.bz 1 (u l))
    (b' : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A₀.bz 1 (l ∘ ψ') = A₀.bz 1 (u l)) : f = f' := by
  obtain ⟨w, -, h⟩ := exists_factor_forms_pullback G G' J₀ i₀ J i e r
  obtain ⟨w', o, h'⟩ := exists_factor_forms_pullback G G' J₀ i₀ J i e' r'
  have tg : A.IsProPGroupOfCurve₂ := ⟨M', ∅, k', G', J, i⟩
  obtain ⟨_, _, -, l, F, -, sp, -, hl, -⟩ := weightsZeroAndOne_holds p X Y.odd Y.Q A tg ⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩
  refine AlgHom.ext fun z => Subtype.ext ((e z).symm.trans (.trans (θ'.symm_apply_eq.1 (fixes_fibreSums_of_scalar_on_forms nh (σ := (θ.trans θ'.symm).restrictScalars ℚ_[p]) (θ.trans θ'.symm).commutes
    (ρ := θ'.symm (w / w')) (fun g m => θ'.symm_apply_eq.2 ?_) z ((coe_field_eq_fibreSums_openTop A G' J).le z.2))) (e' z)))
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp g).1 m)
  show θ _ = θ' _
  rw [map_mul, θ'.apply_symm_apply, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  obtain ⟨H, h1, h2, -⟩ := exists_form_of_weightOne₂ ⟨M, ∅, k, G, J₀, i₀⟩ (Wv_map_of_Uq tg q (hl n).1)
  have lf := (sp _).2 (Submodule.subset_span ⟨n, rfl⟩)
  have z := (hl n).1.1
  rw [Algebra.smul_def, map_mul, map_mul, θ.commutes, θ'.commutes, h _ _ H z lf (hl n).2 h1 (b _ z ▸ h2), h' _ _ H z lf (hl n).2 h1 (b' _ z ▸ h2), mul_left_comm (w / w'), ← mul_assoc (w / w'), div_mul_cancel₀ _ o]
end ProPGrothendieck.HyperbolicCurves
