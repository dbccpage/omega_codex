import Gln.GaussianModel.AllRanks.Base.Dilates
import Gln.GaussianModel.AllRanks.Units.Main
import Gln.GaussianModel.AllRanks.Twisted.Main
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.LegHeights

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Scalar Function MeasureTheory 𝔸
open Base (smooth)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {ε : ℝ} {u : Label (Const L) ℝ} {U R : Set Site}

namespace Base

omit [Arith L] in
theorem hasSize_coordInvariant_sum_for_vote {M : Lin} [World M] {B Λ : Type} {e : Formula (Const L) B Λ ι} (b : IsUniformDisjointLabel u U R) (r : On U e.rel) {j : SitedFieldEmbedding (Const L) M}
    (neutral : ∀ {ι : Type} [Finite ι] (X : (Const L).Sub ι), Neutral (j X)) {T : B → Λ → M.Sub Unit} {c : B → Λ → ℝ}
    (h : ∀ δ > 0, ∀ b, ∃ K, Grand.Alike (T b) K ∧ ∀ s, HasSize (K (e.label s)) (c b (e.label s)) δ) :
    HasSize (e.formulaMixtureVote u U j T) (∑ s, c (e.kind (e.frame s)) (e.label s)) 0 := .of_forall_pos fun ε p => by
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (Fintype.card e.Slots)
  choose K alike size using h δ q
  obtain ⟨g, eq⟩ := (Formula.vote_eventually_mixture_eq_eval b.shared r j u K).exists
  obtain ⟨X, bdl, l, d⟩ : HasSize (e.eval j K g) _ _ :=
    (HasSize.of_neutral (neutral e.rel)).relImage ((HasSize.pi fun s => (hasSize_perm (g (e.frame s))).2 (size _ s)).reindex _)
  have ⟨x, y⟩ := (b.image j).vote_bdl_mixture_and_ht_le (fun _ => neutral _) bdl
  rw [Formula.vote_mixture_eq_of_alike b r alike, eq]
  exact ⟨_, x, by linarith, ((b.image j).dist_subspaceMixtureVote_le ..).trans (d.trans (by simpa using small.le))⟩

theorem alike_map {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {F : SubField Ω} (σ : PartialFieldEmb F Ω') (onto : ∀ {ι : Type} [Finite ι] (Y : Ω'.Sub ι), ∃ X, F X ∧ σ X = Y)
    {Λ : Type} {K K' : Λ → Ω.Sub Unit} (k : ∀ l, F (K l)) (k' : ∀ l, F (K' l)) (h : Grand.Alike K K') : Grand.Alike (σ <| K ·) (σ <| K' ·) := .of_eq fun ι _ l C => by
  obtain ⟨C, c, rfl⟩ := onto C
  obtain ⟨C, rfl⟩ := F.exists_incl c
  have e {K : Λ → Ω.Sub Unit} (k : ∀ l, F (K l)) :
      solCount (fun _ => ()) (σ (F.incl C)) (fun s => σ (K (l s))) = solCount (fun _ => ()) (F.incl C) fun s => K (l s) := by
    choose K e using fun l => F.exists_incl (k l)
    simp only [← e]
    exact (solCount_map (j := σ.after F.incl fun _ _ => F.incl_mem) ..).trans (solCount_map (j := F.incl) ..).symm
  rw [e k, e k']
  exact le_antisymm (by simpa using h.le ι l (F.incl C)) (by simpa using h.ge ι l (F.incl C))

variable (L n) in
noncomputable def smoothModel (w : Pos) (ψ : smooth n) : (Sht (matrices L) n).Sub Unit := (Sht.model _ n).kernels w (ψ.1.about 0)

theorem vote_exists_smooth_coordInvariant_dist_lt (X : (Sht (matrices L) n).Sub ι) (p : 0 < ε) : ∃ (e : Formula (Const L) Pos (smooth n) ι) (u U R : _), IsUniformDisjointLabel u U R ∧ On U e.rel ∧
    dist (e.formulaMixtureVote u U (Sht.const _ n) (smoothModel L n)) X < ε := by
  obtain ⟨e, gap⟩ := (Sht.invariants_kernels n (matrices L)).ge (X := X) trivial _ (half_pos p)
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (half_pos p) (Fintype.card e.Slots)
  have near (w : Pos) (E) : ∃ ψ, dist (smoothModel L n w ψ) ((Sht.model _ n).kernels w E) ≤ δ := by
    obtain ⟨T, -, -, -, K⟩ := (Sht.isGeneric (matrices L) n).isModel w
    obtain ⟨ψ, rfl⟩ := Divisor.exists_about (E := E) (x := 0) fun u _ => ⟨shift u, add_zero u⟩
    obtain ⟨χ, m, d⟩ := dense_smooth ψ _ (div_pos q T.unit_pos)
    exact ⟨⟨χ, m⟩, by rw [smoothModel, ← K, dist_comm]; exact (T.dist_K_about_le ..).trans ((le_div_iff₀' T.unit_pos).1 d)⟩
  choose ψ near using near
  obtain ⟨U, c, o, r⟩ := Site.exists_large ((eventually_on X).and (eventually_on e.rel))
  obtain ⟨u, R, b, -⟩ := exists_isUniformDisjointLabel (rich_top : (⊤ : SubField (Const L)).Rich).packings c
  refine ⟨e.relabel id ψ, u, U, R, b, r, ?_⟩
  grw [Formula.vote_mixture_relabel, dist_triangle_right _ X (e.formulaMixtureVote u U (Sht.const _ n) (Sht.model _ n).kernels), Formula.vote_dist_mixture_le_gap b r _ _ o,
    Formula.dist_formulaMixtureVote_le b r, gap]
  have := Finset.sum_le_card_nsmul .univ _ δ fun s _ => near (e.kind (e.frame s)) (e.label s)
  rw [Finset.card_univ, nsmul_eq_mul] at this
  exact (add_lt_add_left (this.trans_lt small) _).le.trans (add_halves ε).le

def HasEquations {Ω M : Lin} [Tensor Ω] [Complete Ω] [World M] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Maass.Curve Ω G P} {v : C.Var}
    (H : General v M) (ψ : Profile G) (s : ℝ) : Prop :=
  ∃ (ψ' : Profile G) (F : ℕ → Auto Ω), Disjoint ψ ψ' ∧ HasDivisor v v.base (⇑ψ - ⇑ψ') atTop F ∧ ∀ δ > 0, ∀ᶠ j in atTop, H.Size (F j).1.graph s δ

theorem exists_size_hodgeMetricFramesVote {Λ I : Type} {e : Formula (Const L) Pos Λ ι} (b : IsUniformDisjointLabel u U R) (r : On U e.rel) (f : I → Pos → Λ → Cond n)
    (h : ∀ w l, ∃ K c, IsCompact K ∧ ∀ i, support (f i w l).1 ⊆ K ∧ ∀ x, (f i w l).1 x ≤ c) : ∃ s, ∀ (H : FarHeight (matrices L) n) i,
      HasSize (H.emb (e.formulaMixtureVote u U (Sht.const _ n) fun w l => Sht.model (matrices L) n w (f i w l))) s 0 := by
  have key (w : Pos) (l : Λ) : ∃ s, ∀ (H : FarHeight (matrices L) n) i, HasSize (H.model w (f i w l)) s 0 := by
    obtain ⟨K, c, k, h⟩ := h w l
    obtain ⟨R, one, M, z, box⟩ := Height.exists_box k
    have := FarHeight.basisConst_pos n; have := w.2; have := Real.log_nonneg one
    exact ⟨_, fun H i => (H.origin.hasSize_kernel w one z ((h i).1.trans box) (κ := max c 1) (by simp) fun x => le_max_of_le_left ((h i).2 x)).mono
      (mul_le_of_le_one_right (by positivity) (min_le_left ..)) le_rfl⟩
  choose c size using key
  refine ⟨∑ s, c (e.kind (e.frame s)) (e.label s), fun H i => ?_⟩
  rw [Formula.map_formulaMixtureVote b r]
  exact hasSize_coordInvariant_sum_for_vote b r (c := c) (fun X => by simpa using H.neutral_coeff X) fun δ p w =>
    ⟨fun l => H.model w (f i w l), by exact ((H.isGeneric.alike_model w).comp (f i w)).symm, fun s => (size w (e.label s) H i).mono le_rfl p.le⟩

variable {e : Formula (Const L) Pos (smooth n) ι} (b : IsUniformDisjointLabel u U R) (r : On U e.rel)

include b r in
theorem hasSize_smooth_coordInvariant_for_vote {S : Stage (matrices L) n} (h : View S.flow) (takes : h.hom.Takes S.var.base h.var.base)
    (free : Injective fun g : FarGroup n => g • h.var.base) {l : Filter _} [l.NeBot] (le : l ≤ Base.fresh S.var) {c} (base : h.IsBase c l id) {s : smooth n → ℝ}
    (theta : ∀ ψ, HasEquations h.height ψ.1 (s ψ)) :
    HasSize (h.rationalConstantsEmbedding (S.ext.emb (e.formulaMixtureVote u U (Sht.const _ n) (smoothModel L n)))) (∑ i, 6 * c * (s (e.label i) + e.kind (e.frame i))) 0 := by
  have const ⦃ι : Type⦄ [Finite ι] (X : (Sht (matrices L) n).Sub ι) := S.isOver.const X
  rw [← PartialFieldEmb.after_apply _ _ const, Formula.map_formulaMixtureVote b r]
  refine hasSize_coordInvariant_sum_for_vote b r (c := fun w ψ => 6 * c * (s ψ + w)) (fun X => h.neutral ⟨_, SitedFieldEmbedding.range_self _ X, rfl⟩) fun δ p w => ?_
  obtain ⟨T, k⟩ := h.exists_frames (T := id) w.2 (Eventually.mono (le fresh_frame) fun _ => And.left)
  replace base := base w.2 k
  choose ψ' F d div size using theta
  obtain ⟨i, f, size⟩ := (base.frame.and (eventually_all.2 fun i => base.size_K (Jets.disjoint_of_free free (d (e.label i))) (div _) (size _) p)).exists
  refine ⟨fun ψ => h.height.emb ((T i).K (ψ.1.about h.var.base)), ?_, size⟩
  obtain ⟨V, m, width, top, K⟩ := (Sht.isGeneric (matrices L) n).isModel w
  have whole : Whole S.var w (S.ext.frame V) := ⟨S.isOver.frames V m, (S.ext.width_eq m).trans width, by simp [S.ext.K_zero m, top]⟩
  obtain ⟨V', m', maps⟩ := h.exists_frame one_pos whole.mem
  have eq (ψ : smooth n) : h.hom.emb (S.ext.emb (smoothModel L n w ψ)) = V'.K (ψ.1.about h.var.base) := by
    have := ((h.takes_after S.pointed takes one_pos).maps whole.mem m' maps).K ψ
    rwa [h.after_apply, S.base, S.ext.K_about m, S.flow.emb_one (S.var.const_le (const _)), level_profile, show (1 : ℝ) • ψ.1 = ψ by ext; simp, K] at this
  simp only [PartialFieldEmb.after_apply, h.toWorld_eq_height_emb_hom_emb, eq]
  exact alike_map h.height.emb h.height.surjective (fun _ => m'.2 _) (fun _ => f.1.2 _)
    (((View.Takes.whole ⟨m', maps⟩ whole).alike ⟨f.1, f.2.1.trans (one_mul _).symm, f.2.2⟩).comp _)

open Theta Twisted in
theorem exists_farMean_rhoHt_le (σ : Test (Fin n) ℂ) : ∃ s, ∀ H : FarHeight (matrices L) n, (farMean n).Le (fun ξ => H.rhoHt 0 (realPartWave (tw ξ) σ)) s := by
  by_contra! bad
  choose H bad using fun j : ℕ => bad (2 ^ j * j)
  have z (j φ) : 0 ≤ (2 : ℝ)⁻¹ ^ j * (H j).rhoHt 0 φ := mul_nonneg (by positivity) ((H j).origin.rhoHt_nonneg φ)
  have geo := hasSum_geometric_of_lt_one (r := 2⁻¹) (by simp) (by norm_num)
  have sum (φ) := (geo.summable.mul_right _).of_nonneg_of_le (z · φ) fun j =>
    mul_le_mul_of_nonneg_left ((H j).origin.rhoHt_le φ φ.level_ne_zero dvd_rfl) (by positivity)
  obtain ⟨C, cheb⟩ : ∃ C, ∀ j, IsChebyshev C ((H j).rhoHt 0) := ⟨_, fun j => (H j).origin.isChebyshev⟩
  have mix : IsChebyshev (2 * C) fun φ => ∑' j, (2 : ℝ)⁻¹ ^ j * (H j).rhoHt 0 φ := ⟨by linarith [(cheb 0).1], fun s p φ M c a b l spread =>
    (hasSum_le (fun j => by
      simp only [mul_left_comm (p _), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((cheb j).2 s p φ a b l spread) (by positivity))
      (hasSum_sum fun a _ => (sum (φ a)).hasSum.mul_left (p a)) (geo.mul_right (C * M ^ (n + 1) * (∑ a ∈ s, p a * Test.decay (φ a) + c)))).trans_eq (by ring)⟩
  obtain ⟨γ, s, -, mean, -, le⟩ := exists_ffactor mix σ.level_ne_zero
  obtain ⟨j, large⟩ := exists_nat_ge (‖embed σ‖ * s)
  refine bad j ((((mean.mul (norm_nonneg _)).trans large).mul (by positivity)).mono (.of_forall fun ξ => ?_))
  rw [← inv_mul_le_iff₀ (by positivity), ← inv_pow, mul_comm _ (γ ξ)]
  exact ((sum _).le_tsum j fun i _ => z i _).trans (le ξ σ dvd_rfl)

open FarHeight Theta Twisted in
theorem exists_equations (m : Mirror (matrices L) n) (ψ : smooth n) : ∃ s, ∀ (H : FarHeight (matrices L) n) {A : Maass.Curve H.world (FarGroup n) (Fin n → 𝔸)}
    {x : (Sht.line (matrices L) n).Ext A} (O : Above A 0), x.emb = H.emb.comp m.emb → x.pt 0 = 0 → HasEquations (dual O.isGround) ψ.1 s := by
  obtain ⟨β, t⟩ := ψ
  obtain ⟨y, d⟩ := (Divisor.eventually_disjoint β β).exists
  obtain ⟨σ, c, mass, e⟩ : ∃ σ : Test (Fin n) ℝ, HasCompactSupport σ ∧ ∫ x, σ x = 0 ∧ (fun g => σ (shift.symm g)) = ⇑β - ⇑(β.about y) :=
    let χ : Test (Fin n) ℝ := ⟨_, t⟩
    have c : HasCompactSupport χ := β.hasCompactSupport.comp_homeomorph shift
    ⟨χ - Test.translate (shift.symm y) χ, c.sub (c.comp_homeomorph (.subRight (shift.symm y))),
      (integral_sub χ.integrable (Test.integrable _)).trans (sub_eq_zero.2 (integral_sub_right_eq_self χ _).symm),
      funext fun g => by rw [Pi.sub_apply, Divisor.about_group_apply, ← div_eq_mul_inv]; rfl⟩
  obtain ⟨s, mean⟩ := exists_farMean_rhoHt_le (L := L) (fieldInvFourier σ)
  refine ⟨s + 1, fun H A x O emb pt => ?_⟩
  obtain ⟨Θ, k⟩ := General.exists_isTheta (H := dual O.isGround) (s := s) (fun K k d ε => nearTheta_dual O.isGround O.base (H.hasCross m O emb pt) c mass k d)
    (f := fun y => H.rhoHt 0 (realPartWave (tw (invFun O.ext.pt y)) (fieldInvFourier σ))) (by simpa only [General.ofExt_le, leftInverse_invFun O.ext.injective _] using mean H)
    (.of_forall fun y => H.origin.size_rho _)
  exact ⟨_, Θ, d.symm, e ▸ k.divisor, fun δ => k.eventually_size (by simp)⟩

include b r

theorem vote_bounded_smooth_coordInvariant {s : Sight n (Sht (matrices L) n)} (far : s.IsFar) : Bdl (s.emb (e.formulaMixtureVote u U (Sht.const _ n) (smoothModel L n))) := by
  obtain ⟨S⟩ : Nonempty (Stage (matrices L) n) := inferInstance
  obtain ⟨l, le, _, base⟩ := S.exists_base
  obtain ⟨h, rfl⟩ := S.exists_lens far
  obtain ⟨c, base⟩ := base h
  choose ψ' s d theta using fun ψ : smooth n => h.thetas.smooth ψ.2
  have one (ψ : Profile (FarGroup n)) : (1 : ℝ) • ψ = ψ := by ext; simp
  exact (hasSize_zero.1 (hasSize_smooth_coordInvariant_for_vote b r h.toView h.takes h.free le base (s := s) fun ψ =>
    ⟨ψ' ψ, (theta ψ 1 one_pos).imp fun _ k => ⟨d ψ, by simpa only [one, one_mul] using k⟩⟩)).1

theorem exists_size_second : ∃ s, ∀ H : FarHeight (matrices L) n, HasSize (H.emb (e.formulaMixtureVote u U (Sht.const _ n) (smoothModel L n))) s 0 :=
  (exists_size_hodgeMetricFramesVote b r (fun (_ : Unit) w ψ => ((ψ.1.about 0).divisorProfile, w.1)) fun _ ψ => let ⟨c, h⟩ := (ψ.1.about (0 : Fin n → 𝔸)).exists_apply_le
    ⟨_, c, (ψ.1.about 0).divisorProfile.hasCompactSupport, fun _ => ⟨subset_tsupport _, h⟩⟩).imp fun _ h H => h H ()

theorem exists_size_first (m : Mirror (matrices L) n) :
    ∃ s, ∀ H : FarHeight (matrices L) n, HasSize (H.emb (m (e.formulaMixtureVote u U (Sht.const _ n) (smoothModel L n)))) s 0 := by
  obtain ⟨S⟩ : Nonempty (Stage (matrices L) n) := inferInstance
  obtain ⟨f, u', U', R', b', r', moves⟩ := (Sht.isGeneric (matrices L) n).vote_exists_coordInvariant_not_tendsto
  obtain ⟨E, bdl, t⟩ := m.exists_function S.ext S.var S.isOver.const_eq.ge S.isOver.frames b' r'
  have ne : ¬S.var.const E := fun c => by
    obtain ⟨Y, rfl⟩ := S.onto c
    refine moves (m Y) (Stage.untwist <| tendsto_iff_dist_tendsto_zero.2 (t.congr fun ξ => ?_))
    rw [S.var.val_const _ c, Emb.dist_eq, ← m.emb.dist_eq, dist_comm, m.apply_symm_apply]
  obtain ⟨κ, size⟩ := exists_size_hodgeMetricFramesVote b' r' (fun ξ w E => ((E.divisorAtFrequency ξ).divisorProfile, w.1)) fun _ E => let ⟨c, h⟩ := E.exists_apply_le
    ⟨_, c, E.hasCompactSupport_points.isCompact.image continuous_fst, fun ξ => ⟨fun u n => ⟨(u, _), subset_tsupport _ n, rfl⟩, fun _ => h _⟩⟩
  choose s theta using exists_equations m
  refine ⟨∑ i, 6 * (10000 * (1 + κ / S.var.ht E)) * (s (e.label i) + e.kind (e.frame i)), fun H => ?_⟩
  obtain ⟨O⟩ := nonempty_above ((Sht.line (matrices L) n).map (H.emb.comp m.emb)).full (Curve.isFull_full _) 0
  let x := (Curve.Ext.ofFull _).comp (.ofMap (Sht.line (matrices L) n) (H.emb.comp m.emb))
  have emb : x.emb = H.emb.comp m.emb := rfl
  obtain ⟨l, le, _, base⟩ := exists_base (𝓗 := {S.first H m O emb fun _ => rfl}) S.full (fun _ a => S.field_le_first H m O emb (fun _ => rfl) a) bdl ne
  have := hasSize_smooth_coordInvariant_for_vote b r (S.first H m O emb fun _ => rfl) (S.takes_hom x O rfl) (O.free (Translates.smul_injective 0)) le
    (base _ rfl κ (S.tame_of_values H m O emb _ bdl (fun ξ => by rw [m.apply_symm_apply]; exact size H ((twist n).1.mulVec ξ)) t)) fun ψ => theta ψ H O emb rfl
  rwa [S.view_toWorld_ext_emb] at this

end Base

theorem Base.lipschitz_smooth (ψ : smooth n) : (ψ.1.about 0).divisorProfile.Lipschitz := by
  let χ : Test (Fin n) ℝ := ⟨_, ψ.2⟩
  refine ⟨χ.level, χ.level_ne_zero, χ.seminorm 1, fun u v m => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := χ.slice (𝔸.finite u)) (C := χ.seminorm 1) (fun _ _ => SchwartzMap.differentiableAt _)
    (fun x _ => le_trans (by rw [norm_iteratedFDeriv_one]; exact le_mul_of_one_le_left (norm_nonneg _) (by simp))
      ((Schwartz.le_size _ le_rfl x).trans (χ.size_le_seminorm 1 (𝔸.finite u)))) (x := real v) (y := real u) trivial trivial
  rw [Test.slice_apply, Test.slice_apply, vec_real_finite, χ.hasLevel.periodic (x := vec _ _) (y := v) (by simp) (by simpa using m)] at this
  simp only [Divisor.divisorProfile_apply, about_shift, sub_zero, map_sub]
  exact this

theorem Sht.vote_dense_bounded_height_coordInvariant (X : (Sht (matrices L) n).Sub ι) (p : 0 < ε) : ∃ (e : FarFormula L n ι) (u S R : _), IsUniformDisjointLabel u S R ∧ On S e.rel ∧
    (∀ s, (e.label s).1.Lipschitz) ∧ letI A := e.formulaMixtureVote u S (Sht.const _ n) (Sht.model (matrices L) n)
    dist A X < ε ∧ (∀ s : FarHeightComposite L n, Bdl (s.emb A)) ∧ ∀ (H : FarHeight (matrices L) n) (μ : Mirror (matrices L) n), Tendsto H.excess H.𝒰 atTop →
      ∃ b, ∀ R > 0, ht (H.emb (Sht.act _ (Lower.widen n R) A)) ≤ R ^ n * b ∧ ht (H.emb (μ (Sht.act _ (Lower.widen n R) A))) ≤ b := by
  obtain ⟨e, u, U, R, b, r, d⟩ := Base.vote_exists_smooth_coordInvariant_dist_lt X p
  refine ⟨e.relabel id fun w ψ => ((ψ.1.about 0).divisorProfile, w.1), u, U, R, b, r, fun _ => Base.lipschitz_smooth _, ?_⟩
  rw [Formula.vote_mixture_relabel, show (fun w (ψ : smooth n) => model (matrices L) n (id w) ((ψ.1.about 0).divisorProfile, w.1)) = Base.smoothModel L n from rfl]
  refine ⟨d, fun s => Base.vote_bounded_smooth_coordInvariant b r s.isFar, fun H μ line => ?_⟩
  obtain ⟨s, second⟩ := Base.exists_size_second b r
  obtain ⟨t, first⟩ := Base.exists_size_first b r μ
  generalize e.formulaMixtureVote u U (Sht.const _ n) (Base.smoothModel L n) = A at first second
  refine ⟨max s t, fun R p => ⟨(hasSize_zero.1 (FarHeight.hasSize_widen line p ((second _).mono (le_max_left ..) le_rfl))).2, le_max_of_le_right ?_⟩⟩
  have q := inv_pos.2 p
  have := FarHeight.hasSize_widen line q (first _)
  rw [μ.act_apply _ (Lower.widen n _).2, μ.map_flow, Lower.inverseTransposeOverField_widen q, Lower.absDet_widen q, inv_inv] at this
  exact (hasSize_zero.1 ((H.hasSize_flow _ (R⁻¹ ^ n).log).1 (by rwa [Real.exp_log (pow_pos q n)]))).2

end Grand
