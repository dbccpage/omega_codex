import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.ShortTorsion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SectionCone

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Slicing FormsAsCovers.Language Real Finset Transport ZeroObject Robustness.Ranks GenericFibreTheory.Rational
open Transport.Frame hiding turns_of_rk
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Rate (Moves)
open FormsAsCovers.Rate.Fast (abs_proj mass_le_two_mul)
open Language.Thick (coh len_coh)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Rate.Roof (toRows isIso_toRows serreQuotientRank serreQuotientRank_map serreQuotientRank_comp_mono serreQuotientRank_epi_comp)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {g h v : G} {α β δ C : ℝ} {X Y : 𝔸.Mod R} {z : Fin (r + 1) → ℂ}

theorem rank_of_models {f : X ⟶ Y} {K L} {u : K ⟶ L} {i : X.obj ≅ (𝔸.Q R).obj K} {j : Y.obj ≅ (𝔸.Q R).obj L} (e : f.hom ≫ j.hom = i.hom ≫ (𝔸.Q R).map u) {a b}
    (k : 𝔸.Saturated K a) (l : 𝔸.Saturated L b) (s) : .ofReal (rank ((cohMap f).app a ≫ (coh 0 Y).act a b s)) = erank (ShortComplex.homologyMap
      ((GrMod.eval 𝒜 (ModuleCat.{0} R) a).mapShortComplex.map ((HomologicalComplex.shortComplexFunctor _ _ 0).map u) ≫ (L.sc 0).mapNatTrans (Thick.actNat 𝒜 R a b s))) := by
  trans erank ((HomologicalComplex.homologyMap u 0).app a ≫ (L.homology 0).act a b s)
  · have := isIso_toRows k 0; have := isIso_toRows l 0
    have move {K L K' L' : GrMod 𝒜 (Serre.Quot (BigLength.null R))} {u : K ⟶ L} {v : K' ⟶ L'} {i j} (e : u ≫ j = i ≫ v) (_ : IsIso (i.app a)) (_ : IsIso (j.app b)) :
        serreQuotientRank (u.app a ≫ L.act _ b s) = serreQuotientRank (v.app a ≫ L'.act _ b s) := by
      rw [← serreQuotientRank_comp_mono _ (j.app _), Category.assoc, j.comm, ← Category.assoc, ← GrMod.comp_app, e, GrMod.comp_app, Category.assoc, serreQuotientRank_epi_comp]
    rw [Rate.Roof.ofReal_rank, ← serreQuotientRank_map, Functor.map_comp]
    exact (move ((Rate.Roof.Rows 𝔸 R 0).map_commSq ⟨e⟩).w ((Rate.Roof.Row 𝔸 R _ 0).map_isIso i.hom) ((Rate.Roof.Row 𝔸 R _ 0).map_isIso j.hom)).trans
      (move ((toRows 𝔸 R 0).naturality u) ‹_› ‹_›).symm
  have x := ShortComplex.mapHomologyIso_inv_naturality ((HomologicalComplex.shortComplexFunctor _ _ 0).map u) (GrMod.eval 𝒜 (ModuleCat.{0} R) a)
  refine (congrArg erank ((_ ≫= NatTrans.app_homology (Thick.actNat 𝒜 R a b s) (L.sc 0)).trans ((reassoc_of% x) _))).trans ?_
  rw [imageLength_epi_comp, ← Category.assoc, imageLength_comp_mono, ShortComplex.homologyMap_comp]

variable (M : Moves 𝒜 .univ)

theorem rank_mul_act (f : X ⟶ Y) (g s) {a b y} (mem : y ∈ 𝒜 (b - a)) : rank ((cohMap ((M.on 0).map f ≫ M.mul g s Y)).app a ≫ (coh 0 ((M.on g).obj Y)).act a b y) =
    rank ((cohMap f).app a ≫ (coh 0 Y).act a (b + g) (M.map y * s)) := by
  suffices _ = rank ((cohMap f).app (a + 0) ≫ (coh 0 Y).act (a + 0) (b + g) (M.map y * s)) by rwa [add_zero] at this
  obtain ⟨⟨K, k, ⟨i⟩⟩, _, -, ⟨j⟩⟩ := And.intro X.obj.exists_saturated Y.obj.exists_saturated
  obtain ⟨L, u, l, j, e⟩ : ∃ (L : _) (u : K ⟶ L) (_ : ∀ a, 𝔸.Saturated L a) (j : Y.obj ≅ _), f.hom ≫ j.hom = i.hom ≫ (𝔸.Q R).map u :=
    let ⟨L, u, v, _, e, l⟩ := exists_left_fraction (i.inv ≫ f.hom ≫ j.hom); ⟨L, u, l, j ≪≫ asIso ((𝔸.Q R).map v), by rw [← e]; simp⟩
  have sat {K} (k : ∀ a, 𝔸.Saturated K a) b a : 𝔸.Saturated (((M.res 𝔸 R b).mapHomologicalComplex _).obj K) a :=
    ((M.hom 𝔸).saturated_res_iff (K := (twistComplex 𝒜 R b).obj K)).2 (saturated_twist.2 (k _))
  let m b := model 𝔸 𝔸 (M.res 𝔸 R b)
  let τ := (M.act 𝔸 R g s).mapHomologicalComplex (.up ℤ)
  have e₁ : (derive 𝔸 𝔸 (M.res 𝔸 R 0)).map f.hom ≫ ((m 0).on j).hom = ((m 0).on i).hom ≫ (𝔸.Q R).map (((M.res 𝔸 R 0).mapHomologicalComplex _).map u) := by
    simp only [Model.on, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, e, Functor.map_comp_assoc]; exact _ ≫= (m 0).iso.hom.naturality u
  have e₂ : (M.mul g s Y).hom ≫ ((m g).on j).hom = ((m 0).on j).hom ≫ (𝔸.Q R).map (τ.app L) := (m 0).strict (m g) τ j
  rw [← ENNReal.ofReal_eq_ofReal_iff (rank_nonneg _) (rank_nonneg _), rank_of_models e (k _) (l _)]
  refine (rank_of_models (f := (M.on 0).map f ≫ M.mul g s Y) (u := ((M.res 𝔸 R 0).mapHomologicalComplex _).map u ≫ τ.app L) (i := (m 0).on i) (j := (m g).on j)
    ((CommSq.horiz_comp ⟨e₁⟩ ⟨e₂⟩).w.trans (_ ≫= (Functor.map_comp ..).symm)) (sat k 0 a) (sat l g b) y).trans (congrArg (fun f => erank (ShortComplex.homologyMap f)) ?_)
  have key n : ((u.f n).app (a + 0) ≫ (L.X n).act (a + 0) (a + g) s) ≫ ((M.res 𝔸 R g).obj (L.X n)).act a b y = (u.f n).app (a + 0) ≫ (L.X n).act _ (b + g) (M.map y * s) := by
    rw [M.res_act _ _ mem, Category.assoc, (L.X n).act_comp' (by simpa using M.mem mem)]
  exact ShortComplex.hom_ext _ _ (key _) (key _) (key _)

theorem size_cone_mul (h g s) (X : 𝔸.Mod R) : size h (cone (M.mul g s X)) = loss h g s.1 X := by
  rw [size_eq_sum, loss_eq_sum]
  refine sum_congr rfl fun n _ => (hasSum_row ..).unique ((hasSum_row _ 0).congr_fun fun j => ?_)
  rw [len_coh, len_coh, M.homologyLength_cone_eq_coker_add_ker, Thick.homologyLength_cone_eq_sub_hrank, Thick.hrank_mul, Thick.hrank_mul, Thick.hl_down_obj_eq, Thick.hl_down_obj_eq, zero_smul, zero_add, zero_add,
    len_kernel, len_cokernel, ← len_coh, ← len_coh]; rfl

theorem loss_conj {θ θ'} (p : θ ∈ 𝒜 0) (q : θ' ∈ 𝒜 0) (e : θ * θ' = 1) (e' : θ' * θ = 1) (s) (X : 𝔸.Mod R) : loss h g (θ * s * θ') X = loss h g s X :=
  sum_congr rfl fun n _ => tsum_congr fun j => by
    generalize coh j X = N; generalize n • h = a
    have iso {θ θ'} (p : θ ∈ 𝒜 0) (e : θ * θ' = 1) (q : θ' ∈ 𝒜 0) (e' : θ' * θ = 1) a : IsIso (N.act a a θ) :=
      ⟨N.act a a θ', by rw [N.act_comp (by simpa), e', N.act_one], by rw [N.act_comp (by simpa), e, N.act_one]⟩
    have := iso p e q e' (a + g); have := iso q e' p e a
    simp only [isoError, len_kernel, len_cokernel]
    rw [← N.act_comp (b := a) (by simpa), ← N.act_comp' (b := a + g) (by simpa using p), rank_epi_comp, rank_comp_mono]

variable [Module ℝ G] {A : Rich 𝔸}

theorem proj_le_of_row [Algebra ℚ R] {a b N o : ℕ} (w : IsWindow A h a b N C (σ.comap (tw 𝔸 R (o • h)))) {I Z : 𝔸.Mod R} (j : I ⟶ Z) (i : σ.Between (-(1 / 4)) (1 / 4) I)
    (z : σ.Between (-(1 / 4)) (1 / 4) Z) (reg : ∀ n ∈ Icc 1 N, irreg Z (n • h + -(o • h)) = 0) :
    σ.proj (-(1 / 10)) Z ≤ σ.proj (-(1 / 10)) I + C * (len ((coh 0 Z).obj (a • h + -(o • h))) - rank ((cohMap j).app (a • h + -(o • h)))) := by
  have := pi_gt_three
  have back (E : 𝔸.Mod R) : (tw 𝔸 R (o • h)).obj ((tw 𝔸 R (-(o • h))).obj E) ≅ E := twAdd (neg_add_cancel _) E ≪≫ twZero rfl E
  have t := tri_cone ((tw 𝔸 R (-(o • h))).map j)
  have e := Robustness.Ranks.len_tri t (a • h)
  rw [Robustness.Ranks.rank_tw, show len ((coh 0 ((tw 𝔸 R (-(o • h))).obj Z)).obj (a • h)) = len ((coh 0 Z).obj (a • h + -(o • h))) by simp [len_coh]] at e
  have key := ((σ.comap (tw 𝔸 R (o • h))).rk_le₂ t.isExt _).trans (add_le_add le_rfl (w.rk_le (toCone _) (show σ.above _ _ from (z.of_iso (back Z).symm).above.mono)
    (((show (σ.comap (tw 𝔸 R (o • h))).below (1 / 4) ((tw 𝔸 R (-(o • h))).obj I) from (i.of_iso (back I).symm).below).shift 1).of_iso t.coneIso'.symm)
    (fun n m => (irreg_tw.trans (reg n m)).trans_le (rank_nonneg _)) le_rfl))
  rw [rk_comap, rk_comap, σ.rk_iso (back _), σ.rk_iso (back _), σ.rk_eq_proj z.mono, σ.rk_eq_proj i.mono] at key
  rwa [e, add_sub_cancel_left]

variable (f : IsSharp A h C z σ)
include f

theorem exists_kernel (pos : 0 < δ) (d : Dom A (δ • h) g) (small : C * δ ≤ 1 / 100) (s) (b : σ.Between α β X) (lo : α ∈ Set.Icc (-(1 / 5)) 0) (hi : β ∈ Set.Icc 0 (1 / 5)) :
    ∃ (N I : _) (e : _ ⟶ I) (i : I ⟶ _), e ≫ i = M.mul g s X ∧ IsExt N ((M.on 0).obj X) I ∧ σ.Between (α - C * δ) (1 / 2) N ∧
      σ.Between (α - 2 * (C * δ)) (β + 2 * (C * δ)) I ∧ loss h g s.1 X ≤ C * (34 * σ.proj (-(1 / 10)) N + 16 * (C * Frame.slope r * (δ * size h X))) := by
  have C1 := f.one_le; have := pi_gt_three; have := pi_lt_four; obtain ⟨⟨_, _⟩, _, _⟩ := And.intro lo hi
  have p : 0 < C * δ := by positivity
  have U := Long.turns_of_rk p (by linarith) (f.rk_on M)
  have src := U.between b
  have tgt := (U.between ((f.turns pos.le d).between b)).of_iso (M.onTw g X)
  obtain ⟨F, k, t, same⟩ : ∃ (F : _) (k : F ⟶ _), IsTri k (M.mul g s X) ∧ σ.mass (cone (M.mul g s X)) = σ.mass F :=
    let ⟨_, t⟩ := tri_cone (M.mul g s X); ⟨_, _, ⟨_, Pretriangulated.inv_rot_of_distTriang _ t⟩, (σ.mass_shift ..).symm⟩
  have c := σ.cuts (1 / 2) F
  obtain ⟨j, _, cut⟩ := c.isExt
  obtain ⟨i, e⟩ := (tri_cone (j ≫ k)).desc (M.mul g s X) (by rw [Category.assoc, t.zero, comp_zero])
  have u := ((ext_comp (rfl : j ≫ k = _)).iso₁ cut.coneIso).iso₃ t.coneIso
  have low : σ.above (α - 2 * (C * δ)) (cone (j ≫ k)) := u.above₂ c.above.mono tgt.above.mono
  have ker : σ.Between (α - C * δ) (1 / 2) (σ.lo (1 / 2) F) := ⟨(ext_cone (j ≫ k)).above₁ src.above low.mono, c.below⟩
  refine ⟨_, _, _, i, e, ext_cone _, ker, ⟨low, (ext_cone _).below₃ c.below.mono src.below.mono⟩, ?_⟩
  have top : σ.below (π + 1 / 4) F := t.isExt.below₁ src.below.mono tgt.below.mono
  have sector := σ.mass_mul_cos_le (θ := π / 2 + 3 / 8) (w := π / 2 - 1 / 8) (top.between_hi (1 / 2)).mono (by angles)
  have sine : 1 / 16 ≤ sin (1 / 8) := (mul_le_sin (by norm_num) (by angles)).trans' (by field_simp; linarith)
  have add := σ.proj_additive (π / 2 + 3 / 8)
  have slow := abs_le.1 (abs_tw_le f.ample add (by positivity) (fun X => (abs_proj ..).trans (f.mass_le X)) pos.le (by nlinarith) d X)
  have sum := add t.isExt
  simp only [f.proj_on, add.iso (twZero rfl _)] at sum
  rw [cos_pi_div_two_sub] at sector
  grw [← size_cone_mul, f.le_mass]
  gcongr
  linarith [σ.mass_cuts c, add c.isExt, abs_le.1 (abs_proj σ (π / 2 + 3 / 8) (σ.lo (1 / 2) F)), mul_le_mul_of_nonneg_left sine (σ.mass_nonneg (σ.hi (1 / 2) F)),
    mass_le_two_mul (θ := -(1 / 10)) ker.mono]

omit f in
irreducible_def greedyCostConstant (r : ℕ) (C : ℝ) : ℝ := C * (68 * C + 32 * C ^ 3 * Frame.slope r)

variable {U : Submonoid B} (units : ∀ θ ∈ 𝒜 0, ∀ θ' ∈ 𝒜 0, θ * θ' = 1 → θ' * θ = 1 → θ ∈ U) (keeps : ∀ s ∈ U, M.map s ∈ U)
include units keeps

set_option maxHeartbeats 800000 in
theorem exists_greedy (pos : 0 < δ) (d : Dom A (δ • h) v) (small : C * δ ≤ 1 / 100) (b : σ.Between (-(1 / 10)) (1 / 10) X) {m η : ℝ} (m0 : 0 < m) (le : size h X ≤ m)
    (η0 : 0 < η) (a : G) : ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ (n : ℕ) (N I Z : _) (j : I ⟶ Z), IsExt N ((M.on 0).obj^[n] X) I ∧ σ.Between (-(1 / 4)) (51 / 100) N ∧
      σ.Between (-(1 / 5)) (1 / 5) I ∧ Nonempty ((tw 𝔸 R (t • v)).obj ((M.on 0).obj^[n] X) ≅ Z) ∧
      (∃ u ∈ U, u ∈ 𝒜 (t • v) ∧ rank ((coh 0 X).act a (a + t • v) u) ≤ rank ((cohMap j).app a)) ∧
      ∀ x ∈ Set.Icc η 2⁻¹, ∀ s ∈ U, s ∈ 𝒜 (x • v) → loss h (x • v) s I ≤ greedyCostConstant r C * (x * m) := by
  have C1 := f.one_le; have := pi_gt_three; have := slope_pos r
  have p : 0 < C * δ := by positivity
  by_contra! bad
  suffices ∀ n : ℕ, ∃ t ∈ Set.Icc (n * η) 2⁻¹, ∃ (N I Z : _) (q : (M.on 0).obj^[n] X ⟶ I) (j : I ⟶ Z), IsExt N ((M.on 0).obj^[n] X) I ∧
      σ.Between (-(1 / 5) - t * (C * δ)) (1 / 2 + t * (C * δ)) N ∧ σ.Between (-(1 / 10) - 2 * (t * (C * δ))) (1 / 10 + 2 * (t * (C * δ))) I ∧
      Nonempty ((tw 𝔸 R (t • v)).obj ((M.on 0).obj^[n] X) ≅ Z) ∧ σ.proj (-(1 / 10)) I + t * (2 * C * m) ≤ C * m ∧ ∀ b, ∀ y ∈ U, y ∈ 𝒜 (b - a) →
        ∃ u ∈ U, u ∈ 𝒜 (b - a + t • v) ∧ rank ((coh 0 X).act a (b + t • v) u) ≤ rank ((cohMap (q ≫ j)).app a ≫ (coh 0 Z).act a b y) by
    obtain ⟨n, l⟩ := exists_lt_nsmul η0 2⁻¹
    obtain ⟨t, i, -⟩ := this n
    exact l.not_ge ((nsmul_eq_mul ..).trans_le (i.1.trans i.2))
  intro n
  induction n with
  | zero => exact ⟨0, by simp, 0, X, X, 𝟙 X, 𝟙 X, .zero_id (isZero_zero _) X, ⟨.zero (isZero_zero _), .zero (isZero_zero _)⟩, by simpa using b, ⟨twZero (zero_smul ..) X⟩,
      by grw [le_of_abs_le (abs_proj σ _ X), f.mass_le X, le]; simp, fun b y i m => ⟨y, i, by simpa using m, by rw [zero_smul, add_zero]; simp⟩⟩
  | succ n ih =>
  obtain ⟨t, ⟨large, half⟩, N, I, Z, q, j, ext, ker, narrow, ⟨iso⟩, charge, inv⟩ := ih
  have t0 : 0 ≤ t := large.trans' (by positivity)
  obtain ⟨_, _⟩ : 0 ≤ t * (C * δ) ∧ t * (C * δ) ≤ 1 / 200 := ⟨by positivity, by grw [half, small]; norm_num⟩
  obtain ⟨x, ⟨floor, top⟩, s, unit, mem, big⟩ := bad t ⟨t0, by linarith⟩ n N I Z j ext ker.mono narrow.mono ⟨iso⟩ ((inv a 1 U.one_mem (by simp [SetLike.one_mem_graded])).imp
    fun u k => ⟨k.1, by simpa using k.2.1, by grw [k.2.2, rank_comp_le_left, cohMap_comp, GrMod.comp_app, rank_comp_le_right]⟩)
  have x0 := η0.trans_le floor
  obtain ⟨_, less⟩ : 0 < C * (x * δ) ∧ C * (x * δ) ≤ 1 / 200 := ⟨by positivity, by grw [mul_left_comm, top, small]; norm_num⟩
  obtain ⟨θ, m₁, θ', m₂, e₁, e₂, comm⟩ := M.fresh trivial mem
  obtain ⟨N', I', e, i, eq, ext', ker', narrow', loss⟩ := exists_kernel M f (g := x • v) (mul_pos x0 pos) (d.smul x0.le).congr (by linarith) ⟨_, comm⟩ narrow
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  obtain ⟨T, inner, outer⟩ := (ext.map (M.on 0)).assoc' ext'
  have old := (Long.turns_of_rk ‹0 < C * (x * δ)› (by linarith) (f.rk_on M)).between ker
  have sum := σ.proj_additive (-(1 / 10)) ext'
  rw [f.proj_on, (σ.proj_additive _).iso (twZero rfl _)] at sum
  have drop : x * (2 * C * m) ≤ σ.proj (-(1 / 10)) N' := by
    contrapose! big
    grw [← loss_conj m₁ m₂ e₁ e₂, loss, big, f.le_mass I, mass_le_two_mul (θ := -(1 / 10)) narrow.mono, (le_add_of_nonneg_right (by positivity)).trans charge, greedyCostConstant_def,
      show δ ≤ 1 by nlinarith only [small, C1, pos]]
    exact le_of_eq (by ring)
  have rest := (σ.mass_nonneg _).trans (mass_le_two_mul (θ := -(1 / 10)) narrow'.mono)
  rw [Function.iterate_succ_apply']
  refine ⟨t + x, ⟨by push_cast; linarith, le_of_mul_le_mul_right (a := 2 * C * m) (by linarith) (by positivity)⟩, T, I', _, (M.on 0).map q ≫ e, i ≫ (M.on (x • v)).map j, outer,
    ⟨inner.above₂ old.above.mono ker'.above.mono, inner.below₂ old.below.mono ker'.below.mono⟩, narrow'.mono,
    ⟨((M.commutes_on 0).tw _ _).some ≪≫ (M.on 0).mapIso ((twAdd (add_smul t x v).symm _).symm ≪≫ (tw 𝔸 R (x • v)).mapIso iso) ≪≫ M.onTw _ _⟩, by linarith, fun b y u k => ?_⟩
  obtain ⟨w, u, k', le⟩ := inv (b + x • v) _ (mul_mem (keeps y u) (mul_mem (mul_mem (units _ m₁ _ m₂ e₁ e₂) unit) (units _ m₂ _ m₁ e₂ e₁)))
    (by convert SetLike.mul_mem_graded (M.mem k) (SetLike.mul_mem_graded (SetLike.mul_mem_graded m₁ mem) m₂) using 2; abel)
  refine ⟨w, u, by convert k' using 2; module, ?_⟩
  rwa [Category.assoc, reassoc_of% eq, ← M.mul_comm, ← Functor.map_comp_assoc, rank_mul_act M _ _ _ k, show b + (t + x) • v = b + x • v + t • v by module]

end FormsAsCovers.Summit.Far.Fine
