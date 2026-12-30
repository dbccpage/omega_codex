import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.DefectStability
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.LowerContinuousPart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.PolytopeVolumeRatio
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open Products.Rough (HasLengths ex dm)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

structure IsRough (p : Deg H) (K θ s η : ℝ) (M : Y.Mod H) (χ : Deg H → ℝ) : Prop where
  plain : IsPlain M
  thick : Summit.Model.Over.AreUniformlyThick tripleUltrafilter.1 fun _ => M
  steady : ∃ u, Cvx (u - p) ∧ Cvx ((3 : ℝ) • p - u) ∧ IsSteady M (-u)
  size ⦃a : Deg H⦄ : In K p a → dim M a ≤ s
  thin ⦃a : Deg H⦄ : In K p a → Kernels M a (θ • p) η ∧ dim M (a + θ • p) ≤ dim M a + η
  worth : IsNearThickComplex₂ p K η M χ
  isFirmModule : IsFirm p K M

theorem in_of {p a : Deg H} {x K : ℝ} (cp : Cvx p) (l : |x| ≤ K) (e : x • p = a := by module) : In K p a :=
  e ▸ ⟨(cp.smul (x := K + x) (by linarith [neg_le_of_abs_le l])).congr, (cp.smul (sub_nonneg.2 (le_of_abs_le l))).congr⟩

theorem act_eq_zero {M : Y.Mod H} (f : FormsAsCovers.Rate.Fast.HasRows M) {a g : Deg H} (h : Summit.Model.reach M a (a + g) 1 = 0) : (sp f).act a (a + g) (Y.all.of g 1) = 0 :=
  rank_eq_zero_iff.1 ((rank_act f rfl 1).trans h)

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_covered [NeZero d] (J : ℕ) : ∃ K ≥ (J + 3 : ℝ), ∃ C ≥ (1 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {p t b θ s η χ r} (pos : 0 < r),
    X.IsBig H → IsFull X p t b → θ ∈ Set.Ioc 0 1 → 0 < η → s * s / θ ^ d ≤ r * X.vol p * η → IsRough p K θ s η M χ →
      ∃ (L : Flat fun _ => M) (u cu : _) (ψ : ((Summit.Free.sheaf Y pos H).twist u cu).M ⟶ spread L.mod) (χ' : _) (worth : IsNearThickComplex₂ p J (C * η) (spread L.mod) χ'),
        Cvx ((3 : ℝ) • p - u) ∧ |t χ' - t χ| ≤ b * (C * η) ∧ ∀ (am : IsAmple (Y.flat.all.rich H) p), ∀ n ∈ Finset.Icc 1 J,
          Ranks.koszulHomologyLength₃ am.axes (sp worth.1) (n • p) ≤ C * η ∧ dim (spread L.mod) (n • p) ≤ dm (ψ.app (n • p)).hom.range + C * η := by
  obtain ⟨w, C, C1, flat⟩ := exists_flat d ((2 * d + 3) * (J + 3))
  obtain ⟨K, first, second⟩ := exists_ge_ge w (J + 3)
  have d0 := d.cast_nonneg (α := ℝ); have J0 := J.cast_nonneg (α := ℝ)
  obtain ⟨B, more, large⟩ := exists_ge_ge C ((d + 1) * 3 + 3 * 2 ^ (d + 1) * (d + 2) * C)
  refine ⟨K, second, B, C1.trans more, fun {P _ X Y H M p t b θ s η χ r} pos big full ⟨θ0, θ1⟩ η0 many h => ?_⟩
  have am : IsAmple (Y.flat.all.rich H) p := full.ample
  have cp : Cvx p := am.nef
  have b0 := full.pos
  obtain ⟨⟨L⟩, u, low, high, steady⟩ := And.intro (Summit.Model.Over.nonempty_flat big (fun a => (ENNReal.exists_nat_gt (h.worth.1 a)).imp fun _ l _ => l.le) h.thick) h.steady
  obtain ⟨χ', worth, same⟩ := flat L full η0.le (h.worth.mono cp first le_rfl) fun ε z => (h.isFirmModule ε z).mono fun _ h c k => h c (In.mono k cp first)
  have cu : Cvx u := (low.add cp).congr
  have iu : In 3 p (-u) := (In.of cu high).neg
  have iv : In 3 p (-u + θ • p) := ⟨(high.add (cp.smul θ0.le)).congr, (cu.add (cp.smul (x := 3 - θ) (by linarith))).congr⟩
  have sub {a} (k : In 3 p a) : In K p a := k.mono cp (by linarith)
  obtain ⟨ψ, onto⟩ := exists_cover L big full.ample cu pos θ0 steady (h.thin (sub iu)).1 ⟨h.size (sub iu), h.size (sub iv)⟩ (h.thin (sub iu)).2 many
  have flaw {c g} (k : IsAmple (Y.flat.all.rich H) g) (x : In ((d + 1) * (J + 3)) p c) (y : In (J + 3) p g) : Ranks.koszulHomologyLength₃ k.axes (sp worth.1) c ≤ 3 * 2 ^ (d + 1) * (d + 2) * (C * η) :=
    worth.2.choose_spec.1.koszulDefect_le_of_isNear k.axes fun j l => show In _ p (c + j • g) from
      ((x.add (y.smul j.cast_nonneg)).mono cp (K' := (2 * d + 3) * (J + 3)) (by rify at l; nlinarith only [l, J0])).congr
  refine ⟨L, u, cu, ψ, χ', worth.mono cp (by nlinarith only [d0, J0]) (by gcongr), high, same.trans (by gcongr), fun _ n m => ?_⟩
  rw [Finset.mem_Icc] at m; rify at m
  have row : In J p (n • p) := in_of (x := n) cp (by rw [Nat.abs_cast]; exact m.2)
  have step : In (J + 3) p (n • p - (-u + θ • p)) := (row.add iv.neg).congr
  replace large := mul_le_mul_of_nonneg_right large η0.le
  refine ⟨(flaw am (row.mono cp (by nlinarith only [d0, J0])) (in_of (x := 1) cp (by rw [abs_one]; linarith))).trans (by nlinarith only [large, d0, η0]), ?_⟩
  have := len_le_rank_add_of_ample (spMap (Summit.Model.Over.Sheaf.finite _) worth.1 ψ) (x := 3 * η) (a := -u + θ • p) (u := n • p)
    (Covers.ample_of am one_pos (low.add (cp.smul (x := n - θ) (by linarith))).congr Y.flat) (by rwa [len_eq_dim_of_hasRows, rank_spMap])
    (flaw _ ((iv.add (step.smul d0).neg).mono cp (K' := (d + 1) * (J + 3)) (by linarith)).congr step)
  rw [len_eq_dim_of_hasRows, rank_spMap] at this
  exact this.trans (add_le_add le_rfl (by linarith only [large]))

theorem vol_le_of_pseudo {A B} (h : X.Pseudo (B - A)) (a : IsConvex A) (b : IsConvex B) : X.vol A ≤ X.vol B :=
  ge_of_tendsto (X.tendsto_vol X.isConvex_first b) <| eventually_mem_nhdsWithin.mono fun t (p : 0 < t) =>
    Model.Effective.vol_le ((h one_pos (X.isBig_first.smul p)).mono (le_of_eq (by module))) a (Divisors.add_mem (Divisors.smul_mem p.le X.isConvex_first) b)

theorem loss_free [NeZero d] {p u c w : Deg H} {r k x : ℝ} (pos : 0 < r) (cu : IsConvex u.1) (cp : Cvx p) (cc : Cvx c) (cw : Cvx w) (w0 : 0 ≤ w.1) (le : Cvx (k • p - (c + u)))
    (m : x ∈ Set.Icc 0 k) (tiny : X.Pseudo (x • p.1 - w.1)) :
    Summit.Model.Over.loss ((Summit.Free.sheaf Y pos H).twist u cu).M c (c + w) 1 ≤ r * X.vol p * (2 * k + 1) ^ d * x := by
  let Γ := Summit.Free.sheaf Y pos H
  refine ((isoError_act (Γ.twist u cu).finite rfl 1).symm.trans (isoError_act Γ.finite (add_right_comm c u w) 1)).trans_le
    (((Summit.Model.Over.loss_le_thin (Γ.finite _) (Γ.finite _) (Y.flat.all.one w0) isUnit_one).trans (Summit.Free.thin_module (a := c + u) (b := w) (cc.add cu) cw)).trans ?_)
  have more := vol_le_of_pseudo (A := w.1 + (c + u).1) (B := (c + u + x • p).1) (tiny.mono (le_of_eq (by push_cast; abel))) (cw.add (cc.add cu)) ((cc.add cu).add (cp.smul m.1))
  grw [more, Covers.vol_lipschitz X (cc.add cu) cp le m]; exact le_of_eq (by ring)

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_rough [NeZero d] : ∃ K ≥ (3 : ℝ), ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ s, ∀ η > 0, ∀ᶠ ν : ℝ in 𝓝[>] 0,
    ∀ {P I : Type} [Divisors P] {X : Summit.Model P d} {l : Filter I} {H t D p e a}, Deep X l (H := H) t D (p + e) a → 0 ≤ a → ∀ᶠ i in l, ∀ ⦃Y : X.Over⦄ ⦃M : Y.Mod (H i)⦄ ⦃χ b⦄,
      X.IsBig (H i) → IsFull X (p i) (t i) b → AreSmall X.self (D i) (K⁻¹ • p i) → IsRough (p i) K θ s η M χ →
      (∀ g : Deg (H i), g.1 ∈ D i → ∀ n : ℕ, n ≤ K → Summit.Model.reach M (n • (p + e) i) (n • (p + e) i + g) 1 = 0) → Cvx (e i) → 0 ≤ (e i).1 → X.Pseudo (ν • (p i).1 - (e i).1) →
      (∀ (a) (j : ℕ), In K (p i) a → j ≤ K → dim M a ≤ Summit.Model.reach M a (a + j • e i) 1 + η) → |t i χ| ≤ A * a * s + C * (a + b + 1) * η := by
  obtain ⟨J, ext, wide⟩ := ((exists_extends d).and (eventually_ge_atTop (d + 1))).exists
  obtain ⟨N, N1, A, A0, probe⟩ := exists_rounding_deep_bound d J
  obtain ⟨W, long, F, F0, flaws⟩ := exists_fault d (J + N)
  obtain ⟨K, far, C, C1, cover⟩ := exists_covered d (W + (d + 1))
  have below {n : ℕ} (l : n ≤ W) : n + 3 ≤ K := le_trans (by gcongr; omega) far
  have := cost_twist_constant_pos d 1; have := rise_pos (d := d)
  obtain ⟨B, eB⟩ : ∃ B, B = (2 ^ (d + 1) + 1) * C + 2 := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [eB]; positivity
  obtain ⟨T, T1, Ta, Tb⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (A * (cost d 1 * (d + 1)) * (N * F * B + 2))).and (eventually_ge_atTop (C + J * (4 * C + 3 * N * F * B))))).exists
  refine ⟨K, by simpa using below W.zero_le, A * (cost d 1 * (d + 1)), by positivity, T, by positivity, fun θ mθ s η η0 => ?_⟩
  obtain ⟨R, R0, many⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const η0).eventually_ge_atTop (s * s / θ ^ d))).exists
  filter_upwards [Ioc_mem_nhdsGT one_pos, nhdsWithin_le_nhds (((continuous_const_mul (R * (2 * (W + 3) + 1) ^ d * W)).tendsto' 0 0 (mul_zero _)).eventually_le_const η0)]
    with ν ⟨ν0, ν1⟩ (tiny : _ * ν ≤ η) P I _ X l H t D p e a deep a0
  refine (probe deep a0 (2 * (d + 1) * rise d * (R * 2 ^ d)) (by positivity) η η0).mono fun i probe Y M χ b big full small h kills ce e0 pseudo inj => ?_
  have am : IsAmple (Y.flat.all.rich (H i)) (p i) := full.ample
  have more : IsAmple (Y.flat.all.rich (H i)) (p i + e i) := Covers.ample_of am one_pos ce.congr _
  have cp : Cvx (p i) := am.nef
  have v0 := Covers.vol_pos big am
  obtain ⟨L, u, cu, ψ, χ', worth, high, same, good⟩ := cover (div_pos R0 v0) big full mθ η0 (by rwa [div_mul_cancel₀ _ v0.ne']) h
  have : HasLengths (spread L.mod) := fun a => ⟨worth.1 a⟩
  obtain ⟨S, _, π, ι, onto, into, miss⟩ : ∃ (S : Y.flat.Mod (H i)) (_ : HasLengths S) (π : ((Summit.Free.sheaf Y (div_pos R0 v0) (H i)).twist u cu).M ⟶ S) (ι : S ⟶ spread L.mod),
      (∀ a, Function.Surjective (π.app a).hom) ∧ (∀ a, Function.Injective (ι.app a).hom) ∧ ∀ a, (ι.app a).hom.range = (ψ.app a).hom.range :=
    ⟨Products.GradedSubmodules.mod (Products.GradedSubmodules.map ψ ⊤), inferInstance, ⟨fun a => ModuleCat.ofHom ((ψ.app a).hom.codRestrict _ fun v => ⟨v, trivial, rfl⟩),
      fun a b x => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(ψ.comm a b x) v))⟩, Products.GradedSubmodules.incl _, fun _ ⟨_, v, _, e⟩ => ⟨v, Subtype.ext e⟩,
      fun _ => Subtype.val_injective, fun _ => (Submodule.range_subtype _).trans (Submodule.map_top _)⟩
  replace miss (n) (m : n ∈ Finset.Icc 1 (W + (d + 1))) : dm (ι.app (n • p i)).hom.ker + ex ⊤ (ι.app (n • p i)).hom.range ≤ C * η := by
    rw [LinearMap.ker_eq_bot.2 (into _), miss, dm, Products.Rough.ex_of_le le_rfl, Products.Rough.ex_of_le le_top, sub_self, zero_add]
    exact sub_le_iff_le_add'.2 (good am n m).2
  have loss (n) (m : n ≤ W) (j) (l : j ≤ W) : Summit.Model.Over.loss S (n • p i) (n • p i + j • e i) 1 ≤ 2 * η := (loss_between π ι (onto _) (into _) 1).trans <| by
    have le : (n : ℝ) ≤ W := mod_cast m
    have k : (j : ℝ) ≤ W := mod_cast l
    grw [Covers.dim_next, Covers.reach_next L (by rw [add_sub_cancel_left]; exact nsmul_nonneg e0 j), loss_free (c := n • p i) (w := j • e i) (k := W + 3) (x := j * ν) _ cu cp (cp.smul n.cast_nonneg).congr
      (ce.smul j.cast_nonneg).congr (nsmul_nonneg e0 j) (high.add (cp.smul (sub_nonneg.2 le))).congr ⟨by positivity, by grw [k, ν1]; simp⟩
      ((pseudo.smul j.cast_nonneg).mono (le_of_eq (by push_cast; module))), div_mul_cancel₀ _ v0.ne', k]
    linarith only [tiny, inj (n • p i) j (in_of (x := n) cp (by rw [Nat.abs_cast]; linarith only [below m])) (by linarith only [below l])]
  replace flaws := flaws (M := S) (η := B * η) am more e0 (by positivity) fun n m => by
    rw [Finset.mem_Icc] at m
    have x := le_of_abs_le (fault_near (z := am.axes.cen) (e := p i) (a := n • p i) am.axes.mem ι fun k l => add_nsmul (p i) n k ▸ miss (n + k) (Finset.mem_Icc.2 (by omega)))
    have y : fault (spread L.mod) am.axes.cen (p i) (n • p i) ≤ _ := (fault_le am.axes _).trans (good am n (Finset.mem_Icc.2 (by omega))).1
    rw [eB]
    exact ⟨by linarith only [x, y, η0], fun j l => by linarith only [loss n m.2 j l, show 0 ≤ (2 ^ (d + 1) + 1) * C * η by positivity]⟩
  obtain ⟨Q, Z, f, g, bound, slow, near⟩ := probe more _ (spMap _ (hasRows S) π) big (AreSmall.more (Y := Y.flat) small cp (by rwa [Pi.add_apply, add_sub_cancel_left]) (show 0 ≤ (N : ℝ)⁻¹ by positivity)
    (inv_anti₀ (by positivity) (by linarith only [below (le_of_add_le_right long)])))
    (fun x m => (gauge_free (Y := Y) (div_pos R0 v0) (cp.add ce) cu (high.add (ce.smul zero_le_three)).congr m).trans (by
      have := m.1
      grw [vol_le_of_pseudo (A := (p i + e i).1) (B := (2 : ℝ) • (p i).1) (pseudo.mono fun q => by have := full.nonneg q; dsimp at this ⊢; nlinarith only [this, ν1])
        (cp.add ce) (cp.smul zero_le_two), X.vol_smul cp zero_le_two]
      exact le_of_eq (by field_simp))) fun g m n k => act_eq_zero _ <| by
      have := (L.isPlain fun _ => h.plain.isOver).spread.space
      have zero := Summit.Model.eq_zero_of_reach (M := spread L.mod)
        ((Covers.reach_next L (a := n • (p + e) i) (by rw [add_sub_cancel_left]; exact (small _ m).1)).trans (kills g m n (by linarith only [below ((Finset.mem_Icc.1 k).2.trans (le_of_add_le_right long))])))
      rw [Summit.Model.reach, show S.act _ _ (Y.flat.all.of (n • (p + e) i + g - n • (p + e) i) 1) = 0 from ModuleCat.hom_ext (LinearMap.ext fun v => into _
        ((hom_mul ι v).trans (congr($zero _).trans (map_zero _).symm)))]
      simp
  have covered {j k c} (m : j ∈ Finset.Icc 1 J) (l : k ≤ J) (eq : j • p i + k • e i = c) : IsCovered more (spMap (Summit.Model.Over.Sheaf.finite _) (hasRows S) π) N (F * (B * η)) c := fun n lt => by
    rw [Finset.mem_Icc] at m
    rw [len_eq_dim_of_hasRows, rank_spMap, LinearMap.range_eq_top.2 (onto _)]
    exact ⟨(congrArg _ (by rw [← eq]; module)).trans_le (flaws (j + n) (Finset.mem_Icc.2 (by omega)) (k + n) (by omega)), le_add_of_nonneg_right (by positivity)⟩
  replace near {j k c} (m : j ∈ Finset.Icc 1 J) (l : k ≤ J) (eq : j • p i + k • e i = c) := near (c := c) (eq ▸ ((cp.smul j.cast_nonneg).add (ce.smul k.cast_nonneg)).congr)
    (((cp.smul (sub_nonneg.2 (Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 m).2))).add (ce.smul (sub_nonneg.2 (Nat.cast_le (α := ℝ) |>.2 l)))).congr (by rw [← eq, Pi.add_apply]; module))
    (covered (j := 1) (k := 1) (Finset.left_mem_Icc.2 (by omega)) (by omega) (by simp)) (covered m l eq)
  obtain ⟨σ, k⟩ := ext full Y.flat Y.flat.Cᵐᵒᵖ
  have x := abs_le.1 (k.span f g (isSoft_of_thin full.nonneg ((isThick_iff am).1 ((isThick_iff more).2 (tendsto_of_linear slow)))) fun n m => near m J.zero_le (by simp))
  have y := abs_le.1 (k.value_comparison_of_near cp (Nat.cast_le.2 (by omega)) worth.1 worth)
  have z := abs_le.1 (k.near (spMap (hasRows S) worth.1 ι) fun n m => le_of_eq_of_le (by
    rw [isoError_eq, len_eq_dim_of_hasRows, len_eq_dim_of_hasRows, rank_spMap, Products.Rough.ex_of_le le_top]
    change dm (⊤ : Submodule _ (S.obj _)) + dm (⊤ : Submodule _ ((spread L.mod).obj _)) - 2 * dm (ι.app _).hom.range = _
    linarith only [Products.Rough.dim_range_eq_sub_dim_ker (ι.app (n • p i)).hom]) (miss n (Finset.Icc_subset_Icc_right (by omega) m)))
  have few : size ((p + e) i) Q ≤ cost d 1 * (d + 1) * (s + (N * (F * (B * η)) + 2 * η)) := size_of_rows more.nef fun n m => by
    replace m := Finset.Icc_subset_Icc_right wide m
    have l := (Finset.mem_Icc.1 m).2
    have next := loss n (by omega) n (by omega)
    have first : dim S (n • p i) ≤ s := (ENNReal.toReal_mono (worth.1 _) (RegularPairs.finite_of_injective (into _))).trans ((Covers.dim_next L _).trans_le
      (h.size (a := n • p i) (in_of (x := n) cp (by rw [Nat.abs_cast]; linarith only [below (n := n) (by omega)]))))
    rw [Summit.Model.Over.loss_eq (hasRows S _) (hasRows S _)] at next
    grw [Pi.add_apply, (parts_le (near m l (smul_add ..).symm)).2.2.2, len_eq_dim_of_hasRows, smul_add]
    linarith only [next, first, Summit.Model.reach_le_left (b := n • p i + n • e i) (s := 1) (hasRows S (n • p i))]
  grw [few, Transport.value] at bound
  rw [abs_le] at bound same ⊢
  have := mul_le_mul_of_nonneg_right (add_le_add (add_le_add (mul_le_mul_of_nonneg_right Ta a0) (mul_le_mul_of_nonneg_right Tb full.pos.le)) T1) η0.le
  constructor <;> linarith only [x, y, z, bound, same, this]

end FormsAsCovers.Summit.Far.Spare
