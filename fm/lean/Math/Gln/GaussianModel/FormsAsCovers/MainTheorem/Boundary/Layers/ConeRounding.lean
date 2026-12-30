import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Filter Topology
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Rate (Moves)
open Grand.GradedComplexes (Kills)
open scoped ENNReal Polynomial Grand.GradedComplexes

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r m : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ σ' : Stability (𝔸.Mod R)} {a g h k : G} {θ ε κ x c w C K : ℝ} {X Y Z E : 𝔸.Mod R}
  {𝒟 : Set (GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞)} {z : Fin (r + 1) → ℂ} {y : Axes.Form 𝒜}

open GenericFibreTheory.Rational in
theorem kills_apply (V : Ordinary 𝒜) (k : Kills y (𝟙 X.obj)) : Kills (y ^ 2 ^ V.length) (𝟙 (V.apply X).obj) := by
  induction V generalizing X y with
  | nil => rwa [List.length_nil, pow_zero, pow_one]
  | cons x V ih =>
  have on A : Kills y (𝟙 (((onMod 𝔸 R).obj A).obj X).obj) := by
    refine Tests.Mods.kills_iso (matSum (onMod 𝔸 R ⋙ (evaluation _ _).obj X ⋙ (isFin _).ι) A).symm ?_
    rw [← biproduct.total, Kills, Preadditive.sum_comp]
    exact sum_eq_zero fun i _ => (Tests.Mods.kills_iso ((isFin _).ι.mapIso ((onModIso 𝔸 R (A.X i)).app X)).symm (Tests.Mods.kills_twist_obj.2 k)).src.left _
  rw [List.length_cons, pow_succ', pow_mul, sq]
  exact ih (X := Descent.cone (((onMod 𝔸 R).map x.hom).app X))
    (Tests.Mods.kills_ext (FinPart.isExt_iff.1 (Descent.ext_cone _)).rot (on _) ((Tests.Mods.kills_shift 1).2 (on _)))

theorem kills_quadrant (t : σ.Turns σ.toSlicing (tw 𝔸 R y.g).obj (1 / 12)) (k : Kills y (𝟙 X.obj)) (θ) : Kills y (𝟙 (quadrant σ θ X).obj) :=
  have := two_le_pi
  let ⟨_, _, a⟩ := (σ.cuts (θ + π / 4) X).isExt; let ⟨_, _, b⟩ := (σ.cuts (θ - π / 4) (σ.lo (θ + π / 4) X)).isExt
  Tests.Mods.kills_quot b (σ.cuts _ _).below (t.above (σ.cuts _ _).above) (Tests.Mods.kills_sub a (σ.cuts _ _).below (t.above (σ.cuts _ _).above) k.tgt).src

variable [Module ℝ G] {A : Rich 𝔸}

theorem Lens.kills (L : Lens A σ θ ε k) (h : Kills y (𝟙 X.obj)) : Kills (y ^ 2 ^ (4 * (r + 1))) (𝟙 (L.on X).obj) :=
  Tests.Mods.kills_iso (FinPart.shiftIso ..).symm ((Tests.Mods.kills_shift _).2 ((kills_apply L.V h).of_dvd (pow_dvd_pow y (Nat.pow_le_pow_right two_pos L.length))))

theorem IsNearlyRegularComplex.more {𝒟' : Set _} (more : ∀ δ ∈ 𝒟', δ ∈ 𝒟 ∨ ∀ a, stray δ (coh 0 X) a = 0) (n : IsNearlyRegularComplex A 𝒟 k x X) : IsNearlyRegularComplex A 𝒟' k x X := fun a m =>
  ⟨(n m).1, fun δ i => (more δ i).elim ((n m).2 δ) fun e => (e a).trans_le ((irreg_nonneg ..).trans (n m).1)⟩

section
variable (f : IsSharp A h C z σ) (f' : IsSharp A ((m : ℝ) • h) C z σ') (M : Moves 𝒜 .univ) (d : ∀ δ ∈ 𝒟, IsDefect {g | Dom A (κ • h) g} δ)
  (κ0 : 0 < κ) (small : C * κ ≤ 1 / 12) (m1 : (1 : ℝ) ≤ m) (t : IsExt X Y E)
  (seen : ∀ W ∈ [X, Y], Seen A σ 𝒟 (κ • h) ((2 * κ) • h) W ∧ σ.Between (-(2 * π / 3)) (π / 6) W)
include f f' M d κ0 small m1 t seen

set_option maxHeartbeats 800000 in
theorem exists_killed_slices {eqn : Axes.Form 𝒜} {𝒟' : Set _} (dead : Kills eqn (𝟙 E.obj)) (slight : Dom A (κ • h) (eqn ^ 2 ^ (4 * (r + 1))).g)
    (more : ∀ δ ∈ 𝒟', δ ∈ 𝒟 ∨ ∀ {X : 𝔸.Mod R} a, Kills ((eqn ^ 2 ^ (4 * (r + 1))) ^ 2 ^ (4 * (r + 1))) (𝟙 X.obj) → stray δ (coh 0 X) a = 0) :
    ∃ Q : ℤ × Bool → G → ℝ, ∑ i ∈ near r, Q i = op h (turned z 1 (-(π / 4))) E.obj.chi ∧ ∀ i ∈ near r, op h ((.X - .C 1) ^ (r + 1)) (Q i) = 0 ∧
    ∀ (K T : ℝ) (s : ℕ), 0 ≤ K → K < s → s ≤ T → C * ((r + 5) * (K + s) / m) ≤ 3 / 4 →
      IsLimit A 𝒟' h K (2 * partCostConstant r m C * cost r T) E (op h (.X ^ s * turned z m (angle i)) (Q i)) := by
  have nef := f.ample.nef; have C1 := f.one_le; have := pi_gt_three
  have e0 (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have e1 (n : ℕ) : (1 / (n + 1) : ℝ) ≤ 1 := div_le_self zero_le_one (by simp)
  choose _ L' c c0 second using fun n i => exists_second (v := (2 * κ) • h) f' d (y := κ / m) (by positivity) (by grw [← m1]; linarith)
    (by rw [smul_smul]; field_simp) (by module) (cos_angle i) (e0 n)
  choose c' c1 far using fun n b => f'.exists_far (𝒟 := 𝒟) (κ := 2 * κ / m) (cos_angle (0, b)) (by cases b <;> simp [angle, abs_le] <;> constructor <;> linarith) (e0 n) (by positivity)
  rw [show (2 * κ / m) • (m : ℝ) • h = (2 * κ) • h by rw [smul_smul]; field_simp] at far
  choose x x0 l l' using fun n => (((near r).eventually_all.2 fun i _ => Hall.Angles.Ordinary.small_mul (c n i) (e0 n)).and
    (eventually_all.2 fun b => Hall.Angles.Ordinary.small_mul (c' n b) (e0 n))).exists_gt
  have neat W w n := (seen W w).1.eventually_isNearlyRegularComplex f d κ0.le small (seen W w).2 (x0 n)
  choose ε ε0 ε1 obj577 obj578 using fun n => (eventually_mem_nhdsWithin.and (((eventually_le_nhds (e0 n)).filter_mono nhdsWithin_le_nhds).and
    ((neat X (by simp) n).and (neat Y (by simp) n)))).exists
  have L n := (f.lens (θ := -(π / 4)) (by simp) (ε0 n) κ0).some
  have w0 n := (L n).pos
  replace second n i := second n i (div_pos (x0 n) (w0 n)).le ((L n).ext t) (obj577 n _) (obj578 n _)
  replace far n b := far n b (div_pos (x0 n) (w0 n)).le ((L n).ext t) (obj577 n _) (obj578 n _)
  have below n := (L n).below f M ((ε1 n).trans (e1 n)) E
  have first g : Tendsto (fun n => (L n).w * ((L n).on E).obj.chi g) (hyperfilter ℕ) (𝓝 (op h (turned z 1 (-(π / 4))) E.obj.chi g)) := by
    rw [← IsSharp.proj_tw (A := A) (C := C) (σ := σ) (by simpa using f), ← tendsto_sub_nhds_zero_iff]
    exact tendsto_of_le fun n => ((L n).euler E g).trans ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (ε1 n) (σ.mass_nonneg _)))
  obtain ⟨⟨w, ew⟩, Z, eZ⟩ : (∃ w : ℕ → ℝ, ∀ n, (L n).w = w n) ∧ ∃ Z : ℕ → _, ∀ n, (L n).on E = Z n := ⟨⟨_, fun _ => rfl⟩, _, fun _ => rfl⟩
  have killed n := eZ n ▸ (L n).kills dead
  simp only [ew, eZ] at w0 second far below first
  clear ew eZ L obj577 obj578 neat ε0 ε1 seen t
  obtain ⟨μ, mass⟩ : ∃ μ, ∀ n, w n * σ'.mass (Z n) ≤ μ := ⟨C * (cost r m * (lensCostConstant r C * size h E)), fun n => by
    have := w0 n; have := cost_twist_constant_pos r m
    grw [f'.mass_le, size_le nef (.refl f'.ample.nef), ← (below n).size]; linarith⟩
  have tmass {K : ℝ} {g} (d : Dom A (K • (m : ℝ) • h) g) n θ : w n * σ'.mass ((tw 𝔸 R g).obj (quadrant σ' θ (Z n))) ≤ C * cost r K * C * μ := by
    have := w0 n; have := cost_twist_constant_pos r K
    grw [f'.mass_tw d, f'.le_mass, quadrant, σ'.mass_hi_le, σ'.mass_lo_le, ← mass n]; linarith
  have chi {K : ℝ} {g} (d : Dom A (K • (m : ℝ) • h) g) (X : 𝔸.Mod R) : |X.obj.chi g| ≤ cost r K * C * σ'.mass X := by
    have := cost_twist_constant_pos r K; grw [abs_chi_le_row, row_le f'.ample.nef d, f'.le_mass, mul_assoc]
  choose K dom using fun g => (f'.ample.eventually g).exists
  have this i g : ∃ q, Tendsto (fun n => w n * (quadrant σ' (angle i) (Z n)).obj.chi g) (hyperfilter ℕ) (𝓝 q) :=
    ((isCompact_closedBall (0 : ℝ) (cost r (K g) * C * μ)).ultrafilter_le_nhds' ((hyperfilter ℕ).map _) (Eventually.of_forall (f := (hyperfilter ℕ).1) fun n => by
      have := w0 n; have := cost_twist_constant_pos r (K g)
      refine mem_closedBall_zero_iff.2 ?_
      grw [norm_eq_abs, abs_mul, abs_of_pos (w0 n), chi (dom g), quadrant, σ'.mass_hi_le, σ'.mass_lo_le, ← mass n]; linarith)).imp fun _ => And.right
  choose Q lim using this
  have lims i : Tendsto (fun n => w n • (quadrant σ' (angle i) (Z n)).obj.chi) (hyperfilter ℕ) (𝓝 (Q i)) := tendsto_pi_nhds.2 (lim i)
  refine ⟨Q, funext fun g => ?_, fun i mem => ⟨tendsto_nhds_unique (((op h _).continuous.tendsto _).comp (lims i))
    (tendsto_const_nhds.congr fun n => by rw [Function.comp_apply, map_smul, op_chi nef, smul_zero]), fun K' T s K0 lt le long => ?_⟩⟩
  · rw [Finset.sum_apply, eq_comm, ← sub_eq_zero]
    refine tendsto_nhds_unique ((first g).sub (tendsto_finsetSum _ fun i _ => lim i g)) (tendsto_of_le (c := cost r (K g) * C * 4 * (μ + 1)) fun n => ?_)
    obtain ⟨N, e, big⟩ := ((sum_quadrant σ' (GenericFibreTheory.Test.additive_chi g) (Z n)).and (eventually_ge_atTop (6 * r + 9))).exists
    have := w0 n; have := cost_twist_constant_pos r (K g)
    have one θ : |(quadrant σ' θ (Z n)).obj.chi g| ≤ cost r (K g) * C * (2 * σ'.rk θ (Z n)) := by
      grw [chi (dom g), Rate.Fast.mass_le_two_mul (θ := θ) (between_quadrant ..).mono, ← σ'.rk_eq_proj (between_quadrant ..).mono, quadrant, σ'.rk_hi_le, σ'.rk_lo_le]
    have two b : w n * ∑ j ∈ Icc (-N : ℤ) N \ Icc (-(6 * r + 9) : ℤ) (6 * r + 9), σ'.rk (angle (j, b)) (Z n) ≤ (μ + 1) * (1 / (n + 1)) := by
      rw [sum_congr rfl fun j _ => by rw [show angle (j, b) = angle (0, b) + j * π by simp [angle]]]
      grw [far n b _ fun j m => by simp at m; grind, add_one_mul, ← mass n, mul_add]
      exact add_le_add (by linarith) (le_of_eq_of_le (by field_simp) (l' n b).le)
    beta_reduce at e
    rw [← mul_sum, ← mul_sub, abs_mul, abs_of_pos (w0 n), ← e, near, sum_product, sum_product, ← sum_sdiff_eq_sub (Icc_subset_Icc (by omega) (by omega)), sum_comm]
    grw [Fintype.sum_bool, abs_add_le, abs_sum_le_sum_abs, abs_sum_le_sum_abs, sum_le_sum fun _ _ => one _, sum_le_sum fun _ _ => one _]
    simp only [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (add_le_add (two true) (two false)) (show 0 ≤ cost r (K g) * C by positivity)]
  obtain ⟨y, l₁, l₂⟩ := exists_ge_ge (C * cost r ((r + 5) * (K' + s) / m) * C * μ) (1 + 2 * (C * cost r (κ / m) * C * μ))
  refine ⟨fun n => w n * (L' n i).w, fun n => (tw 𝔸 R ((s : ℝ) • h)).obj ((L' n i).on (quadrant σ' (angle i) (Z n))), (r + 1 + defectConstantCost r) * y, fun n => ⟨?_, ?_⟩, ?_⟩
  · have := (Below.twist nef (.of_abs (x := s) nef ((Nat.abs_cast s).trans_le le)) _).trans
      (((((L' n i).below f' M (e1 n) _).trans (f'.quadrant M (angle i) (Z n))).of_smul nef m1).trans (below n))
    rwa [mul_one, one_mul] at this
  · have p := mul_pos (w0 n) (L' n i).pos; have := w0 n; have := cost_twist_constant_pos r (κ / m)
    rw [mul_assoc, mul_div_assoc]
    refine IsNearlyRegularComplex.more (fun δ i => (more δ i).imp_right fun k a => k a (Tests.Mods.kills_twist_obj.2 (Lens.kills _ (kills_quadrant
      ((f'.turns κ0.le (slight.of_le nef (le_mul_of_one_le_right κ0.le m1)).congr).mono small) (killed n) _)))) ?_
    refine neat_twist_of_irreg_le d f.ample lt (fun a e => (le_div_iff₀' p).2 ?_) fun δ e => (le_div_iff₀' p).2 ?_
    · replace e : Dom A (((r + 5) * (K' + s) / m) • (m : ℝ) • h) a := by rwa [smul_smul, div_mul_cancel₀ _ (by positivity)]
      grw [mul_assoc, (L' n i).irreg_le (((f'.turns (by positivity) e).between (between_quadrant ..)).mono (by linarith) (by linarith)), mul_left_comm, tmass e, l₁, mul_comm]
    · grw [mul_assoc, second n i δ e, ← l₂, one_add_mul, ← mass n, mul_add]
      exact add_le_add (le_of_eq_of_le (by field_simp) (l n i mem).le) (by linarith)
  refine tendsto_pi_nhds.2 fun g => ?_
  have e := (tendsto_pi_nhds.1 (((op h (turned z m (angle i))).continuous.tendsto _).comp (lims i)) (g + s • h)).add <|
    tendsto_of_le (f := fun n => w n * ((L' n i).w * ((L' n i).on (quadrant σ' (angle i) (Z n))).obj.chi (g + s • h) -
      σ'.proj (angle i) ((tw 𝔸 R (g + s • h)).obj (quadrant σ' (angle i) (Z n)))))
      (c := C * cost r (K (g + s • h)) * C * μ) fun n => by
        have := w0 n
        grw [abs_mul, abs_of_pos this, (L' n i).euler, mul_left_comm, tmass (dom _), mul_comm]
  rw [map_mul]
  convert e using 2
  · simp only [Pi.smul_apply, smul_eq_mul, chi_shift, Function.comp_apply, map_smul, f'.proj_tw, Nat.cast_smul_eq_nsmul]; ring
  · exact (op_pow ..).trans (add_zero _).symm

end

end

open Grand.Limit (Divisors)
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h k g Z : Deg H} {E : Y.Cx H} {D : Set (P → ℝ)}

abbrev KilledByEquation (Z : Deg H) (E : Y.Cx H) : Prop := Kills ((Y.all.cox H).form Z) (𝟙 E.obj)

theorem killedByEquation_iff (p : 0 ≤ Z.1) : KilledByEquation Z E ↔ Shear.sec (Y.all.cen Z 1) Z E = 0 := by
  rw [KilledByEquation, Grand.GradedComplexes.kills_id, show ((Y.all.cox H).form Z).cen = Y.all.cen Z 1 from Subtype.ext (ite_eq_left p)]
  exact ⟨fun e => ObjectProperty.hom_ext _ e, congrArg InducedCategory.Hom.hom⟩

theorem KilledByEquation.mono (k : KilledByEquation Z E) (p : 0 ≤ Z.1) (l : Z.1 ≤ g.1) : KilledByEquation g E := k.of_dvd ⟨_, ((Y.all.cox H).form_sub p l).symm⟩

theorem form_pow (p : 0 ≤ Z.1) : ∀ n : ℕ, (Y.all.cox H).form Z ^ n = (Y.all.cox H).form (n • Z)
  | 0 => by simp [Tests.Cox.form_zero]
  | n + 1 => by rw [pow_succ, form_pow p n, succ_nsmul, (Y.all.cox H).form_add (nsmul_nonneg p n) p]

theorem KilledByEquation.rank_eq (k : KilledByEquation Z E) (p : 0 ≤ Z.1) (a) : rank ((coh 0 E).act a (a + Z) (Y.all.of Z 1)) = 0 := by
  obtain ⟨_, ⟨i⟩, s⟩ := Rate.Fast.exists_models E
  refine ((congrArg _ (Large.hrank_times s i (Y.all.cen Z 1) Z a 0)).trans (Thick.rank_model i (s _) (s _) ..).symm).symm.trans ?_
  rw [show E.obj.times (Y.all.cen Z 1) Z = 0 from congr($((killedByEquation_iff p).1 k).hom)]; simp

theorem _root_.FormsAsCovers.Summit.Transport.IsFine.on {u} (f : IsFine D h E) (p : 0 ≤ Z.1) (k : KilledByEquation Z E) (l : Z.1 ≤ u) : IsFine (insert u D) h E :=
  ⟨f.1, f.2, f.3.1, Set.forall_mem_insert.2 ⟨fun a _ b _ e => by
    obtain rfl : u = (b - a).1 := eq_sub_of_add_eq' e
    have := (k.mono p l).rank_eq (p.trans l) a
    rwa [add_sub_cancel] at this, f.3.2⟩⟩

theorem _root_.FormsAsCovers.Summit.Transport.IsFine.fewer {D'} (f : IsFine D h E) (s : D' ⊆ D) : IsFine D' h E := ⟨f.1, f.2, f.3.1, fun Z m => f.3.2 Z (s m)⟩

theorem _root_.FormsAsCovers.Summit.Transport.IsFine.twisted (f : IsFine D (h + k) E) (dom : Dom (Y.all.rich H) k g) : IsFine D h ((tw _ _ g).obj E) := by
  obtain ⟨M, u, good⟩ := f.lies.field
  obtain ⟨e⟩ := Rate.Fast.rows_tw 0 g E
  refine ⟨fun a i j n => (cohomologyLength_twist₂ ..).trans (f.regular (i.add dom) j n), f.thick.twist g,
    ⟨M.twist g, ⟨fun a => u.app (a + g) ≫ (e.inv.app a).hom, fun a b x => ?_⟩, fun a i => ⟨?_, ?_⟩⟩, fun Z m a i b j eq => ?_⟩
  · exact (u.comm_assoc (a + g) (b + g) x _).trans ((_ ≫= congr($(e.inv.comm a b x).hom)).trans (Category.assoc ..).symm)
  · have := (good _ (i.add dom)).1
    exact epi_comp _ ((ObjectProperty.ι _).mapIso ((GrMod.eval _ _ a).mapIso e)).inv
  · simpa only [Model.Over.IsOver, Model.Over.Sheaf.mul_twist] using (good _ (i.add dom)).2
  rw [Thick.rank_tw, ← add_sub_add_right_eq_sub b a g]
  exact f.lies.kills Z m _ (i.add dom) _ (j.add dom) (by push_cast; rw [← eq]; abel)

def power (d : ℕ) : ℕ := 2 ^ (4 * (d + 1)) * 2 ^ (4 * (d + 1))

theorem eventually_killed (d : ℕ) [NeZero d] (K : ℝ) : ∀ᶠ c : ℝ in atTop, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H : (convex P).Convex⦄ ⦃h Z : Deg H⦄ ⦃D⦄
    ⦃A B E : Y.Cx H⦄, X.IsBig H → IsAmple (Y.all.rich H) h → 0 ≤ Z.1 → AreSmall Y (insert (power d • Z).1 D) (c⁻¹ • h) → IsFine D h A → IsFine D h B → IsExt A B E →
      KilledByEquation Z E → Splits (insert (power d • Z).1 D) h K c E := by
  obtain ⟨C, z, one, sum, all⟩ := exists_sharp d
  obtain ⟨κ0, κ1, -⟩ := tiny_spec (d := d) one
  obtain ⟨k, long, le⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (d + 1 : ℝ)).and (eventually_ge_atTop K))).exists
  obtain ⟨m, m1, coarse⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_ge_atTop (2 * (C * ((d + 5) * (26 * k + (26 * k + 1 + d)))))))).exists
  obtain ⟨U, -, first⟩ := exists_quot d (p := turned z 1 (-(π / 4))) (by simp [eval_turned sum]) 1
  choose u deg second using fun i => exists_quot d (p := .X ^ (26 * k + 1) * turned z m (angle i)) (by simpa [eval_turned sum] using cos_angle i) U
  let I := near d ×ˢ range (d + 1)
  filter_upwards [eventually_ge_atTop (tiny d C)⁻¹,
    eventually_ge_atTop ((∑ i ∈ I, |(u i.1).coeff i.2|) * coneLimitCostConstant d (2 * partCostConstant d m C * cost d (26 * k + 1 + d)))] 
    with c c₂ c₃ P _ X Y H h Z D A B E big am pos supports a b t dead
  obtain ⟨σ, f⟩ : ∃ σ : Stability (Y.Cx H), IsSharp (Y.all.rich H) h C z σ := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ _ am
  have c0 := (inv_pos.2 κ0).trans_le c₂
  have small {D} (s : AreSmall Y D (c⁻¹ • h)) : AreSmall Y D (tiny d C • h) := fun Z m => (s Z m).imp_right (.imp fun _ => .imp_right (·.of_le f.ample.nef (inv_le_of_inv_le₀ κ0 c₂)))
  have nef := (f.ample.smul κ0).nef
  obtain ⟨σ', f'⟩ : ∃ σ' : Stability (Y.Cx H), IsSharp (Y.all.rich H) ((m : ℝ) • h) C z σ' := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ _ (f.ample.smul (one_pos.trans_le m1))
  have s' := small supports
  have s : AreSmall Y D _ := fun _ m => s' _ (.inr m)
  have thick := IsThick.ext₃ t a.thick b.thick
  have key (seen : ∀ W ∈ [A, B], Seen (Y.all.rich H) σ (defects Y H D) (tiny d C • h) ((2 * tiny d C) • h) W ∧ σ.Between (-(2 * π / 3)) (π / 6) W) :
      Splits (insert (power d • Z).1 D) h K c E := by
    obtain ⟨Q, total, lim⟩ := exists_killed_slices (𝒟' := defects Y H (insert (power d • Z).1 D)) f f' (moves Y H) (s.isDefect nef) κ0 κ1 m1 t seen dead (by
      have := (s'.dom (.inl rfl)).smul (x := (2 ^ (4 * (d + 1)))⁻¹) (by positivity)
      exact (this.of_le nef (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))).congr (one_smul ..) (by simp [power, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul])) (by
      rintro _ (rfl | ⟨g, e | m, rfl⟩)
      exacts [.inl (.inl rfl), .inr fun a k => (stray_support ..).trans (KilledByEquation.rank_eq (by rwa [← pow_mul, form_pow pos, ← power, ← Subtype.ext e] at k) (e ▸ nsmul_nonneg pos _) a),
        .inl (.inr ⟨g, m, rfl⟩)])
    choose F fine chi within using fun i : I => have mem := mem_product.1 i.2; have l := mem_range_succ_iff.1 mem.2
      ((lim _ mem.1).2 (26 * k) (26 * k + 1 + d) (26 * k + 1 + i.1.2) (by positivity) (by norm_cast; omega) (by norm_cast; omega) (by
        push_cast; grw [l, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)).exists_fine big f.ample thick (s'.isDefect nef) (s' · · |>.1) long
    have congr {p q : Polynomial ℝ} {Q} (z : op h ((.X - .C 1) ^ (d + 1)) Q = 0) : (.X - .C 1) ^ (d + 1) ∣ p - q → op h p Q = op h q Q := fun ⟨a, e⟩ =>
      sub_eq_zero.1 (by rw [← _root_.sub_apply, ← map_sub, e, mul_comm, map_mul]; exact (congrArg (op h a) z).trans (map_zero _))
    have same : E.obj.chi = ∑ i ∈ I, (u i.1).coeff i.2 • op h (.X ^ (26 * k + 1 + i.2) * turned z m (angle i.1)) (Q i.1) := by
      have := congr (op_chi f.ample.nef E) first
      rw [map_mul, map_one] at this
      rw [← (congrArg (op h U) total).trans this |>.trans (rfl : _ = E.obj.chi), map_sum, sum_product]
      refine sum_congr rfl fun i m => ?_
      rw [← congr (lim i m).1 (second i)]
      conv_lhs => rw [(u i).as_sum_range' _ (deg i), sum_mul, map_sum, _root_.sum_apply]
      exact sum_congr rfl fun n _ => by rw [← Polynomial.smul_X_eq_monomial, smul_mul_assoc, map_smul, ← mul_assoc, ← pow_add, add_comm n]; rfl
    refine splits_of F (fun i => (u i.1.1).coeff i.1.2) (f.ample.smul (d.cast_add_one_pos.trans_le long)) (fun j => (fine j).of_subset fun _ i => i.of_le f.ample.nef le)
      within (by rwa [I.sum_coe_sort fun i => |(u i.1).coeff i.2|]) fun a i => ?_
    rw [same, Finset.sum_apply, ← I.sum_coe_sort]; exact sum_congr rfl fun j _ => by rw [chi j a i]; rfl
  have narrow {W} (n : IsFine D h W) : σ.Between (-(2 * π / 3)) (π / 6) W := have := two_le_pi; ((f.isFrame (moves Y H) le_rfl).narrow n.regular).mono
  exact key (by simpa using ⟨⟨seen_of_fine a f s, narrow a⟩, seen_of_fine b f s, narrow b⟩)

end FormsAsCovers.Summit.Transport.Frame
