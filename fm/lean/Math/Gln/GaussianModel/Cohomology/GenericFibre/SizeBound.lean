import Gln.GaussianModel.Cohomology.GenericFibre.Growth
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families
import Gln.GaussianModel.Ramanujan.Module.Large.Koszul
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution

noncomputable section
namespace GaussianCohomology.Extend
open RamanujanBound Variety GaussianFoundations.Laurent CategoryTheory Limits Function Filter Cut
open scoped ENNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} {Y : Variety K} {R R' σ : Type} [OpField R] [OpField R'] [Algebra k R]

@[simps] def powers (x : X.System σ) (n : ℕ) : X.System σ := ⟨n • x.deg, fun a => x.val a ^ n, fun a => X.pow_mem (x.mem a) n,
  x.irr_le.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ⟨n, Ideal.subset_span ⟨a, rfl⟩⟩)))⟩

variable [X.Projective] [Y.Projective]

open Axes in
theorem cohomologyLength_add_le_pow_mul [Fintype σ] (x : X.System (Option σ)) {E : Cx X R} {g : X.G} {j : ℤ} {c : ℝ≥0∞}
    (h : ∀ l ≤ Fintype.card σ, ∀ i ≤ Fintype.card σ, E.hl (g + l • x.deg) (j + i) ≤ c) (a : ℕ) : E.hl (g + a • x.deg) j ≤ (2 * a + 1) ^ Fintype.card σ * c := by
  let z a : Subring.center X.A := ⟨x.val a, Subring.mem_center_iff.2 fun _ => mul_comm ..⟩
  let y a : Axes.Form X.deg := .of (z a) (x.mem a)
  have cone (E : (polar X).axes.Large R) a : ∃ K, IsExt E (((polar X).axes.twist R x.deg).obj E) K ∧ Large.Nil (y a) K ∧ ∀ y, Large.Nil y E → Large.Nil y K :=
    let ⟨K, _, t⟩ := IsTri.cone (E.times (z a) x.deg)
    ⟨K, t.isExt, .cone t (pow_one _) (one_smul ..), fun _ h => .ext t.isExt.rot h.twist h.shift⟩
  have step {E K : (polar X).axes.Large R} (t : IsExt E (((polar X).axes.twist R x.deg).obj E) K) {c} (a : ℕ) (h : ∀ b < a, K.hl (g + b • x.deg) j ≤ c) :
      E.hl (g + a • x.deg) j ≤ E.hl g j + a * c := by
    induction a with
    | zero => simp
    | succ a ih =>
      grw [succ_nsmul, ← add_assoc, ← Axes.cohomologyLength_twist₂, Large.cohomologyLength_le_add t, ih fun b l => h b (by omega), h a (by omega)]
      simp [add_mul, add_assoc]
  suffices ∀ (T : Finset σ) (E : (polar X).axes.Large R) c, (∀ s ∉ T, Large.Nil (y (some s)) E) → (∀ l ≤ T.card, ∀ i ≤ T.card, E.hl (g + l • x.deg) (j + i) ≤ c) →
      ∀ a : ℕ, E.hl (g + a • x.deg) j ≤ (2 * a + 1) ^ T.card * c by simpa using this .univ (((polar X).toLarge R).obj E) c (by simp) (by simpa) a
  intro T E c nil h a
  induction T using Finset.cons_induction generalizing E c a with
  | empty =>
    obtain ⟨K, t, n, keep⟩ := cone E none
    have zero : IsZero K := Large.isZero_of_nil (s := .range x.val) (fun i => Ideal.radical_le_radical_iff.2 x.irr_le ((polar X).polarises.mem_radical ((polar X).mem i)))
      (Set.forall_mem_range.2 fun a => ⟨y a, rfl, a.rec n fun s => keep _ (nil s (by simp))⟩)
    exact (step t a fun _ _ => (Large.isZero_iff.1 zero ..).le).trans (by simpa using h)
  | cons s T _ ih =>
    obtain ⟨K, t, n, keep⟩ := cone E (some s)
    rw [Finset.card_cons] at h ⊢
    have := ih K (c + c) (fun b m => (eq_or_ne b s).elim (· ▸ n) fun e => keep _ (nil b (by simp [m, e]))) fun l p i q => (Large.cohomologyLength_le_add t.rot ..).trans
      (add_le_add (by simpa [succ_nsmul, add_assoc] using h (l + 1) (by omega) i (by omega)) (by simpa [add_assoc] using h l (by omega) (i + 1) (by omega)))
    grw [step t a (c := (2 * a + 1) ^ T.card * (c + c)) fun b l => (this b).trans (by gcongr),
      show E.hl g j ≤ (2 * a + 1) ^ T.card * c from le_mul_of_one_le_of_le (one_le_pow₀ le_add_self) (by simpa using h 0 (by omega) 0)]
    exact le_of_eq (by ring)

variable (R) in
theorem eventually_cohomologyLength_le_sum_row {r : ℕ} (T : Polar X r) (a : X.G) (i : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ (E : Cx X R) (j : ℤ), E.hl a (j + i) ≤ C * ∑ l ∈ .Icc (j - C) (j + C), T.row E l := by
  obtain ⟨N, h⟩ := T.axes.exists_cohomologyLength_le_sum a
  filter_upwards [eventually_ge_atTop (N + i)] with C l E j
  grw [← T.cohomologyDim_toLarge, h, Finset.sum_comm]
  simp only [T.cohomologyDim_toLarge]
  refine mul_le_mul' (by norm_cast; omega) (le_of_eq_of_le (Finset.sum_map _ (addLeftEmbedding (j + i)) (T.row E)).symm (Finset.sum_le_sum_of_subset ?_))
  rw [Finset.map_add_left_Icc]; apply Finset.Icc_subset_Icc <;> omega

variable [Algebra k R'] [Algebra K R'] (S : Setting X Y R R') (free : X.torsion X.A = ⊥)
include free

theorem Setting.polarises {a : ℕ} (z : a ≠ 0) (n : ℕ) : X.Polarises (a • X.pol + n • S.x.deg) :=
  ((X.ample_pol.nsmul z).add_generated ((Generated.of_forms S.x.mem S.x.irr_le).nsmul n)).polarises (free.trans_le bot_le)

theorem Setting.eventually_good (g : X.G) : ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, X.O.Good (g + t • X.pol + u • S.x.deg) := by
  filter_upwards [X.ample_pol.eventually_H_eq_bot_uniform (M := X.O) .of_finite g {S.x.deg} (by simpa using Generated.of_forms S.x.mem S.x.irr_le),
    (Set.finite_Iic (Fintype.card (Option S.σ))).eventually_all.2 fun u _ => X.polarises_pol.eventually_good X.O (g + u • S.x.deg)] with t z start u
  have z (u : ℕ) := z (u • S.x.deg) (nsmul_mem (AddSubmonoid.subset_closure (by simp)) u)
  induction u using Nat.strong_induction_on with | _ u ih =>
  obtain l | l := le_or_gt u (Fintype.card (Option S.σ))
  · rw [add_right_comm]; exact start u l
  have sub {n : ℕ} (l : n ≤ u) : g + t • X.pol + u • S.x.deg - n • S.x.deg = g + t • X.pol + (u - n) • S.x.deg := by rw [sub_nsmul _ l]; abel
  refine .of (fun _ _ m => free.le m) (fun c hc => ?_) (z u)
  obtain ⟨v, m, rfl⟩ := Mod.exists_sum_smul (s := S.x.form) S.x.irr_le (fun T => Mod.good_H.2 (by
    simp only [System.form_deg, Finset.sum_const]; rw [sub (T.card_le_univ.trans l.le)]; exact z _)) hc
  exact (X.toH X.A).range.sum_mem fun a _ => Submodule.smul_mem _ _
    (((ih (u - 1) (by omega)).exists (c := v a) (by rw [← sub (by omega), one_smul]; exact m a)).imp fun _ => And.right)

def Setting.Nice (b : Y.G) : Prop := Y.O.Good b ∧ ∀ g, S.j.deg g = b → ∀ᶠ u : ℕ in atTop, X.O.Good (g + u • S.x.deg)

theorem Setting.eventually_nice (b : Y.G) : ∀ᶠ t : ℕ in atTop, S.Nice (b + t • S.j.deg X.pol) := by
  have pol : Y.Polarises (S.j.deg X.pol) := ⟨X.ample_pol.comap S.j S.fibre.deg_surjective, fun {n b} pos m => by
    rw [← Y.O.proj_of_mem m, ← map_nsmul]
    refine S.fibre.induction b (fun c a => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
    obtain ⟨u, w, m, (e : S.j.ring w = Y.O.proj _ (S.j.ring a))⟩ :=
      (S.fibre.eventually_homog (M := X.O) (N := Y.O) S.j.ring.toSemilinearMap S.j.map_mem (n • X.pol) a).exists
    rw [map_smul, ← e]
    exact Submodule.smul_of_tower_mem _ c (Ideal.radical_le_radical_iff.2 S.fibre.irr_le
      (Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ ((S.polarises free pos.ne' u).mem_radical m))))⟩
  obtain ⟨a, rfl⟩ := S.fibre.deg_surjective b
  filter_upwards [pol.eventually_good Y.O (S.j.deg a), S.eventually_good free a] with t y x
  refine ⟨y, fun g e => ?_⟩
  obtain ⟨n, e⟩ := (S.fibre.deg_eq_zero (g := g - (a + t • X.pol))).1 (by simp [e])
  filter_upwards [eventually_ge_atTop (-n).toNat] with u l
  convert x (u + n).toNat using 1
  rw [← natCast_zsmul _ (Int.toNat _), Int.toNat_of_nonneg (by omega), add_smul, e, natCast_zsmul]; abel

theorem Setting.exists_polars [IsScalarTower k K R'] : ∃ (r : ℕ) (T : ℕ → Polar X (r + 1)) (C : ℕ), (∀ n, (T n).deg = X.pol + n • S.x.deg) ∧ ∃ C' : ℕ,
    ∀ (n : ℕ) (E : Cx X R) (j : ℤ), (n + 1) ^ Fintype.card S.σ * (polar Y).row (S.cx.obj E) j ≤ C' * ∑ l ∈ .Icc (j - C) (j + C), (T (n + 1)).row E l := by
  let P := (space k (Option S.σ)).prod X
  let f n : Variety.Map X P := (powers S.x n).map.pair (.id X)
  have deg n (l : ℤ) g : (f n).deg (l, g) = g + l • n • S.x.deg := add_comm ..
  have (n : ℕ) : (f n).Affine := ⟨(Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_right)).trans <| Ideal.map_le_iff_le_comap.2 <| Ideal.map_le_iff_le_comap.2 fun a m =>
    Ideal.le_radical (Set.mem_of_eq_of_mem congr($(Map.snd_pair (powers S.x n).map (.id X)).ring a) m)⟩
  obtain ⟨r, z, mem, le⟩ := ((Generated.of_forms (X := space k (Option S.σ)) (ordinary_space k _).mem (Ideal.le_radical.trans (ordinary_space k _).irr.le)).prod
    X.generated_pol).exists_forms
  let Z : Polar P (r + 1) := ⟨⟨((1 : ℤ), X.pol), Fin.cons 0 (Fin.cons 0 z), Fin.cases (zero_mem _) (Fin.cases (zero_mem _) mem),
    le.trans (Ideal.radical_mono (Ideal.span_mono (by simp)))⟩,
    (ordinary_space k _).polarises.prod X.polarises_pol⟩
  let T n : Polar X (r + 1) := ⟨Z.toSystem.pullback (f n), by simpa [Z, deg] using S.polarises free one_ne_zero n⟩
  have row n (E : Cx X R) : Z.row ((Cx.push R (f n)).obj E) = (T n).row E := by unfold Polar.row; simp [T]
  choose g e using fun a : ℕ => S.fibre.deg_surjective (a • (polar Y).deg)
  set N := Fintype.card S.σ
  obtain ⟨C, h⟩ := ((Finset.range (Y.width + 1 + 1)).eventually_all.2 fun a _ => (Set.finite_Iic N).eventually_all.2 fun l _ =>
    (Set.finite_Iic N).eventually_all.2 fun i _ => eventually_cohomologyLength_le_sum_row R Z ((l : ℤ), g a) i).exists
  refine ⟨r, T, C, fun n => (deg ..).trans (by simp), (Y.width + 1 + 1) * (N.factorial * 3 ^ N * C), fun n E j => ?_⟩
  generalize hc : ∑ l ∈ .Icc (j - C) (j + C), (T (n + 1)).row E l = c
  rw [Polar.row, Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (N.factorial * 3 ^ N * (C * c)) fun a m => ?_).trans_eq (by simp [mul_assoc])
  have up := cohomologyLength_add_le_pow_mul (powers S.x (n + 1)) (E := E) (g := g a) (j := j) (c := C * c) fun l p i q => by
    simpa [deg, row, hc] using h a m l p i q ((Cx.push R (f (n + 1))).obj E) j
  refine ENNReal.mul_le_of_forall_lt fun _ p y l => (mul_le_mul' p.le le_rfl).trans ?_
  obtain ⟨b, low⟩ := eventually_atTop.1 (S.eventually_le_cohomologyLength (c := y.toReal) (g := g a) (by rwa [e, ENNReal.ofReal_toReal l.ne_top]))
  have := low ((b + 1) * (n + 1)) (by nlinarith)
  rw [mul_smul] at this
  replace := this.trans (up (b + 1))
  rw [vol, ← mul_div_assoc, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul y.toReal_nonneg, ENNReal.ofReal_toReal l.ne_top, ← Nat.cast_pow,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.div_le_iff (by positivity) (by simp)] at this
  grw [show (2 * (b + 1 : ℕ) + 1 : ℝ≥0∞) ≤ 3 * (b + 1 : ℕ) by norm_cast; omega] at this
  refine (ENNReal.mul_le_mul_iff_right (a := (b + 1) ^ N) (by simp) (by simp)).1 ?_
  convert this using 1 <;> push_cast [mul_pow] <;> ring

end GaussianCohomology.Extend
