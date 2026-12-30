import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.UniformPolynomialNorms

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Main Joint Transport
open Real (exp)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : Fibres.FactorWithLines C.pr C.total X} {s : ℝ}

set_option maxHeartbeats 800000 in
theorem thick_on_majorant_of_soft {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {H} {h : Deg H} {E : (Y.all.axes H).Mod R} (am : IsAmple (Y.all.rich H) h) (le : majorant ≤ h.1)
    (soft : Spare.IsSoft h E) : Scales.IsThickOnMajorant E := by
  have pos : 0 ≤ h.1 := fun p => (Grand.Limit.majorant_pos p).le.trans (le p)
  obtain ⟨c, top, -⟩ := (Exact.direction H).2
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (IsConvex.exists_size top) (IsConvex.exists_size H.2)
  have := a.nonneg; have := b.nonneg; have := cost_twist_constant_pos d 1
  obtain ⟨M, M0, below⟩ : ∃ M > (0 : ℝ), (Exact.direction H).1 ≤ M • h.1 := ⟨A + |c| * B + 1, by positivity, fun p => by
    have x : c * H.1 p + (Exact.direction H).1 p ≤ _ := le_of_abs_le (a p)
    change _ ≤ _ * h.1 p
    grw [← le p]; linarith only [x, Grand.Limit.majorant_pos p, neg_le_of_abs_le ((abs_mul c _).trans_le (mul_le_mul_of_nonneg_left (b p) (abs_nonneg c)))]⟩
  obtain ⟨K, dom⟩ := (am.eventually (M • h - Exact.direction H)).exists
  refine (Scales.thick_on_majorant_iff am).2 (squeeze_zero' (.of_forall fun _ => size_nonneg ..) ?_ (tendsto_stretch soft (1 + cost d 1) M0))
  filter_upwards [eventually_mem_nhdsWithin, Layers.Family.eventually_mul K one_pos] with δ (δ0 : 0 < δ) small
  have Z0 : 0 ≤ (δ • Exact.direction H).1 := smul_nonneg δ0.le Exact.direction_nonneg
  replace dom := dom.smul δ0.le
  rw [smul_smul, smul_sub, smul_smul, mul_comm δ, mul_comm δ] at dom
  have key := equation_le (X := X) (Z := δ • Exact.direction H) (G := (M * δ) • h) (E := E) am Z0
    ((smul_le_smul_of_nonneg_left below δ0.le).trans_eq (show _ = (M * δ) • h.1 by module)) (dom.of_le am.nef small.le)
  rw [Robustness.Hodge.size_res, Tests.Cox.form_g]; exact (congrArg (loss _ _ · E) (ite_eq_left Z0)).trans_le key

theorem isBounded (sound : IsSound w) {k} (e : k.map Prod.fst = w.l) : IsBounded w s k := by
  obtain ⟨⟨B, B0, raws⟩, n, price⟩ := And.intro (exists_areUnreducedClasses sound) (Tests.Sheaves.price_exists_degreeNormBound_eq_pow (Tests.Cox.const d 0))
  obtain ⟨f, raw⟩ := raws s k e
  refine ⟨(2 ^ n) ^ (spare w s).length * ((B + 1) * exp (s ^ 2) ^ (Grand.frank G.n - 1 + 1)) ^ f.length, ?_⟩
  filter_upwards [Scales.eventually_stage (d := d) (f.finite_toSet.eventually_all.2 fun x _ => x.exact.choose_spec.2 P _ (x.pulls 1))] with _ stage
  rintro S rfl low heavy
  filter_upwards [S.lim.eventually_ge_atTop 1] with i one
  replace low : majorant ≤ (S.fits.family.h i).1 := le_add_of_le_of_nonneg low (smul_nonneg (S.pos i).le S.nonneg)
  refine ⟨S.fits.family.ample i, fun p => (Grand.Limit.majorant_pos p).le.trans (low p), by positivity, fun Y R _ _ _ E soft => ?_⟩
  obtain ⟨T, all⟩ := stage (F := Y.all) R (S.fits.family.ample i)
  obtain ⟨M, -, mass, chi⟩ := T.exists_out (thick_on_majorant_of_soft (S.fits.family.ample i) low soft)
  have fits := raw.fits heavy; have N0 := S.pos i
  have factor (x) (m : x ∈ f) : Layers.Mild T.T (x.op S.fits.family 1 i) ((B + 1) * exp (s ^ 2) ^ (Grand.frank G.n - 1 + 1)) := by
    obtain ⟨b0, le⟩ := x.exact.choose_spec.1
    have : (x.ζ.pull id).HasNorm .. := all x m T.fit _ (Real.one_le_exp (sq_nonneg s)) (T.sub_mem (x.pulls 1 x.convex.1) (fits.2 x m i).1) _ one
      (one_smul ℝ T.T.H ▸ T.sub_mem ((x.pulls 1 x.convex.2).const_mul N0.le) (by simpa only [one_mul, one_smul] using! (fits.2 x m i).2))
    rw [Exact.Class.pull_id] at this
    replace this := (Layers.Mild.of_limit T.div this (by positivity)).smul (mul_pos one_pos N0)
    rw [T.const] at this
    exact this.mono (le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_right (le.trans (lt_add_one B).le) (by positivity)))
  have line (υ) (m : υ ∈ spare w s) : Layers.Mild T.T (S.N i • Fibres.derive S.H (Tests.Cox.const d 0) (.X υ⁺)) (2 ^ n) := by
    have dom := (fits.line υ (List.mem_append_right _ m)).mono inv_one.le
    refine (Layers.Mild.smul (a := (S.N i)⁻¹ * 2 ^ n) (T.const ▸ .of_norm T.div (fun c χ t M _ => ?_) (by positivity)) N0).mono (le_of_eq (by field_simp))
    have := (Tests.Sheaves.thick_top.isTest_smul (u := S.N i • υ⁺) t le_rfl (by
      rw [Tests.Objects.Dom, T.polar]
      exact ⟨T.nef.2 ⟨(dom i).1, ((1 : ℝ) • S.fits.family.h i + dom.deg i).2⟩, T.nef.2 ⟨(dom i).2, ((1 : ℝ) • S.fits.family.h i - dom.deg i).2⟩⟩) (S.N i)⁻¹).le (M := M) trivial
    rwa [inv_smul_smul₀ N0.ne', price _ T.const, mul_one, abs_of_pos (a := _⁻¹) (by positivity), ← mul_assoc] at this
  have := (Layers.Mild.prod line).3 (Layers.Mild.prod factor).1 ((Layers.Mild.prod factor).within M) one_pos (T.test _)
  rw [T.chi, chi, mass, one_mul, ← mul_assoc] at this
  rwa [← raw.test]

end FormsAsCovers.Summit.Far.Long
