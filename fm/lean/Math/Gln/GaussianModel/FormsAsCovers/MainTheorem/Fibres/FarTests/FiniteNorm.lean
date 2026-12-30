import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FibreValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Existence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves Filter NumberField
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Transport (IsAmple size value)
open FormsAsCovers.Summit.Exact (Class point Fit modelConstantsCost)

variable {P Q : Type} [Divisors P] [Divisors Q] {d : ℕ} [NeZero d] {V D : P → ℝ}

variable (P d) in
def finites : Submodule ℝ (PolarisedTester P) where
  carrier := {t | ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {h}, IsAmple (Y.all.rich H) h → ∃ Λ ≥ 0, ∀ E : Y.Cx H, Transport.IsThick E → |value (t H) E| ≤ Λ * size h E}
  zero_mem' := by simp [value]; exact .of_forall fun _ _ _ _ _ _ => ⟨0, by simp⟩
  add_mem' a b := by
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [a, b] with H a b X Y h k
    obtain ⟨⟨_, p, a⟩, _, q, b⟩ := And.intro (a Y k) (b Y k)
    exact ⟨_, add_nonneg p q, fun E t => (abs_add_le ..).trans ((add_le_add (a E t) (b E t)).trans (add_mul ..).ge)⟩
  smul_mem' c _ a := by
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [a] with H a X Y h k
    obtain ⟨_, p, a⟩ := a Y k
    exact ⟨_, mul_nonneg (abs_nonneg c) p, fun E t => (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left (a E t) (abs_nonneg c)).trans (mul_assoc ..).ge)⟩

variable (d) in
def HasSomeNorm (ζ : Class P) (U : P → ℝ) : Prop := ∃ G, IsConvex G ∧ ∀ᶠ T in (whole P).rich, Fit (modelConstantsCost d) T → T.H - G ∈ T.Nef → ∃ a, ζ.HasNorm T U a

theorem hasSomeNorm {ζ : Class P} {H Z κ m B} {σ : Q → P × ℝ} (h : ζ.IsExact V H Z κ m B) (le : modelConstantsCost d ≤ κ) (cH : IsConvex H) (cZ : IsConvex Z) (s : Exact.Pulls σ) :
    HasSomeNorm d (ζ.pull (σ · |>.1)) (point (V ∘ Prod.fst) Prod.snd ∘ σ) :=
  ⟨_, s cZ, ((h.lower le _ σ s).and (Space.eventually_absorbs (Y := whole Q) (s cH))).mono fun _ ⟨h, R, one, big⟩ fit nef => ⟨_, h fit R one big 1 le_rfl (by rwa [one_smul])⟩⟩

theorem polars_exact {p : (convex P).Convex → Prop} (h : ∀ᶠ H in Exact.polarisations P, p H) : ∀ᶠ H in polars P, ∀ H', Deg H' = Deg H → p H' := by
  obtain ⟨S, a, b, c⟩ := mem_countableGenerate_iff.1 h
  choose! f m e using a
  exact ((eventually_countable_ball b).2 fun _ k => polars_mem (Space.mem_div (m k))).mono fun _ l _ eq => c fun A k => e k ▸ eq.ge (l A k)

variable {k : List (Class P × (P → ℝ))}

theorem eventually_theory (h : ∀ x ∈ k, HasSomeNorm d x.1 (point V x.2)) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {h}, IsAmple (Y.all.rich H) h →
    ∃ (T : Sheaves P) (χ : _), T.Div = Deg H ∧ T.C = Cox.const d 0 ∧ T.IsTest (fun _ => True) 1 χ ∧ (∀ x ∈ k, ∃ a, x.1.HasNorm T (point V x.2) a) ∧
      ∃ c ≥ 0, ∀ E : Y.Cx H, Transport.IsThick E → ∃ M, E.obj.chi = Near.hilbertOf H χ M ∧ T.mass M ≤ c * size h E := by
  choose! G cG h using h
  filter_upwards [polars_exact (Exact.eventually_true (d := d) (((eventually_all_finite k.finite_toSet).2 h).mono fun _ h fit x i => h x i fit)),
    (eventually_all_finite k.finite_toSet).2 fun x i => polars_mem (Space.mem_div (cG x i))] with H norm mem X Y h ample
  obtain ⟨c, pos, big⟩ := ((eventually_gt_atTop 0).and ((eventually_all_finite (p := fun x (c : ℝ) => IsConvex (c • h.1 - G x)) k.finite_toSet).2 fun x i =>
    (ample.eventually ⟨_, mem x i⟩).mono fun _ => And.right)).exists
  have more := ample.smul pos
  replace norm (x i) := norm _ (deg_polarOf more) Y x i (Exact.polar_sub_mem (cG x i) (big x i))
  have div : (Exact.theory Y (polarOf more)).Div = Deg H := (div_theory _ Y).trans (deg_polarOf more)
  refine ⟨_, _, div, rfl, Exact.isTest_euler, norm, _, (Transport.cost_twist_constant_pos d c).le, fun E thick => ?_⟩
  obtain ⟨M, rows, along⟩ := exists_changePolarisation more thick
  induction M using Cox.IsomorphismClass.ind with | _ F =>
  have on : FormsAsCovers.Near.ThickOn (Y.all.cox _) (Exact.direction (polarOf more)) F := by
    have e : (theory (polarOf more) Y).Eff (Exact.direction (polarOf more)) := ⟨(div_theory _ Y).ge (Subtype.prop _), Exact.direction_nonneg⟩
    obtain ⟨R, one, dom⟩ := (theory _ Y).exists_dom e.1
    refine squeeze_zero' (.of_forall fun _ => by simp) ?_ (by simpa only [mul_zero] using (along e).const_mul ((theory (polarOf more) Y).cost R))
    filter_upwards [Ioc_mem_nhdsGT one_pos] with δ ⟨p, l⟩
    replace dom := one_mul R ▸ dom.smul (c := δ) (abs_le.2 ⟨by linarith, l⟩)
    refine le_of_eq_of_le ?_ (dom.mass_le one _)
    rw [← Sheaves.cone_twist _ (eff_smul e p.le) dom.div]
    erw [Cox.twist_eq (K := Y.all.cox _) (g := δ • Exact.direction _), Cox.cone_eq (K := Y.all.cox _) (g := δ • Exact.direction _),
      Cox.ob_eq_ob_iff_nonempty_iso.2 ⟨resCongr _ (Mods.twAdd F rfl ≪≫ Mods.twZero _ (add_neg_cancel _))⟩]
    exact Cox.mass_isoClass.symm
  have same : E.obj.chi = Near.hilbertOf (T := Exact.theory Y _) H (fun M => Period.Local.euler M.1) (FormsAsCovers.Near.thickObject _ on) := funext fun g => (rows g).1.symm
  have mass := (rows 0).2
  rw [Submodule.coe_zero, Sheaves.twist_zero, (Transport.isSize_size _).iso (Mods.twZero E rfl)] at mass
  exact ⟨_, same, mass.trans_le (Transport.size_le ample.nef (.refl more.nef) E)⟩

theorem exists_test {T : Sheaves P} {H a χ} (div : T.Div = Deg H) (const : T.C = Cox.const d 0) (test : T.IsTest (fun _ => True) a χ)
    (norm : ∀ x ∈ k, ∃ a, x.1.HasNorm T (point V x.2) a) : ∃ b t, T.IsTest (fun _ => True) b t ∧ ∀ M, lifts V d H k (Near.hilbertOf H χ M) = Near.hilbertOf H t M := by
  induction k with
  | nil => exact ⟨_, _, test, fun _ => rfl⟩
  | cons x k i =>
    obtain ⟨⟨a, t, test, eq⟩, b, le⟩ := And.intro (i fun y m => norm y (.tail _ m)) (norm x (.head _))
    obtain ⟨lim, new⟩ := (le.mono (le_abs_self b)).isTest (abs_nonneg b) test
    exact ⟨_, _, new, fun M => by rw [lifts_cons, eq, Near.lifted_eq div, ← funext fun M => hilbertTest_eq div const (lim M)]; rfl⟩

theorem lineTest_finite (h : ∀ x ∈ k, HasSomeNorm d x.1 (point V x.2)) (D l) : (lineTest V D d · k l) ∈ finites P d := by
  filter_upwards [eventually_theory h] with H all X Y h ample
  obtain ⟨T, χ, div, const, test, norm, c, pos, each⟩ := all Y ample
  obtain ⟨a, t, test, eq⟩ := exists_test div const test norm
  obtain ⟨b, final⟩ := thick_top.exists_op test (points l * .X (strict D (k.map (·.2) ++ l)))
  refine ⟨b * c, mul_nonneg final.2 pos, fun E thick => ?_⟩
  obtain ⟨M, same, le⟩ := each E thick
  rw [value, lineTest, LinearMap.comp_apply, LinearMap.comp_apply, same, eq, ← const]
  erw [derive_eq div]
  rw [LinearMap.proj_apply, Submodule.coe_zero, Sheaves.twist_zero, mul_assoc]
  exact (final.le trivial).trans (mul_le_mul_of_nonneg_left le final.2)

end FormsAsCovers.Summit.Fibres
