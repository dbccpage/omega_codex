import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.Continuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ExactTest

noncomputable section

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory

set_option backward.isDefEq.respectTransparency false
open Filter Topology Transport Fibres FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (Class TheoryConstantsCost modelConstantsCost polarisations eventually_deg exists_fit_thickSheaves point)
open Grand.Limit (Divisors IsConvex majorant_pos)
open FormsAsCovers.Near (thickSheaves thickObject mass_thickObject)
open FormsAsCovers.Near.Line (pt)
open MvPolynomial (rename)
open Robustness.Hodge (thinOf)
open Layers (DegreeFunctionEnd Mild Within)
open FormsAsCovers.Summit.Near (hilbertOf lifted)

variable {P Q I : Type} [Divisors P] [Divisors Q] {d m n : ℕ} [NeZero d] [Grand.HasField n] {X : Summit.Model Q d} {V : P → ℝ} {U Z : P × ℝ → ℝ} {B R : ℝ}

structure IsTheory (d : ℕ) [NeZero d] (T : FormsAsCovers.Tests.Sheaves Q) {H : (Summit.convex Q).Convex} (p : Deg H) : Prop where
  div : T.Div = Deg H
  const : T.C = Cox.const d 0
  polar : T.H = p.1
  fitTheory : Summit.Exact.Fit (modelConstantsCost d) T
  nef {v} : IsConvex v → v ∈ Deg H → v ∈ T.Nef
  under {R : ℝ} {u} : 0 ≤ R → IsConvex u → IsConvex (R • p.1 - u) → R • T.H - u ∈ T.Nef

theorem IsAlong.exists_theory {Y : X.Over} {H} {p : Deg H} {W : Type} [Ring W] [Algebra ℚ W] [RamanujanBound.BigLength W] {E : (Y.all.axes H).Mod W} (along : IsAlong E)
    (am : IsAmple (Y.all.rich H) p) (big : Grand.Limit.majorant ∈ Deg H) : ∃ (T : _) (M : T.Ob), IsTheory d T p ∧ T.mass M = Transport.size p E ∧
      (∀ ⦃Φ : DegreeFunctionEnd H⦄ ⦃x⦄, Within Φ M x → |Φ E.obj.chi 0| ≤ x) ∧ ∀ ⦃y : Deg H⦄ ⦃θ : ℝ⦄, 0 ≤ y.1 → θ ≤ 2⁻¹ → Dom (Y.all.rich H) (θ • p) y →
        T.mass (T.cone y M) ≤ cost d 1 * ((1 + cost d 1) * thinOf p θ E) := by
  have eq := deg_polarOf am
  have same : SameDegrees (polarOf am) H id := ⟨p.2, am⟩
  have chi := (Summit.Model.Shift.refl Y).chi_directImage same E
  have mass := (size_polar _).symm.trans ((Summit.Model.Shift.refl Y).size_directImage same E _)
  have loss {y : Deg (polarOf am)} (y0 : 0 ≤ y.1) := (Summit.Model.Shift.refl Y).defect_directImage same E ((Summit.convex Q).polar _) (Y.all.one y0)
  have thick := ((Summit.Model.Shift.refl Y).isAlong_cx same along).thickOn (γ := ⟨_, eq.ge big⟩) fun x => (majorant_pos x).le
  generalize ((Summit.Model.Shift.refl Y).cx same).obj E = M at chi mass loss thick
  let T := thickSheaves W (Y.all.cox (polarOf am)) (Y.all.regular _) ⟨_, eq.ge big⟩
  have t := Cox.isTest_chi (R := W) (Y.all.cox (polarOf am)) (Y.all.regular _) fun _ => True
  refine ⟨T, thickObject _ thick, ⟨(div_theory _ Y).trans eq, rfl, rfl, (exists_fit_thickSheaves d 0).choose_spec _ _ _ _ (fun p => (majorant_pos p).le) fun g => by
    obtain ⟨U, c, le⟩ := Summit.Model.exists_convex_ge g
    exact (Divisors.exists_le c).imp fun _ l p => (le p).trans ((le_abs_self _).trans (l p)), fun c m => ⟨⟨_, eq.ge m⟩, c, rfl⟩,
    fun {R u} z c k => Y.all.nef_of_dom (u := R • (polarOf am).1 - u) W z k (by simpa)⟩, (mass_thickObject _).trans mass, fun Φ x h => ?_, fun ⟨y, i⟩ θ y0 half small => ?_⟩
  · refine le_of_eq_of_le (congrArg (|Φ · 0|) (funext fun g => ?_)) ((h (χ := fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0) one_pos
      ⟨fun _ _ _ e => t.additive e, zero_le_one, fun {M} => t.le (M := M.1)⟩).trans_eq (one_mul x))
    change _ = Period.Local.euler ((theoryOf (polarOf am) W Y).twist g (Cox.ob M))
    erw [Cox.twist_eq (K := Y.all.cox (polarOf am)) (g := Submodule.inclusion eq.ge g), Period.Local.euler_ob_eq_chi, Grand.GradedComplexes.chi_twist, zero_add, chi]; rfl
  let y : Deg (polarOf am) := ⟨y, eq.ge i⟩
  have dom : Dom (Y.all.rich (polarOf am)) (θ • (Summit.convex Q).polar (polarOf am)) y := ⟨small.1, small.2⟩
  change ((theoryOf (polarOf am) W Y).cone ((Y.all.cox _).ord y) (Cox.ob M)).mass ≤ _
  rw [show (theoryOf (polarOf am) W Y).cone ((Y.all.cox _).ord y) (Cox.ob M) = (Cox.ob M).cone ((Y.all.cox _).form y) from
    congrArg (fun g => (Cox.ob M).cone ((Y.all.cox _).form g)) (Cox.deg_ord ..), Cox.cone_isoClass, Cox.twist_isoClass, Cox.mass_isoClass, ← size_polar]
  refine (Transport.size_tw (K := 1) ample_polar.nef (dom.of_le ample_polar.nef (by linarith only [half])).neg _).trans ?_
  rw [Robustness.Hodge.size_res]
  refine mul_le_mul_of_nonneg_left (((congrArg (Transport.loss _ _ · M) (ite_eq_left y0)).trans (loss (y := y) y0)).trans_le ?_) (cost_twist_constant_pos d 1).le
  rw [map_one]
  exact (loss_le_thin (U := injective Y H) ⟨_, 1, Y.all.one y0, isUnit_one, rfl⟩ (Filtration.of_mem ..)).trans (Robustness.Hodge.thin_le_thinOf am.nef small (by linarith only [half]) E)

section
variable (d V) (H : (Summit.convex Q).Convex) (N : ℝ)

def factorOp (x : Class P × (Q → P × ℝ)) : DegreeFunctionEnd H := N • lifted (hilbertTest H d (x.1.pull (x.2 · |>.1)) (point (V ∘ Prod.fst) Prod.snd ∘ x.2))
def lineOp (υ : Q → ℝ) : DegreeFunctionEnd H := N • Fibres.derive H (Cox.const d 0) (.X υ⁺)

def product (k : List (Class P × (Q → P × ℝ))) (l : List (Q → ℝ)) : Test H := .proj 0 ∘ₗ ((l.map (lineOp d H N)).prod * (k.map (factorOp d V H N)).prod)

variable {d V H N}

theorem moved_product {ρ : Q → Q} (keeps : ∀ u, u ∘ ρ ∈ Deg H ↔ u ∈ Deg H) (k) {l} (fix : ∀ υ ∈ l, υ ∘ ρ = υ) :
    ExactTestTheory.moved ρ (product d V H N k l) = product d V H N (k.map fun x => (x.1, x.2 ∘ ρ)) l := by
  have zero : relabel ρ (0 : Deg H) = 0 := dite_eq_left (zero_mem (Deg H))
  have all {α : Type} {f g : α → DegreeFunctionEnd H} {l : List α} (h : ∀ a ∈ l, ∀ F, f a (F ∘ relabel ρ) = g a F ∘ relabel ρ) (F) : (l.map f).prod (F ∘ relabel ρ) = (l.map g).prod F ∘ relabel ρ := by
    induction l with
    | nil => rfl
    | cons a l ih => exact (congrArg (f a) (ih (h · <| .tail _ ·))).trans (h a (.head _) _)
  refine LinearMap.ext fun F => (congrFun ((congrArg _ (all (g := fun x => factorOp d V H N (x.1, x.2 ∘ ρ)) (fun x _ F => funext fun g => ?_) F)).trans
    (all (g := lineOp d H N) (fun υ m F => congrArg (N • ·) ((derive_relabel keeps ..).trans ?_)) _)) 0).trans ?_
  · have add (a b : Deg H) : relabel ρ (a + b) = relabel ρ a + relabel ρ b := by simp only [relabel, dite_eq_left ((keeps _).2 (Subtype.prop _))]; rfl
    have : (fun a => F (relabel ρ (a + g))) = (F <| · + relabel ρ g) ∘ relabel ρ := funext fun _ => congrArg F (add ..)
    change N • Fibres.exists_linearLimit.choose (fun _ => derive H _ _ (fun a => F (relabel ρ (a + g))) 0) =
      N • Fibres.exists_linearLimit.choose fun _ => derive H _ _ (F <| · + relabel ρ g) 0
    refine congrArg (N • Fibres.exists_linearLimit.choose ·) (funext fun j => ?_)
    rw [this, derive_relabel keeps, ← Class.pull_poly, Class.pull_pull, Function.comp_apply, zero]; rfl
  · rw [MvPolynomial.rename_X, show υ⁺ ∘ ρ = υ⁺ from congrArg (·⁺) (fix υ m)]; rfl
  rw [Function.comp, zero, product, List.map_map]; rfl

end

variable (d) in
theorem exists_lines : ∃ b, ∀ {T : FormsAsCovers.Tests.Sheaves Q} {H} {p : Deg H} {N : ℝ} {υ : Q → ℝ}, IsTheory d T p → 0 < N → IsConvex υ⁺ → υ⁺ ∈ Deg H → IsConvex (p.1 - N • υ⁺) →
    Mild T (lineOp d H N υ) b ∧ T.Dom N⁻¹ υ⁺ := by
  obtain ⟨n, price⟩ := FormsAsCovers.Tests.Sheaves.price_exists_degreeNormBound_eq_pow (Cox.const d 0)
  refine ⟨2 ^ n, fun {T H p N υ} S pos cv mem low => ?_⟩
  have dom {c : ℝ} (z : 0 ≤ c) : T.Dom c (c • N • υ⁺) := by
    rw [FormsAsCovers.Tests.Objects.Dom, S.polar]
    have deg := (Deg H).smul_mem c ((Deg H).smul_mem N mem)
    refine ⟨S.nef ?_ (add_mem ((Deg H).smul_mem c p.2) deg), S.nef ?_ (sub_mem ((Deg H).smul_mem c p.2) deg)⟩
    · exact ((low.add (cv.const_mul (add_pos pos pos).le)).const_mul z).congr fun _ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [← smul_sub]; exact Divisors.smul_mem z low
  refine ⟨(Mild.smul (a := N⁻¹ * 2 ^ n) (S.const ▸ .of_norm S.div (fun c χ t M _ => ?_) (by positivity)) pos).mono (mul_inv_cancel_left₀ pos.ne' _).le,
    inv_smul_smul₀ pos.ne' υ⁺ ▸ dom (inv_pos.2 pos).le⟩
  have := (FormsAsCovers.Tests.Sheaves.thick_top.isTest_smul t le_rfl (dom zero_le_one) N⁻¹).le (M := M) trivial
  rwa [one_smul, inv_smul_smul₀ pos.ne', price _ S.const, mul_one, abs_of_pos (inv_pos.2 pos), ← mul_assoc] at this

variable (U Z R) in
def Bears (p : Q → ℝ) (N : ℝ) (σ : Q → P × ℝ) : Prop := IsConvex (R • p - U ∘ σ) ∧ IsConvex (p - N • Z ∘ σ) ∧ IsConvex (p - N • pt ∘ σ)

theorem eventually_theory {q : FormsAsCovers.Tests.Sheaves Q → Prop} (h : ∀ᶠ T in (FormsAsCovers.Near.Copy.whole Q).rich, q T) : ∀ᶠ H in polarisations Q, ∀ ⦃T⦄ ⦃p : Deg H⦄, IsTheory d T p → q T :=
  let ⟨_, sub, count, k⟩ := Space.exists_countable_of_eventually_rich h
  ((eventually_countable_ball count).2 fun _ m => eventually_deg (sub m)).mono fun _ h T _ S => k T fun u m => S.nef (sub m) (h u m)

variable (cU : IsConvex U) (cZ : IsConvex Z) (one : 1 ≤ R) (pos : 0 < B)
include cU cZ one pos

theorem eventually_mild {x : Class P × (Q → P × ℝ)} (h : x.1.IsExact V U Z (modelConstantsCost d) m B) (s : Summit.Exact.Pulls x.2) :
    ∀ᶠ H in polarisations Q, ∀ ⦃T⦄ ⦃p : Deg H⦄ ⦃N⦄, IsTheory d T p → 1 ≤ N → Bears U Z R p.1 N x.2 → Mild T (factorOp d V H N x) (B * R ^ (m + 1)) :=
  (eventually_theory (d := d) (h Q _ s)).mono fun H h T p N S large bears => by
    have := (Mild.of_limit S.div (h S S.fitTheory R one (S.under (by positivity) (s cU) bears.1) N large (by
      simpa only [one_smul] using S.under zero_le_one (Divisors.smul_mem (by positivity) (s cZ)) ((one_smul ℝ p.1).symm ▸ bears.2.1))) (by positivity)).smul (one_pos.trans_le large)
    rw [S.const] at this
    exact this.mono (le_of_eq (by field_simp))

variable {k : List (Class P × (Q → P × ℝ))} {l : List (Q → ℝ)} (exact : ∀ x ∈ k, x.1.IsExact V U Z (modelConstantsCost d) m B ∧ Summit.Exact.Pulls x.2) (lines : ∀ υ ∈ l, IsConvex υ⁺)
include exact lines

theorem exists_full : ∃ b, ∃ S ∈ polarisations Q, ∀ (X : Summit.Model Q d) {I : Type} {f : Filter I} {H : I → _} {p : ∀ i, Deg (H i)} {N : I → ℝ},
    (∀ᶠ i in f, H i ∈ S ∧ IsAmple (X.self.all.rich (H i)) (p i) ∧ 1 ≤ N i ∧ (∀ υ ∈ l, IsConvex ((p i).1 - N i • υ⁺)) ∧ ∀ x ∈ k, Bears U Z R (p i).1 (N i) x.2) →
      HasFull X f p (fun i => product d V (H i) (N i) k l) b := by
  obtain ⟨b, spare⟩ := exists_lines (Q := Q) d
  refine ⟨b ^ l.length * (B * R ^ (m + 1)) ^ k.length, _, (eventually_deg Divisors.majorant_mem).and ((l.finite_toSet.eventually_all.2 (eventually_deg <| lines · ·)).and
    (k.finite_toSet.eventually_all.2 fun x i => eventually_mild cU cZ one pos (exact x i).1 (exact x i).2)), fun X I f H p N fits => fits.mono ?_⟩
  intro i ⟨⟨big, deg, mild⟩, am, large, points, bears⟩ W _ _ _ E along
  obtain ⟨T, M, S, mass, value, -⟩ := along.exists_theory am big
  have h := Mild.prod fun x i => mild x i S large (bears x i)
  exact (value ((Mild.prod fun υ i => (spare S (one_pos.trans_le large) (lines υ i) (deg υ i) (points υ i)).1).3 h.1 (h.within M))).trans_eq (by rw [mass, mul_assoc])

theorem exists_steady {pr : P → Graph.Pair n} (calm : ∀ x ∈ k, x.1.HasSmallDefect pr V U Z (modelConstantsCost d)) {ε : ℝ} (z : 0 < ε) : ∃ Λ > 0, ∃ β ∈ 𝓝 1, ∀ ⦃ρ : Q → Q⦄, (∀ υ ∈ l, υ ∘ ρ = υ) →
    (∀ x ∈ k, ∃ g ∈ β, g ∈ Grand.linearGL n ∧ FormsAsCovers.Summit.Exact.Slope.Moved pr g x.2 (x.2 ∘ ρ)) → ∃ S ∈ polarisations Q,
    ∀ (X : Summit.Model Q d) {I : Type} {f : Filter I} {H : I → _} {p : ∀ i, Deg (H i)} {N : I → ℝ}, Tendsto N f atTop →
      (∀ᶠ i in f, H i ∈ S ∧ (∀ v, v ∘ ρ ∈ Deg (H i) ↔ v ∈ Deg (H i)) ∧ IsAmple (X.self.all.rich (H i)) (p i) ∧ (∀ υ ∈ l, IsConvex ((p i).1 - N i • υ⁺)) ∧
        ∀ x ∈ k, Bears U Z R (p i).1 (N i) x.2 ∧ Bears U Z R (p i).1 (N i) (x.2 ∘ ρ)) →
      HasLinear X f p (fun i => product d V (H i) (N i) k l - ExactTestTheory.moved ρ (product d V (H i) (N i) k l)) ε Λ := by
  obtain ⟨b, spare⟩ := exists_lines (Q := Q) d
  obtain ⟨c, c1, first, second⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop b).and (eventually_ge_atTop (B * R ^ (m + 1))))).exists
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt z (c ^ l.length * c ^ k.length * k.length)
  choose! A A0 C h using fun x i => calm x i R one η η0
  obtain ⟨N₀, h⟩ := (k.finite_toSet.eventually_all.2 h).exists
  obtain ⟨K, K0, top⟩ := ((eventually_gt_atTop 0).and (k.finite_toSet.eventually_all.2 fun x _ => eventually_ge_atTop (C x))).exists
  have c₁ := cost_twist_constant_pos d 1
  refine ⟨c ^ l.length * c ^ k.length * (k.length + 1) * (K * (cost d 1 * (1 + cost d 1))), by positivity, _, k.finite_toSet.eventually_all.2 h, fun ρ fix moves => ?_⟩
  choose! g near lin moves using moves
  refine ⟨_, (eventually_deg Divisors.majorant_mem).and ((l.finite_toSet.eventually_all.2 (eventually_deg <| lines · ·)).and (k.finite_toSet.eventually_all.2 fun x i =>
    ((eventually_mild cU cZ one pos (exact x i).1 (exact x i).2).and (eventually_mild (x := (x.1, x.2 ∘ ρ)) cU cZ one pos (exact x i).1 (moves x i).right)).and
      ((eventually_deg ((exact x i).2 Summit.Exact.convex_pt)).and (eventually_theory (d := d) (near x i x i (lin x i) Q _ _ (moves x i)))))), ?_⟩
  intro X I f H p N lim fits θ mθ
  have θ0 := half_pos mθ.1
  filter_upwards [fits, lim.eventually_ge_atTop N₀, lim.eventually_ge_atTop 1, k.finite_toSet.eventually_all.2 fun x _ => lim.eventually_ge_atTop (A x / (θ / 2))]
    with i ⟨⟨big, deg, each⟩, keeps, am, points, bears⟩ late large far Y W _ _ _ E along
  obtain ⟨T, M, S, mass, value, cone⟩ := along.exists_theory am big
  have N0 := one_pos.trans_le large
  have own (x j) := ((each x j).1.1 S large (bears x j).1).mono second
  have other (x j) := ((each x j).1.2 S large (bears x j).2).mono second
  have diff (x) (j : x ∈ k) : Within (factorOp d V (H i) (N i) x - factorOp d V (H i) (N i) (x.1, x.2 ∘ ρ)) M
      (η * Transport.size (p i) E + K * (cost d 1 * ((1 + cost d 1) * thinOf (p i) (θ / 2) E))) := .of_one fun χ test => by
    have cpt := (exact x j).2 Summit.Exact.convex_pt
    have nef {σ} (s : Summit.Exact.Pulls σ) (h : Bears U Z R (p i).1 (N i) σ) : R • T.H - U ∘ σ ∈ T.Nef ∧ T.H - N i • Z ∘ σ ∈ T.Nef := ⟨S.under (by positivity) (s cU) h.1, by
      simpa only [one_smul] using S.under zero_le_one (Divisors.smul_mem N0.le (s cZ)) ((one_smul ℝ (p i).1).symm ▸ h.2.1)⟩
    change |N i • Layers.limit _ _ _ _ 0 - N i • Layers.limit _ _ _ _ 0| ≤ _
    rw [Layers.limit_apply, Layers.limit_apply, ← smul_sub, ← map_sub, ← map_smul]
    refine Layers.abs_limit_le (((each x j).2.2 S S.fitTheory _ late (by rintro _ (rfl | rfl); exacts [nef (exact x j).2 (bears x j).1, nef (moves x j).right (bears x j).2])
      (spare (υ := (x.2 · |>.2)) S N0 cpt (each x j).2.1 (bears x j).1.2.2).2).mono fun e h => le_trans (le_of_eq ?_) ((h χ M test).trans (add_le_add (congrArg _ mass).le
        (mul_le_mul (top x j) (cone (y := A x • ⟨_, (each x j).2.1⟩) (fun _ => mul_nonneg (A0 x j).le (le_max_right ..)) (by linarith only [mθ.2]) (.of_nef (cpt.const_mul (A0 x j).le)
          ((((bears x j).1.2.2.const_mul θ0.le).add (cpt.const_mul (sub_nonneg.2 ((div_le_iff₀ θ0).1 (far x j))))).congr fun q => by
            change _ = θ / 2 * (p i).1 q - A x * _; dsimp; ring))) (T.mass_nonneg _) K0.le))))
    have poly (σ : Q → P × ℝ) : (x.1.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ σ) e = rename (· ∘ σ) (x.1.line V e) := by
      rw [Class.line, ← Class.pull_poly, Class.pull_pull]; rfl
    rw [← Layers.derive_apply S.div, map_sub, S.const, ← poly, ← poly]
    exact (abs_mul ..).trans (congrArg (· * _) (abs_of_pos N0))
  rw [moved_product keeps k fix]
  refine le_trans (le_of_eq (by rw [mul_sub, product, product, List.map_map]; rfl)) ((value ((Mild.prod fun υ j => (spare S N0 (lines υ j) (deg υ j) (points υ j)).1.mono first).3
    (sub_mem (Mild.prod own).1 (Mild.prod other).1) (Mild.change S.div c1 own other diff))).trans ?_)
  have := Transport.size_nonneg (p i) E; have : 0 ≤ thinOf (p i) (θ / 2) E := thin_nonneg ..
  grw [← small, ← lt_add_one (k.length : ℝ)]
  exact le_of_eq (by simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]; ring)

end FormsAsCovers.Summit.Robustness.ExactTestTheory
