import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FiniteNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FrameExtension

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves Filter Topology
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Exact (Class point)
open FormsAsCovers.Summit.Near (hilbertOf)
open MvPolynomial (rename)

variable {P Q : Type} [Divisors P] [Divisors Q] {d e : ℕ} [NeZero d] [NeZero e] {V D : P → ℝ} {σ : Q → P} {H : (convex P).Convex} {H' : (convex Q).Convex}
  {k : List (Class P × (P → ℝ))} {l : List (P → ℝ)}

omit [Divisors P] [Divisors Q] in
theorem strict_pull : ∀ l, strict (D ∘ σ) (l.map (· ∘ σ)) = strict D l ∘ σ
  | [] => rfl
  | υ :: l => congrArg (fun R => (R - υ ∘ σ ⊔ 0) ⊔ 0) (strict_pull l)

omit [Divisors P] [Divisors Q] in
theorem point_pull (υ) : point (V ∘ σ) (υ ∘ σ) = point V υ ∘ σ := funext fun _ => by simp [point]

section
variable (π : Deg H →ₗ[ℝ] Deg H') (eq : ∀ g, (π g).1 = g.1 ∘ σ)
include eq

theorem derive_pull (C) {θ} (m : ∀ u ∈ MvPolynomial.vars θ, u ∈ Deg H) (F) : derive H C θ (F ∘ π) = derive H' C (rename (· ∘ σ) θ) F ∘ π := by
  let φ := AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ π.toAddMonoidHom
  have one (x) : translate H x (F ∘ π) = translate H' (φ x) F ∘ π := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]; rfl
    | single g c => ext; simp [translate, φ]
  refine (one _).trans (congrArg (translate H' · F ∘ π) ?_)
  change φ (MvPolynomial.aeval _ θ) = MvPolynomial.aeval _ (rename _ θ)
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_rename]
  refine MvPolynomial.eval₂Hom_congr' rfl (fun u i _ => (Polynomial.aeval_algHom_apply ..).symm.trans (congrArg (Polynomial.aeval · _) ?_)) rfl
  have a := neg_mem (m u i)
  have b : -(u ∘ σ) ∈ Deg H' := Set.mem_of_eq_of_mem (eq ⟨_, a⟩).symm (π _).2
  rw [difference, difference, dite_eq_left a, dite_eq_left b, ← show π ⟨_, a⟩ = ⟨_, b⟩ from Subtype.ext (eq _), map_sub, map_one]; simp [φ]

variable {T : Sheaves P} {T' : Sheaves Q} (div : T.Div = Deg H) (div' : T'.Div = Deg H') {a a' : ℝ} {χ : T.Ob → ℝ} {χ' : T'.Ob → ℝ} {M : T.Ob} {M' : T'.Ob}
  (test : T.IsTest (fun _ => True) a χ) (test' : T'.IsTest (fun _ => True) a' χ') (same : hilbertOf H χ M = hilbertOf H' χ' M' ∘ π)
include div div' test test' same

theorem op_pull {θ} (m : ∀ u ∈ MvPolynomial.vars θ, u ∈ Deg H) : hilbertOf H (T.op θ χ) M = hilbertOf H' (T'.op (rename (· ∘ σ) θ) χ') M' ∘ π := funext fun g => by
  have x := (congrFun (derive_eq (T := Exact.raise T (le_max_left _ T'.C)) div θ χ M) g).trans (Exact.op_raise _ test ..)
  have y := (congrFun (derive_eq (T := Exact.raise T' (le_max_right T.C _)) div' (rename (· ∘ σ) θ) χ' M') (π g)).trans (Exact.op_raise _ test' ..)
  exact x.symm.trans ((congrFun ((congrArg (derive H _ θ) same).trans (derive_pull π eq _ m _)) g).trans y)

theorem lifts_pull (const : T.C = Cox.const d 0) (const' : T'.C = Cox.const e 0)
    (each : ∀ x ∈ k, (∀ j, ∀ u ∈ (x.1.poly (point V x.2) j).vars, u ∈ Deg H) ∧ (∃ a, x.1.HasNorm T (point V x.2) a) ∧ ∃ a, (x.1.pull σ).HasNorm T' (point V x.2 ∘ σ) a) :
    ∃ b t b' t', T.IsTest (fun _ => True) b t ∧ T'.IsTest (fun _ => True) b' t' ∧ lifts V d H k (hilbertOf H χ M) = hilbertOf H t M ∧
      lifts (V ∘ σ) e H' (k.map fun x => (x.1.pull σ, x.2 ∘ σ)) (hilbertOf H' χ' M') = hilbertOf H' t' M' ∧ hilbertOf H t M = hilbertOf H' t' M' ∘ π := by
  induction k with
  | nil => exact ⟨_, _, _, _, test, test', rfl, rfl, same⟩
  | cons x k i =>
    obtain ⟨⟨_, t, _, t', p, q, u, v, w⟩, vars, ⟨b, le⟩, c, le'⟩ := And.intro (i fun y m => each y (.tail _ m)) (each x (.head _))
    obtain ⟨⟨lim, new⟩, lim', new'⟩ := And.intro ((le.mono (le_abs_self b)).isTest (abs_nonneg b) p) ((le'.mono (le_abs_self c)).isTest (abs_nonneg c) q)
    refine ⟨_, _, _, _, new, new', ?_, ?_, funext fun g => tendsto_nhds_unique (lim _) ((lim' _).congr fun j => ?_)⟩
    · rw [lifts_cons, u, Near.lifted_eq div, ← funext fun M => hilbertTest_eq div const (lim M)]; rfl
    · rw [List.map_cons, lifts_cons, v, Near.lifted_eq div', ← funext fun M => hilbertTest_eq div' const' (lim' M)]; rfl
    rw [Class.pull_poly]; exact (congrFun (op_pull π eq div div' p q w (vars j)) g).symm

end

theorem polars_vars {θ : Tests.Poly P} (h : θ ∈ MvPolynomial.supported ℝ (whole P).Div) : ∀ᶠ H in polars P, ∀ u ∈ θ.vars, u ∈ Deg H :=
  θ.vars.eventually_all.2 fun u i => have m : u ∈ (whole P).Div := MvPolynomial.mem_supported.1 h (Finset.mem_coe.2 i); polars_mem m

theorem lineTest_pull {m} (each : ∀ x ∈ k, x.1.IsValid m ∧ HasSomeNorm d x.1 (point V x.2) ∧ HasSomeNorm e (x.1.pull σ) (point V x.2 ∘ σ)) (v : V ∈ (whole P).Div)
    (div : D ∈ (whole P).Div) (unit : ∀ υ ∈ k.map (·.2) ++ l, υ ∈ units P) (X : Summit.Model P d) (X' : Summit.Model Q e) :
    ∀ᶠ H in polars P, ∀ᶠ H' in polars Q,
      Matches X X' σ (lineTest V D d H k l) (lineTest (V ∘ σ) (D ∘ σ) e H' (k.map fun x => (x.1.pull σ, x.2 ∘ σ)) (l.map (· ∘ σ))) := by
  have var {u : P → ℝ} (h : u ∈ (whole P).Div) : (.X u : Tests.Poly P) ∈ MvPolynomial.supported ℝ (whole P).Div := MvPolynomial.X_mem_supported.2 h
  have vars (x) (i : x ∈ k) (j) := polars_vars ((each x i).1.poly (D := point V x.2)
    (Exact.point_div v (unit x.2 (List.mem_append_left _ (List.mem_map_of_mem i)))) (fun _ => le_max_right ..) j)
  have pts : points l ∈ MvPolynomial.supported ℝ (whole P).Div :=
    Subalgebra.list_prod_mem _ (List.forall_mem_map.2 fun υ i => var (unit_div (unit υ (List.mem_append_right _ i))))
  have last := polars_vars (Subalgebra.mul_mem _ pts (var (strict_div div unit)))
  have right := eventually_theory (d := e) (V := V ∘ σ) (k := k.map fun x => (x.1.pull σ, x.2 ∘ σ)) fun _ m => by
    obtain ⟨x, i, rfl⟩ := List.mem_map.1 m
    dsimp only
    rw [point_pull]
    exact (each x i).2.2
  filter_upwards [eventually_theory (d := d) (V := V) (k := k) fun x i => (each x i).2.1,
    (eventually_all_finite k.finite_toSet).2 fun x i => eventually_countable_forall.2 (vars x i), last] with H left vars last
  filter_upwards [right] with H' right π eq Y Y' F E thick thick' rows
  obtain ⟨⟨T, χ, div, const, test, norm, _, -, all⟩, T', χ', div', const', test', norm', _, -, all'⟩ := And.intro (left Y (ample_polar Y)) (right Y' (ample_polar Y'))
  obtain ⟨⟨M, a, -⟩, M', b, -⟩ := And.intro (all F thick) (all' E thick')
  obtain ⟨_, t, _, t', p, q, u, v, w⟩ := lifts_pull (σ := σ) (M := M) (M' := M') π eq div div' test test' (by rw [← a, ← b, rows]) const const'
    fun x i => ⟨vars x i, norm x i, by simpa only [point_pull] using norm' (x.1.pull σ, x.2 ∘ σ) (List.mem_map_of_mem i)⟩
  simp only [Transport.value, lineTest, LinearMap.comp_apply]
  rw [a, b, u, v, ← const, ← const']
  unfold hilbertOf
  rw [derive_eq div, derive_eq div', LinearMap.proj_apply, LinearMap.proj_apply]
  refine (congrFun (op_pull (σ := σ) π eq div div' p q w last) 0).trans ?_
  rw [Function.comp_apply, map_zero]
  refine congrArg (T'.op · t' _) ?_
  simp only [map_mul, MvPolynomial.rename_X, ← strict_pull, points, map_list_prod, List.map_map, List.map_append]
  exact congrArg₂ _ (congrArg _ (List.map_congr_left fun _ _ => MvPolynomial.rename_X ..)) rfl

end FormsAsCovers.Summit.Fibres
