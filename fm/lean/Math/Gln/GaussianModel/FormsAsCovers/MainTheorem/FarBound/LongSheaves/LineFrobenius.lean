import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.SheavesOverInfinity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.FibreTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.DirectImage

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Transport Fibres
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Near (lifted hilbertOf)

variable {P : Type} [Divisors P] {d m : ℕ} [NeZero d] {σ : P → P} {V : P → ℝ} {c : ℝ} {k : List (Exact.Class P × (P → ℝ))} {l : List (P → ℝ)}

theorem lifts_stretch {H H' : (convex P).Convex} {π : Deg H' →ₗ[ℝ] Deg H} (eq : ∀ g, (π g).1 = g.1 ∘ σ) (band : V ∘ σ = V) (F) : ∀ {k : List (Exact.Class P × (P → ℝ))},
    (∀ x ∈ k, x.1.pull σ = x.1 ∧ ∀ j, ∀ u ∈ (x.1.poly (Exact.point V x.2) j).vars, u ∈ Deg H') → lifts V d H' k (F ∘ π) = lifts V d H (k.map fun x => (x.1, x.2 ∘ σ)) F ∘ π
  | [], _ => rfl
  | x :: k, h => by
    obtain ⟨⟨same, vars⟩, rest⟩ := List.forall_mem_cons.1 h
    have cons (H x k F) : lifts V d H (x :: k) F = lifted (hilbertTest H d x.1 (Exact.point V x.2)) (lifts V d H k F) := rfl
    rw [List.map_cons, cons, cons, lifts_stretch eq band F rest]
    generalize lifts V d H _ F = F
    refine funext fun g => congrArg exists_linearLimit.choose (funext fun j => ?_)
    have := congrFun (derive_pull π eq (Tests.Cox.const d 0) (vars j) (fun a => F (a + π g))) 0
    rw [← Exact.Class.pull_poly, same, ← point_pull, band] at this
    simpa [Function.comp_def, LinearMap.funLeft] using this

theorem op_points {T : Tests.Sheaves P} {a χ} (c0 : 0 ≤ c) (t : T.IsTest (fun _ => True) a χ) : ∀ {l : List (P → ℝ)}, (∀ υ ∈ l, υ ∘ σ = c • υ ∧ υ ⊔ 0 ∈ T.Div) →
    T.op (MvPolynomial.rename (· ∘ σ) (points l)) χ = c ^ l.length • T.op (points l) χ
  | [], _ => by simp [points]
  | υ :: l, h => by
    obtain ⟨⟨same, div⟩, rest⟩ := List.forall_mem_cons.1 h
    obtain ⟨b, u⟩ := T.thick_top.exists_op t (points l)
    have e : (υ ⊔ 0) ∘ σ = c • (υ ⊔ 0) := funext fun p => by simpa [mul_max_of_nonneg _ _ c0] using congrArg (max · 0) (congrFun same p)
    rw [show points (υ :: l) = .X (υ ⊔ 0) * points l from rfl, map_mul, map_mul, Module.End.mul_apply, op_points c0 t rest, map_smul, MvPolynomial.rename_X, e, map_mul]
    ext M; simp [T.thick_top.op_X_smul u trivial div, pow_succ, mul_assoc]

theorem eventually_stretch (X : Summit.Model P d) (c0 : 0 ≤ c) (div : V ∈ (whole P).Div) (band : V ∘ σ = V) (each : ∀ x ∈ k, x.1.IsValid m ∧ x.1.pull σ = x.1 ∧ x.2 ∈ units P)
    (spare : ∀ υ ∈ l, υ ∈ units P ∧ υ ∘ σ = c • υ) : ∀ᶠ H' in polars P, ∀ᶠ H in polars P, ∀ π : Deg H' →ₗ[ℝ] Deg H, (∀ g, (π g).1 = g.1 ∘ σ) → ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsThick E →
      Prime.exact d V k l H' (E.obj.chi ∘ π) = c ^ l.length * Prime.exact d V (k.map fun x => (x.1, x.2 ∘ σ)) l H E.obj.chi := by
  filter_upwards [k.finite_toSet.eventually_all.2 fun x i => eventually_countable_forall.2 fun j =>
    polars_vars ((each x i).1.poly (D := Exact.point V x.2) (Exact.point_div div (each x i).2.2) (fun _ => le_max_right ..) j),
    polars_vars (θ := points l) (Subalgebra.list_prod_mem _ (List.forall_mem_map.2 fun υ i => MvPolynomial.X_mem_supported.2 (unit_div (spare υ i).1)))] with H' vars last
  filter_upwards [Scales.eventually_stage (d := d) (l.finite_toSet.eventually_all.2 fun υ i => Tests.Space.eventually_div (unit_div (spare υ i).1))] with H all π eq Y E thick
  obtain ⟨S, div⟩ := all Y.Cᵐᵒᵖ (F := Y.all) (h := (convex P).polar H) ⟨1, one_pos, by rw [one_smul]; exact Set.mem_of_eq_of_mem (sub_self _) (zero_mem _)⟩
  obtain ⟨M, -, -, chi⟩ := S.exists_out (Scales.thick_on_majorant_of_thick thick)
  have comm (θ) : derive H (Tests.Cox.const d 0) θ * _ = _ * derive H (Tests.Cox.const d 0) θ :=
    (show lifts V d H (k.map fun x => (x.1, x.2 ∘ σ)) ∈ Layers.steady H from list_prod_mem (List.forall_mem_map.2 fun _ _ => Layers.lifted_mem _)) _ ⟨_, rfl⟩
  change derive H' _ _ (lifts V d H' k _) 0 = _ * (derive H _ _ * lifts V d H _) _ 0
  rw [lifts_stretch eq band _ fun x i => ⟨(each x i).2.1, vars x i⟩, derive_pull π eq _ last, Function.comp_apply, map_zero, ← Module.End.mul_apply, comm, comm, Module.End.mul_apply,
    Module.End.mul_apply, ← chi, ← S.chi, ← S.const]
  unfold hilbertOf
  rw [derive_eq S.div _ (fun M => Period.Local.euler (S.out M)), derive_eq S.div _ (fun M => Period.Local.euler (S.out M)), op_points c0 (S.test _) fun υ i => ⟨(spare υ i).2, div υ i⟩]
  exact congrFun (map_smul (lifts V d H _) (c ^ l.length) _) 0

end FormsAsCovers.Summit.Far.Long
