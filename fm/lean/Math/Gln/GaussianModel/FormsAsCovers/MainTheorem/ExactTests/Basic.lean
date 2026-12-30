import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.DirectImage
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Weights
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact
open FormsAsCovers.Tests Space Sheaves Filter Topology FormsAsCovers.Near
open Grand.Limit (Divisors IsConvex majorant majorant_pos units)
open FormsAsCovers.Near.Copy (whole isWhole)
open MvPolynomial (X rename)
variable {P Q Y : Type} {ρ : Q → P} {σ : Y → Q} {s t : Term P} {ζ ξ : Class P} {D H u v e : P → ℝ} {m k j : ℕ} {a b c : ℝ}

theorem Term.pull_pull : (t.pull ρ).pull σ = t.pull (ρ ∘ σ) := by simp only [pull, MvPolynomial.rename_rename]; rfl

@[simp] theorem Term.pull_id : t.pull id = t := by simp [pull, show (fun u : P → ℝ => u) = id from rfl]

theorem Term.pull_poly : (t.pull ρ).poly (D ∘ ρ) = rename (· ∘ ρ) (t.poly D) := by rw [poly, poly, map_mul, MvPolynomial.rename_X]; rfl

theorem Term.pull_smul : (c • t).pull ρ = c • t.pull ρ := congrArg (Term.mk _ _) (map_smul _ c t.Θ)

theorem Term.pull_mul : (s * t).pull ρ = s.pull ρ * t.pull ρ := congrArg (Term.mk _ _) (map_mul _ s.Θ t.Θ)

@[simp] theorem Term.smul_poly : (c • t).poly D = c • t.poly D := mul_smul_comm c _ t.Θ

namespace Class

theorem pull_pull : (ζ.pull ρ).pull σ = ζ.pull (ρ ∘ σ) := by simp [pull, Term.pull_pull]

@[simp] theorem pull_id : ζ.pull id = ζ := by simp [pull]

theorem pull_poly : (ζ.pull ρ).poly (D ∘ ρ) j = rename (· ∘ ρ) (ζ.poly D j) := by simp [pull, poly, map_multiset_sum, Term.pull_poly]

theorem add_terms : (ζ + ξ).terms j = ζ.terms j + ξ.terms j := rfl

theorem smul_terms : (c • ζ).terms j = (ζ.terms j).map (c • ·) := rfl

theorem mul_terms : (ζ * ξ).terms j = (ζ.terms j).bind fun t => (ξ.terms j).map (t * ·) := rfl

@[simp] theorem add_poly : (ζ + ξ).poly D j = ζ.poly D j + ξ.poly D j := by simp [poly, add_terms]

@[simp] theorem smul_poly : (c • ζ).poly D j = c • ζ.poly D j := by simp [poly, smul_terms, Multiset.smul_sum]

theorem mul_poly : (ζ * ξ).poly D j = ((ζ.terms j).map fun s => ((ξ.terms j).map fun t => (s * t).poly D).sum).sum := by
  simp [poly, mul_terms, Multiset.map_bind]

theorem pull_add : (ζ + ξ).pull ρ = ζ.pull ρ + ξ.pull ρ := congrArg mk (funext fun _ => Multiset.map_add ..)

theorem pull_smul : (c • ζ).pull ρ = c • ζ.pull ρ := congrArg mk (by simp [smul_terms, pull, Term.pull_smul])

theorem pull_mul : (ζ * ξ).pull ρ = ζ.pull ρ * ξ.pull ρ := congrArg mk (by simp [mul_terms, pull, Multiset.map_bind, Multiset.bind_map, Term.pull_mul])

theorem HasNorm.isTest {T : Sheaves P} {χ} (h : ζ.HasNorm T D a) (p : 0 ≤ a) (t : T.IsTest (fun _ => True) c χ) :
    (∀ M, Tendsto (fun j => T.op (ζ.poly D j) χ M) (hyperfilter ℕ) (𝓝 (ζ.test T D χ M))) ∧ T.IsTest (fun _ => True) (a * c) (ζ.test T D χ) := by
  have le M : ∀ᶠ j in hyperfilter ℕ, |T.op (ζ.poly D j) χ M| ≤ a * c * T.mass M := Nat.hyperfilter_le_atTop (Eventually.mono h fun _ h => h t trivial)
  have lim M : Tendsto (fun j => T.op (ζ.poly D j) χ M) (hyperfilter ℕ) (𝓝 (ζ.test T D χ M)) := tendsto_nhds_limUnder <|
    (isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map fun j => T.op (ζ.poly D j) χ M) ((le M).mono fun _ => abs_le.1)).imp fun _ => And.right
  exact ⟨lim, fun A B C e x y z => tendsto_nhds_unique (lim B) (((lim A).add (lim C)).congr fun _ => (thick_top.additive_op t.1 _ e x y z).symm), mul_nonneg p t.2,
    fun _ => le_of_tendsto (lim _).abs (le _)⟩

end Class

variable [Divisors P] [Divisors Q] [Divisors Y]

namespace Pulls

protected theorem id : Pulls (id : P → P) := fun _ h => h

theorem fst : Pulls (Prod.fst : P × ℝ → P) := fun _ => Line.Gen.old

variable (h : Pulls ρ)
include h

theorem comp (k : Pulls σ) : Pulls (ρ ∘ σ) := fun _ c => k (h c)

theorem dominates (d : (whole P).Dominates H u) : (whole Q).Dominates (H ∘ ρ) (u ∘ ρ) := ⟨h d.1, h d.2⟩

theorem div (d : u ∈ (whole P).Div) : u ∘ ρ ∈ (whole Q).Div := let ⟨_, d⟩ := Space.exists_dominates d; (h.dominates d).div

theorem size : ∃ M > 0, ∀ q, majorant (ρ q) ≤ M * majorant q :=
  let ⟨M, s⟩ := (h Divisors.majorant_mem).exists_size; ⟨M + 1, by linarith [s.nonneg], (s.mono (lt_add_one M).le).le⟩

theorem line {υ : Q → ℝ} (unit : υ ∈ units Q) : Pulls fun q => (ρ q, υ q) := fun u (c : Line.Gen u) => by
  induction c with
  | old c => exact h c
  | unit c => exact .of_unit (Submodule.smul_mem _ c unit)
  | add _ _ a b => exact a.add b
  | smul p _ a => exact a.const_mul p
  | sup _ _ a b => exact a.max b
  | limit v _ near c =>
    obtain ⟨M, pos, a⟩ := h.size
    obtain ⟨N, b⟩ := (IsConvex.of_unit unit).exists_size
    have := b.nonneg
    refine Divisors.limit_mem fun ε p => ?_
    have q : ε / (M + N) > 0 := by positivity
    refine ⟨_, c _ q, fun x => (near _ q _).trans ?_⟩
    grw [a, b.abs_le]; apply le_of_eq; field_simp

theorem supported {Θ : Tests.Poly P} (m : Θ ∈ MvPolynomial.supported ℝ (whole P).Div) : rename (· ∘ ρ) Θ ∈ MvPolynomial.supported ℝ (whole Q).Div :=
  MvPolynomial.mem_supported.2 fun _ i => let ⟨_, a, e⟩ := MvPolynomial.mem_vars_rename _ _ i; e ▸ h.div (MvPolynomial.mem_supported.1 m a)

end Pulls

namespace Term.IsValid
variable (h : t.IsValid m)
include h

theorem mul_div (d : u ∈ (whole P).Div) (le : ∀ p, |u p| ≤ c * t.e p) : t.f * u ∈ (whole P).Div := by
  obtain ⟨b, bound⟩ := h.bounded
  have dom {u} (d : u ∈ (whole P).Div) := Copy.eventually_domLE (isWhole.div.1 d)
  obtain ⟨M, one, lb, lc, x, y, z⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop b).and ((eventually_ge_atTop c).and ((dom h.div.1).and ((dom d).and (dom h.div.2)))))).exists
  convert isWhole.div.2 (Copy.isDivisor_of_domLE (Copy.domLE_mul_div h.nonneg one x y z (fun p => (le p).trans (mul_le_mul_of_nonneg_right lc (h.nonneg p))) fun p => by
    have : 0 ≤ t.e p := h.nonneg p
    grw [Pi.mul_apply, abs_mul, bound, lb, abs_of_nonneg this])) using 1
  ext p
  by_cases z : t.e p = 0
  · simp [show u p = 0 by simpa [z] using le p]
  · simp [z, mul_comm]

theorem first (d : D ∈ (whole P).Div) (p : 0 ≤ D) : t.first D ∈ (whole P).Div :=
  h.mul_div (c := 1) (inf_div d h.div.1) fun x => by rw [abs_of_nonneg (le_inf p h.nonneg x)]; simp

theorem poly (d : D ∈ (whole P).Div) (p : 0 ≤ D) : t.poly D ∈ MvPolynomial.supported ℝ (whole P).Div := mul_mem (MvPolynomial.X_mem_supported.2 (h.first d p)) h.mem

theorem pull (k : Pulls ρ) : (t.pull ρ).IsValid m :=
  ⟨fun _ => h.1 _, h.2.imp fun _ l _ => l _, ⟨k.div h.3.1, k.div h.3.2⟩, k.supported h.4, h.5.rename_isHomogeneous⟩

theorem smul (c : ℝ) : (c • t).IsValid m := ⟨h.1, h.2, h.3, Subalgebra.smul_mem _ h.4 c, (MvPolynomial.homogeneousSubmodule _ ℝ m).smul_mem c h.5⟩

theorem inf (d : e ∈ (whole P).Div) (p : 0 ≤ e) : (Term.mk t.f (e ⊓ t.e) t.Θ).IsValid m := ⟨le_inf p h.1, h.2, ⟨inf_div d h.3.1, h.first d p⟩, h.4, h.5⟩

theorem mul (g : s.IsValid k) : (t * s).IsValid (m + k) := by
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro h.bounded g.bounded
  refine ⟨le_inf h.1 g.1, ⟨a * b, fun p => (abs_mul ..).trans_le (mul_le_mul (x p) (y p) (abs_nonneg _) ((abs_nonneg _).trans (x p)))⟩, ⟨inf_div h.3.1 g.3.1, ?_⟩,
    mul_mem h.4 g.4, h.5.mul g.5⟩
  rw [show (t * s).f * (t * s).e = t.f * s.first t.e from mul_assoc ..]
  refine h.mul_div (c := |b|) (g.first h.3.1 h.1) fun p => ?_
  grw [Term.first, Pi.mul_apply, abs_mul, (y p).trans (le_abs_self b), abs_of_nonneg (le_inf h.1 g.1 p), Pi.inf_apply, min_le_left]

end Term.IsValid

namespace Class.IsValid
variable (h : ζ.IsValid m)
include h

theorem poly (d : D ∈ (whole P).Div) (p : 0 ≤ D) (j) : ζ.poly D j ∈ MvPolynomial.supported ℝ (whole P).Div :=
  multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun t i => (h j t i).poly d p)

theorem homogeneous (D j) : (ζ.poly D j).IsHomogeneous (m + 1) := multiset_sum_mem (S := MvPolynomial.homogeneousSubmodule _ ℝ (m + 1)) _
  (Multiset.forall_mem_map_iff.2 fun t i => add_comm 1 m ▸ (MvPolynomial.isHomogeneous_X ..).mul (h j t i).5)

theorem pull (k : Pulls ρ) : (ζ.pull ρ).IsValid m := fun j => Multiset.forall_mem_map_iff.2 fun t i => (h j t i).pull k

theorem smul (c : ℝ) : (c • ζ).IsValid m := fun j => Multiset.forall_mem_map_iff.2 fun t i => (h j t i).smul c

theorem add (g : ξ.IsValid m) : (ζ + ξ).IsValid m := fun j t i => (Multiset.mem_add.1 i).elim (h j t) (g j t)

theorem mul (g : ξ.IsValid k) : (ζ * ξ).IsValid (m + k) := fun j _ i => by
  obtain ⟨s, a, i⟩ := Multiset.mem_bind.1 i
  obtain ⟨t, b, rfl⟩ := Multiset.mem_map.1 i
  exact (h j s a).mul (g j t b)

end Class.IsValid

def Inert (P : Type) := P × ℝ

def Inert.out (x : Inert P) : P := x.1

def Inert.of (p : P) : Inert P := (p, 0)

instance : Divisors (Inert P) where
  majorant x := majorant x.out
  units := (units P).map (.funLeft ℝ ℝ Inert.out)
  cone := {u | ∃ v : P → ℝ, IsConvex v ∧ v ∘ Inert.out = u}
  nonempty := (Divisors.nonempty P).map .of
  majorant_pos _ := majorant_pos _
  majorant_mem := ⟨_, Divisors.majorant_mem, rfl⟩
  unit_mem := fun ⟨u, m, e⟩ => ⟨u, .of_unit m, e⟩
  exists_le := by rintro _ ⟨u, c, rfl⟩; exact (Divisors.exists_le c).imp fun _ h _ => h _
  add_mem := by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, a.add b, rfl⟩
  smul_mem := by rintro _ _ p ⟨_, a, rfl⟩; exact ⟨_, a.const_mul p, rfl⟩
  sup_mem := by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, a.max b, rfl⟩
  limit_mem {u} h := by
    refine ⟨u ∘ .of, Divisors.limit_mem fun ε p => ?_, funext fun x => eq_of_forall_dist_le fun ε p => ?_⟩
    · obtain ⟨_, ⟨v, c, rfl⟩, k⟩ := h ε p; exact ⟨v, c, fun p => k (.of p)⟩
    have := majorant_pos x.out
    obtain ⟨_, ⟨v, -, rfl⟩, k⟩ := h (ε / 2 / majorant x.out) (by positivity)
    refine (dist_triangle_right _ _ (v x.out)).trans ((add_le_add (k (.of x.out)) (k x)).trans_eq ?_)
    rw [show (Inert.of x.out).out = x.out from rfl]; field_simp; ring

theorem Pulls.out : Pulls (Inert.out (P := P)) := fun _ c => ⟨_, c, rfl⟩

theorem Pulls.of : Pulls (Inert.of (P := P)) := by rintro _ ⟨_, c, rfl⟩; exact c

def Push.inert (T : Sheaves Q) (ρ : Q → P) (pos : 0 < c) : Push (Inert P) T :=
  ⟨fun q => (ρ q, c⁻¹ * T.H q), c, (·.2), pos, funext fun _ => mul_inv_cancel_left₀ pos.ne' _⟩

theorem Pulls.rich (h : Pulls ρ) {Φ : Sheaves (Inert P) → Prop} (k : ∀ᶠ T in (whole _).rich, Φ T) :
    ∀ᶠ T in (whole Q).rich, ∀ c (pos : 0 < c), Φ (Push.inert T ρ pos).sheaves := by
  obtain ⟨t, sub, count, k⟩ := Space.exists_countable_of_eventually_rich k
  filter_upwards [(eventually_countable_ball count).2 fun u m => eventually_nef (Y := whole Q) (h (Pulls.of (sub m)))] with T rich c pos
  refine k _ fun u m => ?_
  obtain ⟨v, -, rfl⟩ := sub m
  exact T.Nef.smul_mem pos.le (rich _ m)

end FormsAsCovers.Summit.Exact
