import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
namespace ArtinSoluble.L.Op.ZetaEulerProduct
open Filter Topology Classical

theorem tendsto_of_rec {I : Type} {J : Finset ℕ} {a : I → ℕ → ℂ} {b : ℕ → ℂ} {c : (I →₀ ℤ) → ℂ} {q : I} {z : ℂ}
    (R : ∀ w n, ∑ j ∈ J, a w j * c (n - .single w j) = if n w = 0 then c n else 0)
    (sum : HasSum (fun n => ∑ i ∈ J, b i * c (n - .single q (-i))) z) :
    Tendsto (fun T : Finset I => (∏ w ∈ T, ∑ j ∈ J, a w j) * z) atTop (𝓝 ((∑ i ∈ J, b i) * c 0)) := by
  let C (T : Finset I) (n : I →₀ ℤ) := if ∀ w ∈ T, n w = 0 then c n else 0
  have H (T) : HasSum (fun n => ∑ i ∈ J, b i * C T (n - .single q (-i))) ((∏ w ∈ T, ∑ j ∈ J, a w j) * z) := by
    induction T using Finset.induction with
    | empty => simpa [C] using sum
    | insert w T out ih =>
      have (n : I →₀ ℤ) : C (insert w T) n = ∑ j ∈ J, a w j * C T (n - .single w j) := by
        have (j : ℤ) : (∀ v ∈ T, (n - .single w j : I →₀ ℤ) v = 0) ↔ ∀ v ∈ T, n v = 0 :=
          forall₂_congr fun v m => by simp [ne_of_mem_of_not_mem m out]
        simp only [C, this]; simp [R, ← ite_and, and_comm]
      rw [Finset.prod_insert out, mul_assoc, Finset.sum_mul]
      refine (hasSum_sum fun (j : ℕ) _ => ((Equiv.subRight (Finsupp.single w (j : ℤ))).hasSum_iff.2 ih).mul_left (a w j)).congr_fun fun n => ?_
      simp only [this, Function.comp, Finset.mul_sum, Equiv.subRight_apply, mul_left_comm (b _), sub_right_comm _ (Finsupp.single q _)]
      exact Finset.sum_comm
  rw [Finset.sum_mul, ← (hasSum_sum fun i (_ : i ∈ J) => (hasSum_ite_eq (Finsupp.single q (-i : ℤ)) (c 0)).mul_left (b i)).tsum_eq]
  simp only [← (H _).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (H {q}).summable.norm (fun n => tendsto_finset_sum _ fun i _ => .const_mul _ ?_)
    (eventually_atTop.2 ⟨{q}, fun T le n => ?_⟩)
  · split_ifs with e
    · simp [e, C]
    obtain ⟨w, ne⟩ := Finsupp.ne_iff.1 (sub_ne_zero.2 e)
    exact tendsto_atTop_of_eventually_const (i₀ := {w}) fun T le => if_neg fun h => ne (h w (by simpa using le))
  by_cases h : ∀ w ∈ T, w ≠ q → n w = 0
  · refine (congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ (if_congr ⟨fun k w m => k w (le m), fun k w m => ?_⟩ rfl rfl))).le
    by_cases e : w = q
    exacts [k w (by simpa), by simp [e, h w m]]
  · rw [Finset.sum_eq_zero fun i _ => by exact mul_eq_zero_of_right _ (if_neg fun k => h fun w m e => by simpa [e] using k w m), norm_zero]
    exact norm_nonneg _

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (χ : G →* ℂ) (U : Subgroup G) (v u : V)

def Acts (f : G → ℂ) (c : ℂ) : Prop := ∀ σ : G ⧸ U → G, (∀ x, (σ x : G ⧸ U) = x) → ∀ ξ : V →ₗ[ℂ] ℂ,
  HasSum (fun x => χ (σ x) * f (σ x) * ξ (ρ (σ x) v)) (c * ξ u)

variable {ρ χ U v u} {J : Type} {s : Finset J}

theorem Acts.sum {f : J → G → ℂ} {c : J → ℂ} (a : J → ℂ) (h : ∀ j ∈ s, Acts ρ χ U v u (f j) (c j)) :
    Acts ρ χ U v u (fun x => ∑ j ∈ s, a j * f j x) (∑ j ∈ s, a j * c j) := fun σ e ξ => by
  simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm (a _) (χ _)] using hasSum_sum fun j m => (h j m σ e ξ).mul_left (a j)

theorem Acts.conv {f c} (h : Acts ρ χ U v u f c) {y : J → G} {t a : ℂ} (ht : ∀ j ∈ s, χ (y j) = t) (ha : ∑ j ∈ s, ρ (y j) u = a • u) :
    Acts ρ χ U v u (fun x => ∑ j ∈ s, f ((y j)⁻¹ * x)) (a * t * c) := fun σ e ξ => by
  rw [show a * t * c * ξ u = c * (t • ξ) (a • u) by simp; ring, ← ha]
  simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
  refine hasSum_sum fun j m => (MulAction.toPerm (y j)).hasSum_iff.1 ((h (fun x => (y j)⁻¹ * σ (y j • x))
    (fun x => inv_smul_eq_iff.2 (e (y j • x))) ((t • ξ) ∘ₗ ρ (y j))).congr_fun fun x => ?_)
  have := ((Group.isUnit (y j)).map χ).ne_zero
  simp [← ht j m]; field_simp

variable [TopologicalSpace G] [IsTopologicalGroup G] (o : IsOpen (U : Set G))
include o

theorem finite_mk {S : Set G} (c : IsCompact S) : (QuotientGroup.mk '' S : Set (G ⧸ U)).Finite :=
  have := QuotientGroup.discreteTopology o
  (c.image QuotientGroup.continuous_mk).finite_of_discrete

theorem finite_orbit (c : IsCompact (U : Set G)) (g : G) : (MulAction.orbit U (g : G ⧸ U)).Finite :=
  (finite_mk o (c.image (continuous_mul_const g))).subset fun _ ⟨u, e⟩ => ⟨_, ⟨u, u.2, rfl⟩, e⟩

theorem hasSum_deg (c : IsCompact (U : Set G)) (f : G → ℂ) [DecidableEq J] (deg : G → J) (ω : G ⧸ U → V) (ξ : V →ₗ[ℂ] ℂ) {d : J → ℂ} {z}
    (sum : HasSum (fun d : DoubleCoset.Quotient (U : Set G) U => f d.out * ξ (∑ᶠ (x : G ⧸ U) (_ : DoubleCoset.mk U U x.out = d), ω x)) z)
    (inv : ∀ a ∈ U, ∀ b ∈ U, ∀ x, f (a * x * b) = f x ∧ deg (a * x * b) = deg x)
    (h : ∀ n, HasSum (fun x : G ⧸ U => if deg x.out = n then f x.out * ξ (ω x) else 0) (d n)) : HasSum d z := by
  refine (sum.tsum_fiberwise (deg ·.out)).congr_fun fun n => ?_
  rw [← ((h n).tsum_fiberwise fun x => DoubleCoset.mk U U x.out).tsum_eq, tsum_subtype _ fun d : DoubleCoset.Quotient (U : Set G) U =>
    f d.out * ξ (∑ᶠ (x : G ⧸ U) (_ : DoubleCoset.mk U U x.out = d), ω x)]
  refine tsum_congr fun d => ?_
  have key (x : G ⧸ U) (e : DoubleCoset.mk U U x.out = d) := (CompatibilityTheory.DoubleCoset.eq U U d.out x.out).1 (d.out_eq.trans e.symm)
  have : Fintype {x : G ⧸ U // DoubleCoset.mk U U x.out = d} := Set.Finite.fintype <| (finite_orbit o c d.out).subset fun x m => by
    obtain ⟨a, ha, b, hb, e⟩ := key x m
    exact ⟨⟨a, ha⟩, by rw [← QuotientGroup.out_eq' x, e, QuotientGroup.mk_mul_of_mem _ hb]; rfl⟩
  have e (x : {x : G ⧸ U // DoubleCoset.mk U U x.out = d}) : f x.1.out = f d.out ∧ deg x.1.out = deg d.out := by
    obtain ⟨a, ha, b, hb, e⟩ := key x x.2
    exact e ▸ inv a ha b hb _
  refine (tsum_fintype (L := .unconditional _) fun x : {x : G ⧸ U // DoubleCoset.mk U U x.out = d} => if deg x.1.out = n then f x.1.out * ξ (ω x) else 0).trans ?_
  rw [Set.indicator_apply, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  simp [e, Finset.mul_sum]

end ArtinSoluble.L.Op.ZetaEulerProduct
