import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Taylor.MeasureSeries
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.An.MeasureTaylorSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open scoped MC Diag
variable {p : ℕ} [Fact p.Prime] {C A G Λ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C] [IsUltrametricDist C]
  [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {F F' : C → A} {a a' : ℕ → A} {M : ℝ}
local notation "𝐙" => Multiplicative ℤ_[p]
local macro "padic" : tactic => `(tactic| have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C)

variable (p C) in
theorem rad : 0 < ‖(p : C)‖ ∧ ‖(p : C)‖ < 1 := by
  padic; rw [← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap']; exact ⟨norm_pos_iff.2 (NeZero.ne _), Padic.norm_p_lt_one⟩

omit [CompleteSpace A] in
theorem tri {x y z : A} (h : ‖x - y‖ ≤ M) (k : ‖x - z‖ ≤ M) : ‖y - z‖ ≤ M := by
  rw [← dist_eq_norm] at *; exact (IsUltrametricDist.dist_triangle_max y x z).trans (max_le (dist_comm x y ▸ h) k)

variable (p F a) in
def Ser : Prop := ∀ x : C, ‖x‖ ≤ ‖(p : C)‖ → HasSum (fun k => x ^ k • a k) (F x)
variable (p F) in
def coef : ℕ → A := Classical.epsilon (Ser p F)

theorem ser_zero : Ser p (0 : C → A) 0 := fun _ _ => by simp

namespace Ser
variable (h : Ser p F a)
include h

theorem sub_le (h' : Ser p F' a') (le : ∀ x : C, ‖x‖ ≤ ‖(p : C)‖ → ‖F x - F' x‖ ≤ M) (k) : ‖a k - a' k‖ ≤ (‖(p : C)‖ ^ k)⁻¹ * M := by
  have n (x : PadicAlgCl p) (e : ‖x‖ = 1) : ‖algebraMap _ C x * p‖ ≤ ‖(p : C)‖ := by rw [norm_mul, norm_algebraMap', e, one_mul]
  rw [le_inv_mul_iff₀ (pow_pos (rad p C).1 k), ← norm_pow, ← norm_smul]
  exact Runge.cauchy p (C := C) (a := fun k => (p : C) ^ k • (a k - a' k)) (fun x e => by
    simpa only [smul_sub, mul_pow, mul_smul] using (h _ (n x e)).sub (h' _ (n x e))) (fun x e => le _ (n x e)) k

theorem le (le : ∀ x : C, ‖x‖ ≤ ‖(p : C)‖ → ‖F x‖ ≤ M) (k) : ‖a k‖ ≤ (‖(p : C)‖ ^ k)⁻¹ * M := by simpa using h.sub_le ser_zero (M := M) (by simpa using le) k

theorem eq : coef p F = a := funext fun k => by
  simpa [sub_eq_zero] using (show Ser p F (coef p F) from Classical.epsilon_spec ⟨a, h⟩).sub_le h (M := 0) (by simp) k

theorem zero : a 0 = F 0 := by simpa using ((h 0 (by simp)).unique (hasSum_single 0 fun k n => by simp [n])).symm

theorem lip (le : ∀ x : C, ‖x‖ ≤ ‖(p : C)‖ → ‖F x‖ ≤ M) {x : C} (l : ‖x‖ ≤ ‖(p : C)‖) : ‖F x - F 0‖ ≤ ‖x‖ / ‖(p : C)‖ * M := by
  have M0 := (norm_nonneg _).trans (le x l)
  have := ((hasSum_nat_add_iff' 1).2 (h x l)).tsum_eq
  rw [Finset.sum_range_one, pow_zero, one_smul, h.zero] at this
  refine this ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
  grw [norm_smul, h.le le, ← mul_assoc, norm_pow, ← div_eq_mul_inv, ← div_pow, pow_le_of_le_one (by positivity) (div_le_one_of_le₀ l (norm_nonneg _)) k.succ_ne_zero]
end Ser

theorem ser_of_near (h : ∀ ε > 0, ∃ F' a, Ser p F' a ∧ ∀ x : C, ‖x‖ ≤ ‖(p : C)‖ → ‖F x - F' x‖ ≤ ε) : Ser p F (coef p F) := by
  obtain ⟨ε, anti, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f a s near using fun n => h _ (pos n)
  have le (n m : ℕ) (l : n ≤ m) := (s n).sub_le (s m) fun x k => tri (near n x k) ((near m x k).trans (anti.antitone l))
  choose b t using fun k => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := (a · k)) _ (fun n m l => (dist_eq_norm ..).trans_le (le n m l k))
    (by simpa using lim.const_mul (‖(p : C)‖ ^ k)⁻¹))
  refine Classical.epsilon_spec (p := Ser p F) ⟨b, fun x l => Metric.tendsto_nhds.2 fun δ d => ?_⟩
  obtain ⟨n, lt⟩ := (lim.eventually_lt_const d).exists
  filter_upwards [(s n x l).eventually (eventually_norm_sub_lt _ (pos n))] with u k
  refine ((dist_eq_norm ..).trans_le (tri (x := ∑ k ∈ u, x ^ k • a n k) ?_ (tri ((norm_sub_rev ..).trans_le k.le) ((norm_sub_rev ..).trans_le (near n x l))))).trans_lt lt
  rw [← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pos n).le fun k _ => ?_
  grw [← smul_sub, norm_smul, norm_pow, l, ← le_inv_mul_iff₀ (pow_pos (rad p C).1 k)]
  exact le_of_tendsto ((t k).const_sub _).norm ((eventually_ge_atTop n).mono (le n · · k))

variable (p) in
def nu (z : C) : Chars 𝐙 C := Classical.epsilon fun ν => (ν (.ofAdd 1) : C) = z

variable {z x : C} (hz : ‖z - 1‖ < 1)
include hz

theorem nu_spec (l : ‖x‖ ≤ ‖(p : C)‖) : (nu p (z + x) (.ofAdd 1) : C) = z + x ∧ nu p (z + x) ∈ Chars.ball C .univ (max ‖z - 1‖ ‖(p : C)‖) := by
  padic
  have lt := max_lt hz (rad p C).2
  have le : ‖z + x - 1‖ ≤ max ‖z - 1‖ ‖(p : C)‖ := by grw [add_sub_right_comm, IsUltrametricDist.norm_add_le_max, l]
  have free : IsFreeFamily p fun _ : Unit => (.ofAdd 1 : 𝐙) := .of_hom ⟨.mk' (fun z => .ofAdd fun _ => z.toAdd) fun _ _ => rfl, continuous_pi fun _ => continuous_id⟩ fun _ => rfl
  have e : (nu p (z + x) (.ofAdd 1) : C) = z + x := Classical.epsilon_spec (p := fun ν : Chars 𝐙 C => (ν (.ofAdd 1) : C) = z + x)
    ((Chars.exists_of_free free _ fun _ => le.trans_lt lt).imp fun _ h => h.1 ())
  rw [← Chars.ball_of_dense (D := {(.ofAdd 1 : 𝐙)}) (by positivity) lt (padicInt_closed_induction isClosed_closure fun n => subset_closure (Subgroup.pow_mem _ (Subgroup.mem_closure_singleton_self _) n))]
  exact ⟨e, by rintro _ rfl; rwa [e]⟩

theorem affinoid {U : Set (Chars G C)} (h : Chars.Affinoid U) : Chars.Affinoid (U.image2 (fun χ x => χ.coprod (nu p (z + x))) {x | ‖x‖ ≤ ‖(p : C)‖}) := by
  padic
  exact ((h.comp (.fst G 𝐙)).mul ((Chars.affinoid_ball (p := p) (max_lt hz (rad p C).2)).comp (.snd G 𝐙))).mono
    (Set.image2_subset_iff.2 fun χ m x l => ⟨_, ⟨χ, m, rfl⟩, _, ⟨_, (nu_spec hz l).2, rfl⟩, rfl⟩)

variable [Fact (7 ≤ p)] [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {ι : Λ →+* A} (hι : IsPoint ι) {β : Λ} (hβ : β - 1 ∈ maximalIdeal Λ) (e : ι β = algebraMap C A z)
include hι hβ e

theorem ser_ev (a) (χ : Chars G C) : Ser p (fun x => ev ι a (χ.coprod (nu p (z + x)))) fun k => ev ι ((tay p G hβ a).coeff k) χ := fun x l => by
  padic
  obtain ⟨M, le⟩ := hι.bdd
  have sum {v : ℕ → A} (h : ∀ k, ‖v k‖ ≤ M) : Summable fun k => x ^ k • v k :=
    ((summable_geometric_of_lt_one (norm_nonneg x) (l.trans_lt (rad p C).2)).mul_right M).of_norm_bounded fun k => by grw [norm_smul, norm_pow, h]
  have v : hι.evHom (χ.coprod (nu p (z + x))) (var p G β) = algebraMap C A x := by rw [var, map_sub]; simp [ev_of (p := p), ev_algebraMap (p := p), (nu_spec hz l).1, e]
  have i (b) : hι.evHom (χ.coprod (nu p (z + x))) (inl p Λ G b) = ev ι b χ := (hι.ev_push ..).trans (congrArg _ (by ext; simp))
  choose c h using (taylor hβ · a)
  rw [(sum fun _ => norm_ev_le le ..).hasSum_iff_tendsto_nat]
  have := (sum fun k => norm_ev_le le (c k) (χ.coprod (nu p (z + x)))).tendsto_atTop_zero.const_sub (ev ι a (χ.coprod (nu p (z + x))))
  rw [sub_zero] at this
  refine this.congr fun n => sub_eq_of_eq_add ((congrArg (hι.evHom (χ.coprod (nu p (z + x)))) (h n)).trans ?_)
  simp only [map_add, map_sum, map_mul, map_pow, v, i, Algebra.smul_def]; rfl

theorem hol_coef {X : Set (Chars G C)} {X'} (mem : ∀ χ ∈ X, ∀ ν : Chars 𝐙 C, χ.coprod ν ∈ X') {f : Chars (G × 𝐙) C → A} (h : HolOn X' f) :
    (∀ χ ∈ X, Ser p (fun x => f (χ.coprod (nu p (z + x)))) (coef p fun x => f (χ.coprod (nu p (z + x))))) ∧
    ∀ k, HolOn X fun χ => coef p (fun x => f (χ.coprod (nu p (z + x)))) k := by
  padic
  have po (v : G × 𝐙 →₀ A) (χ : Chars G C) : Ser p (fun x => Chars.poly v (χ.coprod (nu p (z + x)))) fun k => ∑ g ∈ v.support, ev ι ((tay p G hβ (of Λ g)).coeff k) χ * v g := fun x l => by
    simp only [Finset.smul_sum]
    exact hasSum_sum fun g _ => by simpa only [Algebra.smul_def, mul_assoc, ev_of (p := p)] using (ser_ev hz hι hβ e (of Λ g) χ x l).mul_right (v g)
  have ap (U) (l : U ⊆ X) (a : Chars.Affinoid U) := h _ (Set.image2_subset_iff.2 fun χ m _ _ => mem χ (l m) _) (affinoid (p := p) hz a)
  simp only [Chars.Approx, Set.forall_mem_image2] at ap
  have s (χ) (m : χ ∈ X) := ser_of_near (p := p) (F := fun x => f (χ.coprod (nu p (z + x)))) fun ε l =>
    (ap _ (Set.singleton_subset_iff.2 m) (.singleton χ) ε l).elim fun v k => ⟨_, _, po v χ, k χ rfl⟩
  refine ⟨s, fun k U l a => Chars.approx_iff.2 (.of_approx (‖(p : C)‖ ^ k)⁻¹ fun ε d => (ap U l a ε d).elim fun v le => ⟨_, ?_, fun χ m => (s χ (l m)).sub_le (po v χ) (le χ m) k⟩)⟩
  exact (Chars.Hol.sum _ (fun g _ => (hι.hol_ev _).mul (.const _)) U a).unif

end ArtinAllFields.EF.An.MeasureTaylorSeries
