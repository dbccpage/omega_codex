import Gln.GaussianModel.FormsAsCovers.Bounds.HeckeRecurrence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.UniformBound

noncomputable section
namespace FormsAsCovers.Summit.Far.Prime
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves Fibres Filter NumberField Finset
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss)
open scoped Polynomial

def IsTempered (g : ℝ[X]) : Prop := ∃ s : Multiset ℂ, (∀ z ∈ s, ‖z‖ ≤ 1) ∧ g.map Complex.ofRealHom = FormsAsCovers.Bound.withRoots s

namespace IsTempered
open Polynomial
variable {g : ℝ[X]} (h : IsTempered g)
include h

theorem monic : g.Monic := let ⟨_, _, e⟩ := h; monic_of_injective Complex.ofRealHom.injective (e ▸ monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)

theorem eventually_coeff (e : ℕ) : ∀ᶠ C : ℝ in atTop, ∀ j : ℕ, |(X ^ j %ₘ g).coeff e| ≤ C * (j + 1) ^ g.natDegree := by
  classical
  obtain ⟨s, unit, eq⟩ := id h
  have deg : g.natDegree = s.card := by rw [← natDegree_map Complex.ofRealHom, eq]; exact natDegree_multiset_prod_X_sub_C_eq_card s
  obtain ⟨c, k⟩ := FormsAsCovers.Bound.exists_satisfiesRecurrence_le (m := g.natDegree) unit fun z => (Multiset.count_le_card ..).trans (by omega)
  let L := lcoeff ℂ e ∘ₗ modByMonicHom (g.map Complex.ofRealHom)
  have := k L (∑ j ∈ range s.card, ‖L (X ^ j)‖) ⟨by positivity, fun q => by simp [L, ← eq, mul_self_modByMonic (h.monic.map _)],
    fun j l => single_le_sum (f := fun j => ‖L (X ^ j)‖) (by simp) (mem_range.2 l)⟩
  filter_upwards [eventually_ge_atTop (c * ∑ j ∈ range s.card, ‖L (X ^ j)‖)] with C l j
  grw [← l, mul_right_comm, ← this]
  rw [show (X ^ j : ℂ[X]) = (X ^ j : ℝ[X]).map Complex.ofRealHom by simp]
  simp only [L, LinearMap.comp_apply, modByMonicHom_apply, ← map_modByMonic _ h.monic]; simp

theorem sub_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {𝒩 : Submodule ℝ V} {v : ℕ → V} (null : ∀ j, ∑ e ∈ g.support, g.coeff e • v (j + e) ∈ 𝒩) (j : ℕ) :
    v j - ∑ e ∈ range (g.natDegree + 1), (X ^ j %ₘ g).coeff e • v e ∈ 𝒩 := by
  let L : ℝ[X] →ₗ[ℝ] V := lsum fun j => .toSpanSingleton ℝ V (v j)
  have one j c : L (monomial j c) = c • v j := by simp [L]
  have all q : L (q * g) ∈ 𝒩 := by
    induction q using Polynomial.induction_on' with
    | add _ _ a b => rw [add_mul, map_add]; exact add_mem a b
    | monomial j c => rw [g.as_sum_support]; simpa only [mul_sum, monomial_mul_monomial, map_sum, one, mul_smul, smul_sum] using 𝒩.smul_mem c (null j)
  convert all (X ^ j /ₘ g) using 1
  simp only [← one, ← map_sum]
  rw [← as_sum_range' _ _ (Nat.lt_succ_of_le (natDegree_modByMonic_le _ h.monic)), sub_eq_iff_eq_add', ← map_add, mul_comm, modByMonic_add_div, X_pow_eq_monomial, one, one_smul]

end IsTempered

variable {P : Type} {Z : P → ℝ} {𝓣 : Filter (Sheaves P)} {𝒩 : Submodule ℝ (Operator P)} {Φ Ψ : Operator P} {a b : ℝ}

variable (𝓣 Z Φ a) in
def HasNorm : Prop := ∀ᶠ T in 𝓣, ∀ ⦃b χ⦄, T.IsTest (T.LiesOn Z) b χ → T.IsTest (T.LiesOn Z) (a * b) (Φ T χ)

variable (𝓣 𝒩 Z Φ a) in
def IsNullUpToNormCost : Prop := ∃ Ψ, Φ - Ψ ∈ 𝒩 ∧ HasNorm Z 𝓣 Ψ a

theorem IsNullUpToNormCost.of_sub (h : IsNullUpToNormCost Z 𝓣 𝒩 Ψ a) (m : Φ - Ψ ∈ 𝒩) : IsNullUpToNormCost Z 𝓣 𝒩 Φ a := h.imp fun _ => .imp_left fun k => by simpa using add_mem m k

theorem IsNullUpToNormCost.mono (h : IsNullUpToNormCost Z 𝓣 𝒩 Φ a) (l : a ≤ b) : IsNullUpToNormCost Z 𝓣 𝒩 Φ b :=
  h.imp fun _ => .imp_right fun k => Eventually.mono k fun _ k _ _ t => (k t).of_le (mul_le_mul_of_nonneg_right l t.2)

theorem IsNullUpToNormCost.sum {Φ : ℕ → Operator P} (c : ℕ → ℝ) {m} (h : ∀ e < m, IsNullUpToNormCost Z 𝓣 𝒩 (Φ e) a) :
    IsNullUpToNormCost Z 𝓣 𝒩 (∑ e ∈ range m, c e • Φ e) ((∑ e ∈ range m, |c e|) * a) := by
  induction m with
  | zero => exact ⟨0, by simp, Eventually.of_forall fun _ _ _ t => by simpa using t.smul 0⟩
  | succ m i =>
    obtain ⟨⟨Ψ, x, k⟩, Θ, y, l⟩ := And.intro (i fun e l => h e (by omega)) (h m (by omega))
    rw [sum_range_succ, sum_range_succ]
    exact ⟨Ψ + c m • Θ, Set.mem_of_eq_of_mem (by module) (add_mem x (𝒩.smul_mem (c m) y)),
      (Eventually.and k l).mono fun _ ⟨k, l⟩ _ _ t => ((k t).add ((l t).smul (c m))).of_le (by linarith)⟩

variable [Divisors P] {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] {v w : List ((P → Pair n) × (Lattices n N → ℝ))}

variable (Z w) in
def word : Operator P := fun T χ => w.foldr (fun x => test x.1 T x.2 Z) χ

variable (Z w) in
def IsWord : Prop := ∀ x ∈ w, IsSpecial Z N x.1 ∧ ∃ σ, IsShort x.2 σ

theorem IsWord.isLocal (h : IsWord Z w) : IsLocal Z d (word Z w) := by
  induction w with
  | nil => exact isLocal_id
  | cons x w i => obtain ⟨⟨z, _, s⟩, rest⟩ := List.forall_mem_cons.1 h; exact (z.isLocal s).comp (i rest) z.1.div

variable (d Z 𝒩) in
def AreNull : Prop := ∀ ⦃Φ Ψ : Operator P⦄, (∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∀ M, T.LiesOn Z M → Φ T χ M = Ψ T χ M) → Φ - Ψ ∈ 𝒩

theorem AreNull.isNullUpToNormCost_word_append (null : AreNull Z 𝒩 d) {ι : Type} {pr : ι → P → Pair n} {f : ι → ℕ → Lattices n N → ℝ} {c : ℕ → ℝ} {j m : ℕ} {l : List ι}
    (h : ∀ i ∈ l, IsSpecial Z N (pr i) ∧ (∀ e, ∃ σ, IsShort (f i e) σ) ∧ (∀ e < m, HasNorm Z 𝓣 (fun T => test (pr i) T (f i e) Z) b) ∧
      ∀ w, IsWord Z w → word Z ((pr i, f i j) :: w) - ∑ e ∈ range m, c e • word Z ((pr i, f i e) :: w) ∈ 𝒩) (is : IsWord Z w) (norm : HasNorm Z 𝓣 (word Z w) a) :
    IsNullUpToNormCost Z 𝓣 𝒩 (word Z (l.map (fun i => (pr i, f i j)) ++ w)) (((∑ e ∈ range m, |c e|) * b) ^ l.length * a) := by
  induction l generalizing w a with
  | nil => exact ⟨word Z w, by simp, by simpa⟩
  | cons i l old =>
    obtain ⟨⟨z, short, near, recurs⟩, rest⟩ := List.forall_mem_cons.1 h
    have far : IsWord Z (l.map fun i => (pr i, f i j)) := List.forall_mem_map.2 fun i m => ⟨(rest i m).1, (rest i m).2.1 j⟩
    refine ((IsNullUpToNormCost.sum c fun e lt => (old (w := (pr i, f i e) :: w) (a := b * a) rest (List.forall_mem_cons.2 ⟨⟨z, short e⟩, is⟩) ?_).of_sub (null ?_)).of_sub
      (recurs _ (List.forall_mem_append.2 ⟨far, is⟩))).mono (by rw [List.length_cons, pow_succ]; linarith)
    · exact (Eventually.and (near e lt) norm).mono fun _ ⟨k, l⟩ x _ t => mul_assoc b a x ▸ k (l t)
    filter_upwards [z.comm (short e).choose_spec (far.isLocal (d := d)), (is.isLocal (d := d)).bound] with T comm ⟨_, k⟩ _ χ t M on
    simpa only [word, List.foldr_cons, List.foldr_append] using comm (k t) M on

variable {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ : ℝ → ℝ}

variable (N Z 𝒩 φ ρ) in
def SatisfiesHeckeRecurrence₂ (pr : P → Pair n) (g : ℝ[X]) (τ s : ℝ) : Prop := ∀ (j : ℤ) (w), IsWord Z w →
  ∑ e ∈ g.support, g.coeff e • word Z ((pr, weightOf N φ (cutoffAt n ρ (s + (j + e) * τ))) :: w) ∈ 𝒩

variable [IsGauss (Fld n)] {Q : Type} [Divisors Q] {pr : Q → Pair n} (fam : Infinity.True.IsFamily pr) (rank : 2 ≤ frank n)
include fam rank

variable (N) in
theorem exists_near : ∃ G : Q → ℝ, IsConvex G ∧ ∀ (d : ℕ) [NeZero d] ⦃φ ρ⦄, Cusp.IsTame (E := Fld n) (k := frank n) N φ → IsCutoff 0 ρ → ∀ y : ℝ, ∀ R ≥ (1 : ℝ), ∀ᶠ E in atTop,
    ∀ ⦃P : Type⦄ [Divisors P] ⦃π : P → Q⦄ ⦃Z 𝓣⦄, Exact.Pulls π → IsSpecial Z N (pr ∘ π) → 𝓣 ≤ theories P d → (∀ᶠ T in 𝓣, R • T.H - G ∘ π ∈ T.Nef) →
      ∀ s ∈ Set.Icc 0 y, HasNorm Z 𝓣 (fun T => test (pr ∘ π) T (weightOf N φ (cutoffAt n ρ s)) Z) E := by
  refine (exists_norm N fam rank).imp fun G => .imp_right fun k d _ φ ρ tame cut y R one => ?_
  obtain ⟨⟨e, q, E, k⟩, M, le⟩ := And.intro (k d) (cut.1.continuous.bounded_above_of_compact_support cut.compact)
  obtain ⟨C, bound⟩ := tame.bound e
  obtain ⟨A, bound⟩ : ∃ A, ∀ s ∈ Set.Icc 0 y, Cusp.Bound (weightOf (n := n) N φ (cutoffAt n ρ s)) e A := ⟨_, fun s m => bound _ (|M| + 1) (y + 1) (by positivity) fun σ ne => by
    have near := abs_le.1 (cut.2 (x := s - -σ) fun z => ne (by simp only [cutoffAt, z]; simp))
    have : (0 : ℝ) ≤ frank n - 1 := sub_nonneg.2 (mod_cast one_le_two.trans rank)
    refine ⟨?_, abs_le.2 (by constructor <;> linarith [m.1, m.2])⟩
    rw [Complex.norm_real, cutoffAt, mul_assoc, ← Real.exp_add, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith [mul_nonneg this m.1]))).trans (by linarith [le (s - -σ), le_abs_self M])⟩
  filter_upwards [eventually_ge_atTop (E * R ^ q * A)] with B large P _ π Z 𝓣 pulls z sub nef s m
  exact (((k pulls z ((cut.cutoffAt s).isShort tame) (bound s m)).filter_mono sub).and nef).mono fun _ ⟨k, nef⟩ _ _ t =>
    (k R one nef t).of_le (mul_le_mul_of_nonneg_right large t.2)

variable (N) in
theorem cost_exists_null_upTo_power_norm : ∃ G : Q → ℝ, IsConvex G ∧ ∀ (d : ℕ) [NeZero d] ⦃φ ρ g⦄, Cusp.IsTame (E := Fld n) (k := frank n) N φ → IsCutoff 0 ρ → IsTempered g → ∀ A : Finset ℂ, ∀ τ > 0, ∀ R ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ ⦃P : Type⦄ [Divisors P] ⦃Z : P → ℝ⦄ ⦃𝓣 𝒩 l⦄, 𝓣 ≤ theories P d → AreNull Z 𝒩 d → ∀ s ≥ 0, (∀ x ∈ l, Prod.snd x ∈ A ∧ IsSpecial Z N x.1 ∧
      SatisfiesHeckeRecurrence₂ Z 𝒩 N (x.2 • φ) ρ x.1 g τ s ∧ ∃ π, Exact.Pulls π ∧ x.1 = pr ∘ π ∧ ∀ᶠ T in 𝓣, R • T.H - G ∘ π ∈ T.Nef) →
        IsNullUpToNormCost Z 𝓣 𝒩 (weightTestProduct N φ l Z (cutoffAt n ρ s)) ((C * (s + 1) ^ g.natDegree) ^ l.length) := by
  refine (exists_near N fam rank).imp fun G => .imp_right fun k d _ φ ρ g tame cut temp A τ τ0 R one => ?_
  obtain ⟨E, E0, near, coeff⟩ := ((eventually_ge_atTop 0).and ((A.eventually_all.2 fun a _ => k d (tame_smul tame a) cut ((g.natDegree + 1) * τ) R one).and
    ((range (g.natDegree + 1)).eventually_all.2 fun e _ => temp.eventually_coeff e))).exists
  refine ⟨(g.natDegree + 1) * E * (τ⁻¹ + 1) ^ g.natDegree * E, by positivity, fun P _ Z 𝓣 𝒩 l sub null s s0 h => ?_⟩
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, j * τ ≤ s ∧ s < (j + 1) * τ := ⟨_, (le_div_iff₀ τ0).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ τ0).1 (Nat.lt_floor_add_one _)⟩
  have := null.isNullUpToNormCost_word_append (𝓣 := 𝓣) (l := l) (pr := Prod.fst) (f := fun x e => weightOf N (x.2 • φ) (cutoffAt n ρ (s + (e - j) * τ))) (b := E) (w := []) (a := 1) (fun x m => by
    obtain ⟨mem, z, recurs, π, pulls, eq, nef⟩ := h x m
    refine ⟨z, fun _ => ⟨_, (cut.cutoffAt _).isShort (tame_smul tame _)⟩, fun e (lt : e < g.natDegree + 1) => ?_, fun w is =>
      temp.sub_mem (v := fun e => word Z ((x.1, weightOf N (x.2 • φ) (cutoffAt n ρ (s + (e - j) * τ))) :: w)) (fun i => ?_) j⟩
    · have : (e : ℝ) * τ ≤ g.natDegree * τ := by gcongr; omega
      rw [eq] at z ⊢
      exact near _ mem pulls z sub nef _ ⟨by linarith [mul_nonneg e.cast_nonneg τ0.le], by linarith⟩
    simpa only [Int.cast_sub, Int.cast_natCast, Nat.cast_add, add_sub_right_comm] using recurs (i - j) w is) (by simp [IsWord]) (Eventually.of_forall fun _ _ _ t => by rwa [one_mul])
    (c := (Polynomial.X ^ j %ₘ g).coeff) (j := j) (m := g.natDegree + 1)
  refine (this.of_sub (null (.of_forall fun _ _ _ _ _ _ => by simp [word, weightTestProduct, List.foldr_map]))).mono ?_
  have few : (j : ℝ) + 1 ≤ (τ⁻¹ + 1) * (s + 1) := by linarith [(le_mul_inv_iff₀ τ0).2 lo, inv_pos.2 τ0]
  rw [mul_one]; gcongr ?_ ^ _
  grw [sum_le_sum fun e m => coeff e m j, few]; simp [mul_pow]; linarith

end FormsAsCovers.Summit.Far.Prime
