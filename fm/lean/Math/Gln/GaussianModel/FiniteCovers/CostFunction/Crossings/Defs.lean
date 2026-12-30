import Gln.GaussianModel.FiniteCovers.CostFunction.CellwiseGates
import Gln.GaussianModel.Foundations.Motives.Reductions.Measurable

noncomputable section
namespace FiniteCoverTheory.Plane.Band
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z}

structure Crossing (B : P.Band) where
  β : Z → ℝ
  profile : IsOpenProfile β
  mass_mem : mass β ∈ Ioc 0 1
  width : mass B.ψ + 1 < B.w
  low : ∃ ξ ≤ 0, ∀ z, B.ψ z ≠ 0 → Z.pos z ∈ Ioo ξ (ξ + Real.log 2)
  high : ∃ ξ ≥ 1, ∀ z, β z ≠ 0 → Z.pos z ∈ Ioo ξ (ξ + Real.log 2)
  S : Finset Nat.Primes
  Δ : Nat.Primes → ℝ
  good : ∀ p ∈ S, p ∈ P.good
  pos : ∀ p ∈ S, 0 < Δ p
  le : ∀ p ∈ S, ∀ᵐ v ∂placesOver P.D p, ∀ z, 0 < β (z * P.θ (p, v)) → β (z * P.θ (p, v)) + Δ p / Real.log p / Z.exp z ≤ B.ψ z

namespace Crossing
variable {B : P.Band} (X : B.Crossing) (p : Nat.Primes) (v : L.Place) (N N' N'' : L.Sub Unit) {f g : Nat.Primes → ℝ} {c : ℝ}

@[simps] def probe : P.Band := ⟨B.w, X.β, X.profile, X.mass_mem.1, by linarith [X.width, X.mass_mem.2, B.pos]⟩

abbrev K : L.Sub Unit := P.K B.w X.β
abbrev red : Spec L (Loc v (X.Δ p * P.D.ord p v)) := redAt v (X.Δ p * P.D.ord p v)

def hat : Flag.Map (L.Sub Unit) (Jets (X.red p v X.K)) := (jet _).comp (redMap v _)

def span : ℝ := ∫ v, rk (X.hat p v N ⊔ X.hat p v N') ∂placesOver P.D p
def share : ℝ := X.span p N N
def beyond : ℝ := X.span p N N' - X.share p N'

def deg : ℝ := ∑ p ∈ X.S, X.Δ p
def mean (f : Nat.Primes → ℝ) : ℝ := (∑ p ∈ X.S, X.Δ p * f p) / X.deg

theorem hat_apply : X.hat p v N = jet _ (X.red p v N) := rfl

theorem w_pos (X : B.Crossing) : (0 : ℝ) < B.w := B.pos.trans B.lt
theorem jetCorank_eq_mass_div : cork X.K = mass X.β / B.w := X.probe.fibred.jetCorank_eq_mass_div₂
theorem corank_K_pos : 0 < cork X.K := X.jetCorank_eq_mass_div ▸ div_pos X.mass_mem.1 X.w_pos
@[simp] theorem corank_reduction : cork (X.red p v N) = cork N := by simp [cork, Spec.rk_eq]
@[simp] theorem rk_top : rk (⊤ : Jets (X.red p v X.K)) = 1 := Jets.rk_top (corank_pos_iff_ne_top.1 (by rw [corank_reduction]; exact X.corank_K_pos))

theorem disjoint {z} (h : B.ψ z ≠ 0) : X.β z = 0 := by
  obtain ⟨a, l, x⟩ := X.low
  obtain ⟨b, k, y⟩ := X.high
  by_contra n; linarith [(x z h).2, (y z n).1, Real.log_le_sub_one_of_pos two_pos]

theorem deg_nonneg : 0 ≤ X.deg := Finset.sum_nonneg fun p m => (X.pos p m).le

theorem sum_mono (h : ∀ p ∈ X.S, f p ≤ g p) : ∑ p ∈ X.S, X.Δ p * f p ≤ ∑ p ∈ X.S, X.Δ p * g p :=
  Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (h p m) (X.pos p m).le

theorem mean_mono (h : ∀ p ∈ X.S, f p ≤ g p) : X.mean f ≤ X.mean g := div_le_div_of_nonneg_right (X.sum_mono h) X.deg_nonneg
theorem mean_congr (h : ∀ p ∈ X.S, f p = g p) : X.mean f = X.mean g := (X.mean_mono (h · · |>.le)).antisymm (X.mean_mono (h · · |>.ge))
theorem mean_add : (X.mean fun p => f p + g p) = X.mean f + X.mean g := by simp [mean, mul_add, Finset.sum_add_distrib, add_div]
theorem mean_sub : (X.mean fun p => f p - g p) = X.mean f - X.mean g := by simp [mean, mul_sub, sub_div]
theorem mean_mul : (X.mean fun p => c * f p) = c * X.mean f := by simp only [mean, ← mul_div_assoc, Finset.mul_sum, mul_left_comm]
@[simp] theorem mean_zero : (X.mean fun _ => 0) = 0 := by simp [mean]
theorem mean_const (h : X.deg ≠ 0) : (X.mean fun _ => c) = c := by rw [mean, ← Finset.sum_mul]; exact mul_div_cancel_left₀ _ h
theorem mean_nonneg (h : ∀ p ∈ X.S, 0 ≤ f p) : 0 ≤ X.mean f := by simpa using X.mean_mono h

theorem mean_le (n : 0 ≤ c) (h : ∀ p ∈ X.S, f p ≤ c) : X.mean f ≤ c := by
  by_cases z : X.deg = 0
  · simpa [mean, z]
  · exact (X.mean_mono h).trans (X.mean_const z).le

theorem deg_mul_mean (f) : X.deg * X.mean f = ∑ p ∈ X.S, X.Δ p * f p := by
  rcases X.S.eq_empty_or_nonempty with e | n
  · simp [deg, e]
  · exact mul_div_cancel₀ _ (Finset.sum_pos X.pos n).ne'

theorem span_comm : X.span p N N' = X.span p N' N := by simp only [span, sup_comm]
@[simp] theorem span_self : X.span p N N = X.share p N := rfl
@[simp] theorem span_bot : X.span p N ⊥ = X.share p N := by simp [share, span]
@[simp] theorem span_top : X.span p N ⊤ = 1 := by simp [span]
@[simp] theorem share_top : X.share p ⊤ = 1 := X.span_top p _
@[simp] theorem share_bot : X.share p ⊥ = 0 := by simp [share, span, rk_bot]
@[simp] theorem beyond_self : X.beyond p N N = 0 := sub_self _
@[simp] theorem beyond_bot : X.beyond p N ⊥ = X.share p N := by simp [beyond]
theorem share_eq : X.share p N = ∫ v, rk (X.hat p v N) ∂placesOver P.D p := by simp [share, span]
theorem span_nonneg : 0 ≤ X.span p N N' := integral_nonneg fun _ => rk_nonneg _
theorem beyond_swap : X.beyond p N' N = X.beyond p N N' + X.share p N' - X.share p N := by simp [beyond, span_comm]

theorem excess_jet_le_div_jetCorank {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (K A A' : α) : exc (jet K A) (jet K A') ≤ exc A A' / cork K := by
  rw [Jets.excess_jets_eq_div_corank]; exact div_le_div_of_nonneg_right (excess_sup_right_le ..) (jetCorank_nonneg K)

variable {p} (m : p ∈ X.S)
include m

theorem integrable : Integrable (fun v => rk (X.hat p v N ⊔ X.hat p v N')) (placesOver P.D p) := by
  have := Meas.integrable_rk_over (D := P.D) (p := p) (Z := fun v => X.red p v N ⊔ X.red p v N' ⊔ X.red p v X.K)
    ((Meas _ _).sup ((Meas _ _).sup (Meas.redAt _) (Meas.redAt _)) (Meas.redAt _)) (X.pos p m)
  simp only [hat_apply, ← jet_sup, rk_jet, sh, corank_reduction, exc, Spec.rk_eq]
  exact (this.sub (integrable_const _)).div_const _

theorem integrable_rk : Integrable (fun v => rk (X.hat p v N)) (placesOver P.D p) := by simpa using X.integrable N N m
theorem integrable_excess_hat : Integrable (fun v => exc (X.hat p v N) (X.hat p v N')) (placesOver P.D p) := (X.integrable N N' m).sub (X.integrable_rk N' m)

theorem beyond_eq : X.beyond p N N' = ∫ v, exc (X.hat p v N) (X.hat p v N') ∂placesOver P.D p := by
  rw [beyond, share_eq, span, ← integral_sub (X.integrable N N' m) (X.integrable_rk N' m)]; rfl

theorem beyond_nonneg : 0 ≤ X.beyond p N N' := X.beyond_eq N N' m ▸ integral_nonneg fun _ => exc_nonneg ..

theorem beyond_triangle : X.beyond p N N'' ≤ X.beyond p N N' + X.beyond p N' N'' := by
  have i N N' := X.integrable_excess_hat N N' m
  simp only [X.beyond_eq _ _ m]; rw [← integral_add (i ..) (i ..)]
  exact integral_mono (i ..) ((i ..).add (i ..)) fun _ => excess_triangle₄ ..

theorem beyond_le : X.beyond p N N' ≤ exc N N' / cork X.K := by
  rw [X.beyond_eq _ _ m]
  refine (integral_mono (X.integrable_excess_hat N N' m) (integrable_const (exc N N' / cork X.K)) fun v => (excess_jet_le_div_jetCorank ..).trans ?_).trans (by simp)
  rw [corank_reduction]; exact div_le_div_of_nonneg_right ((X.red p v).excess_spec_le ..) (jetCorank_nonneg _)

variable {N N'} {M M' : L.Sub Unit}

theorem span_mono (h : N ≤ M) (k : N' ≤ M') : X.span p N N' ≤ X.span p M M' :=
  integral_mono (X.integrable _ _ m) (X.integrable _ _ m) fun v => by dsimp only; gcongr

theorem share_mono (h : N ≤ M) : X.share p N ≤ X.share p M := X.span_mono m h h

theorem beyond_mono (h : N ≤ M) (k : M' ≤ N') : X.beyond p N N' ≤ X.beyond p M M' := by
  simp only [X.beyond_eq _ _ m]
  exact integral_mono (X.integrable_excess_hat _ _ m) (X.integrable_excess_hat _ _ m) fun v => by dsimp only; gcongr

variable (N N' M M')

theorem span_le_one : X.span p N N' ≤ 1 := by simpa using X.span_mono m le_rfl (N := N) (le_top (a := N'))

theorem span_le_add : X.span p N N' ≤ X.span p M M' + (X.beyond p N M + X.beyond p N' M') := by
  have i N N' := X.integrable_excess_hat N N' m
  have j N N' := X.integrable N N' m
  simp only [X.beyond_eq _ _ m, span]; rw [← integral_add' (i ..) (i ..), ← integral_add' (j ..) ((i ..).add (i ..))]
  exact integral_mono (j ..) ((j ..).add ((i ..).add (i ..))) fun v => (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl (excess_sup_sup ..))

theorem abs_span_sub_le : |X.span p N N' - X.span p M M'| ≤ (dist N M + dist N' M') / cork X.K := by
  have h N M := (X.beyond_le N M m).trans (div_le_div_of_nonneg_right (excess_le_dist₂ ..) (jetCorank_nonneg _))
  rw [abs_le, add_div]
  constructor <;> linarith [X.span_le_add N N' m M M', X.span_le_add M M' m N N', h N M, h N' M', dist_comm M N ▸ h M N, dist_comm M' N' ▸ h M' N']

theorem span_inf_add_sup : X.span p (N ⊓ M) (N' ⊓ M') + X.span p (N ⊔ M) (N' ⊔ M') + (X.span p N M + X.span p N' M') ≤
    X.span p N N' + X.span p M M' + (X.share p (N ⊔ M) + X.share p (N' ⊔ M')) := by
  have j N N' := X.integrable N N' m
  have k N N' M M' := (j N N').add (j M M')
  simp only [share, span, ← integral_add' (j _ _) (j _ _), ← integral_add' (k _ _ _ _) (k _ _ _ _)]
  refine integral_mono ((k ..).add (k ..)) ((k ..).add (k ..)) fun v => ?_
  simp only [Pi.add_apply, sup_idem]
  generalize X.hat p v = f
  have a := excess_sup_sup (f (N ⊔ M)) (f (N' ⊔ M')) (f N ⊔ f M) (f N' ⊔ f M')
  rw [excess_of_ge₂ (f.le_sup ..), excess_of_ge₂ (f.le_sup ..), excess_of_ge₂ (sup_le_sup (f.le_sup ..) (f.le_sup ..)), sup_sup_sup_comm] at a
  have b : rk (f (N ⊓ M) ⊔ f (N' ⊓ M')) ≤ rk ((f N ⊔ f N') ⊓ (f M ⊔ f M')) := rk_mono (le_inf (by gcongr <;> simp) (by gcongr <;> simp))
  linarith [rk_sup_add_inf (f N ⊔ f N') (f M ⊔ f M')]

end Crossing
end FiniteCoverTheory.Plane.Band
