import Gln.GaussianModel.AllRanks.CountingFunctions.Ruzsa
import Gln.GaussianModel.AllRanks.CountingFunctions.Sizes

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {φ : Scaling k} {H : Sizes k} {𝒰 : Ultrafilter I} {d : ℕ}
  {N M P Y Z W : I → Sys Ω} {κ : I → ℝ} {Λ Λ' t v σ : ℝ}

def Scaling.dyadic (φ : Scaling k) (W : I → Sys Ω) (a : ℤ) : I → Sys Ω := fun n => φ.flow (2 ^ a) (W n)

theorem Scaling.dyadic_dyadic (φ : Scaling k) (W : I → Sys Ω) (a b : ℤ) : φ.dyadic (φ.dyadic W a) b = φ.dyadic W (b + a) :=
  funext fun n => by simp only [dyadic]; rw [φ.flow_flow (by positivity) (by positivity), zpow_add₀ two_ne_zero]

theorem Scaling.dyadic_mul (φ : Scaling k) (N M : I → Sys Ω) (a : ℤ) : φ.dyadic (N * M) a = φ.dyadic N a * φ.dyadic M a := funext fun _ => map_mul ..

@[simp] theorem Scaling.dyadic_zero (φ : Scaling k) (W : I → Sys Ω) : φ.dyadic W 0 = W := funext fun _ => by simp [dyadic]

theorem Systems.dyadic (x : Systems k 𝒰 N) (φ : Scaling k) (a : ℤ) : Systems k 𝒰 (φ.dyadic N a) := x.flow φ _

theorem IsPart.of_tendsto (x : Systems k 𝒰 N) (y : ∀ᶠ n in 𝒰, (Y n).IsSub k (N n)) (t : Tendsto (fun n => (Y n).rank / (N n).rank) 𝒰 (𝓝 σ)) (p : 0 < σ) :
    IsPart k 𝒰 Y N := ⟨σ / 2, half_pos p, by
  filter_upwards [x, y, t.eventually_const_le (half_lt_self p)] with n x y l using ⟨y, (le_div_iff₀ x.pos).1 l⟩⟩

theorem exists_minimisers [Complete Ω] (x : Systems k 𝒰 N) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : ∃ (Y : I → Sys Ω) (σ : ℝ), σ ∈ Set.Icc 0 1 ∧
    (∀ᶠ n in 𝒰, (Y n).IsSub k (N n)) ∧ Tendsto (fun n => (Y n).rank / (N n).rank) 𝒰 (𝓝 σ) ∧
    Tendsto (fun n => ((N n).size - (Y n).size) / (N n).rank / κ n) 𝒰 (𝓝 (hullIn k 𝒰 N κ Λ - Λ * σ)) ∧
    ∀ t ≥ 0, hullIn k 𝒰 N κ t ≤ hullIn k 𝒰 N κ Λ + (t - Λ) * σ := by
  choose! Y s sub mem share corank _ tan using fun n (x : (N n).Over k ⊤) => exists_minimiser x (mul_nonneg l (p n).le)
  have lim := tendsto_limUnder_of_mem (x.mono mem)
  refine ⟨Y, _, isClosed_Icc.mem_of_tendsto lim (x.mono mem), x.mono sub, lim.congr' (x.mono fun n x => ?_),
    ((tendsto_hullIn x p l).sub (lim.const_mul Λ)).congr' (x.mono fun n x => ?_),
    fun t z => le_of_tendsto_of_tendsto (tendsto_hullIn x p z) ((tendsto_hullIn x p l).add (lim.const_mul _)) (x.mono fun n x => ?_)⟩ <;>
    have := p n <;> have := x.pos <;> dsimp only
  · rw [share n x]; field_simp
  · rw [corank n x]; field_simp
  · rw [div_add' _ _ _ (p n).ne']; gcongr ?_ / _; linarith [tan n x (t * κ n) (by positivity)]

namespace Stable
variable (𝓢 : Stable φ H 𝒰 d)

structure Reads (P : I → Sys Ω) (κ : I → ℝ) (N : I → Sys Ω) : Prop where
  negligible : H.Negligible 𝒰 P
  pos (n) : 0 < κ n
  «over» : Systems k 𝒰 N
  eq {Λ : ℝ} : 0 ≤ Λ → hullIn k 𝒰 (P * N) κ Λ = 𝓢.hull N Λ

theorem exists_reads {α : Sort*} [Countable α] (N : α → I → Sys Ω) : ∃ P κ, ∀ a, Systems k 𝒰 (N a) → 𝓢.Reads P κ (N a) :=
  have ⟨P, κ, z, p, h⟩ := 𝓢.bases (Set.countable_range N)
  ⟨P, κ, fun a x => ⟨z, p, x, h _ ⟨a, rfl⟩ x _⟩⟩

theorem exists_reads₂ (x : Systems k 𝒰 N) (y : Systems k 𝒰 M) : ∃ P κ, 𝓢.Reads P κ N ∧ 𝓢.Reads P κ M :=
  have ⟨P, κ, h⟩ := 𝓢.exists_reads ![N, M]; ⟨P, κ, h 0 x, h 1 y⟩

section
variable {𝓢}

theorem Reads.systems (b : 𝓢.Reads P κ N) : Systems k 𝒰 (P * N) := b.negligible.systems.mul b.over

theorem Reads.tendsto (b : 𝓢.Reads P κ N) (l : 0 ≤ Λ) : Tendsto (fun n => (P n * N n).hull k (Λ * κ n) / κ n) 𝒰 (𝓝 (𝓢.hull N Λ)) :=
  b.eq l ▸ tendsto_hullIn b.systems b.pos l

theorem IsBase.reads (b : 𝓢.IsBase P κ N) : 𝓢.Reads P κ N := ⟨b.negligible, b.pos, b.over, b.eq⟩

theorem IsBase.tendsto (b : 𝓢.IsBase P κ N) (l : 0 ≤ Λ) : Tendsto (fun n => (P n * N n).hull k (Λ * κ n) / κ n) 𝒰 (𝓝 (𝓢.hull N Λ)) := b.reads.tendsto l

end

section
variable (x : Systems k 𝒰 N)
include x

theorem hull_nonneg (l : 0 ≤ Λ) : 0 ≤ 𝓢.hull N Λ := have ⟨_, _, b, _⟩ := 𝓢.exists_reads₂ x x; b.eq l ▸ hullIn_nonneg b.systems b.pos l

theorem hull_le (l : 0 ≤ Λ) : 𝓢.hull N Λ ≤ Λ := have ⟨_, _, b, _⟩ := 𝓢.exists_reads₂ x x; b.eq l ▸ hullIn_le b.systems b.pos l

theorem hull_zero : 𝓢.hull N 0 = 0 := (𝓢.hull_le x le_rfl).antisymm (𝓢.hull_nonneg x le_rfl)

theorem hull_mono (l : 0 ≤ Λ) (h : Λ ≤ Λ') : 𝓢.hull N Λ ≤ 𝓢.hull N Λ' := by
  obtain ⟨_, _, b, -⟩ := 𝓢.exists_reads₂ x x
  rw [← b.eq l, ← b.eq (l.trans h)]; exact hullIn_mono b.systems b.pos l h

theorem hull_le_add (l : 0 ≤ Λ) (h : Λ ≤ Λ') : 𝓢.hull N Λ' ≤ 𝓢.hull N Λ + (Λ' - Λ) := by
  obtain ⟨_, _, b, -⟩ := 𝓢.exists_reads₂ x x
  rw [← b.eq l, ← b.eq (l.trans h)]; exact hullIn_le_add b.systems b.pos l h

theorem hull_mul_le (l : 0 ≤ Λ) (t1 : 1 ≤ t) : 𝓢.hull N (t * Λ) ≤ t * 𝓢.hull N Λ := by
  obtain ⟨_, _, b, -⟩ := 𝓢.exists_reads₂ x x
  rw [← b.eq l, ← b.eq (by positivity)]; exact hullIn_mul_le b.systems b.pos l t1

theorem hull_div_anti (p : 0 < Λ) (l : Λ ≤ Λ') : 𝓢.hull N Λ' / Λ' ≤ 𝓢.hull N Λ / Λ := by
  have := 𝓢.hull_mul_le x p.le ((one_le_div p).2 l)
  rw [div_mul_cancel₀ _ p.ne'] at this
  rw [div_le_iff₀ (p.trans_le l)]; exact this.trans_eq (by ring)

theorem concaveOn_hull : ConcaveOn ℝ (Set.Ici 0) (𝓢.hull N) :=
  have ⟨_, _, b, _⟩ := 𝓢.exists_reads₂ x x; (concaveOn_hullIn b.systems b.pos).congr fun _ l => b.eq l

theorem hull_congr (e : ∀ᶠ n in 𝒰, N n = M n) (l : 0 ≤ Λ) : 𝓢.hull N Λ = 𝓢.hull M Λ := by
  obtain ⟨_, _, b, b'⟩ := 𝓢.exists_reads₂ (M := M) x ((x.and e).mono fun _ h => h.2 ▸ h.1)
  rw [← b.eq l, ← b'.eq l]; exact hullIn_congr (e.mono fun _ h => by simp [h])

theorem hull_le_of_covers (y : Systems k 𝒰 M) (h : ∀ ε > 0, ∀ᶠ n in 𝒰, Sys.Covers k ε (M n) (N n)) (l : 0 ≤ Λ) : 𝓢.hull N Λ ≤ 𝓢.hull M Λ := by
  obtain ⟨P, κ, b, b'⟩ := 𝓢.exists_reads₂ x y
  refine le_of_forall_pos_le_add fun θ p => ?_
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt p Λ
  refine le_of_tendsto_of_tendsto (b.tendsto l) ((b'.tendsto l).add_const θ) ?_
  filter_upwards [h ε ε0, b.negligible.systems] with n h o
  have := b.pos n
  rw [div_add' _ _ _ this.ne', mul_comm (P n), mul_comm (P n)]; gcongr ?_ / _
  linear_combination h _ o (Λ * κ n) (by positivity) + κ n * lt.le

theorem hull_dyadic (a : ℤ) (l : 0 ≤ Λ) : 𝓢.hull (φ.dyadic N a) ((2 ^ a) ^ d * Λ) = (2 ^ a) ^ d * 𝓢.hull N Λ := by
  have per : Function.Periodic (fun a : ℤ => 𝓢.hull (φ.dyadic N a) ((2 ^ a) ^ d * Λ) / (2 ^ a) ^ d) 1 := fun a => by
    have e := 𝓢.flow (Λ := (2 ^ a) ^ d * Λ) (x.dyadic φ a) (by positivity)
    rw [show (fun n => φ.flow 2 (φ.dyadic N a n)) = φ.dyadic (φ.dyadic N a) 1 by ext; simp [Scaling.dyadic], φ.dyadic_dyadic] at e
    dsimp only
    rw [add_comm a, zpow_one_add₀ two_ne_zero, mul_pow, mul_assoc, e, mul_div_mul_left _ _ (by positivity)]
  rw [mul_comm _ (𝓢.hull N Λ), ← div_eq_iff (by positivity)]; simpa using per.int_mul_eq a

theorem hull_dyadic_min (e : ∀ Λ ≥ 0, 𝓢.hull N Λ = min v Λ) (a : ℤ) (l : 0 ≤ Λ) : 𝓢.hull (φ.dyadic N a) Λ = min ((2 ^ a) ^ d * v) Λ := by
  have := 𝓢.hull_dyadic (Λ := Λ / (2 ^ a) ^ d) x a (by positivity)
  rwa [e _ (by positivity), mul_min_of_nonneg _ _ (by positivity), mul_div_cancel₀ _ (by positivity)] at this

end

variable [Complete Ω]

theorem exists_reads_inv {α : Sort*} [Countable α] (N : α → I → Sys Ω) :
    ∃ (P : I → Sys Ω) (κ : I → ℝ), (∀ n, (P n).Over k ⊤ ∧ ∃ m : ℕ, (P n).rank = (m : ℝ)⁻¹) ∧ ∀ a, Systems k 𝒰 (N a) → 𝓢.Reads P κ (N a) := by
  obtain ⟨P, κ, z, p, h⟩ := 𝓢.bases (Set.countable_range N)
  have some (X : Sys Ω) : ∃ Y : Sys Ω, (Y.Over k ⊤ ∧ ∃ m : ℕ, Y.rank = (m : ℝ)⁻¹) ∧ (X.Over k ⊤ → ∃ Q, k Q ∧ Q ≠ ⊥ ∧ Y = X * sys Q ⊥) := by
    by_cases x : X.Over k ⊤
    · have := x.pos
      obtain ⟨m, big⟩ := exists_nat_ge X.rank⁻¹
      have m0 := (inv_pos.2 x.pos).trans_le big
      obtain ⟨Q, q, -, -, e⟩ := 𝓢.rich.exists_between (N' := (⊥ : Ω.Sub Unit)) (t := X.rank⁻¹ / m) k.bot k.top le_top (by rw [rk_bot]; positivity)
        (by simpa using (div_le_one m0).2 big)
      have ne : Q ≠ ⊥ := rk_eq_zero.not.1 (by rw [e]; positivity)
      exact ⟨_, ⟨x.mul (Sys.over_const q ne), m, by rw [Sys.rank_mul, Sys.rank_sys, excess_bot₂, e]; field_simp⟩, fun _ => ⟨Q, q, ne, rfl⟩⟩
    · exact ⟨1, ⟨.one, 1, by simp⟩, fun o => (x o).elim⟩
  choose Y inv e using some
  refine ⟨fun n => Y (P n), κ, fun _ => inv _, fun a x => ⟨fun s l => Eventually.mono (z s l) fun n o => ⟨(inv _).1, ?_⟩, p, x, fun {Λ} l => ?_⟩⟩
  · obtain ⟨Q, q, ne, e⟩ := e _ o.1
    simpa only [e, Sizes.tilt, Height.tilt_mul_const _ 𝓢.rich o.1 q ne zero_le_one] using o.2
  · rw [← h _ ⟨a, rfl⟩ x Λ l]
    refine Tendsto.limUnder_eq ((tendsto_hullIn (z.systems.mul x) p l).congr' ((z.systems.and x).mono fun n o => ?_))
    obtain ⟨Q, q, ne, e⟩ := e _ o.1
    simp only [Pi.mul_apply]
    rw [e, mul_right_comm, Sys.hull_mul_const 𝓢.rich (o.1.mul o.2).source (Sys.over_const q ne) (mul_nonneg l (p n).le)]

theorem hull_le_mul (x : Systems k 𝒰 N) (y : Systems k 𝒰 M) (l : 0 ≤ Λ) : 𝓢.hull N Λ ≤ 𝓢.hull (N * M) Λ := by
  obtain ⟨_, _, b, b'⟩ := 𝓢.exists_reads₂ x (x.mul y)
  rw [← b.eq l, ← b'.eq l, ← mul_assoc]; exact hullIn_le_mul b.systems b.pos 𝓢.rich y l

theorem hull_le_mul_left (x : Systems k 𝒰 N) (y : Systems k 𝒰 M) (l : 0 ≤ Λ) : 𝓢.hull N Λ ≤ 𝓢.hull (M * N) Λ := mul_comm N M ▸ 𝓢.hull_le_mul x y l

theorem hull_mul_le_of_size (x : Systems k 𝒰 N) (y : Systems k 𝒰 M) (t0 : 0 ≤ t) (h : ∀ᶠ n in 𝒰, (M n).size ≤ t * (M n).rank) (l : 0 ≤ Λ) :
    𝓢.hull (N * M) (t * Λ) ≤ t * 𝓢.hull N Λ := by
  obtain ⟨_, _, b, b'⟩ := 𝓢.exists_reads₂ x (x.mul y)
  rw [← b.eq l, ← b'.eq (by positivity), ← mul_assoc]; exact hullIn_mul_le_of_size b.systems b.pos 𝓢.rich y t0 h l

theorem hull_sub_le (x : Systems k 𝒰 N) (s : 0 < σ) (h : ∀ᶠ n in 𝒰, (Y n).IsSub k (N n) ∧ σ * (N n).rank ≤ (Y n).rank) (l : 0 ≤ Λ) (le : Λ ≤ Λ') :
    σ * (𝓢.hull Y Λ' - 𝓢.hull Y Λ) ≤ 𝓢.hull N Λ' - 𝓢.hull N Λ := by
  obtain ⟨_, _, b, b'⟩ := 𝓢.exists_reads₂ x (IsPart.systems ⟨σ, s, h⟩ x)
  rw [← b.eq l, ← b'.eq l, ← b.eq (l.trans le), ← b'.eq (l.trans le)]
  refine hullIn_sub_le b.systems b.pos s ((h.and b.negligible.systems).mono fun n ⟨h, o⟩ => ⟨h.1.mul_left o.source, ?_⟩) l le
  simpa [mul_left_comm σ] using mul_le_mul_of_nonneg_left h.2 o.pos.le

theorem tendsto_hull_mul {J : Type*} {L : Filter J} {Z : J → I → Sys Ω} (z : ∀ δ > 0, ∀ᶠ j in L, H.Within 𝒰 (Z j) 1 δ) (x : Systems k 𝒰 N) (l : 0 ≤ Λ) :
    Tendsto (fun j => 𝓢.hull (Z j * N) Λ) L (𝓝 (𝓢.hull N Λ)) := (nhds_basis_Icc_pos _).tendsto_right_iff.2 fun _ p =>
  have ⟨δ, δ0, h⟩ := 𝓢.small x l p
  (z δ δ0).mono fun _ z => ⟨(sub_le_self _ p.le).trans (𝓢.hull_le_mul_left x z.systems l), h _ z⟩

theorem tendsto_hull_dyadic (w : H.Bounded 𝒰 W) (x : Systems k 𝒰 N) (l : 0 ≤ Λ) : Tendsto (fun a => 𝓢.hull (φ.dyadic W a * N) Λ) atBot (𝓝 (𝓢.hull N Λ)) :=
  𝓢.tendsto_hull_mul (fun _ p => tendsto_two_zpow.eventually (w.eventually_flow 𝓢.scales one_pos p)) x l

theorem hull_negligible (z : H.Negligible 𝒰 Z) (x : Systems k 𝒰 N) (l : 0 ≤ Λ) : 𝓢.hull (Z * N) Λ = 𝓢.hull N Λ :=
  tendsto_nhds_unique tendsto_const_nhds (𝓢.tendsto_hull_mul (L := pure ()) (Z := fun _ => Z) z x l)

theorem isMeter (w : Systems k 𝒰 W) : IsMeter k fun X => 𝓢.hull (W * fun _ => X) := .of_tendsto (l := (𝒰 : Filter I)) fun X V x v => by
  obtain ⟨P, κ, b, b'⟩ := 𝓢.exists_reads₂ (w.mul (.const x)) (w.mul (.const v))
  refine ⟨fun n X Λ => (P n * W n * X).hull k (Λ * κ n) / κ n, (b.negligible.systems.mul w).mono fun n o => (isMeter_hull 𝓢.rich o).unit (b.pos n), fun Λ l => ?_⟩
  simp only [mul_assoc]; exact ⟨b.tendsto l.le, b'.tendsto l.le⟩

end Stable
end Grand.Count
