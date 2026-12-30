import Gln.GaussianModel.FormsAsCovers.FibrePowers.Counting

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {𝒰 : Ultrafilter I} {N M N' M' P Z : I → Sys Ω} {κ : I → ℝ} {Λ ε δ δ' c v : ℝ}

namespace Flow
variable (φ : Flow k) {X Y : Sys Ω}

section
variable {s t : ℝ}

@[simp] theorem flow_sys (t : ℝ) (N A : Ω.Sub Unit) : φ.flow t (sys N A) = sys (φ.emb t N) (φ.emb t A) := sysMap_sys ..
@[simp] theorem flow_one (X : Sys Ω) : φ.flow 1 X = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [φ.emb_one]
theorem flow_flow (p : 0 < s) (q : 0 < t) (X : Sys Ω) : φ.flow s (φ.flow t X) = φ.flow (s * t) X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [φ.emb_mul p q]
theorem flow_flow_inv (p : 0 < t) (X : Sys Ω) : φ.flow t (φ.flow t⁻¹ X) = X := by simp [φ.flow_flow p (inv_pos.2 p), p.ne']
@[simp] theorem rank_flow (t : ℝ) (X : Sys Ω) : (φ.flow t X).rank = X.rank := rank_sysMap ..
@[simp] theorem size_flow (t : ℝ) (X : Sys Ω) : (φ.flow t X).size = X.size := size_sysMap ..

theorem over_flow (p : 0 < t) (x : X.Over k ⊤) : (φ.flow t X).Over k ⊤ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  exact ⟨by simpa using φ.emb_mem p (Sys.over_sys.1 x).1, trivial, by rw [rank_flow]; exact x.pos⟩

theorem hull_flow (p : 0 < t) (X : Sys Ω) (Λ : ℝ) : (φ.flow t X).hull k Λ = X.hull k Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [flow_sys, Sys.hull_sys, rawHull]
  have e (A B : Ω.Sub Unit) : exc (φ.emb t A) (φ.emb t B) = exc A B := (φ.emb t).toEmb.excess_hom_eq ..
  rw [e]; congr 1
  refine (Function.Surjective.iInf_congr (fun K : {K : Ω.Sub Unit // k K} => (⟨φ.emb t K.1, φ.emb_mem p K.2⟩ : {K : Ω.Sub Unit // k K}))
    (fun K => ⟨⟨φ.emb t⁻¹ K.1, φ.emb_mem (inv_pos.2 p) K.2⟩, ?_⟩) fun K => by simp only [e]).symm
  simp [← φ.emb_mul p (inv_pos.2 p), p.ne', φ.emb_one]

theorem isSub_flow (p : 0 < t) (s : Y.IsSub k X) : (φ.flow t Y).IsSub k (φ.flow t X) := by
  obtain ⟨C, N, A, m, l, rfl, rfl⟩ := s
  simp only [flow_sys]
  exact Sys.isSub_sys (φ.emb_mem p m) ((φ.emb t).toLax.mono l) _

theorem covers_flow (p : 0 < t) (h : Sys.Covers k ε X Y) : Sys.Covers k ε (φ.flow t X) (φ.flow t Y) := fun M m Λ l => by
  rw [← φ.flow_flow_inv p M, ← map_mul, ← map_mul, φ.hull_flow p, φ.hull_flow p]
  exact h _ (φ.over_flow (inv_pos.2 p) m) Λ l

end
variable {s t : ℚ}

@[simp] theorem along_one (N : I → Sys Ω) : φ.along 1 N = N := by ext1; simp
theorem along_along (p : 0 < s) (q : 0 < t) (N : I → Sys Ω) : φ.along s (φ.along t N) = φ.along (s * t) N := by
  ext1; simp [φ.flow_flow (Rat.cast_pos.2 p) (Rat.cast_pos.2 q)]
theorem along_along_inv (p : 0 < t) (N : I → Sys Ω) : φ.along t (φ.along t⁻¹ N) = N := by simp [φ.along_along p (inv_pos.2 p), p.ne']

variable {φ} in
theorem _root_.Grand.Count.Systems.along (x : Systems k 𝒰 N) (p : 0 < t) : Systems k 𝒰 (φ.along t N) :=
  x.mono fun _ => φ.over_flow (Rat.cast_pos.2 p)

theorem hullIn_along (p : 0 < t) (N : I → Sys Ω) : hullIn k 𝒰 (φ.along t N) = hullIn k 𝒰 N := by
  ext; simp only [hullIn, along_apply, φ.hull_flow (Rat.cast_pos.2 p)]

end Flow

namespace Under

theorem of_zero (h : ∀ᶠ n in 𝒰, Sys.Covers k 0 (M n) (N n)) : Under k 𝒰 N M := fun _ p => h.mono fun _ h => h.mono p.le
theorem of_eq (h : N = M) : Under k 𝒰 N M := h ▸ of_zero (.of_forall fun _ => Sys.Covers.refl _ _)
theorem refl (N : I → Sys Ω) : Under k 𝒰 N N := of_eq rfl

theorem trans (h : Under k 𝒰 N M) (h' : Under k 𝒰 M P) : Under k 𝒰 N P := fun ε p => by
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with n a b using (b.trans a).mono (add_halves ε).le

instance : Trans (Under k 𝒰) (Under k 𝒰) (Under k 𝒰) := ⟨trans⟩

theorem congr (h : Under k 𝒰 N M) (a : N = N') (b : M = M') : Under k 𝒰 N' M' := a ▸ b ▸ h

theorem mul_right (h : Under k 𝒰 N M) (z : Systems k 𝒰 Z) : Under k 𝒰 (N * Z) (M * Z) := fun ε p => by
  filter_upwards [h ε p, z] with n a z using a.mul_right z

theorem mul_left (h : Under k 𝒰 N M) (z : Systems k 𝒰 Z) : Under k 𝒰 (Z * N) (Z * M) := (h.mul_right z).congr (mul_comm ..) (mul_comm ..)

theorem mul (h : Under k 𝒰 N M) (h' : Under k 𝒰 N' M') (x : Systems k 𝒰 N') (y : Systems k 𝒰 M) : Under k 𝒰 (N * N') (M * M') :=
  (h.mul_right x).trans (h'.mul_left y)

theorem self_mul [Complete Ω] (r : k.Rich) (x : Systems k 𝒰 N) (z : Systems k 𝒰 Z) : Under k 𝒰 N (N * Z) :=
  of_zero <| (x.and z).mono fun _ h => Sys.covers_mul r h.1 h.2

theorem mul_self [Complete Ω] (r : k.Rich) (x : Systems k 𝒰 N) (z : Systems k 𝒰 Z) : Under k 𝒰 N (Z * N) := mul_comm N Z ▸ self_mul r x z

theorem hullIn_le (h : Under k 𝒰 N M) (x : Systems k 𝒰 N) (y : Systems k 𝒰 M) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : hullIn k 𝒰 N κ Λ ≤ hullIn k 𝒰 M κ Λ := by
  refine (le_of_small (f := fun ε => hullIn k 𝒰 M κ Λ + ε * Λ) (fun ε e _ => ?_) (by fun_prop)).trans_eq (by simp)
  refine le_of_tendsto_of_tendsto (tendsto_hullIn x p l) ((tendsto_hullIn y p l).add_const _) ((h ε e).mono fun n h => ?_)
  have := p n
  exact (div_le_iff₀ this).2 ((h.hull_le (by positivity)).trans_eq (by field_simp))

end Under

def HasPiece (k : SubField Ω) (c : ℝ) (X T : Sys Ω) : Prop :=
  ∀ C : Sys Ω, C.Over k ⊤ → ∀ Λ ≥ 0, c * (T * C).hull k Λ + (1 - c) * C.hull k Λ ≤ (X * C).hull k Λ

namespace HasPiece
variable {X Y T : Sys Ω} {c' : ℝ}

theorem trans (h : HasPiece k c X Y) (h' : HasPiece k c' Y T) (z : 0 ≤ c) : HasPiece k (c * c') X T := fun C o Λ l => by
  linear_combination h C o Λ l + c * h' C o Λ l

variable [Complete Ω] (r : k.Rich)
include r

theorem mono (h : HasPiece k c X T) (t : T.Over k ⊤) (le : c' ≤ c) : HasPiece k c' X T := fun C o Λ l => by
  nlinarith [h C o Λ l, hull_le_mul_left r o t l]

theorem mul_hull_le {C : Sys Ω} (x : k X.source) (o : C.Over k ⊤) (l : 0 ≤ Λ) : X.rank * C.hull k Λ ≤ X.rank * (X * C).hull k Λ := by
  obtain e | p := X.rank_nonneg.eq_or_lt
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (hull_le_mul_left r o ⟨x, trivial, p⟩ l) p.le

theorem of_le {N K A : Ω.Sub Unit} (x : (sys N A).Over k ⊤) (m : k K) (le : K ≤ N) :
    HasPiece k (exc K A / exc N A) (sys N A) (sys K A) ∧ HasPiece k (exc N (A ⊔ K) / exc N A) (sys N A) (sys N (A ⊔ K)) := by
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 x
  constructor <;> intro C o Λ l
  all_goals
    have a := Sys.hull_mul_add_quot m n o l le A
    have b := mul_hull_le (X := sys K A) r (by simpa) o l
    have d := mul_hull_le (X := sys N (A ⊔ K)) r (by simpa) o l
    simp only [Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le le] at a b d ⊢
    field_simp
    linarith

theorem of_isSub (x : X.Over k ⊤) (s : T.IsSub k X) (p : 0 < c) (l : c * X.rank ≤ T.rank) : HasPiece k c X T := by
  have t := s.over x ((mul_pos p x.pos).trans_le l)
  replace l := (le_div_iff₀ x.pos).2 l
  obtain ⟨K, N, A, m, le, rfl, rfl⟩ := s
  exact (of_le r x m le).1.mono r t (by simpa using l)

theorem covers (h : HasPiece k c X T) (x : X.Over k ⊤) (t : T.Over k ⊤) (z : 0 ≤ c) (o : c ≤ 1) (m : ℕ) : Sys.Covers k ((1 - c) ^ m) (X ^ m) T := by
  intro C y Λ l
  induction m with
  | zero => simp only [pow_zero, one_mul]; linarith [(t.mul y).hull_le l, C.hull_nonneg (k := k) l]
  | succ m ih =>
    have a := h _ ((x.pow m).mul y) Λ l
    have b := hull_le_mul_left r (t.mul y) (x.pow m) l
    rw [mul_left_comm] at b
    rw [pow_succ' X, mul_assoc]
    have := sub_nonneg.2 o
    linear_combination a + c * b + (1 - c) * ih

end HasPiece

namespace Smallness
variable {φ : Flow k} {𝓣 : Smallness φ} {t : ℚ}

theorem exists_piece [Complete Ω] (𝓣 : Smallness φ) (r : k.Rich) (p : 0 < c) (q : 0 < δ) :
    ∃ η > 0, ∀ X T : Sys Ω, 𝓣.Tiny η X → T.Over k ⊤ → HasPiece k c X T → 𝓣.Tiny δ T := by
  have pow (m : ℕ) : ∀ δ > 0, ∃ η > 0, ∀ X : Sys Ω, 𝓣.Tiny η X → 𝓣.Tiny δ (X ^ m) := by
    induction m with
    | zero => exact fun δ p => ⟨1, one_pos, fun _ _ => by simpa using 𝓣.one p⟩
    | succ m ih =>
      intro δ p
      obtain ⟨η, e, h⟩ := ih (δ / 3) (by positivity)
      exact ⟨min η (δ / 3), by positivity, fun X x => pow_succ X m ▸ 𝓣.mul (h X (𝓣.mono x (by simp))) (𝓣.mono x (by simp))⟩
  obtain ⟨m, l⟩ := exists_pow_lt_of_lt_one (half_pos q) (sub_lt_self 1 (lt_min p one_pos))
  refine (pow m _ (half_pos q)).imp fun η => .imp_right fun h X T x t s => 𝓣.covers (h X x) t ?_
  exact ((s.mono r t (min_le_left c 1)).covers r (𝓣.over x) t (by positivity) (by simp) m).mono l.le

namespace Small

theorem systems (h : 𝓣.Small 𝒰 δ N) : Systems k 𝒰 N := Eventually.mono h fun _ => 𝓣.over
theorem mono (h : 𝓣.Small 𝒰 δ N) (l : δ ≤ δ') : 𝓣.Small 𝒰 δ' N := Eventually.mono h fun _ h => 𝓣.mono h l
theorem mul (h : 𝓣.Small 𝒰 (δ / 3) N) (h' : 𝓣.Small 𝒰 (δ / 3) M) : 𝓣.Small 𝒰 δ (N * M) := (Eventually.and h h').mono fun _ h => 𝓣.mul h.1 h.2

theorem under (h : 𝓣.Small 𝒰 (δ / 2) M) (p : 0 < δ) (x : Systems k 𝒰 N) (u : Under k 𝒰 N M) : 𝓣.Small 𝒰 δ N := by
  filter_upwards [h, x, u _ (half_pos p)] with n using 𝓣.covers

end Small

namespace Negligible

theorem systems (h : 𝓣.Negligible 𝒰 N) : Systems k 𝒰 N := (h 1 one_pos).systems
protected theorem one : 𝓣.Negligible 𝒰 (1 : I → Sys Ω) := fun _ p => .of_forall fun _ => 𝓣.one p
protected theorem mul (h : 𝓣.Negligible 𝒰 N) (h' : 𝓣.Negligible 𝒰 M) : 𝓣.Negligible 𝒰 (N * M) := fun δ p => (h _ (by positivity)).mul (h' _ (by positivity))

protected theorem prod {α : Type*} {s : Finset α} {N : α → I → Sys Ω} (h : ∀ a ∈ s, 𝓣.Negligible 𝒰 (N a)) : 𝓣.Negligible 𝒰 (∏ a ∈ s, N a) :=
  Finset.prod_induction _ _ (fun _ _ => .mul) .one h

protected theorem pow (h : 𝓣.Negligible 𝒰 N) (m : ℕ) : 𝓣.Negligible 𝒰 (N ^ m) := by
  simpa using Negligible.prod (s := .range m) fun _ _ => h

theorem along (h : 𝓣.Negligible 𝒰 N) (p : 0 < t) : 𝓣.Negligible 𝒰 (φ.along t N) := fun δ q =>
  Eventually.mono (h (δ / max (t : ℝ) 1) (by positivity)) fun _ h => 𝓣.mono (𝓣.flow h (Rat.cast_pos.2 p)) (mul_div_cancel₀ _ (by positivity)).le

theorem under (h : 𝓣.Negligible 𝒰 M) (x : Systems k 𝒰 N) (u : Under k 𝒰 N M) : 𝓣.Negligible 𝒰 N := fun _ p => (h _ (half_pos p)).under p x u

theorem bounded (h : 𝓣.Negligible 𝒰 N) : 𝓣.Bounded 𝒰 N := fun δ q => eventually_mem_nhdsWithin.mono fun _ p => h.along p δ q

theorem part [Complete Ω] (r : k.Rich) (h : 𝓣.Negligible 𝒰 M) : IsPart k 𝒰 N M → 𝓣.Negligible 𝒰 N := fun ⟨c, p, s⟩ δ q => by
  obtain ⟨η, e, l⟩ := 𝓣.exists_piece r p q
  filter_upwards [h η e, s] with n x s
  exact l _ _ x (s.1.over (𝓣.over x) ((mul_pos p (𝓣.over x).pos).trans_le s.2)) (.of_isSub r (𝓣.over x) s.1 p s.2)

end Negligible

theorem Bounded.mul (h : 𝓣.Bounded 𝒰 N) (h' : 𝓣.Bounded 𝒰 M) : 𝓣.Bounded 𝒰 (N * M) := fun δ p => by
  filter_upwards [h (δ / 3) (by positivity), h' (δ / 3) (by positivity)] with t a b
  rw [map_mul]; exact a.mul b

macro "by_systems" : tactic => `(tactic| focus ((repeat' with_reducible first
  | assumption | exact Smallness.Negligible.systems ‹_› | exact Smallness.IsRuler.systems ‹_› | exact Systems.one | apply Systems.mul | apply Systems.pow
  | refine Systems.along ?_ (by with_unfolding_all positivity)); done))

theorem exists_above [Complete Ω] [Unbounded (𝒰 : Filter I)] (r : k.Rich) {α : Type} [Countable α] {Z : α → I → Sys Ω} (h : ∀ a, 𝓣.Negligible 𝒰 (Z a)) :
    ∃ P, 𝓣.Negligible 𝒰 P ∧ ∀ a, Under k 𝒰 (Z a) P := by
  classical
  obtain ⟨P, all⟩ := exists_diagonal (l := (𝒰 : Filter I)) (A := fun _ => Sys Ω)
    (p := fun (m : ℕ ⊕ α) n P => m.elim (fun m : ℕ => 𝓣.Tiny (1 / (m + 1)) P) fun a => Sys.Covers k 0 P (Z a n)) fun t => by
      refine ((eventually_all_finset t).2 fun m mem => ?_).mono fun n h => ⟨(∏ a ∈ t.toRight, Z a) n, h⟩
      obtain m | a := m
      · exact Negligible.prod (fun a _ => h a) _ (by positivity)
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_toRight.2 mem)]
        filter_upwards [(h a).systems, (Negligible.prod (s := t.toRight.erase a) fun a _ => h a).systems] with n using Sys.covers_mul r
  refine ⟨P, fun δ p => ?_, fun a => .of_zero (all (.inr a))⟩
  obtain ⟨m, l⟩ := exists_nat_one_div_lt p
  exact Small.mono (all (.inl m)) l.le

theorem exists_all [Complete Ω] [Unbounded (𝒰 : Filter I)] (r : k.Rich) {α : Type} [Countable α] {p : α → (I → Sys Ω) → Prop}
    (h : ∀ a, ∃ Z, 𝓣.Negligible 𝒰 Z ∧ ∀ P, 𝓣.Negligible 𝒰 P → Under k 𝒰 Z P → p a P) : ∃ P, 𝓣.Negligible 𝒰 P ∧ ∀ a, p a P := by
  choose Z z h using h
  exact (exists_above r z).imp fun P l => ⟨l.1, fun a => h a P l.1 (l.2 a)⟩

namespace LeUpToNegligible

theorem of_under (h : Under k 𝒰 N M) : 𝓣.LeUpToNegligible 𝒰 N M := ⟨1, .one, by simpa⟩
theorem refl (N : I → Sys Ω) : 𝓣.LeUpToNegligible 𝒰 N N := of_under (.refl N)

theorem trans : 𝓣.LeUpToNegligible 𝒰 N M → 𝓣.LeUpToNegligible 𝒰 M M' → 𝓣.LeUpToNegligible 𝒰 N M'
  | ⟨P, p, h⟩, ⟨Q, q, h'⟩ => ⟨P * Q, p.mul q, mul_assoc P Q M' ▸ h.trans (h'.mul_left p.systems)⟩

theorem mul (x : Systems k 𝒰 N') (y : Systems k 𝒰 M) : 𝓣.LeUpToNegligible 𝒰 N M → 𝓣.LeUpToNegligible 𝒰 N' M' → 𝓣.LeUpToNegligible 𝒰 (N * N') (M * M')
  | ⟨P, p, h⟩, ⟨Q, q, h'⟩ => ⟨P * Q, p.mul q, mul_mul_mul_comm P M Q M' ▸ h.mul h' x (p.systems.mul y)⟩

theorem along (q : 0 < t) : 𝓣.LeUpToNegligible 𝒰 N M → 𝓣.LeUpToNegligible 𝒰 (φ.along t N) (φ.along t M)
  | ⟨P, p, h⟩ => ⟨_, p.along q, fun ε e => (h ε e).mono fun n h => by simpa using φ.covers_flow (Rat.cast_pos.2 q) h⟩

end LeUpToNegligible

theorem exists_limit [Unbounded (𝒰 : Filter I)] {J : Type*} (𝒱 : Ultrafilter J) {S : J → I → Sys Ω} {μ : J → I → ℝ} {s : Set (I → Sys Ω)}
    (small : ∀ δ > 0, ∀ᶠ j in 𝒱, 𝓣.Small 𝒰 δ (S j) ∧ ∀ n, 0 < μ j n) (c : s.Countable) : ∃ P κ, 𝓣.Negligible 𝒰 P ∧ (∀ n, 0 < κ n) ∧
      ∀ N ∈ s, Systems k 𝒰 N → ∀ Λ ≥ 0, Tendsto (fun j => hullIn k 𝒰 (S j * N) (μ j) Λ) 𝒱 (𝓝 (hullIn k 𝒰 (P * N) κ Λ)) := by
  have := c.to_subtype
  obtain ⟨h, lim⟩ : ∃ h : (I → Sys Ω) → ℝ → ℝ, ∀ N, Systems k 𝒰 N → ∀ Λ ≥ 0, Tendsto (fun j => hullIn k 𝒰 (S j * N) (μ j) Λ) 𝒱 (𝓝 (h N Λ)) :=
    ⟨_, fun N x Λ l => tendsto_limUnder_of_mem ((small 1 one_pos).mono fun j w =>
      ⟨hullIn_nonneg (w.1.systems.mul x) w.2 l, hullIn_le (w.1.systems.mul x) w.2 l⟩)⟩
  let q (m : ℕ × Option (s × ℚ)) (n : I) (P : Sys Ω) (κ : ℝ) : Prop := m.2.elim (𝓣.Tiny (1 / (m.1 + 1)) P) fun x =>
    Systems k 𝒰 x.1.1 → dist ((P * x.1.1 n).hull k (|(x.2 : ℝ)| * κ) / κ) (h x.1 |(x.2 : ℝ)|) < 1 / (m.1 + 1)
  have ev (m) : ∀ᶠ j in 𝒱, ∀ᶠ n in 𝒰, q m n (S j n) (μ j n) := by
    obtain ⟨m, _ | ⟨N, y⟩⟩ := m
    · exact (small _ (by positivity)).mono fun _ h => h.1
    · simp only [q, Option.elim, eventually_imp_distrib_left]; intro x
      filter_upwards [small 1 one_pos, Metric.tendsto_nhds.1 (lim N x _ (abs_nonneg (y : ℝ))) (1 / (m + 1)) (by positivity)] with p w lt
      exact ((tendsto_hullIn (w.1.systems.mul x) w.2 (abs_nonneg _)).dist tendsto_const_nhds).eventually_lt_const lt
  obtain ⟨a, all⟩ := exists_diagonal (l := (𝒰 : Filter I)) (A := fun _ => Sys Ω × Set.Ioi (0 : ℝ)) (p := fun m n a => q m n a.1 a.2) fun t => by
    obtain ⟨j, w, e⟩ := ((small 1 one_pos).and ((eventually_all_finset t).2 fun m _ => ev m)).exists
    exact ((eventually_all_finset t).2 e).mono fun n h => ⟨⟨S j n, μ j n, w.2 n⟩, h⟩
  have neg : 𝓣.Negligible 𝒰 fun n => (a n).1 := fun δ p =>
    have ⟨m, lt⟩ := exists_nat_one_div_lt p
    Small.mono (all (m, none)) lt.le
  have pos (n) : 0 < (a n).2.1 := (a n).2.2
  refine ⟨_, _, neg, pos, fun N mem x Λ l => ?_⟩
  convert lim N x Λ l using 2
  have lip {X : I → Sys Ω} {κ} (x : Systems k 𝒰 X) (p : ∀ n, 0 < κ n) : LipschitzWith 1 fun Λ : ℝ => hullIn k 𝒰 X κ |Λ| := .of_le_add fun u v => by
    obtain l | l := le_total |u| |v|
    · exact (hullIn_mono x p (abs_nonneg _) l).trans (by simp)
    · exact (hullIn_le_add x p (abs_nonneg _) l).trans (by gcongr; exact abs_sub_abs_le_abs_sub u v)
  have lip' : LipschitzWith 1 fun Λ : ℝ => h N |Λ| := (isClosed_setOfPred_lipschitzWith 1).mem_of_tendsto
    (tendsto_pi_nhds.2 fun Λ : ℝ => lim N x _ (abs_nonneg Λ)) ((small 1 one_pos).mono fun p w => lip (w.1.systems.mul x) w.2)
  rw [← abs_of_nonneg l]
  refine congr_fun (Rat.denseRange_cast.equalizer (lip (neg.systems.mul x) pos).continuous lip'.continuous (funext fun y => ?_)) Λ
  exact Tendsto.limUnder_eq (Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun m _ => (all (m, some (⟨N, mem⟩, y))).mono fun _ h => h x)

end Smallness
end FormsAsCovers.Powers
