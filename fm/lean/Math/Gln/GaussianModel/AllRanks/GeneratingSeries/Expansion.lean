import Gln.GaussianModel.AllRanks.GeneratingSeries.ContinuousLinearMaps
import Gln.GaussianModel.AllRanks.GeneratingSeries.RapidDecay
import Gln.GaussianModel.AllRanks.Zeros.ExplicitClassSpaces

noncomputable section

namespace Grand.Series

open Limit Tube
open Test (WaveIndex modulatedWindow coeff)
open Zero (Space)

variable {n N k d : ℕ} [HasField n] {P ι J I T : Type} [Fintype ι] {S : J → ℝ} {R w : I → ℝ} {c : J → ℂ}

def Uniformly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : J → Test ι E) : Prop := ∀ l, ∃ A, ∀ j, (φ j).seminorm l ≤ A

theorem Uniformly.comp {φ : J → Test ι ℝ} (h : Uniformly φ) (e : I → J) : Uniformly fun i => φ (e i) := fun l => (h l).imp fun _ a _ => a _

theorem Uniformly.bounded {φ : J → Test ι ℝ} (h : Uniformly φ) (l) : Bounded S fun j => (φ j).seminorm l :=
  (h l).elim fun A a => (Bounded.const A).of_nonneg (fun _ => Test.seminorm_nonneg _ _) a

theorem Uniformly.prodTest {φ : J → Fin k → Test ι ℝ} (h : ∀ a, Uniformly (φ · a)) : Uniformly fun j => prodTest (φ j) := fun l => by
  choose A b using fun a => h a l
  refine ⟨∏ a, 2 ^ l * A a, fun j => (Test.seminorm_map_le _ _ l).trans ?_⟩
  grw [Complex.ofRealCLM_norm, one_mul, Test.seminorm_columns_le]
  gcongr with a
  exacts [fun a _ => mul_nonneg (by positivity) (Test.seminorm_nonneg _ _), b a j]

structure Expansion (N : ℕ) (Ψ : Test (ι × Fin k) ℂ) where
  Index : Type
  scale : Index → ℝ
  coeff : Index → ℂ
  fn : Index → Fin k → Test ι ℝ
  counted : Counted scale
  negligible : Negligible scale coeff
  level : ∀ j a, (fn j a).level ∣ N
  uniformly : ∀ a, Uniformly (fn · a)
  hasSum : ∀ x, HasSum (fun j => coeff j * prodTest (fn j) x) (Ψ x)

theorem nonempty_expansion [NeZero k] [NeZero N] {Ψ : Test (ι × Fin k) ℂ} (l : Ψ.level ∣ N) : Nonempty (Expansion N Ψ) := by
  have neg : Negligible WaveIndex.weight fun j => coeff j Ψ := (negligible_iff WaveIndex.one_le_weight).2 fun K =>
    let ⟨_, _, _, b⟩ := Test.coeff_le (ι × Fin k) ℂ K
    ⟨_, fun j => (le_div_iff₀' (pow_pos (one_pos.trans_le j.one_le_weight) K)).2 (b Ψ j)⟩
  let r (j : WaveIndex (ι × Fin k)) := √‖coeff j Ψ‖ ^ (k : ℝ)⁻¹
  have small : Negligible WaveIndex.weight r := neg.norm.sqrt.rpow (by simp [NeZero.pos k])
  refine ⟨{j : WaveIndex (ι × Fin k) // j.Fits N}, (·.1.weight), fun j => coeff j.1 Ψ / √‖coeff j.1 Ψ‖, fun j a => r j • modulatedWindow (j.1.part (·, a)),
    (Counted.of_summable (fun j => one_pos.trans_le j.one_le_weight) (WaveIndex.summable_weight _) .self).comp Subtype.val_injective,
    (neg.norm.sqrt.comp Subtype.val).of_le fun j => by simp [abs_of_nonneg], fun j a => (Test.level_smul_dvd _ _).trans (j.2.part _).level_dvd, fun a l => ?_, fun x => ?_⟩
  · obtain ⟨C, p, b⟩ := Test.seminorm_wave_le_size_pow ι l
    refine (small.exists_mul_le (b := fun j => C * j.weight ^ l) (by bounded)).imp fun A h j => le_trans ?_ (h j)
    obtain ⟨D, ne, -, u⟩ := j.1.exists_fits
    grw [Test.seminorm_smul, mul_comm, b]
    gcongr
    exacts [zero_le_one.trans (WaveIndex.one_le_size _), (j.1.size_part_le (Prod.mk_left_injective a)).trans
      ((le_mul_of_one_le_left (zero_le_one.trans j.1.one_le_size) (Nat.one_le_cast.2 (by omega))).trans u)]
  · refine ((hasSum_subtype_iff_of_support_subset (s := {j : WaveIndex _ | j.Fits N}) fun j h => fits_of_coeff (left_ne_zero_of_smul h) l (NeZero.ne N)).2
      ((Test.sums_complex Ψ).hasSum x)).congr_fun fun j => ?_
    rw [prodTest, MultilinearMap.map_smul_univ, ← Test.wave_eq_columns, Fin.prod_const, Real.rpow_inv_natCast_pow (Real.sqrt_nonneg _) (NeZero.ne k)]
    by_cases h : coeff j.1 Ψ = 0 <;> simp [h, ← mul_assoc]

theorem sums_of [NeZero N] (h : Counted S) (neg : Negligible S c) {ψ : J → Test ι ℂ} {Ψ : Test ι ℂ} (l : ∀ j, (ψ j).level ∣ N) (u : Uniformly ψ)
    (s : ∀ x, HasSum (fun j => c j * ψ j x) (Ψ x)) : Test.Sums (fun j => c j • ψ j) N Ψ :=
  ⟨NeZero.ne N, fun j => (Test.level_smul_dvd _ _).trans (l j), fun k => (u k).elim fun A a => ((neg.summable_norm h).mul_right A).of_nonneg_of_le
    (fun _ => Test.seminorm_nonneg _ _) fun j => by grw [Test.seminorm_smul, a], s⟩

variable [Setting n P] {X : J → I → Class P} {Y : I → Class P}

theorem Rapid.hasSum (r : Rapid (fun x : J × I => R x.2) (fun x => w x.2) fun x => X x.1 x.2) (h : Counted S) (neg : Negligible S c)
    (s : ∀ i, HasSum (fun j => c j • X j i) (Y i)) : Rapid R w Y := by
  obtain ⟨A, a⟩ := (neg.norm.rpow (inv_root_pos P)).summable h
  refine r.imp fun C r K => (r K).elim fun M l => ⟨A * M, fun i => (le_div_iff₀' (big_pow_pos _ _)).1 ?_⟩
  rw [mul_assoc, mul_div_assoc]
  exact (s i).norm_le_of_bounded (a.mul_right _) fun j => by grw [norm_smul_class, (le_div_iff₀' (big_pow_pos _ _)).2 (l (j, i))]

def Keeps (B : Space P) (R : I → ℝ) (X : I → Class P) : Prop :=
  ∃ (y : I → B) (ε : I → ℝ) (C : ℕ), ∃ θ > (0 : ℝ), Negligible R ε ∧ ∀ i, B.incl (y i) = X i ∧ ‖y i‖ ≤ big (R i) ^ C * (‖X i‖ + ‖ε i‖) ^ θ + ‖ε i‖

theorem Keeps.rapid {B : Space P} (h : Keeps B R Y) (e : J → I) {w : J → ℝ} (b : Bounded (fun j => R (e j)) w) (r : Rapid (fun j => R (e j)) w fun j => Y (e j)) :
    ∃ y : J → B, (∀ j, B.incl (y j) = Y (e j)) ∧ Rapid (fun j => R (e j)) w y := by
  obtain ⟨y, ε, C, θ, p, neg, l⟩ := h
  have t := Rapid.of_negligible (H := fun j => R (e j)) ((neg.comp e).trans b).norm
  refine ⟨_, fun j => (l (e j)).1, (Rapid.add (((r.norm.add t).rpow p).of_le_mul (Bounded.self.big.pow C) fun j => ?_) t).of_le fun j => (l (e j)).2⟩
  rw [norm_mul, mul_comm, Real.norm_of_nonneg (r := _ + _) (by positivity)]

theorem keeps_of_holds {B : Space P} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Λ : J → V →L[ℂ] Class P} (h : B.Holds R Y S Λ) : Keeps B R Y :=
  let ⟨y, C, θ, p, l⟩ := h.1
  ⟨y, 0, C, θ, p, .zero, by simpa using l⟩

theorem Keeps.comp {B : Space P} (h : Keeps B R Y) (e : J → I) : Keeps B (fun j => R (e j)) fun j => Y (e j) :=
  let ⟨_, _, C, θ, p, neg, l⟩ := h
  ⟨_, _, C, θ, p, neg.comp e, fun j => l (e j)⟩

theorem bounded_left (a b : I → ℝ) : Bounded (fun i => big (a i) * big (b i)) a :=
  Bounded.self.of_abs_le fun _ => (abs_le_big _).trans (le_mul_of_one_le_right (big_pos _).le (one_le_big _))

theorem bounded_right (a b : I → ℝ) : Bounded (fun i => big (a i) * big (b i)) b := by simpa only [mul_comm] using bounded_left b a

variable (d) in
def Generic (Q : Space P → Prop) : Prop := ∃ (ι : Type) (R : ι → ℝ) (X : ι → Class P), Counted R ∧ IsPoly d R X ∧
  ∀ B : Space P, (∃ (y : ι → B) (C : ℕ), ∃ θ > (0 : ℝ), ∀ i, B.incl (y i) = X i ∧ ‖y i‖ ≤ big (R i) ^ C * ‖X i‖ ^ θ) → Q B

theorem isPoly_sum {X : I → Class P} {Y : J → Class P} (a : IsPoly d R X) (b : IsPoly d S Y) : IsPoly d (Sum.elim R S) (Sum.elim X Y) := by
  have key {ι : Type} {R' : ι → ℝ} {X : ι → Class P} (h : IsPoly d R' X) (f : I ⊕ J → Option ι) (e : ∀ x, ∀ i ∈ f x, R' i = Sum.elim R S x) :
      IsPoly d (Sum.elim R S) fun x => ∑ i ∈ (f x).toFinset, X i :=
    .sum_finset (.of_le_const 1 fun x => by cases f x <;> simp) (h.reindex _ (Bounded.self.congr fun x => (e _ _ (Option.mem_toFinset.1 x.2.2)).symm))
  exact ((key a Sum.getLeft? (by simp)).add (key b Sum.getRight? (by simp))).congr (by simp)

namespace Generic

variable {Q Q' : Space P → Prop}

theorem mono (h : Generic d Q) (l : ∀ B, Q B → Q' B) : Generic d Q' := let ⟨_, _, _, a, b, c⟩ := h; ⟨_, _, _, a, b, fun B k => l B (c B k)⟩

theorem and (h : Generic d Q) (h' : Generic d Q') : Generic d fun B => Q B ∧ Q' B :=
  let ⟨⟨_, _, _, a, b, c⟩, _, _, _, a', b', c'⟩ := And.intro h h'
  ⟨_, _, _, Zero.counted_sum a a', isPoly_sum b b', fun B ⟨_, C, θ, p, l⟩ => ⟨c B ⟨_, C, θ, p, fun i => l (.inl i)⟩, c' B ⟨_, C, θ, p, fun i => l (.inr i)⟩⟩⟩

theorem all [Finite T] {Q : T → Space P → Prop} (h : ∀ t, Generic d (Q t)) : Generic d fun B => ∀ t, Q t B := by
  have := Fintype.ofFinite T
  suffices ∀ s : Finset T, Generic d fun B => ∀ t ∈ s, Q t B by simpa using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, 0, _, .of_finite, .zero, by simp⟩
  | cons t s _ ih => simpa using (h t).and ih

theorem allOrders (h : Generic d Q) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {Λ : J → V →L[ℂ] Class P} (c : Counted S)
    (p : IsPoly d (S ·.1) fun p : J × {w : V // ‖w‖ ≤ 1} => Λ p.1 p.2) :
    Zero.AllOrders d fun B => Q B ∧ ∃ L : J → V →L[ℂ] B, Bounded S L ∧ ∀ a w, B.incl (L a w) = Λ a w :=
  let ⟨_, _, _, a, b, q⟩ := h
  (Zero.allOrders_holds a c b p).mono fun B k => ⟨q B k.1, k.2⟩

end Generic

theorem negligible_incl (B : Space P) {y : I → B} (h : Negligible R y) : Negligible R fun i => B.incl (y i) := by
  obtain ⟨r, p, l⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((B.incl.continuous.norm.tendsto' 0 0 (by simp)).eventually (eventually_le_nhds one_pos))
  refine ((Bounded.const (‖(r : ℂ)⁻¹‖ ^ (root P : ℝ)⁻¹ * 1)).mul_negligible (h.norm.rpow (inv_root_pos P))).of_le fun i =>
    Zero.norm_le_of_ball B.incl.toLinearMap (fun w b => ?_) _
  rw [← inv_smul_smul₀ (Complex.ofReal_ne_zero.2 p.ne') w, map_smul, norm_smul_class]
  gcongr
  exact l (by simpa [norm_smul, abs_of_pos p, p] using b)

theorem generic_keeps (hS : Counted S) (hR : Counted R) (neg : Negligible S c) (p : IsPoly d (fun x : J × I => big (S x.1) * big (R x.2)) fun x => X x.1 x.2)
    (sum : ∀ i, HasSum (fun j => c j • X j i) (Y i)) : Generic d (Keeps · R Y) := by
  classical
  let s (i) := (hS.finite (big (R i))).toFinset
  have mem {i j} : j ∈ s i ↔ big (S j) ≤ big (R i) := Set.Finite.mem_toFinset _
  have le : Bounded (fun x : Σ i, s i => R x.1) fun x => S x.2 := Bounded.self.big.of_abs_le fun x => (abs_le_big _).trans (mem.1 x.2.2)
  have head : IsPoly d R fun i => ∑ j ∈ s i, c j • X j i := .sum_finset (hS.bounded_card le)
    ((p.reindex (fun x : Σ i, s i => (x.2, x.1)) (le.big.mul Bounded.self.big)).smul ((neg.bounded.comp _).trans le))
  refine ⟨_, _, _, Zero.counted_sum (hS.prod hR (bounded_left _ _) (bounded_right _ _)) hR, isPoly_sum p head, fun B ⟨y, C, θ, pos, l⟩ => ?_⟩
  have b : Bounded (fun x : I × J => big (S x.2) * big (R x.1)) fun x => y (.inl x.swap) :=
    (((Bounded.self.big.pow C).mul (p.bounded.norm.rpow pos.le)).of_le fun x => (l (.inl x)).2).comp Prod.swap
  have t : Negligible (fun x : I × J => big (S x.2) * big (R x.1)) fun x => (if x.2 ∈ s x.1 then 0 else c x.2) • y (.inl x.swap) :=
    (Negligible.by_cases (fun x : I × J => x.2 ∈ s x.1) (Negligible.zero.congr fun x => (ite_eq_left x.2).symm) (((neg.comp _).trans (Bounded.self.big.mul
      (Bounded.self.big.of_nonneg (fun _ => (big_pos _).le) fun x => (not_le.1 (mt mem.2 x.2)).le))).congr fun x => (ite_eq_right x.2).symm)).smul_bounded b
  have tail := Negligible.tsum (f := fun i j => (if j ∈ s i then 0 else c j) • y (.inl (j, i))) hS t (bounded_right _ _) (bounded_left _ _)
  have eq (i) : ∑ j ∈ s i, c j • X j i + B.incl (∑' j, (if j ∈ s i then 0 else c j) • y (.inl (j, i))) = Y i := by
    have u := B.incl.hasSum (((t.comp (i, ·)).trans (bounded_left _ _)).summable hS).hasSum
    rw [← Finset.sum_ite_of_true (p := (· ∈ s i)) (fun _ => id) _ 0]
    exact ((hasSum_sum_of_ne_finset_zero fun j m => ite_eq_right m).add u).unique ((sum i).congr_fun fun j => by
      by_cases m : j ∈ s i <;> simp [m, (l _).1])
  refine ⟨fun i => y (.inr i) + ∑' j, (if j ∈ s i then 0 else c j) • y (.inl (j, i)), _, C, θ, pos, tail.norm.add (negligible_incl B tail).norm,
    fun i => ⟨by rw [map_add, (l _).1]; exact eq i, ?_⟩⟩
  rw [Real.norm_of_nonneg (by positivity)]
  refine norm_add_le_of_le ((l _).2.trans ?_) (le_add_of_nonneg_right (norm_nonneg _))
  have := big_pos (R i)
  dsimp only [Sum.elim_inr]
  grw [eq_sub_of_add_eq (eq i), norm_sub_le]
  gcongr; exact le_add_of_nonneg_left (norm_nonneg _)

end Grand.Series
