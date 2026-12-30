import Gln.GaussianModel.Arakelov.Currents.CycleModels.QuotientModels

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite GaussianFoundations.Laurent Locus
open QuaternionForms hiding mean
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded Λ)
open RamanujanBound (copyAlong IsHard)
open Hodge (Form basic charge closed res fn AmbientAffineSpace)
open Fintype (card)
variable {F R E X : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S T T' : Blocks}
  [Nonempty S.ι] [Nonempty T.ι] [Nonempty T'.ι]

namespace Infinite
open Sheaf
variable (𝔓 : Infinite τ γ E) [Theta.Multipliers R]

variable [moves : Fact (∀ i, S.moving i)] (Z : RamanujanBound.Variety Qbar) [e : Embedded Z S] (I : Ideal Z.A)

def _root_.Arakelov.Current.equations : Set (S.Poly ℂ) := MvPolynomial.map (algebraMap Qbar ℂ) '' {p | (∃ g, p ∈ S.forms Qbar g) ∧ e.reduce p ∈ I}

theorem mem_tiny [Z.Homog I] {a} (zero : Hodge.Vanishes {x ∈ Hodge.locus S | ∀ p, e.reduce p ∈ I → p.aeval x = 0} a) : a ∈ 𝔓.tiny (equations Z I) := by
  have hom : ∀ f ∈ equations Z I, ∃ a, f ∈ S.locus.forms a := by rintro _ ⟨_, ⟨⟨_, h⟩, -⟩, rfl⟩; exact ⟨_, complexify_mem h⟩
  refine vanishes_mem zero _ (fun a h ε l => .of_forall fun _ T => ?_) fun f s z _ => 𝔓.mul_mem_tiny hom s fun x m k => z x ⟨m, aeval_eq_zero Z I m fun g p h i => ?_⟩
  · rw [(isCurrent T.isVolume).closed a h, norm_zero]; exact mul_nonneg l.le ENNReal.toReal_nonneg
  exact (MvPolynomial.eval_map ..).symm.trans (k _ ⟨p, ⟨⟨g, h⟩, i⟩, rfl⟩)

variable {Z I} in
theorem pow_mem_marked {δ : ℝ} {m : S.Mark} (h : ∀ᶠ n : ℕ in atTop, I ^ ⌈δ * n⌉₊ ≤ (m.ideal fun _ => n).map e.reduce) {f} (i : f ∈ equations Z I) {n : ℕ} (pos : 0 < n) (small : δ ≤ (n : ℝ)⁻¹) :
    ∀ᶠ i in τ.𝒰, S.locus.reduce f ^ (τ.N i / n) ∈ marked m i := by
  obtain ⟨p, ⟨⟨g, hom⟩, i⟩, rfl⟩ := i
  filter_upwards [τ.tendsto_N.eventually h, Divisible.out (τ := τ) n pos] with j le d
  have l : ⌈δ * τ.N j⌉₊ ≤ τ.N j / n := Nat.ceil_le.2 (by grw [small, Nat.cast_div_charZero d, inv_mul_eq_div])
  have := toComplex_marked (Z := Z) (m := m) (i := j) (f := e.reduce (p ^ (τ.N j / n))) ((e.deg_eq _).ge ⟨_, MvPolynomial.IsWeightedHomogeneous.pow hom _, rfl⟩) (by
    rw [map_pow, show S.units (τ.N j) = fun _ => τ.N j from funext fun k => ite_eq_left (moves.out k)]; exact le (Ideal.pow_le_pow_right l (Ideal.pow_mem_pow i _)))
  rwa [toComplex_reduce, map_pow] at this

theorem sheaf_marks (B : Problem S F Unit) (t : Set S.Mark) (D) : (𝔓.sheaf (grid τ S) ((·, 1) '' t ∪ B)).obj D =
    (𝔓.sheaf (grid τ S) B).obj D ⊓ ⨅ m : t, (𝔓.mark (grid τ S) (marked m.1) D.1).comap (.proj ()) := Submodule.ext fun v => by
  rw [Set.union_comm, mem_sheaf_union, Submodule.mem_inf, Set.forall_mem_image]; simp [row_apply]

theorem exists_thin_marks {J : Set (S.Poly ℂ)} {B : Problem S F Unit} {t : Set S.Mark} {a : S.ι → ℚ} {m ε} (p : (𝔓.sheaf (grid τ S) ((·, 1) '' t ∪ B)).Good (a - (𝔓.test S.locus).n))
    (q : (𝔓.sheaf (grid τ S) B).Good (a - (𝔓.test S.locus).n)) (kill : ∀ k ∈ t, ∀ f ∈ J, ∀ n ∈ Set.Ioc 0 m, ∀ᶠ i in τ.𝒰, S.locus.reduce f ^ (τ.N i / n) ∈ marked k i)
    (small : ∀ k : ℤ, |k| ≤ (𝔓.test S.locus).n → (𝔓.sheaf (grid τ S) B).rank (a + k) - (𝔓.sheaf (grid τ S) ((·, 1) '' t ∪ B)).rank (a + k) ≤ ε) : ∃ T : _ → 𝔓.Thin J m,
      (∀ j, Locus.rank (T j).T 0 ≤ (exists_bound (Y := S.locus) 𝔓).choose * ε) ∧
        ∀ p, mean p (𝔓.sheaf (grid τ S) B) a - mean p (𝔓.sheaf (grid τ S) ((·, 1) '' t ∪ B)) a = ∑ j, (𝔓.test S.locus).round.κ j * p.sum (volume (T j).T) :=
  𝔓.exists_thin J (sheaf_anti Set.subset_union_right) p q (fun a => ⨅ m : t, (𝔓.mark (grid τ S) (marked m.1) a).comap (.proj ()))
    (fun _ => .iInf fun _ => (saturated_mark Grid.Fits.sees).comap _) (𝔓.sheaf_marks B t) (fun f i n l D _ h _ k => (Submodule.mem_iInf _).2 fun m =>
      act_mark h ((kill m m.2 f i n l).mono fun _ h _ _ => Ideal.mul_mem_right _ _ h) D.1 ((mem_sheaf.1 k).1 ()).1) small

theorem good_of_regular {W : Problem S F Unit} {a₀ : ℕ} (h : γ.RegularFrom a₀ W) {k : ℤ} {N : ℕ} (l : a₀ + (S.room + 2) + N ≤ k) : (𝔓.sheaf (grid τ S) W).Good (k - N) :=
  (𝔓.good (a := a₀ + (S.room + 2)) (le_add_of_nonneg_left a₀.cast_nonneg') fun _ l => h.2 _ fun i =>
    mod_cast (le_add_of_nonneg_right (room_pos S).le).trans (l i : (a₀ + (S.room + 2) : ℚ) ≤ _)).mono fun _ => show (a₀ + (S.room + 2) : ℚ) ≤ k - N by norm_cast; omega

variable [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasSections]

theorem exists_weights (o : ℤ) : ∃ b : Fin (card S.Var + 1) → ℝ, ∀ {W : Problem S F Unit} (p), γ.IsCycle W → (𝔓.sheaf (grid τ S) W).Good (o - (𝔓.test S.locus).n) →
    𝔓.reading Z (γ.cl Z W) (.inl p) = ∑ j, b j * mean p (𝔓.sheaf (grid τ S) W) (o + j : ℤ) := by
  obtain ⟨b, -, lagrange⟩ := exists_lagrange (card S.Var) o
  refine ⟨(b · |>.eval 0), fun {W} p cycle good => .trans ?_ (sum_congr rfl fun _ _ => mul_comm ..)⟩
  have := lagrange (fun k => mean p (𝔓.sheaf (grid τ S) W) k) (by simpa using (adds_mean p).recurs (a := 0) (o := o) unimodular_axes (by simpa using good))
  exact (𝔓.value_reads_sheaf_reading Z (grid τ S) cycle (.inl p)).unique (Value.sum (fun j => ⟨b j, rfl, .of_forall fun _ => rfl⟩) ..) (eventually_atTop.2 ⟨_, this⟩)

theorem supports [Z.Homog I] (a₀ : ℕ) : ∃ s : Finset ℕ, (∀ k ∈ s, a₀ ≤ k) ∧ ∀ a ∈ closed S, a ∈ charge S 0 →
    Hodge.Vanishes {x ∈ Hodge.locus S | ∀ p, e.reduce p ∈ I → p.aeval x = 0} a → ∀ ε > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (B : Problem S F Unit) (t : Set S.Mark) c, letI W := (·, 1) '' t ∪ B
      (∀ m ∈ t, ∀ᶠ n : ℕ in atTop, I ^ ⌈δ * n⌉₊ ≤ (m.ideal fun _ => n).map e.reduce) → γ.RegularFrom a₀ B → γ.RegularFrom a₀ W →
        (γ.cl Z B - γ.cl Z W, c) ∈ 𝔓.has Z → ‖c a‖ ≤ ε * ∑ k ∈ s, (γ.dim B (fun _ => k) - γ.dim W fun _ => k) := by
  obtain ⟨o, eq⟩ : ∃ o : ℤ, o = a₀ + (S.room + 2) + (𝔓.test S.locus).n := ⟨_, rfl⟩
  obtain ⟨b, value⟩ := 𝔓.exists_weights Z o
  obtain ⟨s, mem⟩ : ∃ s : Finset ℕ, ∀ k, k ∈ s ↔ a₀ + (S.room + 2) ≤ k ∧ k ≤ a₀ + (S.room + 2) + 2 * (𝔓.test S.locus).n + card S.Var := ⟨_, fun _ => mem_Icc⟩
  refine ⟨s, fun k m => le_self_add.trans ((mem k).1 m).1, fun a cl neutral zero ε pos => ?_⟩
  obtain ⟨η, η0, le⟩ := exists_pos_mul_lt pos (∑ i, |b i| * ∑ j, |(𝔓.test S.locus).round.κ j| * (exists_bound (Y := S.locus) 𝔓).choose)
  obtain ⟨m, m0, tiny⟩ := ((eventually_gt_atTop 0).and (𝔓.mem_tiny Z I zero η η0)).exists
  filter_upwards [Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < (m : ℝ)⁻¹)] with δ small B t c marks hB hW has
  have rank (W : Problem S F Unit) {k} (m : k ∈ s) : (𝔓.sheaf (grid τ S) W).rank k = γ.dim W fun _ => k := by
    simpa using 𝔓.rank_sheaf _ W (a := k) fun _ => Nat.cast_pos.2 (by have := (mem k).1 m; omega)
  have nonneg k (m : k ∈ s) : 0 ≤ γ.dim B (fun _ => k) - γ.dim ((·, 1) '' t ∪ B) fun _ => k := by
    rw [← rank _ m, ← rank _ m]; exact sub_nonneg.2 (rank_mono (sheaf_anti Set.subset_union_right) _)
  have thin (i : Fin (card S.Var + 1)) := 𝔓.exists_thin_marks (J := equations Z I) (m := m) (𝔓.good_of_regular (k := o + i) hW (by omega)) (𝔓.good_of_regular hB (by omega))
    (ε := ∑ k ∈ s, (γ.dim B (fun _ => k) - γ.dim ((·, 1) '' t ∪ B) fun _ => k))
    (fun k m _ i n l => pow_mem_marked (marks k m) i l.1 (small.2.trans (inv_anti₀ (Nat.cast_pos.2 l.1) (Nat.cast_le.2 l.2)))) fun k l => by
      rw [abs_le] at l
      obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (a := o + i + k) (by omega)
      have m := (mem n).2 (by omega)
      rw [← Int.cast_add, e, Int.cast_natCast, rank _ m, rank _ m]; exact single_le_sum nonneg m
  choose T mass sub using thin
  have key p : 𝔓.reading Z (γ.cl Z B - γ.cl Z ((·, 1) '' t ∪ B)) (.inl p) = ∑ i, b i * ∑ j, (𝔓.test S.locus).round.κ j * p.sum (volume (T i j).T) := by
    rw [map_sub, Pi.sub_apply, value p (eventually_atTop.2 ⟨fun _ => a₀, hB.2⟩) (𝔓.good_of_regular hB eq.ge),
      value p (eventually_atTop.2 ⟨fun _ => a₀, hW.2⟩) (𝔓.good_of_regular hW eq.ge), ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_sub, sub]
  obtain ⟨-, -, p, q, -, k, -⟩ := exists_computes (Part.isMap ⟨.refl _, fun _ => rfl⟩) (Part.analytic _) cl neutral
  rw [show c a = ∑ i, b i • ∑ j, (𝔓.test S.locus).round.κ j • current (T i j).isVolume a by
    rw [has_computes has k, key, key]; simp [fun i j => k (T i j).isVolume, sum_add_distrib, mul_add, mul_sum, mul_left_comm Complex.I]]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le.le (sum_nonneg nonneg))
  simp only [sum_mul, mul_assoc]
  refine norm_sum_le_of_le _ fun i _ => (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun j _ => ?_) (abs_nonneg _))
  exact (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left ((tiny _).trans ((mul_le_mul_of_nonneg_left (mass i j) η0.le).trans (mul_left_comm ..).le)) (abs_nonneg _))

end Infinite
end Arakelov.Current
