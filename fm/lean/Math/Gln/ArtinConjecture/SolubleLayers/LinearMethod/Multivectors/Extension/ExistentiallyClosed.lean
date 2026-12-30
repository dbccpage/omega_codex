import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.HolomorphicFunctions
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology IsUltrametricDist
variable {ι k C A : Type} [NontriviallyNormedField k] [NormedField C] [NormedAlgebra k C]

variable (k C) in
def retr : Filter (C → k) := ⨅ f : MvPolynomial C k, comap (fun ρ => ‖MvPolynomial.eval ρ f‖) (𝓝 ‖MvPolynomial.aeval id f‖)

theorem tendsto_retr (f : MvPolynomial C k) : Tendsto (fun ρ => ‖MvPolynomial.eval ρ f‖) (retr k C) (𝓝 ‖MvPolynomial.aeval id f‖) :=
  tendsto_iInf' f tendsto_comap

def IsScalarLimit (m : (C → k) → k) (c : C) : Prop := Tendsto (fun ρ => m ρ - ρ c) (retr k C) (𝓝 0)

namespace IsScalarLimit
variable {m n : (C → k) → k} {c d : C}

theorem self (c : C) : IsScalarLimit (fun ρ : C → k => ρ c) c := by simpa [IsScalarLimit] using tendsto_const_nhds

theorem poly (f : MvPolynomial C k) : IsScalarLimit (MvPolynomial.eval · f) (MvPolynomial.aeval id f) :=
  tendsto_zero_iff_norm_tendsto_zero.2 (by
    have := tendsto_retr (f - MvPolynomial.X (MvPolynomial.aeval (id : C → C) f) : MvPolynomial C k); simpa using this)

theorem const (a : k) : IsScalarLimit (fun _ => a) (algebraMap k C a) := by simpa using poly (C := C) (.C a)

theorem one : IsScalarLimit (fun _ => (1 : k)) (1 : C) := by simpa using const (C := C) (1 : k)

theorem congr (h : IsScalarLimit m c) (e : ∀ᶠ ρ in retr k C, m ρ = n ρ) : IsScalarLimit n c := Tendsto.congr' (e.mono fun _ e => by simp only [e]) h

theorem norm (h : IsScalarLimit m c) : Tendsto (‖m ·‖) (retr k C) (𝓝 ‖c‖) := by
  have := (tendsto_retr (k := k) (.X c)).add (squeeze_zero_norm (fun ρ => abs_norm_sub_norm_le (m ρ) (ρ c))
    (f := fun ρ => ‖m ρ‖ - ‖ρ c‖) (tendsto_zero_iff_norm_tendsto_zero.1 h))
  simpa using this

theorem add (h : IsScalarLimit m c) (l : IsScalarLimit n d) : IsScalarLimit (fun ρ => m ρ + n ρ) (c + d) := by
  unfold IsScalarLimit
  convert (Tendsto.add h l).add (poly (.X c + .X d)) using 2 <;> simp; ring

theorem mul (h : IsScalarLimit m c) (l : IsScalarLimit n d) : IsScalarLimit (fun ρ => m ρ * n ρ) (c * d) := by
  unfold IsScalarLimit
  convert ((Tendsto.zero_mul_isBoundedUnder_le h l.norm.isBoundedUnder_le).add
    (Tendsto.zero_mul_isBoundedUnder_le l (self c).norm.isBoundedUnder_le)).add (poly (.X c * .X d)) using 2 <;> simp; ring

theorem sub (h : IsScalarLimit m c) (l : IsScalarLimit n d) : IsScalarLimit (fun ρ => m ρ - n ρ) (c - d) := by
  simpa [sub_eq_add_neg] using h.add ((const (-1)).mul l)

theorem pow (h : IsScalarLimit m c) (j : ℕ) : IsScalarLimit (m · ^ j) (c ^ j) := by
  induction j with
  | zero => simpa using one
  | succ j ih => simpa only [pow_succ] using ih.mul h

theorem inv (h : IsScalarLimit m c) (ne : c ≠ 0) : IsScalarLimit (fun ρ => (m ρ)⁻¹) c⁻¹ := by
  have a := (one.sub (h.mul (self c⁻¹))).norm
  rw [mul_inv_cancel₀ ne, sub_self, norm_zero] at a
  replace a := a.div h.norm (norm_ne_zero_iff.2 ne)
  rw [zero_div] at a
  refine tendsto_zero_iff_norm_tendsto_zero.2 (a.congr' ((h.norm.eventually_ne (norm_ne_zero_iff.2 ne)).mono fun ρ e => ?_))
  rw [Pi.div_apply, ← norm_div, sub_div, mul_div_cancel_left₀ _ (norm_ne_zero_iff.1 e), one_div]

theorem eq_zero_iff [(retr k C).NeBot] (h : IsScalarLimit m c) : c = 0 ↔ Tendsto m (retr k C) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, ← norm_eq_zero]
  exact ⟨fun e => e ▸ h.norm, tendsto_nhds_unique h.norm⟩

end IsScalarLimit

variable [NormedCommRing A] [NormedAlgebra k A] [NormedAlgebra C A] [IsUltrametricDist A]

inductive Comb : ((C → k) → A) → A → Prop
  | single {m c} (h : IsScalarLimit m c) (a : A) : Comb (m · • a) (c • a)
  | add {f g x y} : Comb f x → Comb g y → Comb (fun ρ => f ρ + g ρ) (x + y)

def Lim (f : (C → k) → A) (y : A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g x, Comb g x ∧ ‖y - x‖ ≤ ε ∧ ∀ᶠ ρ in retr k C, ‖f ρ - g ρ‖ ≤ ε

theorem add_le {a b c : A} {ε : ℝ} (h : ‖a‖ ≤ ε) (l : ‖b‖ ≤ ε) (e : a + b = c := by ring) : ‖c‖ ≤ ε :=
  e ▸ (norm_add_le_max _ _).trans (max_le h l)

theorem sub_le {a b c : A} {ε : ℝ} (h : ‖a‖ ≤ ε) (l : ‖b‖ ≤ ε) (e : a - b = c := by ring) : ‖c‖ ≤ ε :=
  add_le h ((norm_neg b).trans_le l) (by rw [← e]; ring)

variable {f g : (C → k) → A} {x y : A} {m : (C → k) → k} {c : C} {B : ℝ}

theorem Comb.lim (h : Comb f x) : Lim f x := fun _ e => ⟨f, x, h, by simp [e.le]⟩

theorem Comb.mul (h : Comb f x) (l : Comb g y) : Comb (fun ρ => f ρ * g ρ) (x * y) := by
  induction h with
  | add _ _ a b => simpa only [add_mul] using a.add b
  | single h a => induction l with
    | add _ _ a b => simpa only [mul_add] using a.add b
    | single l b => simpa only [smul_mul_smul_comm] using Comb.single (h.mul l) (a * b)

theorem Comb.bdd (h : Comb f x) : ∀ᶠ B in atTop, ∀ᶠ ρ in retr k C, ‖f ρ‖ ≤ B := by
  induction h with
  | add _ _ a b => exact (a.and b).mono fun _ h => (h.1.and h.2).mono fun _ h => add_le h.1 h.2
  | single h a => simpa only [norm_smul] using (eventually_gt_atTop _).mono fun _ l => (h.norm.mul_const ‖a‖).eventually_le_const l

variable (A) in
theorem IsScalarLimit.lim (h : IsScalarLimit m c) : Lim (fun ρ => algebraMap k A (m ρ)) (algebraMap C A c) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using (Comb.single h (1 : A)).lim

namespace Lim

theorem of_approx (h : ∀ ε : ℝ, 0 < ε → ∃ g x, Lim g x ∧ ‖y - x‖ ≤ ε ∧ ∀ᶠ ρ in retr k C, ‖f ρ - g ρ‖ ≤ ε) : Lim f y := fun ε e => by
  obtain ⟨g, x, h, a, b⟩ := h ε e
  obtain ⟨g', x', h, a', b'⟩ := h ε e
  exact ⟨g', x', h, add_le a a', (b.and b').mono fun _ h => add_le h.1 h.2⟩

theorem congr (h : Lim f x) (e : ∀ᶠ ρ in retr k C, f ρ = g ρ) : Lim g x :=
  of_approx fun _ l => ⟨f, x, h, by simp [l.le], e.mono fun _ e => by simp [e, l.le]⟩

theorem add (h : Lim f x) (l : Lim g y) : Lim (fun ρ => f ρ + g ρ) (x + y) := fun ε e => by
  obtain ⟨_, _, h, a, b⟩ := h ε e
  obtain ⟨_, _, l, a', b'⟩ := l ε e
  exact ⟨_, _, h.add l, add_le a a', (b.and b').mono fun _ h => add_le h.1 h.2⟩

theorem bdd (h : Lim f x) : ∃ B > 0, ‖x‖ ≤ B ∧ ∀ᶠ ρ in retr k C, ‖f ρ‖ ≤ B := by
  obtain ⟨g, _, h, -, b⟩ := h 1 one_pos
  obtain ⟨B, h, B1, l⟩ := (h.bdd.and ((eventually_ge_atTop 1).and (eventually_ge_atTop ‖x‖))).exists
  exact ⟨B, one_pos.trans_le B1, l, (h.and b).mono fun _ h => add_le h.1 (h.2.trans B1)⟩

theorem mul (h : Lim f x) (l : Lim g y) : Lim (fun ρ => f ρ * g ρ) (x * y) := fun ε e => by
  have le {a b : A} {B : ℝ} (B0 : 0 < B) (h : ‖a‖ ≤ ε / B) (l : ‖b‖ ≤ B) : ‖a * b‖ ≤ ε := (norm_mul_le_of_le h l).trans (by field_simp; rfl)
  obtain ⟨B, B0, u, v⟩ := l.bdd
  obtain ⟨_, _, h, a, b⟩ := h _ (div_pos e B0)
  obtain ⟨D, D0, u', v'⟩ := h.lim.bdd
  obtain ⟨_, _, l, a', b'⟩ := l _ (div_pos e D0)
  refine ⟨_, _, h.mul l, add_le (le B0 a u) (le D0 a' u'), ?_⟩
  filter_upwards [b, v, b', v'] with _ a u a' u' using add_le (le B0 a u) (le D0 a' u')

variable [IsScalarTower k C A]

theorem const (a : A) : Lim (fun _ : C → k => a) a := by simpa using (Comb.single (IsScalarLimit.one (k := k) (C := C)) a).lim

theorem sub (h : Lim f x) (l : Lim g y) : Lim (fun ρ => f ρ - g ρ) (x - y) := by simpa [sub_eq_add_neg] using h.add ((const (-1)).mul l)

theorem prod (s : Finset ι) {f : ι → (C → k) → A} {x : ι → A} (h : ∀ i, Lim (f i) (x i)) : Lim (fun ρ => ∏ i ∈ s, f i ρ) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s _ ih => simpa only [Finset.prod_cons] using (h i).mul ih

theorem sum (s : Finset ι) {f : ι → (C → k) → A} {x : ι → A} (h : ∀ i, Lim (f i) (x i)) : Lim (fun ρ => ∑ i ∈ s, f i ρ) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem pow (h : Lim f x) (n : ℕ) : Lim (f · ^ n) (x ^ n) := by simpa using prod (.range n) fun _ => h

end Lim

variable [IsScalarTower k C A] [CompleteSpace k]

variable (k) in
theorem exists_orth (s : Finset ι) (a : ι → A) (x : A) {t : ℝ} (ht : 1 < t) :
    ∃ b : ι → k, ∀ d : ι → k, ‖x - ∑ j ∈ s, b j • a j‖ ≤ t * ‖x - ∑ j ∈ s, d j • a j‖ := by
  let W := Submodule.span k (a '' s)
  have mem (w) : w ∈ W ↔ ∃ b : ι → k, ∑ j ∈ s, b j • a j = w := Submodule.mem_span_image_finset_iff_exists_fun' k
  by_cases m : x ∈ W
  · exact ((mem x).1 m).imp fun b e d => by rw [e, sub_self, norm_zero]; positivity
  have : FiniteDimensional k W := .span_of_finite k (s.finite_toSet.image a)
  obtain ⟨w, hw, l⟩ := (Metric.infDist_lt_iff W.nonempty).1
    (lt_mul_left ((W.closed_of_finiteDimensional.notMem_iff_infDist_pos W.nonempty).1 m) ht)
  refine ((mem w).1 hw).imp fun b e d => ?_
  rw [e, ← dist_eq_norm, ← dist_eq_norm]
  exact l.le.trans (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem ((mem _).2 ⟨d, rfl⟩)) (by positivity))

variable [(retr k C).NeBot]

theorem norm_sum_le (s : Finset ι) (a : ι → A) {m : ι → (C → k) → k} {c : ι → C} (h : ∀ i, IsScalarLimit (m i) (c i))
    (l : ∀ᶠ ρ in retr k C, ‖∑ i ∈ s, m i ρ • a i‖ ≤ B) : ‖∑ i ∈ s, c i • a i‖ ≤ B := by
  induction s using Finset.cons_induction generalizing m c B with
  | empty => simpa using l
  | cons i s _ ih =>
    have B0 : 0 ≤ B := (norm_nonneg _).trans l.exists.choose_spec
    refine (le_iff_forall_one_lt_le_mul₀ B0).2 fun t ht => ?_
    obtain ⟨b, hb⟩ := exists_orth k s a (a i) ht
    simp only [Finset.sum_cons] at l ⊢
    have u : ∀ᶠ ρ in retr k C, ‖m i ρ • (a i - ∑ j ∈ s, b j • a j)‖ ≤ B * t := l.mono fun ρ l => by
      by_cases z : m i ρ = 0
      · rw [z, zero_smul, norm_zero]; positivity
      grw [norm_smul, hb fun j => -(m j ρ / m i ρ), ← l, mul_left_comm, ← norm_smul, mul_comm]
      simp [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ z]
    refine add_le (b := c i • (a i - ∑ j ∈ s, b j • a j)) (ih (fun j => (h j).add ((h i).mul (.const (b j))))
      ((l.and u).mono fun ρ h => sub_le (h.1.trans (le_mul_of_one_le_right B0 ht.le)) h.2 ?_)) ?_ ?_
    · simp only [add_smul, smul_sub, Finset.smul_sum, mul_smul, Finset.sum_add_distrib]; ring
    · simp only [norm_smul] at u ⊢
      exact le_of_tendsto ((h i).norm.mul_const _) u
    · simp only [add_smul, smul_sub, Finset.smul_sum, mul_smul, Finset.sum_add_distrib, algebraMap_smul]; ring

namespace Lim

theorem norm_le (h : Lim f x) (l : ∀ᶠ ρ in retr k C, ‖f ρ‖ ≤ B) : ‖x‖ ≤ B := by
  refine le_of_forall_gt_imp_ge_of_dense fun D lt => ?_
  obtain ⟨g, y, h, a, b⟩ := h D (((norm_nonneg _).trans l.exists.choose_spec).trans_lt lt)
  obtain ⟨ι, _, v, m, c, hm, rfl, rfl⟩ : ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (m : ι → (C → k) → k) (c : ι → C), (∀ i, IsScalarLimit (m i) (c i)) ∧
      g = (fun ρ => ∑ i, m i ρ • a i) ∧ y = ∑ i, c i • a i := by
    clear a b
    induction h with
    | single h a => exact ⟨Unit, inferInstance, fun _ => a, _, _, fun _ => h, by simp, by simp⟩
    | add _ _ u v =>
      obtain ⟨ι, _, a, m, c, h, rfl, rfl⟩ := u
      obtain ⟨κ, _, b, n, d, l, rfl, rfl⟩ := v
      exact ⟨ι ⊕ κ, inferInstance, Sum.elim a b, Sum.elim m n, Sum.elim c d, Sum.rec h l, by simp, by simp⟩
  exact add_le a (norm_sum_le .univ v hm ((l.and b).mono fun _ h => sub_le (h.1.trans lt.le) h.2))

theorem eq (h : Lim f x) (l : Lim g y) (e : ∀ᶠ ρ in retr k C, f ρ = g ρ) : x = y :=
  eq_of_norm_sub_le_zero ((h.sub l).norm_le (e.mono fun _ e => by simp [e]))

theorem unique (h : Lim f x) (l : Lim f y) : x = y := h.eq l (by simp)

end Lim

variable (f) in
def limit : A := Classical.epsilon (Lim f)

theorem Lim.limit_eq (h : Lim f x) : limit f = x := Lim.unique (Classical.epsilon_spec ⟨x, h⟩) h

variable [CompleteSpace A]

theorem lim_limit (h : ∀ ε : ℝ, 0 < ε → ∃ g x, Lim g x ∧ ∀ᶠ ρ in retr k C, ‖f ρ - g ρ‖ ≤ ε) : Lim f (limit f) := by
  choose g x h l using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨y, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := x) _ (fun n j le => (dist_eq_norm _ _).trans_le
    (((h n).sub (h j)).norm_le (((l n).and (l j)).mono fun _ h => sub_le (h.2.trans (Nat.one_div_le_one_div le)) h.1)))
    tendsto_one_div_add_atTop_nhds_zero_nat)
  refine Classical.epsilon_spec ⟨y, Lim.of_approx fun ε e => ?_⟩
  obtain ⟨n, a, b⟩ := ((t.eventually_mem (Metric.closedBall_mem_nhds y e)).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e)).exists
  exact ⟨_, _, h n, mem_closedBall_iff_norm'.1 a, (l n).mono fun _ h => h.trans b⟩

variable {X Y : Type} {M : Submonoid (X → k)} {M' : Submonoid (Y → C)} {V : Set X} {U : Set Y} {P : Y → ((C → k) → X) → Prop}

variable (M M' V U P) in
structure Above : Prop where
  ex : ∀ y ∈ U, ∃ x, P y x
  mem : ∀ y ∈ U, ∀ x, P y x → ∀ᶠ ρ in retr k C, x ρ ∈ V
  mon : ∀ m ∈ M, ∃ m', UnifLim M' U m' ∧ ∀ y ∈ U, ∀ x, P y x → IsScalarLimit (fun ρ => m (x ρ)) (m' y)

theorem Above.extend (H : Above M M' V U P) {f : X → A} (hf : UnifLim M V f) :
    ∃ F, UnifLim M' U F ∧ ∀ y ∈ U, ∀ x, P y x → Lim (fun ρ => f (x ρ)) (F y) := by
  have key (ε : ℝ) (e : 0 < ε) : ∃ (g : X → A) (G : _), UnifLim M' U G ∧ ∀ y ∈ U, ∀ x, P y x →
      Lim (fun ρ => g (x ρ)) (G y) ∧ ∀ᶠ ρ in retr k C, ‖f (x ρ) - g (x ρ)‖ ≤ ε := by
    obtain ⟨g, h, l⟩ := hf ε e
    suffices ∃ G, UnifLim M' U G ∧ ∀ y ∈ U, ∀ x, P y x → Lim (fun ρ => g (x ρ)) (G y) from
      ⟨g, this.imp fun G h => ⟨h.1, fun y m x q => ⟨h.2 y m x q, (H.mem y m x q).mono fun _ => l _⟩⟩⟩
    clear l
    induction h with
    | single h v =>
      obtain ⟨m, h, l⟩ := H.mon _ h
      exact ⟨_, h.map (.toSpanSingleton C v), fun y m x q => (Comb.single (l y m x q) v).lim⟩
    | add _ _ a b =>
      obtain ⟨_, a, a'⟩ := a
      obtain ⟨_, b, b'⟩ := b
      exact ⟨_, a.add b, fun y m x q => (a' y m x q).add (b' y m x q)⟩
  choose g G hG lim le using key
  have this (y) (m : y ∈ U) : ∃ F, ∀ ε e, ‖F - G ε e y‖ ≤ ε :=
    let ⟨x, q⟩ := H.ex y m
    ⟨_, fun ε e => ((lim_limit fun ε e => ⟨_, _, lim ε e y m x q, le ε e y m x q⟩).sub (lim ε e y m x q)).norm_le (le ε e y m x q)⟩
  choose! F hF using this
  exact ⟨F, .of_approx 1 fun ε e => ⟨_, hG ε e, fun y m => by simpa using hF y m ε e⟩,
    fun y m x q => .of_approx fun ε e => ⟨_, _, lim ε e y m x q, hF y m ε e, le ε e y m x q⟩⟩

theorem Above.scalar [CompleteSpace C] [IsUltrametricDist C] (H : Above M M' V U P) {f : X → k} (hf : UnifLim M V f) :
    ∃ F, UnifLim M' U F ∧ ∀ y ∈ U, ∀ x, P y x → IsScalarLimit (fun ρ => f (x ρ)) (F y) := by
  refine (H.extend (hf.map (algebraMapCLM k C))).imp fun F h => ⟨h.1, fun y m x q => NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_⟩
  obtain ⟨g, hg, l⟩ := hf (ε / 3) (by positivity)
  obtain ⟨c, s⟩ : ∃ c, IsScalarLimit (fun ρ => g (x ρ)) c := by
    clear l
    induction hg with
    | single h v => obtain ⟨_, -, l⟩ := H.mon _ h; exact ⟨_, (l y m x q).mul (.const v)⟩
    | add _ _ a b => exact ⟨_, a.choose_spec.add b.choose_spec⟩
  have le : ‖F y - c‖ ≤ ε / 3 := ((h.2 y m x q).sub (s.lim C)).norm_le ((H.mem y m x q).mono fun ρ m => by
    rw [coe_algebraMapCLM, ← map_sub, norm_algebraMap']; exact l _ m)
  filter_upwards [H.mem y m x q, ((IsScalarLimit.self (F y)).sub s).norm.eventually_lt_const (u := ε / 2) (by linarith)] with ρ m a
  rw [← sub_sub_sub_cancel_right _ _ (g (x ρ))]
  linarith [norm_sub_le_of_le (l _ m) a.le]

attribute [irreducible] IsScalarLimit Lim

end ArtinSoluble.L.Multivectors.MultivectorExtension
