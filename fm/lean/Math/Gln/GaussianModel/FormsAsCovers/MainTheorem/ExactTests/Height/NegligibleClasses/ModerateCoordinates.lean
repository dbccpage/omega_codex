import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.ModerateGrowth

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology TensorProduct FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (TheoryConstantsCost Fit)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X aeval)
variable {P I J : Type} [Divisors P] {l : I → ℕ} {u f g s : I → P → ℝ} {c : I → ℝ} {φ : ℝ → ℝ} {H : P → ℝ}

theorem exists_taylor (t : φ.HasTemperateGrowth) (s : Slow l c) : ∃ b, Slow l b ∧ ∀ i x y, |x| ≤ c i → |y| ≤ c i → |φ y - φ x - deriv φ x * (y - x)| ≤ b i * (y - x) ^ 2 := by
  have t₁ := temperate_deriv t; have t₂ := temperate_deriv t₁
  obtain ⟨k, C, le⟩ := t₂.2 0
  refine ⟨_, (Slow.const |C|).mul (((Slow.const 1).add s).pow k), fun i x y a b => Norm.Twice.taylor
    ⟨fun x => (t.1.differentiable (by simp) x).hasDerivAt, fun x => (t₁.1.differentiable (by simp) x).hasDerivAt, t₂.1.continuous⟩ fun w m => ?_⟩
  have := le w
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  grw [this, ← abs_le.2 (Set.uIcc_subset_Icc (abs_le.1 a) (abs_le.1 b) m), ← le_abs_self C]

variable (P I) in
structure Scope where
  κ : TheoryConstantsCost
  (z W : P → ℝ)
  unit : ∃ A, IsConvex A ∧ IsConvex (-A) ∧ A ⊔ 0 = z
  concave : IsConvex (-W)
  l : I → ℕ
  piece : I → P → ℝ
  div (i) : piece i ∈ (whole P).Div
  Δ : ℕ → P → ℝ

namespace Scope
variable (S : Scope P I)

abbrev restrict (Δ : ℕ → P → ℝ) : Scope P I := { S with Δ := Δ }
abbrev comap (e : J → I) : Scope P J := { S with l := fun j => S.l (e j), piece := fun j => S.piece (e j), div := fun j => S.div (e j) }

theorem isBand_whole : Near.IsBand (whole P) S.z S.W := let ⟨_, c, _, e⟩ := S.unit; ⟨e ▸ c.max .zero, e ▸ le_sup_right, S.concave⟩
theorem z_nonneg (p) : 0 ≤ S.z p := S.isBand_whole.nonneg p

def fibre (h : IsConvex fun p => H p - S.z p) : Norm.Fibre (whole P) where
  z := S.z
  H := H
  nonneg := S.z_nonneg
  dom := ⟨((IsConvex.dominates S.isBand_whole.convex).mono h).1, h⟩
  unit := S.unit
  closed h := IsConvex.of_limit fun ε p => by
    have cz : IsConvex S.z := S.isBand_whole.convex
    obtain ⟨M, s⟩ := cz.exists_size
    have := s.nonneg
    obtain ⟨v, c, l⟩ := h (ε / (M + 1)) (by positivity)
    exact ⟨v, c, fun q => (l q).trans (by grw [(s.mono (le_add_of_nonneg_right zero_le_one)).le q]; exact le_of_eq (by field_simp))⟩

theorem sized (h : Capped S.l f) : Sized S.l fun i => S.z * f i := by simpa [Sized, Capped, mul_div_right_comm] using (sized_const (l := S.l) S.isBand_whole.convex).mul h

theorem semi_lines (bf : Capped S.l f) (mf : (fun i => S.z * f i) ∈ moderate P S.l) (bu : Capped S.l u) (bs : Capped S.l s)
    (h : ∀ i p q, u i p + s i p * (f i q - f i p) ≤ u i q) : Semi S.l fun i => S.z * u i := by
  have mz := moderate_const (l := S.l) S.isBand_whole.dz
  obtain ⟨H, cH, a, b⟩ := (eventually_convex.and (((semi_of_mem mz).both (semi_of_mem (neg_mem mz))).and ((semi_of_mem mf).both (semi_of_mem (neg_mem mf))))).exists
  obtain ⟨⟨j, a, b⟩, ⟨k, size⟩, n, bd⟩ := And.intro (a.and b).exists (And.intro ((bu.sub (bs.mul bf)).abs.add bs.abs) bf)
  refine ⟨H, cH, _, ((Slow.const 2).mul (.power k)).mul (.power j), fun i => Norm.mem_of_on (Y := whole P) ?_⟩
  exact (S.fibre (H := S.z) (by simpa using .zero)).on_of_lines (f := f i) (A := (S.l i + 2) ^ k) (B := (S.l i + 2) ^ n) (by positivity) (fun p => bd (i, p))
    (fun x le => ((a i _ _ ((norm_fst_le x).trans le)).add (b i _ _ ((norm_snd_le x).trans le))).congr fun _ => by dsimp [fibre]; ring)
    fun p _ => ⟨(u i p - s i p * f i p, s i p), (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_of_abs_le (size (i, p))), by simp, fun q _ => by linarith [h i p q]⟩

def IsReal (f : I → P → ℝ) : Prop := Capped S.l f ∧ (fun i => S.z * f i) ∈ moderate P S.l ∧ (fun i => S.z * f i ^ 2) ∈ moderate P S.l

variable {S}
theorem semi_sq (b : Capped S.l f) (m : (fun i => S.z * f i) ∈ moderate P S.l) : Semi S.l fun i => S.z * f i ^ 2 :=
  S.semi_lines (u := f ^ 2) (s := fun i p => 2 * f i p) b m (b.pow 2) ((Slow.const 2).mul b) fun i p q => by dsimp; linarith [sq_nonneg (f i q - f i p)]

theorem IsReal.add (h : S.IsReal f) (k : S.IsReal g) : S.IsReal (f + g) :=
  have b : Capped S.l (f + g) := h.1.add k.1
  have m : (fun i => S.z * (f + g) i) ∈ moderate P S.l := moderate_congr (add_mem h.2.1 k.2.1) fun _ _ => mul_add ..
  ⟨b, m, moderate_of_semi (S.sized (f := (f + g) ^ 2) (b.pow 2)) (semi_sq b m) <|
    ((semi_sq (f := f - g) (h.1.sub k.1) (moderate_congr (sub_mem h.2.1 k.2.1) fun _ _ => mul_sub ..)).add ((add_mem h.2.2 k.2.2).2 _ (.const (-2)))).congr fun _ _ => by dsimp; ring⟩

theorem IsReal.comp (h : S.IsReal f) (t : φ.HasTemperateGrowth) : S.IsReal fun i p => φ (f i p) := by
  suffices ∀ {φ : ℝ → ℝ}, φ.HasTemperateGrowth → (fun i => S.z * fun p => φ (f i p)) ∈ moderate P S.l from ⟨h.1.temperate t, this t, this (t.pow 2)⟩
  suffices ∀ {φ : ℝ → ℝ}, φ.HasTemperateGrowth → Semi S.l fun i => S.z * fun p => φ (f i p) from
    fun {_} t => moderate_of_semi (S.sized (h.1.temperate t)) (this t) ((this t.neg).congr (by simp))
  intro φ t
  obtain ⟨k, le⟩ := h.1
  obtain ⟨c, s, near⟩ := exists_taylor t (.power (l := S.l) k)
  exact ((S.semi_lines (u := fun i p => φ (f i p) + c i * f i p ^ 2) (s := fun i p => deriv φ (f i p) + c i * (2 * f i p)) h.1 h.2.1
    ((h.1.temperate t).add ((s.comp Prod.fst).mul (h.1.pow 2))) ((h.1.temperate (temperate_deriv t)).add ((s.comp Prod.fst).mul ((Slow.const 2).mul h.1)))
    fun i p q => by linarith [abs_le.1 (near i _ _ (le (i, p)) (le (i, q)))]).add (h.2.2.2 _ s.neg)).congr fun _ _ => by dsimp; ring

theorem IsReal.smul (h : S.IsReal f) (s : Slow S.l c) : S.IsReal fun i p => c i * f i p :=
  ⟨(s.comp Prod.fst).mul h.1, moderate_congr (moderate_smul s h.2.1) fun _ _ => mul_left_comm .., moderate_congr (moderate_smul (s.pow 2) h.2.2) fun _ _ => by dsimp; ring⟩

theorem isReal_slow (s : Slow S.l c) : S.IsReal fun i _ => c i := by
  simpa using IsReal.smul (S := S) (f := 1) ⟨.const 1, by simpa using moderate_const S.isBand_whole.dz⟩ s

variable (S)
def reals : Subalgebra ℝ (I → P → ℝ) where
  carrier := {f | S.IsReal f}
  add_mem' := IsReal.add
  algebraMap_mem' c := isReal_slow (.const c)
  mul_mem' {f g} (h : S.IsReal f) (k : S.IsReal g) := by
    have t : (fun x : ℝ => x ^ 2).HasTemperateGrowth := by fun_prop
    convert (((h.add k).comp t).add (((h.comp t).add (k.comp t)).smul (.const (-1)))).smul (.const 2⁻¹) using 0
    exact iff_of_eq (congrArg S.IsReal (by ext; dsimp; ring))

def coords : StarSubalgebra ℂ (I → P → ℂ) where
  carrier := {f | (fun i p => (f i p).re) ∈ S.reals ∧ (fun i p => (f i p).im) ∈ S.reals}
  add_mem' h k := ⟨add_mem h.1 k.1, add_mem h.2 k.2⟩
  mul_mem' h k := ⟨sub_mem (mul_mem h.1 k.1) (mul_mem h.2 k.2), add_mem (mul_mem h.1 k.2) (mul_mem h.2 k.1)⟩
  algebraMap_mem' c := ⟨S.reals.algebraMap_mem c.re, S.reals.algebraMap_mem c.im⟩
  star_mem' h := ⟨h.1, neg_mem h.2⟩

def filter : Filter (I × P) := (Filter.comap S.l atTop).bind fun i => (atTop : Filter ℕ).bind fun L => 𝓟 {x | x.1 = i ∧ 0 < S.piece i x.2 ∧ 0 < S.Δ (S.l i) x.2 ∧ L * S.z x.2 < S.W x.2}

def Small (u : I → P → ℝ) : Prop := ∀ k : ℕ, ∀ᶠ x in S.filter, |u x.1 x.2| ≤ S.z x.2 / (S.l x.1 + 2) ^ k

def Tiny (f : I → P → ℂ) : Prop := ∀ k : ℕ, ∀ᶠ x in S.filter, 0 < S.z x.2 → ‖f x.1 x.2‖ ≤ 1 / (S.l x.1 + 2) ^ k

variable {S}
theorem eventually_iff {q : I × P → Prop} : (∀ᶠ x in S.filter, q x) ↔
    ∀ᶠ n in atTop, ∀ i, S.l i = n → ∀ᶠ L : ℕ in atTop, ∀ p, 0 < S.piece i p → 0 < S.Δ (S.l i) p → L * S.z p < S.W p → q (i, p) := by
  simp only [filter, eventually_bind, eventually_comap, eventually_principal, Prod.forall, Set.mem_setOf_eq, and_imp, forall_comm (α := I) (β := P), forall_eq]

theorem tendsto_l : Tendsto (fun x => S.l x.1) S.filter atTop := fun _ m =>
  eventually_iff.2 (mem_of_superset m fun _ m _ e => .of_forall fun _ _ _ _ _ => Set.mem_of_eq_of_mem e m)

theorem tendsto_size : Tendsto (fun x => (S.l x.1 + 2 : ℝ)) S.filter atTop := (tendsto_natCast_atTop_atTop.comp tendsto_l).atTop_add tendsto_const_nhds

theorem eventually_exp {c : ℝ} (pc : 0 < c) (C : ℝ) (k j : ℕ) : ∀ᶠ x in S.filter, C * (S.l x.1 + 2) ^ k * Real.exp (-c * S.l x.1) ≤ 1 / (S.l x.1 + 2) ^ j := by
  filter_upwards [(((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k + j : ℕ) c pc).comp S.tendsto_size).const_mul (C * Real.exp (c * 2))).eventually_le_const (u := 1) (by simp)] with x h
  refine (le_div_iff₀ (by positivity)).2 (h.trans_eq' ?_)
  rw [Function.comp, Real.rpow_natCast, mul_add, Real.exp_add, neg_mul c 2, Real.exp_neg, pow_add]; field_simp

theorem small_of_exp {c : ℝ} (pc : 0 < c) (C : ℝ) (k : ℕ) (h : ∀ᶠ x in S.filter, |u x.1 x.2| ≤ C * (S.l x.1 + 2) ^ k * Real.exp (-c * S.l x.1) * S.z x.2) : S.Small u := fun j =>
  (h.and (eventually_exp pc C k j)).mono fun x h => h.1.trans (by have := S.z_nonneg x.2; grw [h.2, one_div_mul_eq_div])

theorem tiny_of_exp {f : I → P → ℂ} {c : ℝ} (pc : 0 < c) (C : ℝ) (k : ℕ) (h : ∀ᶠ x in S.filter, 0 < S.z x.2 → ‖f x.1 x.2‖ ≤ C * (S.l x.1 + 2) ^ k * Real.exp (-c * S.l x.1)) : S.Tiny f :=
  fun j => (h.and (eventually_exp pc C k j)).mono fun _ h p => (h.1 p).trans h.2

theorem reals_slow (s : Slow S.l c) : (fun i _ => c i) ∈ S.reals := isReal_slow s
theorem reals_comap (h : f ∈ S.reals) (e : J → I) : (fun j => f (e j)) ∈ (S.comap e).reals := ⟨h.1.comp (Prod.map e id), moderate_comp h.2.1 e, moderate_comp h.2.2 e⟩
theorem reals_comp (h : f ∈ S.reals) (t : φ.HasTemperateGrowth) : (fun i p => φ (f i p)) ∈ S.reals := IsReal.comp h t
theorem coords_real (h : f ∈ S.reals) : (fun i p => (f i p : ℂ)) ∈ S.coords := ⟨h, zero_mem _⟩
theorem moderate_reals (h : f ∈ S.reals) : (fun i => S.z * f i) ∈ moderate P S.l := h.2.1

theorem reals_seq {f : ℕ → P → ℝ} (b : Capped id f) (m : (fun n => S.z * f n) ∈ growing P) : (fun i => f (S.l i)) ∈ S.reals :=
  let N : Scope P ℕ := { S with l := id, piece := 0, div := fun _ => zero_mem _ }
  N.reals_comap ⟨b, m, growing_of_semi (N.sized (f := f ^ 2) (b.pow 2)) (N.semi_sq b m)⟩ S.l

theorem reals_fixed {f : P → ℝ} {B : ℝ} (b : ∀ p, |f p| ≤ B) (d : S.z * f ∈ (whole P).Div) : (fun _ => f) ∈ S.reals :=
  reals_seq (f := fun _ => f) ((Slow.const B).of_le fun _ => b _) (moderate_const d)

theorem reals_growing {u} (h : u ∈ growing P) (C : ℝ) (k : ℕ) (b : ∀ n p, |u n p| ≤ C * (n + 2) ^ k * S.z p) : (fun i p => u (S.l i) p / S.z p) ∈ S.reals :=
  reals_seq (f := fun n p => u n p / S.z p) (slow_of_le |C| k fun x => by
    have pos := S.z_nonneg x.2
    rw [abs_div, abs_of_nonneg pos]; exact div_le_of_le_mul₀ pos (by positivity) (by grw [b, ← le_abs_self C, id]))
    (moderate_congr h fun n p => mul_div_cancel_of_imp' fun e => by simpa [e] using b n p)

end Scope
end FormsAsCovers.Summit.Height
