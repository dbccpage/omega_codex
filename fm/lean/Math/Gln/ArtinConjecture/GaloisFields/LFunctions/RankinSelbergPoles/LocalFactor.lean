import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_claim
open ArtinGalois.Pair

def loc (D : Multiset ℂ) (q : ℝ) (w : ℂ) : ℂ := (D.map fun γ => 1 - γ * (q : ℂ) ^ (-(1 + w))).prod

theorem loc_diff (D : Multiset ℂ) {q : ℝ} (hq : 0 < q) : Differentiable ℂ (loc D q) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  induction D using Multiset.induction_on with
  | empty =>
    have e : loc 0 q = fun _ => 1 := by funext w; simp [loc]
    rw [e]; exact differentiable_const _
  | cons γ D ih =>
    have e : loc (γ ::ₘ D) q = fun w => (1 - γ * (q : ℂ) ^ (-(1 + w))) * loc D q w := by
      funext w; simp [loc, Multiset.map_cons, Multiset.prod_cons]
    rw [e]
    refine Differentiable.mul ?_ ih
    refine (differentiable_const _).sub ((differentiable_const _).mul ?_)
    exact Differentiable.const_cpow (by fun_prop) (Or.inl hq0)

theorem ser_D (D : Multiset ℂ) (u : ℂ) (hu : ∀ γ ∈ D, ‖γ * u‖ < 1) : ∃ s : ℂ,
    HasSum (fun n : ℕ => (D.map fun γ => (γ * u) ^ (n + 1) / (n + 1)).sum) s ∧
      exp (-s) = (D.map fun γ => 1 - γ * u).prod := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, by simp [hasSum_zero], by simp⟩
  | cons γ D ih =>
    obtain ⟨s, hs, he⟩ := ih fun g hg => hu g (Multiset.mem_cons_of_mem hg)
    have h1 := hu γ (Multiset.mem_cons_self γ D)
    refine ⟨-log (1 - γ * u) + s, ?_, ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hasSum_taylorSeries_neg_log' h1).add hs
    · have hne : 1 - γ * u ≠ 0 := by
        intro h
        have : γ * u = 1 := by linear_combination -h
        rw [this, norm_one] at h1; exact lt_irrefl _ h1
      rw [neg_add, neg_neg, Complex.exp_add, Complex.exp_log hne, he]
      simp [Multiset.map_cons, Multiset.prod_cons]

theorem ps_mul (A B : Multiset ℂ) (k : ℕ) :
    ps A k * star (ps B k) = (((A ×ˢ B).map fun p => p.1 * star p.2).map (· ^ k)).sum := by
  have hB : star (ps B k) = (B.map fun b => star b ^ k).sum := by
    unfold ps
    induction B using Multiset.induction_on with
    | empty => simp
    | cons b B ih => simp [Multiset.map_cons, Multiset.sum_cons, star_add, ih, star_pow]
  rw [hB]
  induction A using Multiset.induction_on with
  | empty => simp [ps]
  | cons a A ih =>
    simp only [ps, Multiset.map_cons, Multiset.sum_cons, Multiset.cons_product, Multiset.map_add,
      Multiset.sum_add, Multiset.map_map] at ih ⊢
    rw [add_mul, ih]
    congr 1
    rw [← Multiset.sum_map_mul_left]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    simp [Function.comp, mul_pow]

theorem loc_series (A B : Multiset ℂ) {q : ℝ} (hq : 1 < q) : ∃ R : ℝ, 0 ≤ R ∧ ∀ w : ℂ, R < w.re → ∃ s : ℂ,
    HasSum (fun m : ℕ => ps A (m + 1) * star (ps B (m + 1)) /
      ((m + 1 : ℂ) * ((q : ℝ) : ℂ) ^ ((m + 1 : ℂ) * (1 + w)))) s ∧
    exp (-s) = loc ((A ×ˢ B).map fun p => p.1 * star p.2) q w := by
  set D := (A ×ˢ B).map fun p => p.1 * star p.2
  set N : ℝ := (D.map fun γ => ‖γ‖).sum
  have hq0 : 0 < q := one_pos.trans hq
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0.ne'
  have ev := (tendsto_rpow_atTop_of_base_gt_one q hq).eventually_gt_atTop N
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.1 ev
  refine ⟨max R0 0, le_max_right _ _, fun w hw => ?_⟩
  set u : ℂ := (q : ℂ) ^ (-(1 + w))
  have hun : ‖u‖ = q ^ (-(1 + w.re)) := by
    simp only [u]; rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
  have norms_le_uniformBound : N < q ^ (1 + w.re) := by
    have h1 := hR0 w.re (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hw))
    have h2 : q ^ w.re ≤ q ^ (1 + w.re) := Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    linarith
  have hu : ∀ γ ∈ D, ‖γ * u‖ < 1 := by
    intro γ hγ
    have hγN : ‖γ‖ ≤ N := by
      have := Multiset.single_le_sum (fun x hx => by
        obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg g) _ (Multiset.mem_map_of_mem (fun γ => ‖γ‖) hγ)
      exact this
    rw [norm_mul, hun, Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  obtain ⟨s, hs, he⟩ := ser_D D u hu
  refine ⟨s, ?_, he⟩
  convert hs using 1
  funext m
  rw [ps_mul]
  have hden : ((m + 1 : ℂ) * ((q : ℝ) : ℂ) ^ ((m + 1 : ℂ) * (1 + w))) = (m + 1 : ℂ) * (u ^ (m + 1))⁻¹ := by
    congr 1
    have : ((m + 1 : ℂ)) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.cpow_nat_mul]
    simp only [u]
    rw [Complex.cpow_neg, inv_pow, inv_inv]
  rw [hden, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
  apply congrArg
  apply Multiset.map_congr rfl
  intro γ _
  have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hu0 : u ≠ 0 := by
    simp only [u]; intro h; exact hqc ((Complex.cpow_eq_zero_iff _ _).1 h).1
  field_simp
  ring

variable {F : Type} [Field F] [NumberField F]

def cut (B : Finset (RamanujanSelberg.Pl F)) (a : Dat F) : Dat F := fun v m => if v ∈ B then 0 else a v m

theorem term_cut (B : Finset (RamanujanSelberg.Pl F)) (a b : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    term (cut B a) b z p = if p.1 ∈ B then 0 else term a b z p := by
  unfold term cut; split_ifs <;> simp

theorem norm_cut_le (B : Finset (RamanujanSelberg.Pl F)) (a : Dat F) (v : RamanujanSelberg.Pl F) (m : ℕ) : ‖cut B a v m‖ ≤ ‖a v m‖ := by
  unfold cut; split_ifs <;> simp

theorem conv_cut (B : Finset (RamanujanSelberg.Pl F)) {a : Dat F} (ha : Conv a) : Conv (cut B a) := by
  rw [ArtinGaloisProofs.e_adj.conv_iff] at ha ⊢
  intro x hx
  refine Summable.of_nonneg_of_le (fun p => ArtinGaloisProofs.e_adj.wt_nn _ x p) (fun p => ?_) (ha x hx)
  have := ArtinGaloisProofs.e_adj.qpos p.1
  unfold ArtinGaloisProofs.e_adj.wt
  gcongr
  exact norm_cut_le B a _ _

theorem bd_cut (B : Finset (RamanujanSelberg.Pl F)) {a : Dat F} {ϑ : ℝ} (ha : Bd ϑ a) : Bd ϑ (cut B a) := by
  obtain ⟨C, hC⟩ := ha
  exact ⟨C, fun v m hm => (norm_cut_le B a v m).trans (hC v m hm)⟩

theorem ae_cut (B : Finset (RamanujanSelberg.Pl F)) (a : Dat F) : EqAtAlmostAllPlaces a (cut B a) := by
  have : ∀ᶠ v in Filter.cofinite, v ∉ B := B.eventually_cofinite_notMem
  exact this.mono fun v hv m _ => by simp [cut, hv]

theorem hasSum_off {f : RamanujanSelberg.Pl F × ℕ → ℂ} (B : Finset (RamanujanSelberg.Pl F)) (hf : Summable f) (s : RamanujanSelberg.Pl F → ℂ)
    (hs : ∀ v ∈ B, HasSum (fun m => f (v, m)) (s v)) :
    HasSum (fun p => if p.1 ∈ B then 0 else f p) (∑' p, f p - ∑ v ∈ B, s v) := by
  have h1 : ∀ v ∈ B, HasSum (fun p : RamanujanSelberg.Pl F × ℕ => if p.1 = v then f p else 0) (s v) := by
    intro v hv
    have hinj : Function.Injective (fun m : ℕ => (v, m)) := fun a b h => (Prod.mk.inj h).2
    have hsupp : ∀ p ∉ Set.range (fun m : ℕ => (v, m)), (fun p : RamanujanSelberg.Pl F × ℕ => if p.1 = v then f p else 0) p = 0 := by
      intro p hp
      by_cases h : p.1 = v
      · exact absurd ⟨p.2, by rw [← h]⟩ hp
      · simp [h]
    rw [← hinj.hasSum_iff hsupp]
    have e : ((fun p : RamanujanSelberg.Pl F × ℕ => if p.1 = v then f p else 0) ∘ fun m : ℕ => (v, m)) = fun m => f (v, m) := by
      funext m; simp
    rw [e]; exact hs v hv
  have h2 := hasSum_sum h1
  have h3 := hf.hasSum.sub h2
  have e : (fun p : RamanujanSelberg.Pl F × ℕ => if p.1 ∈ B then 0 else f p) =
      fun b => f b - ∑ i ∈ B, if b.1 = i then f b else 0 := by
    funext p
    rw [Finset.sum_ite_eq B p.1 (fun _ => f p)]
    split_ifs <;> simp
  rw [e]; exact h3

theorem wt_anti (a : Dat F) {x x' : ℝ} (h : x ≤ x') (p : RamanujanSelberg.Pl F × ℕ) :
    ArtinGaloisProofs.e_adj.wt a x' p ≤ ArtinGaloisProofs.e_adj.wt a x p := by
  have hq := ArtinGaloisProofs.e_adj.one_lt_residueCard₁₈ p.1
  unfold ArtinGaloisProofs.e_adj.wt
  gcongr
  all_goals exact hq.le

theorem term_diff (a b : Dat F) (p : RamanujanSelberg.Pl F × ℕ) : Differentiable ℂ (fun z => term a b z p) := by
  have hq : ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ArtinGaloisProofs.e_adj.qpos p.1).ne'
  have hm : (p.2 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p.2
  unfold term
  refine Differentiable.div (differentiable_const _) ((differentiable_const _).mul ?_) fun z => ?_
  · exact Differentiable.const_cpow (by fun_prop) (Or.inl hq)
  · exact mul_ne_zero hm fun h => hq ((Complex.cpow_eq_zero_iff _ _).1 h).1

theorem differentiableOn_Z_re_pos {a b : Dat F} (ha : Conv a) (hb : Conv b) : DifferentiableOn ℂ (Z a b) {z : ℂ | 0 < z.re} := by
  intro z0 hz0
  have hz0' : 0 < z0.re := hz0
  set U : Set ℂ := {w : ℂ | z0.re / 2 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hx : 0 < z0.re / 2 := by linarith
  have hs := ((ArtinGaloisProofs.e_adj.conv_iff a).1 ha _ hx).add ((ArtinGaloisProofs.e_adj.conv_iff b).1 hb _ hx)
  have hd : DifferentiableOn ℂ (fun w => ∑' p, term a b w p) U :=
    differentiableOn_tsum_of_summable_norm hs (fun p => (term_diff a b p).differentiableOn) hU
      fun p w hw => (ArtinGaloisProofs.e_adj.norm_term_le a b w p).trans
        (add_le_add (wt_anti a (le_of_lt hw) p) (wt_anti b (le_of_lt hw) p))
  have hm : z0 ∈ U := by show z0.re / 2 < z0.re; linarith
  exact (hd.differentiableAt (hU.mem_nhds hm)).differentiableWithinAt

end ArtinGaloisProofs.e_claim
