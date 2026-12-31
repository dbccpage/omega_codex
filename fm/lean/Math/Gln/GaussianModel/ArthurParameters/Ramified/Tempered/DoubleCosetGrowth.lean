import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.WallsPanels
import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.CowlingHaagerupHowe

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified.Tempered
open Change NumberField Matrix Filter Topology Cartan IsDedekindDomain.HeightOneSpectrum
open Chevalley (char Disc InCell)
open KatoIdentity (root value)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace ComplexConjugate Pointwise MatrixGroups
variable {ι n E H H' : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [Field E] [NumberField E] {v : Place E}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "K" => adicCompletion E v
local notation "O" => adicCompletionIntegers E v
open Polynomial (X)
variable {m Γ : Type} [Fintype m] [DecidableEq m] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {r r' : ℝ} {γ γ' : GL m (v.adicCompletion E)}
attribute [local irreducible] IwahoriSubgroup₂ loc affineWeylLift

def Bdd (r : ℝ) (γ : GL m K) : Prop := ∀ a b, ‖γ.1 a b‖ ≤ r ∧ ‖γ⁻¹.1 a b‖ ≤ r

theorem Bdd.mul (p : Bdd r γ) (q : Bdd r' γ') : Bdd (r * r') (γ * γ') := fun a b => by
  have : Nonempty m := ⟨a⟩
  exact ⟨IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun c _ => norm_mul_le_of_le (p a c).1 (q c b).1,
    mul_comm r' r ▸ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun c _ => norm_mul_le_of_le (q a c).2 (p c b).2⟩

theorem Bdd.inv (p : Bdd r γ) : Bdd r γ⁻¹ := fun a b => (p a b).symm

theorem Bdd.one : Bdd 1 (1 : GL m K) := fun a b => by by_cases e : a = b <;> simp [e]

theorem bdd_integral {x} (h : x ∈ G.integral v) : Bdd 1 x.1 := by
  have {x} (h : x ∈ G.integral v) (a b) : ‖x.1.1 a b‖ ≤ 1 := by
    obtain ⟨y, -, e⟩ := h
    exact Valued.toNormedField.norm_le_one_iff.2 ((congr(Valued.v ($e.1 a b))).ge.trans (y.1 a b).2)
  exact fun a b => ⟨this h a b, this (inv_mem h) a b⟩

structure IsBlock (p : G.points K →* GL m K) (j : m → n) : Prop where
  inj : j.Injective
  eq (x a b) : (p x).1 a b = x.1.1 (j a) (j b)
  root (i) : ∃ a b, G.wt (j a) = G.wt (j b) + C.A i

def IsProper (p : G.points K →* Γ) : Prop := ∀ S : Set Γ, IsCompact S → ∃ B : ℕ, ∀ (k : ℕ) (x), p x ∈ S ^ k → ∀ i, |C.A i ⬝ᵥ (loc x).shift| ≤ (B * k : ℕ)

theorem IsProper.of_comp {Δ : Type} [Group Δ] [TopologicalSpace Δ] {p : G.points K →* Γ} {q : G.points K →* Δ} (h : IsProper q) (f : Γ →* Δ) (c : Continuous f)
    (e : ∀ x, f (p x) = q x) : IsProper p := fun S k => (h _ (k.image c)).imp fun _ h k x m => h k x (Set.image_pow f S k ▸ ⟨_, m, e x⟩)

namespace IsBlock
variable {p : G.points (v.adicCompletion E) →* GL m (v.adicCompletion E)} {j : m → n} (h : IsBlock p j)
include h

theorem bdd {x} (k : x ∈ G.integral v) : Bdd 1 (p x) := fun a b => by rw [← map_inv, h.eq, h.eq]; exact bdd_integral k ..

theorem continuous : Continuous p := by
  have : Continuous fun x => (p x).1 := continuous_matrix fun a b => by simp only [h.eq]; exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem ..
  exact Units.continuous_iff.2 ⟨this, by simpa only [← map_inv] using! this.comp continuous_inv⟩

omit h in
theorem exists_shift (x : G.points K) : ∃ a ∈ G.integral v, ∃ b ∈ G.integral v, (a * x * b).1 = G.cochar (loc x).shift (disc v).τ := by
  obtain ⟨a, p, b, q, e⟩ := loc_eq_loc.1 (loc_affineWeylLift (G := G) (v := v) (w := loc x))
  obtain ⟨c, r, k⟩ := Spectrum.exists_integral G v (G.lift_mem_hyper (disc v) (loc x).lin)
  refine ⟨a, iwahori_le_integral₂ p, b * c⁻¹, mul_mem (iwahori_le_integral₂ q) (inv_mem r), ?_⟩
  rw [← mul_assoc, ← e, Subgroup.coe_mul, Subgroup.coe_inv, k, affineWeylLift]; exact mul_inv_cancel_right ..

theorem shift_le {k : ℕ} {x} (b : Bdd (‖(disc v).τ.1‖⁻¹ ^ k) (p x)) (i) : |C.A i ⬝ᵥ (loc x).shift| ≤ 2 * k := by
  obtain ⟨a, l, c, r, e⟩ := exists_shift x
  have (a : m) : -k ≤ G.wt (j a) ⬝ᵥ (loc x).shift ∧ -k ≤ -(G.wt (j a) ⬝ᵥ (loc x).shift) := by
    have := ((h.bdd l).mul b).mul (h.bdd r) a a
    rw [← map_mul, ← map_mul, ← map_inv, h.eq, h.eq, Subgroup.coe_inv, e, ← G.cochar_neg, G.coe_cochar, G.coe_cochar] at this
    simpa [← zpow_le_zpow_iff_right_of_lt_one₀ (norm_pos_iff.2 (disc v).τ.ne_zero) norm_τ, -neg_le_neg_iff] using this
  obtain ⟨a, b, e⟩ := h.root i
  have p := this a; have q := this b
  rw [e, add_dotProduct] at p; rw [abs_le]; omega

theorem isProper : IsProper p := fun S c => by
  have big := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ (norm_pos_iff.2 (disc v).τ.ne_zero)).2 norm_τ)
  have {f : GL m K → K} (k : Continuous f) : ∀ᶠ B : ℕ in atTop, ∀ γ ∈ S, ‖f γ‖ ≤ ‖(disc v).τ.1‖⁻¹ ^ B := by
    obtain ⟨r, le⟩ := c.exists_bound_of_continuousOn k.continuousOn
    exact (big.eventually_ge_atTop r).mono fun _ h γ m => (le γ m).trans h
  obtain ⟨B, le⟩ := (eventually_all.2 fun a => eventually_all.2 fun b =>
    (this (Units.continuous_val.matrix_elem a b)).and (this (Units.continuous_coe_inv.matrix_elem a b))).exists
  have (k : ℕ) : ∀ γ ∈ S ^ k, Bdd (‖(disc v).τ.1‖⁻¹ ^ (B * k)) γ := by
    induction k with
    | zero => simpa using Bdd.one
    | succ k ih => rw [pow_succ, mul_add_one, pow_add]; rintro _ ⟨x, p, y, q, rfl⟩; exact (ih x p).mul fun a b => ⟨(le a b).1 y q, (le a b).2 y q⟩
  exact ⟨2 * B, fun k x m i => by simpa [mul_assoc] using h.shift_le (this k _ m) i⟩

end IsBlock

variable (C) in
theorem exists_ball : ∃ P Q : Polynomial ℝ, ∀ k : ℕ, ∃ S : Finset C.AffWeyl, S.card ≤ P.eval (k : ℝ) ∧
    ∀ w : C.AffWeyl, (∀ i, |C.A i ⬝ᵥ w.shift| ≤ k) → w ∈ S ∧ w.length ≤ Q.eval (k : ℝ) := by
  classical
  obtain ⟨B, le⟩ := Finite.exists_le fun α : C.Root => ∑ i, (KatoIdentity.coef C α.wt i).natAbs
  refine ⟨(2 * X (R := ℝ) + 1) ^ Fintype.card ι * Fintype.card C.Weyl, Fintype.card C.Root * (B * X (R := ℝ) + 1), fun k => ?_⟩
  have inj : Function.Injective fun w : C.AffWeyl => (C.A *ᵥ w.shift, w.lin) := fun _ _ e => AffWeyl.ext (KatoIdentity.mulVec_injective C congr($e.1)) congr($e.2)
  refine ⟨((Fintype.piFinset fun _ => .Icc (-k : ℤ) k) ×ˢ .univ).preimage _ inj.injOn, ?_, fun w h => ⟨by simpa [abs_le, mulVec] using h, ?_⟩⟩
  · grw [Finset.card_preimage, Finset.card_filter_le]; simp [show (k + 1 + k : ℤ).toNat = 2 * k + 1 by omega]
  have : w.inversions ⊆ (Finset.univ ×ˢ .range (B * k + 1)).image fun x : C.Root × ℕ => (⟨x.1, x.2⟩ : C.AffRoot) := fun a ⟨p, q⟩ => by
    have : |(w.lin • a.root).wt ⬝ᵥ w.shift| ≤ B * k := by
      rw [← KatoIdentity.coef_root, ← dotProduct_mulVec]
      grw [← le (w.lin • a.root), dotProduct, Finset.abs_sum_le_sum_abs]; push_cast
      simp only [Finset.sum_mul, abs_mul]; gcongr with i; exact h i
    simp only [AffRoot.Pos, AffRoot.smul_level, Root.smul_wt, abs_le] at p q this
    exact Finset.mem_image.2 ⟨(a.root, a.level.toNat), by simp; grind, AffRoot.ext rfl (by simp; grind)⟩
  grw [AffWeyl.length, Set.ncard_le_ncard this (Finset.finite_toSet _), Set.ncard_coe_finset, Finset.card_image_le]; simp

open Classical in
theorem IsProper.grows {p : G.points K →* Γ} (h : IsProper p) (cont : Continuous p) {N : Subgroup Γ} (compact : IsCompact (N : Set Γ)) (o : IsOpen (N : Set Γ))
    {ρ : Γ →* H ≃ₗᵢ[ℂ] H} {δ} (orth : ∀ g, cf ρ δ g = if g ∈ N then 1 else 0) {φ : Γ → ℂ} (fix : ∀ g, ∀ k ∈ N, φ (g * k) = φ g)
    (supp : ∀ g, φ g ≠ 0 → ∃ x, (p x : Γ ⧸ N) = g) {c : ℝ} {d : ℕ} (le : ∀ x, √v.asIdeal.absNorm ^ (loc x).length * ‖φ (p x)‖ ≤ c * (1 + (loc x).length) ^ d) :
    Grows ρ δ φ := fun S cS => by
  have := QuotientGroup.discreteTopology o
  have out (g : Γ) : φ (g : Γ ⧸ N).out = φ g := Spectrum.apply_out (fix g)
  have orth (a : Γ ⧸ N) (g : Γ) : ⟪ρ a.out δ, ρ g δ⟫_ℂ = if a = g then 1 else 0 := by rw [inner_rep, rep_mul, ← cf, orth]; simp [← QuotientGroup.eq]
  obtain ⟨Y, eY⟩ := ((isCompact_iwahoriSubgroup.image cont).image (QuotientGroup.continuous_mk (N := N))).finite_of_discrete.exists_finset_coe
  obtain ⟨B, small⟩ := h _ (cS.union compact)
  obtain ⟨P, Q, ball⟩ := exists_ball C
  refine ⟨1 + (P * (Polynomial.C (Y.card * c ^ 2) * ((1 + Q) ^ d) ^ 2)).comp (B * (X (R := ℝ) + 1)), fun k => ?_⟩
  have : IsCompact (S ^ k) := by induction k; exacts [isCompact_singleton, by rw [pow_succ]; exact .mul ‹_› cS]
  obtain ⟨F, eF⟩ := (this.image (QuotientGroup.continuous_mk (N := N))).finite_of_discrete.exists_finset_coe
  obtain ⟨W, card, ball⟩ := ball (B * (k + 1))
  have near {x} (m : ↑(p x) ∈ F) := ball _ <| small (k + 1) x <| by
    obtain ⟨g, m, e⟩ := eF.le m
    exact pow_succ (S ∪ N) k ▸ ⟨g, Set.pow_subset_pow_left Set.subset_union_left m, _, .inr (QuotientGroup.eq.1 e), mul_inv_cancel_left ..⟩
  refine ⟨∑ a ∈ F, conj (φ a.out) • ρ a.out δ, ?_, fun g m => by simp [sum_inner, inner_smul_left, orth, out, show ↑g ∈ F from eF.ge ⟨g, m, rfl⟩]⟩
  suffices ∑ a ∈ F, ‖φ a.out‖ ^ 2 ≤ W.card • (Y.card * c ^ 2 * ((1 + Q.eval ↑(B * (k + 1))) ^ d) ^ 2) by
    have e : ‖∑ a ∈ F, conj (φ a.out) • ρ a.out δ‖ ^ 2 = ∑ a ∈ F, ‖φ a.out‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), (orthonormal_iff_ite.2 (by simp [orth])).inner_sum]; simp [Complex.mul_conj', ← Complex.ofReal_pow]
    grw [nsmul_eq_mul, card, ← e] at this
    simp at this ⊢; nlinarith
  grw [← Finset.sum_le_card_nsmul W fun w => ∑ a ∈ F with ∃ x, loc x = w ∧ ↑(p x) = a, ‖φ a.out‖ ^ 2]
  · simp only [Finset.sum_filter]; rw [Finset.sum_comm]; gcongr with a m
    by_cases z : φ a.out = 0
    · simp [z]
    obtain ⟨x, e⟩ := supp _ z; rw [QuotientGroup.out_eq'] at e
    exact le_trans (ite_eq_left ⟨x, rfl, e⟩).ge (Finset.single_le_sum (f := fun w => if ∃ x, loc x = w ∧ ↑(p x) = a then ‖φ a.out‖ ^ 2 else 0)
      (fun _ _ => by positivity) (near (e ▸ m)).1)
  intro w _
  obtain ⟨R, card, cover⟩ := exists_reps (G := G) (v := v) w
  have pos : (0 : ℝ) < v.asIdeal.absNorm := mod_cast (Spectrum.absNorm_ne_zero v).bot_lt
  grw [Finset.sum_le_card_nsmul _ _ ((c * (1 + Q.eval ↑(B * (k + 1))) ^ d) ^ 2 / v.asIdeal.absNorm ^ w.length), nsmul_eq_mul,
    Finset.card_le_card (t := .image₂ (p · • ·) R Y), Finset.card_image₂_le, card]
  · exact le_of_eq (by push_cast; field_simp)
  all_goals intro a m; obtain ⟨mem, x, rfl, rfl⟩ := Finset.mem_filter.1 m
  · obtain ⟨r, a, j, b, rfl⟩ := cover x rfl
    exact Finset.mem_image₂.2 ⟨r, a, _, eY.ge ⟨_, ⟨j, b, rfl⟩, rfl⟩, by simp⟩
  have := pow_le_pow_left₀ (by positivity) (le x) 2
  rw [mul_pow, pow_right_comm, Real.sq_sqrt pos.le] at this
  grw [out, le_div_iff₀' (by positivity), this, mul_pow, mul_pow, (near mem).2]

end ArthurParameters.Ramified.Tempered
