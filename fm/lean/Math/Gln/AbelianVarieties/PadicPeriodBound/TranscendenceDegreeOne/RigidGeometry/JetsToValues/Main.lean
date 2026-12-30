import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.JetsToValues.GradedJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.JetsToValues.PresentationAtPoint

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MumfordTateTateForms.AS (hd)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace Lg
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open X
theorem littleO_of_eventually_le {f g : ℕ → ℝ} (h : ∀ᶠ j in c.UU, 0 ≤ f j ∧ f j * c.τ j ≤ g j) : Lil c.b f g :=
  squeeze_zero' (h.mono fun _ h => div_nonneg h.1 ((mul_nonneg h.1 (Nat.cast_nonneg _)).trans h.2)) ((h.and c.τ_pos).mono fun j h =>
    div_le_of_le_mul₀ ((mul_nonneg h.1.1 (Nat.cast_nonneg _)).trans h.1.2) (inv_nonneg.2 (Nat.cast_nonneg _)) ((le_inv_mul_iff₀' (Nat.cast_pos.2 h.2)).2 h.1.2))
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp c.τ_top))
variable {π : c.Pt p} {s : c.NodeClassWithJet} {W : Set Ax} {io : ℂ →+* ℂ_[p]} {x : Fin n → ℂ_[p]}
theorem scale₃ (C : ℕ) (h : ∀ᶠ j in c.UU, c.Q₀ j ^ 3 ≤ π.r j) : ∀ᶠ j in c.UU, 1 ≤ c.τ j ∧ c.Q₀ j * c.τ j ^ 4 ≤ π.r j ∧ c.τ j * c.κ j ^ 2 ≤ π.r j ∧ 1 ≤ c.Q₀ j ∧
    C * (π.r j + c.τ j * π.r j + c.τ j ^ 2 * c.κ j ^ 5 + 1) ≤ π.r j * c.τ j ^ 2 := by
  have E := c.E_pos
  filter_upwards [h, c.κτ_Q₀ 2 (r := 5) (by omega) 1, c.κτ_Q₀ 1 (r := 2) (by omega) 1, c.κτ_Q₀ 4 (r := 0) (by omega) 1, c.τ_top.eventually_ge_atTop (3 * C + 1)] with j h a b d t
  simp only [one_mul, pow_one, pow_zero] at a b d
  have q := (Nat.le_self_pow three_ne_zero _).trans h
  refine ⟨by omega, le_trans ?_ h, by linarith, by omega, ?_⟩
  · rw [pow_succ' _ 2]; exact Nat.mul_le_mul_left _ ((Nat.le_of_succ_le d).trans (Nat.le_self_pow two_ne_zero _))
  · calc _ ≤ C * (3 * (c.τ j * π.r j)) := Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right (π.r j) (show 1 ≤ c.τ j by omega)])
      _ = π.r j * (3 * C * c.τ j) := by ring
      _ ≤ _ := by rw [sq]; gcongr; omega
variable (r : s.JetGridPresentation W (π.r * c.τ) (π.r * c.τ ^ 2) (π.r * c.τ * c.κ ^ 2)) (G : Φ.Good io s.z) (N : Φ.Near io s.z x) (e : ∀ t : K, π.io t = io t) (I : r.Int π.io)
  (h : ∀ᶠ j in c.UU, (∀ f, π.φ j f = Φ.val io s.z x (ext Φ f)) ∧ π.r j ^ 6 ≤ c.Q j ∧ c.Q₀ j ^ 3 ≤ π.r j)
def pres : Pres π W (tf s io x) where
  F := r.F
  d := r.d
  a := r.b
  w j u := ev x (cB π.io r j u)
  ok := by
    obtain ⟨C, J⟩ := jets r G N e I
    filter_upwards [h, J, eventually_mem_coeffFiltrationSubgroup r I, r.ok, scale₃ C (h.mono fun _ h => h.2.2), π.ok] with j h J B ok sc P
    have y : ∀ i, π.φ j ((c.X j).y i) = x i := fun i => (h.1 _).trans (value_extendZero_coordinate c.std.2.1 io s.z.2 x i)
    have xs : π.xs j = fun i => .C (x i) + .X i := funext fun i => by rw [Pt.xs, y]
    have H : ((π.r * c.τ * c.κ ^ 2) j) ^ 2 ≤ c.Q j := le_trans (by
      calc _ ≤ (π.r j * π.r j) ^ 2 := Nat.pow_le_pow_left ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ sc.2.2.1)) _
        _ = π.r j ^ 4 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (π.o.fin j).2.1 (by omega)) h.2.1
    have cw := fun u => (cen (x := x) (b := r.b j u) (φ := π.io.comp (algebraMap _ K)) B.1).2 rfl
    rw [xs]
    refine ⟨ok.1, fun u => ⟨cw u, (Nat.pow_le_pow_left (ok.2.1 u).2.1 _).trans H, fun β => ?_, fun a m t => ((ok.2.1 u).2.2 a m t).trans
      (Real.exp_le_exp.2 (Real.le_sqrt_of_sq_le (by exact_mod_cast H)))⟩, fun α => ⟨(ok.2.2 α).1, (ok.2.2 α).2.1, J _ _ _ (fun u _ => cw u) sc.2.2.2.2 α⟩⟩
    rw [coeff_ev, Finset.mul_sum]
    refine sum_mem fun a _ => ?_
    rw [← mul_assoc]
    refine mul_mem (Subring.subset_closure ⟨mul_mem (pow_mem (natCast_mem _ _) _) ?_, ?_⟩) (prod_mem fun i _ => mul_mem (natCast_mem _ _) (pow_mem (y i ▸ P.2.1 _) _))
    · rw [cB, MvPolynomial.coeff_smul, MvPolynomial.coeff_map]
      exact mul_mem (inv_mem ((π.o.fin j).2.2 _)) ((π.o.fin j).2.2 _)
    · rw [norm_mul, norm_pow, show ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p], inv_pow]
      exact inv_mul_le_one_of_le₀ (le_trans (B.2 u a) (by rw [mul_one])) (by positivity)
end Lg
open Lg X in
theorem jets_at_node_to_interval_values_of (hP : NodeToDiscPassage) (hW : WholeJetsIsometricOnLow) (hS : BranchesFirstProperty) : JetsAtNodeToIntervalValues := fun k A dg 𝒮 𝒮₁ =>
  ((hP k A dg 𝒮 𝒮₁).and ((hW k A dg 𝒮 𝒮₁).and (hS k A dg 𝒮 𝒮₁))).mono fun _ ⟨hP, hW, hS⟩ K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e d₁ d₂ sd d₃
      p _ io x π s W r y n₁ u η pt ei I _ h dv co mv sq => by
  have sc := scale₃ 0 (h.mono fun _ h => h.2.2)
  have L : Le' (c := c) 4 (c.sc 1 ·) (π.r ·) := sc.mono fun j a => by
    beta_reduce; exact_mod_cast (Nat.mul_le_mul_right _ (show c.sc 1 j ≤ c.Q₀ j from Nat.div_le_self _ _)).trans a.2.1
  have L1 : Le' (c := c) 4 1 (π.r ·) := sc.mono fun j a => (one_mul _).trans_le (by beta_reduce; exact_mod_cast (Nat.le_mul_of_pos_left _ a.2.2.2.1).trans a.2.1)
  have H : Hy π e := ⟨hS _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ p π e L1, fun Λ w => (hW _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ p π e Λ w L1).1⟩
  refine ⟨⟨u, n₁, dv, co.mem, co.ren, co.wrap, co.pos, fun t lo z a b => a ▸ sq _ t z b, pres r pt.1 pt.2.1 ei I h, fun Λ i₀ i ex su cw => ?_⟩⟩
  obtain ⟨Λ', w, a, a', su', o, le⟩ := mv_le (N := N) (h := fun j σ => s.tr (false, i, n₁) j ((c.eG j).symm (1 * σ))) (x := col (c := c) (false, i, n₁)) (F := r.F)
    H ex co.mem.1.1 (tl r.o c.Q₀)
  have o' : ∀ᶠ j in c.UU, ∀ v, Λ'.o.e j v ≤ π.r j * c.τ j ∧ π.r j * c.τ j ≤ Λ'.o.e j v + π.r j := by
    filter_upwards [o, sd, r.side.1, sc] with j o sd ro sc v
    have q := (Nat.le_mul_of_pos_right _ (pow_pos sc.1 4)).trans sc.2.1
    rw [o, show e.e j (Sum.inl v) = c.Q₀ j from sd _, show (tl r.o c.Q₀).e j v = π.r j * c.τ j / c.Q₀ j from (congrArg (max 1 <| · / _) (ro v)).trans
      (max_eq_right (Nat.div_pos (q.trans (Nat.le_mul_of_pos_right _ sc.1)) sc.2.2.2.1))]
    exact ⟨Nat.div_mul_le_self _ _, (Nat.lt_div_mul_add sc.2.2.2.1).le.trans (Nat.add_le_add_left q _)⟩
  have := le.trans (hP _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e d₁ d₂ sd d₃ p π io s x 1 W _ _ _ r Λ' _ u η
    ⟨⟨fun f m => pt_norm ⟨c.std.2.1, c.std.2.2.1, inferInstance⟩ io s.z pt.1 (isIntegral_algebraMap (x := (⟨f, m⟩ : RegK Φ K))), pt.2.2.1.2⟩, pt.2.1, ei, h.mono fun _ h => h.1⟩ I
    ((ex.2.and sd).mono fun j b v => a ▸ (b.1.1 v).trans (b.2 _)) (littleO_of_eventually_le (.of_forall fun j => ⟨Nat.cast_nonneg _, (Nat.cast_mul _ _).ge⟩)) L w
    ⟨su' su, fun v => littleO_of_eventually_le (o'.mono fun j b => ⟨sub_nonneg.2 (Nat.cast_le.2 (b v).1), le_trans (mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add'.2 ((Nat.cast_le.2 (b v).2).trans_eq (Nat.cast_add _ _))) (Nat.cast_nonneg _)) (Nat.cast_mul _ _).ge⟩),
      (o'.and (cw.and (pres r pt.1 pt.2.1 ei I h).ok)).mono fun j b => ⟨fun v => (b.1 v).1, fun v m => by rw [a', b.2.1 v m]; exact (b.2.2.2.1 v).1⟩⟩ (mv i))
  rwa [show (fun j σ => s.tr (false, i, n₁) j ((c.eG j).symm (1 * σ))) = fun j σ => trs i σ (n₁ j • tn fun t => (s.e t : c.Zn j)) from
    funext₂ fun j σ => by simp only [NodeClassWithJet.tr, trs, one_mul, Pi.smul_apply, nsmul_eq_mul]] at this

end TranscendenceDegreeOne.E
