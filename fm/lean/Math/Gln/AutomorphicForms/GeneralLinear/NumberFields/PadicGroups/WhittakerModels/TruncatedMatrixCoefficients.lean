import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.ShnolArgument
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.SmoothRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.IwasawaCartan
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.IwahoriFactorisation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace TemperedCoefficientTruncation
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n r s : ℕ} {g h : GLv v n} {ϖ : (kv v)ˣ}

variable (v n r) in
def ball : Set (GLv v n) := {g | ∀ a b, ‖g.val a b‖ ≤ q v ^ r ∧ ‖g⁻¹.val a b‖ ≤ q v ^ r}
theorem ball_inv (hg : g ∈ ball v n r) : g⁻¹ ∈ ball v n r := fun a b => (hg a b).symm
theorem ball_mul (hg : g ∈ ball v n r) (hh : h ∈ ball v n s) : g * h ∈ ball v n (s + r) := fun a b => by
  have := (q_pos (v := v)).le
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, pow_add]
  exact ⟨(Pairs.entry_mul (by positivity) (by positivity) (fun i k => (hg i k).1) (fun i k => (hh i k).1) a b).trans_eq (mul_comm ..),
    Pairs.entry_mul (by positivity) (by positivity) (fun i k => (hh i k).2) (fun i k => (hg i k).2) a b⟩
theorem mem_ball_zero_of_mem_maximalCompact (hg : g ∈ KO v n) : g ∈ ball v n 0 := fun a b => (pow_zero (q v)).symm ▸ Pairs.mem_integralGL_iff_norm_inv_le_one.1 hg a b
theorem ball_right (hg : g ∈ ball v n r) (hh : h ∈ KO v n) : g * h ∈ ball v n r := by simpa only [zero_add] using ball_mul hg (mem_ball_zero_of_mem_maximalCompact hh)
theorem ball_mono : Monotone (ball v n) := fun _ _ le _ hg a b => have := pow_le_pow_right₀ (Pairs.one_lt_q (v := v)).le le; ⟨(hg a b).1.trans this, (hg a b).2.trans this⟩
theorem ball_eventually (g : GLv v n) : ∀ᶠ r in atTop, g ∈ ball v n r := have t := tendsto_pow_atTop_atTop_of_one_lt (Pairs.one_lt_q (v := v))
  eventually_all.2 fun _ => eventually_all.2 fun _ => (t.eventually_ge_atTop _).and (t.eventually_ge_atTop _)
theorem ball_diagPow (hϖ : Unif v ϖ) {l : Fin n → ℤ} (hl : diagPow ϖ l ∈ ball v n r) (i : Fin n) : l i ∈ Finset.Icc (-r : ℤ) r := by
  have := hl i i
  simp only [← diagPow_neg] at this
  simp only [diagPow, dg, diagonal_apply_eq, norm_unif_zpow hϖ, ← zpow_natCast, zpow_le_zpow_iff_right₀ Pairs.one_lt_q, Pi.neg_apply] at this
  exact Finset.mem_Icc.2 (by omega)

theorem count [AdeleTopologyProperties K] (L : Place v) (e : Level v) : ∃ m ≥ (0 : ℝ), ∀ l : Fin n → ℤ, ∃ Y : Finset (GLv v n ⧸ e.sub n), (Y.card : ℝ) ≤ m * q v ^ twoRhoPairing l ∧
    (Antitone l → ∀ k ∈ KO v n, ∀ k' ∈ KO v n, ((k * diagPow L.ϖ l * k' : GLv v n) : _ ⧸ e.sub n) ∈ Y) := by
  obtain ⟨T, -, hT⟩ := e.cover (Pairs.isCompact_integralGL₇ (n := n))
  refine ⟨T.card * T.card, by positivity, fun l => ?_⟩
  by_cases hl : Antitone l
  · obtain ⟨Y, c, hY⟩ := (s_operators L).cosets n e l hl
    refine ⟨((T ×ˢ T) ×ˢ Y).image fun x => (x.1.1 * x.2 * x.1.2 : GLv v n), (Nat.cast_le.2 Finset.card_image_le).trans ?_, fun _ k hk k' hk' => ?_⟩
    · simp only [Finset.card_product, Nat.cast_mul]; gcongr
    · obtain ⟨a, ha, h1, -⟩ := hT k hk
      obtain ⟨y, hy, h2⟩ := hY _ h1
      obtain ⟨b, hb, h3, -⟩ := hT _ (mul_mem h2.1 hk')
      exact Finset.mem_image.2 ⟨((a, b), y), by simp [ha, hb, hy], QuotientGroup.eq.2 (by simpa only [_root_.mul_inv_rev, mul_assoc] using (show _ ∈ e.sub n from h3))⟩
  · have := q_pos (v := v)
    exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; positivity, fun a => (hl a).elim⟩

theorem bound {π : Irr v n} (hπ : π.Tempered) (hϖ : Unif v ϖ) {e : Level v} {x} (hx : Fixed π.ρ (e.grp n) x) {ℓ : Module.Dual ℂ π.V} (hℓ : ∀ κ ∈ e.sub n, ∀ y, ℓ (π.ρ κ y) = ℓ y) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C, ∀ l, Antitone l → ∀ k ∈ KO v n, ∀ k' ∈ KO v n, ‖ℓ (π.ρ (k * diagPow ϖ l * k')⁻¹ x)‖ ≤ C * q v ^ (σ * ∑ i, |(l i : ℝ)| - twoRhoPairing l / 2) := by
  obtain ⟨T, sT, hT⟩ := e.cover (Pairs.isCompact_integralGL₇ (n := n))
  choose C hC using fun p : T × T => hπ ϖ hϖ _ ⟨π.ρ p.2 x, ℓ ∘ₗ π.ρ p.1, isOpen_stab (by
    filter_upwards [(e.isOpen n).mem_nhds Level.one_mem] with κ hκ
    ext y
    have := hℓ _ (Pairs.Kl_conj (sT p.1.2) (Level.inv_mem hκ)) (π.ρ p.1 y)
    rwa [← rep_mul, inv_mul_cancel_right, rep_mul] at this), rfl⟩ σ hσ
  refine ⟨∑ p, |C p|, fun l hl k hk k' hk' => ?_⟩
  have w := Pairs.weylUnit_mem_KO (v := v) n.zero_le
  obtain ⟨a, ha, -, h1⟩ := hT _ (mul_mem (inv_mem hk') w)
  obtain ⟨b, hb, h2, -⟩ := hT _ (mul_mem w (inv_mem hk))
  have e1 : Pairs.weylUnit _ n.zero_le * (diagPow ϖ (fun i => -l i.rev) * Pairs.weylUnit _ n.zero_le) = (diagPow ϖ l)⁻¹ := by
    rw [← mul_assoc, diagPow, Pairs.weylUnit_mul_diag, mul_assoc, Pairs.weylUnit_mul_self, mul_one, ← diagPow_neg]
    simp only [Fin.rev_rev]; rfl
  have e2 : (k * diagPow ϖ l * k')⁻¹ = k'⁻¹ * Pairs.weylUnit _ n.zero_le * a⁻¹ * (a * (diagPow ϖ (fun i => -l i.rev) * (b * (b⁻¹ * (Pairs.weylUnit _ n.zero_le * k⁻¹))))) := by
    simp only [_root_.mul_inv_rev, ← e1, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  have e3 : twoRhoPairing (fun i => -l i.rev) = twoRhoPairing l := Fintype.sum_equiv Fin.revPerm _ _ fun i => by
    have := i.2
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e4 : ∑ i : Fin n, |((-l i.rev : ℤ) : ℝ)| = ∑ i, |(l i : ℝ)| := Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp
  have := hC (⟨a, ha⟩, ⟨b, hb⟩) (fun i => -l i.rev) fun i j le => neg_le_neg (hl (Fin.rev_le_rev.2 le))
  rw [e3, e4] at this
  rw [e2, rep_mul, hℓ _ h1, rep_mul, rep_mul, rep_mul, hx _ h2]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) (Real.rpow_nonneg q_pos.le _))
end TemperedCoefficientTruncation

open TemperedCoefficientTruncation in
theorem s_truncate {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (v : Pl K) : St_truncate v := by
  intro n π e x S ε hε hπ x0 hx hS
  obtain ⟨L, -⟩ := Pairs.exists_standard' K
  have hϖ := (L v).unif
  obtain ⟨ℓ, ℓ1, hℓ⟩ := exists_functional (C := e.sub n) π.adm.1 (e.isCompact n) hx x0
  obtain ⟨m, m0, hm⟩ := count (n := n) (L v) e
  choose Y cY hY using hm
  choose lam anti k hk k' hk' eq using fun y : GLv v n ⧸ e.sub n => cartan hϖ y.out
  let c (y : GLv v n ⧸ e.sub n) := ℓ (π.ρ y.out⁻¹ x)
  have hc (g : GLv v n) : c g = ℓ (π.ρ g⁻¹ x) := by
    obtain ⟨κ, a⟩ := QuotientGroup.mk_out_eq_mul (e.sub n) g
    simp only [c, a, _root_.mul_inv_rev, rep_mul, hℓ _ (inv_mem κ.2)]
  have memY (y) : y ∈ Y (lam y) := by simpa only [← eq y, Quotient.out_eq] using hY _ (anti y) _ (hk y) _ (hk' y)
  have memI (r y) (a : y.out ∈ ball v n r) : lam y ∈ Fintype.piFinset fun _ => Finset.Icc (-r : ℤ) r := Fintype.mem_piFinset.2 (ball_diagPow hϖ (by
    simpa [eq y, mul_assoc] using ball_right (ball_mul (mem_ball_zero_of_mem_maximalCompact (inv_mem (hk y))) a) (inv_mem (hk' y))))
  have fin (r) : {y : GLv v n ⧸ e.sub n | y.out ∈ ball v n r}.Finite :=
    (Finset.biUnion _ Y).finite_toSet.subset fun y a => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, memI r y a, memY y⟩)
  have hB (r) (g : GLv v n) : (g : _ ⧸ e.sub n) ∈ (fin r).toFinset ↔ g ∈ ball v n r := by
    obtain ⟨κ, a⟩ := QuotientGroup.mk_out_eq_mul (e.sub n) g
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, a]
    exact ⟨fun b => by simpa using ball_right b (inv_mem κ.2.1), fun b => ball_right b κ.2.1⟩
  have mv {d r : ℕ} {g} (a : g ∈ ball v n d) (y) (b : y ∈ (fin r).toFinset) : g • y ∈ (fin (r + d)).toFinset := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact (hB _ (g * y)).2 (ball_mul a ((hB _ _).1 b))
  obtain ⟨d, hd⟩ := ((S.eventually_all).2 fun ν _ => (ν.support.eventually_all).2 fun g _ => ball_eventually g).exists
  have sub (σ : ℝ) (hσ : σ > 0) : ∃ C, ∀ r, ∑ y ∈ (fin r).toFinset, ‖c y‖ ^ 2 ≤ C * Real.exp (σ * r) := by
    have n0 : (0 : ℝ) < n := Nat.cast_pos.2 π.pos
    have q0 := q_pos (v := v)
    have lq := Real.log_pos (Pairs.one_lt_q (v := v))
    obtain ⟨τ, τ0, rfl⟩ : ∃ τ > (0 : ℝ), σ = 2 * n * τ := ⟨σ / (2 * n), by positivity, by field_simp⟩
    obtain ⟨C, hC⟩ := bound hπ hϖ hx hℓ (σ := τ / (2 * Real.log (q v))) (by positivity)
    refine ⟨(2 / τ + 1) ^ n * (m * C ^ 2), fun r => ?_⟩
    rw [← Finset.sum_fiberwise_of_maps_to fun y a => memI r y ((fin r).mem_toFinset.1 a)]
    refine (Finset.sum_le_card_nsmul _ _ (m * C ^ 2 * Real.exp (n * (τ * r))) fun l hl => ?_).trans ?_
    · refine (Finset.sum_le_card_nsmul _ _ (C ^ 2 * Real.exp (n * (τ * r)) / q v ^ twoRhoPairing l) fun y hy => ?_).trans ?_
      · obtain rfl := (Finset.mem_filter.1 hy).2
        have s : ∑ i, |(lam y i : ℝ)| ≤ n * r := by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |(lam y i : ℝ)|) r fun i _ => by exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hl i))
        have := hC _ (anti y) _ (hk y) _ (hk' y)
        rw [← eq y] at this
        refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans ?_
        rw [mul_pow, mul_div_assoc, ← Real.rpow_intCast, Real.rpow_def_of_pos q0, Real.rpow_def_of_pos q0, ← Real.exp_sub, ← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
        have : Real.log (q v) * (τ / (2 * Real.log (q v))) = τ / 2 := by field_simp
        rw [mul_sub (Real.log _), ← mul_assoc (Real.log _), this]
        push_cast
        nlinarith
      · rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Finset.card_le_card fun y hy => (Finset.mem_filter.1 hy).2 ▸ memY y)).trans (cY l)) (by positivity)).trans_eq ?_
        field_simp
    · have : (2 * r + 1 : ℝ) ≤ (2 / τ + 1) * Real.exp (τ * r) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
        rw [show (2 / τ + 1) * (τ * r + 1) = 2 * r + 1 + (2 / τ + τ * r) by field_simp; ring]
        exact le_add_of_nonneg_right (by positivity)
      rw [nsmul_eq_mul, Fintype.card_piFinset_const, Int.card_Icc, show ((r : ℤ) + 1 - -r).toNat = 2 * r + 1 by omega, show 2 * n * τ * r = n * (τ * r) + n * (τ * r) by ring, Real.exp_add,
        mul_mul_mul_comm, Real.exp_nat_mul, ← mul_pow]
      push_cast
      gcongr
  obtain ⟨r, f, hf, lt⟩ := shnol_cutoff_of_subexponential_growth (S := S) (c := c) (fun ν hν y => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      have := apply_comb (ρ := π.ρ) (ℓ ∘ₗ π.ρ y⁻¹) ν x
      rw [hS ν hν, map_zero] at this
      rw [this]
      refine Finsupp.sum_congr fun g _ => congrArg (ν g * ·) ((hc (g⁻¹ * y)).trans ?_)
      rw [_root_.mul_inv_rev, inv_inv, rep_mul]; rfl)
    (B := fun r => (fin r).toFinset) (fun i j le => Set.Finite.toFinset_mono fun y a => ball_mono le a) (fun ν hν g hg r y hy => ⟨mv (hd ν hν g hg) y hy, mv (ball_inv (hd ν hν g hg)) y hy⟩)
    ⟨(1 : GLv v n), (hB _ _).2 (mem_ball_zero_of_mem_maximalCompact (one_mem _)), by simp [hc, ℓ1]⟩ sub hε
  refine ⟨e.sub n, f, rfl, fun κ hκ y => ?_, lt⟩
  have : κ • y ∈ (fin r).toFinset ↔ y ∈ (fin r).toFinset := ⟨fun a => by simpa using mv (mem_ball_zero_of_mem_maximalCompact (inv_mem hκ.1)) _ a, mv (mem_ball_zero_of_mem_maximalCompact hκ.1) y⟩
  simp only [hf, this]
  congr 1
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  refine (hc (κ * y)).trans ?_
  rw [hc, _root_.mul_inv_rev, rep_mul, hx _ (Level.inv_mem hκ)]

end GeneralLinearForms.LocalBijection
