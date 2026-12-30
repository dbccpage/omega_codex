import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.MetricIndependence.PathIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.MetricIndependence.LatticeMetricLogarithm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Induction.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Statement

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Height.Metric

open Filter Topology Matrix Scope
open Real (exp log exp_pos)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)

variable {P I Λ : Type} [Divisors P] [PseudoMetricSpace Λ] {k : ℕ} [NeZero k] {c : ℝ} {G : P → ℝ} {g : P → Matrix (Fin k) (Fin k) ℂ} {Θ : Tests.Poly P}

set_option maxHeartbeats 800000 in
theorem total_eq_zero {S : Scope P I} (F : Flags c S.z S.W {q | 0 < G q} g Θ) {g₀ : I → Mat k} {m : Mat k} {K} (two : 2 ≤ k) (d : G ∈ (whole P).Div) (grows : S.Δ ∈ growing P) (pos : 0 ≤ S.Δ)
    (one : 1 ≤ K) (on : ∀ n q, 0 < S.Δ n q → S.z q < G q ∧ S.Δ n q ≤ K * S.W q) (firm : IsRelativelyCompactInGL fun q : {q | 0 < G q} => g q) (unit : IsUnit m)
    (line : IsRelativelyCompactInGL fun x : I × unitInterval => m + x.2.1 • (g₀ x.1 - m))
    (close : ∀ i q, 0 < S.piece i q → 0 < G q → ∀ v ≠ 0, ∀ w ≠ 0, dist (view (g₀ i)⁻¹ v w) (view (g q)⁻¹ v w) ≤ exp (-S.l i)) :
    total (k - 1) (S.greens.a 1) (S.cl fun _ => F.ξ) (S.cl fun _ => F.η) (S.greens.a 1 * -S.scalar (volume <| g₀ ·))
      (∑ a, ∑ b, S.greens.a (S.co fun _ => F.E a b) * S.greens.a (S.co fun _ => F.B b a)) = 0 := by
  have hz : IsConvex S.z ∧ ∀ p, 0 ≤ S.z p := let ⟨_, a, _, e⟩ := S.unit; e ▸ ⟨a.max .zero, fun _ => le_sup_right⟩
  obtain ⟨y, div, le, finite, soft⟩ := exists_lattice hz F firm
  obtain ⟨a, pa, b, range⟩ := firm.inv.gains
  have deep {p : I → P → Prop} (h : ∀ i, ∀ᶠ L : ℕ in atTop, ∀ q, 0 < G q ∧ 0 < S.z q ∧ L * S.z q < S.W q → p i q) : ∀ᶠ x in S.filter, 0 < G x.2 ∧ (0 < S.z x.2 →
      dist (view (g₀ x.1)⁻¹ (F.α x.2) (F.p x.2)) (view (g x.2)⁻¹ (F.α x.2) (F.p x.2)) ≤ exp (-S.l x.1) ∧ p x.1 x.2) :=
    Scope.eventually_iff.2 (.of_forall fun _ i _ => (h i).mono fun _ h q x y l => have o := (hz.2 q).trans_lt (on _ q y).1
      ⟨o, fun z => ⟨close i q x o _ (star_ne_zero.1 ((isSide_left F).1 ⟨q, o, z⟩)) _ ((isSide_right F).1 ⟨q, o, z⟩), h q ⟨o, z, l⟩⟩⟩)
  simp only [view, Prod.dist_eq, max_le_iff, dist_pi_le_iff (exp_pos _).le] at deep
  have near := deep (p := fun _ _ => True) (by simp)
  have h : Suits F g₀ := by
    refine ⟨d, (on · · · |>.1.le), by simpa using line.comp (·, 1), |b| + 1, (deep (p := fun i q => pairing (g q)⁻¹ (F.α q) (F.p q) ≤ |b| * exp (-S.l i)) fun i => ?_).mono fun x k o => ?_⟩
    · filter_upwards [F.edge, eventually_ge_atTop (S.l i)] with L edge late q ⟨o, z, l⟩
      have u := len_pos (star_ne_zero.1 ((isSide_left F).1 ⟨q, o, z⟩)); have v := (isSide_right F).1 ⟨q, o, z⟩
      have : 0 < sqLen (F.p q) := len_pos v; have := len_nonneg ((g q)⁻¹ *ᵥ F.p q)
      grw [pairing, edge q o z l, ← le_abs_self b, ← (range ⟨q, o⟩ _ v).2, ← (lt_div_iff₀ z).2 l, ← late]; exact le_of_eq (by simp only [gain, right]; field_simp)
    · linarith [(k.2 o.2).2, (abs_le.1 (k.2 o.2).1.2.2).2]
  have small {u : I → P → ℝ} (C) (k : ∀ᶠ x in S.filter, (S.z x.2 = 0 → u x.1 x.2 = 0) ∧ (0 < S.z x.2 → |u x.1 x.2 / S.z x.2| ≤ C * exp (-S.l x.1))) : S.Small u :=
    small_of_exp one_pos C 0 (k.mono fun x k => (hz.2 x.2).eq_or_lt'.elim (fun e => by simp [e, k.1 e]) fun p => by simpa [abs_div, abs_of_pos p, div_le_iff₀ p] using k.2 p)
  obtain ⟨N, f, shows, eN, eη, values⟩ := h.shows h.firm.inv
  have little : S.Small fun i => F.η + S.z * f i - y := small 2 <| (deep fun i => soft _ (exp_pos (-S.l i))).mono fun ⟨i, q⟩ ⟨o, k⟩ =>
    ⟨fun e => by simp [finite q o e, show S.z q = 0 from e], fun z => le_of_eq_of_le (congrArg _ (by have : S.z q ≠ 0 := z.ne'; dsimp; rw [(values i ⟨q, o, z⟩).1]; field_simp; ring))
      ((norm_add_le_of_le (E := ℝ) (k z).1.2.1.2 (k z).2.1).trans_eq (two_mul _).symm)⟩
  have frozen : F.Frozen N y := by
    refine ⟨⟨_, shows, little⟩, fun a b => tiny_of_exp one_pos 1 0 (near.mono fun x k z => ?_), div, le, ⟨max |log a| |log b| + 1, (soft 1 one_pos).mono fun L k q o l => ?_⟩,
      fun j ε p => (soft ε p).mono fun _ k q o z l => (k q ⟨o, z, l⟩).2 j⟩
    · simpa [(values x.1 ⟨_, k.1, z⟩).2, dist_eq_norm] using (k.2 z).1.2.1.1 a b
    obtain e | z := (hz.2 q).eq_or_lt'
    · simp [e, finite q o e]
    obtain ⟨x, y⟩ := range ⟨q, o⟩ _ ((isSide_right F).1 ⟨q, o, z⟩)
    simpa [abs_div, abs_of_pos z, div_le_iff₀ z] using norm_sub_le_of_le (E := ℝ) (abs_le_max_abs_abs (Real.log_le_log pa x) (Real.log_le_log (pa.trans_le x) y)) (k q ⟨o, z, l⟩).1
  have zero {f : I → {q | 0 < G q ∧ 0 < S.z q} → ℂ} (e : ∀ i q, 0 = f i q) : val S f = 0 := (h.on.val_eq (zero_mem _) e).trans (map_zero _)
  have plain {w : {q | 0 < G q ∧ 0 < S.z q} → Fin k → ℂ} (x) : (logs S w x fun _ => 1) = S.cl fun _ => x := by rw [logs, zero (by simp [seen, gain]), map_zero, add_zero]
  refine .trans ?_ ((h.value_eq (j := k - 1) (g := fun _ => m) line (by omega)).symm.trans ((h.value_const unit (by omega)).trans
    (.trans ?_ (frozen.chern_eq_zero (j := k - 1) two d grows pos one on (by omega)))))
  · have side := (isSide_left F).mem h.firm.inv.star
    simp only [value, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (h.firm.unit _)), plain, mixed]
    congr 1
    · obtain ⟨f, real, e, cl⟩ := h.on.exists_real (side none)
      refine .symm ((congrArg _ cl).trans ?_)
      rw [← sub_eq_zero, ← map_add, ← map_sub]
      refine cl_small (sub_mem (add_mem (moderate_const (F.div_x _)) real.2.1) (moderate_const F.div_ξ)) (small 1 (near.mono fun ⟨i, q⟩ ⟨o, k⟩ =>
        ⟨fun e => by simp [F.ξ_max o e, show S.z q = 0 from e], fun z => le_of_eq_of_le (congrArg abs ?_) ((k z).1.1.2.trans_eq (one_mul _).symm)⟩))
      have : S.z q ≠ 0 := z.ne'
      dsimp; rw [e i ⟨q, o, z⟩, F.ξ_eq o z, F.x_eq o z Finset.univ_nonempty, log_gain (firm.inv.star.unit ⟨q, o⟩) ((isSide_left F).1 ⟨q, o, z⟩), ← star_vecMul, len_star, len_star]
      unfold part; simp; field_simp; ring
    · obtain ⟨_, l⟩ := h.firm.volumes
      simpa [mul_comm, ← Pi.zero_def] using (h.on.a_const l 1).symm
    congr! 4 with a _ b _
    · exact .symm (h.on.val_near (side (some (a, b))) (F.coord_E a b).mem 2 ((deep fun i => (F.E_near _ (exp_pos (-S.l i))).mono fun _ k q h => k q h.1 h.2.1 h.2.2 a b).mono fun x k o =>
        le_of_eq_of_le (congrArg _ (by rw [← star_vecMul (g x.2)⁻¹, ray_star, sub_sub_sub_cancel_right]; rfl))
          ((norm_sub_le_of_le ((dist_eq_norm ..).ge.trans ((k.2 o.2).1.1.1 a b)) (k.2 o.2).2).trans_eq (two_mul _).symm)))
    · exact .symm (h.on.val_eq (F.coord_B b a).mem fun _ q => by simp [seen, F.B_eq q.2.1 q.2.2])
  simp only [value, inv_one, conjTranspose_one, one_mul, plain, eN, eη]
  rw [zero (by simp [volume]), map_zero, neg_zero, total, lin_zero, one_mul, sub_eq_zero.1 ((map_sub ..).symm.trans (cl_small (sub_mem shows.moderate (moderate_const div)) little))]
  congr 3; ext a b
  exact h.on.val_eq (F.coord_A _ a b).mem fun _ q => by rw [F.A_eq q.2.1 q.2.2 Finset.univ_nonempty]; unfold part; simp [seen, ray_star]

set_option maxHeartbeats 800000 in
variable (k c) in
theorem exists_height (two : 2 ≤ k) : ∃ Q R : MvPolynomial Bool ℝ, Q.IsHomogeneous (k - 2) ∧ R.IsHomogeneous (k - 2) ∧ ∀ {P Λ : Type} [Divisors P] [PseudoMetricSpace Λ] {z W G : P → ℝ}
    {γ : Λ → Mat k} {g : P → Λ} {K : Set Λ} {Θ} {u : Bool → P → ℝ} (F : Flags c z W {q | 0 < G q} (γ <| g ·) Θ), (∀ b q, cond b F.η F.ξ q = 2 * u b q + c * z q) →
      (∃ A, IsConvex A ∧ IsConvex (-A) ∧ A ⊔ 0 = z) → IsConvex (-W) → G ∈ (whole P).Div → (∀ q, 0 < G q → g q ∈ K) → (∃ C ≥ (0 : ℝ), ∀ q, G q ≤ C * max (W q) 0) → IsCompact K →
        Continuous γ → Convex ℝ (γ '' K) → (∀ x ∈ K, IsUnit (γ x)) → K.Nonempty → Exact.IsHeight z W G g Θ fun x => rename u (Q + .C (volume (γ x)) * R) := by
  obtain ⟨Q, R, q, r, expand⟩ := exists_total (k - 2) c
  refine ⟨_, _, q.C_mul (-((-2) ^ (k - 1))⁻¹), r.C_mul ((-2) ^ (k - 1))⁻¹, ?_⟩
  intro P Λ _ _ z W G γ g K Θ u F slots unit concave div mem ⟨C, zC, below⟩ compact cont convex units ⟨o, base⟩ κ Δ dΔ pos ⟨M, le⟩
  choose ρ pρ near using fun n : ℕ => exists_radius (γ := fun x => (γ x)⁻¹) compact
    (fun x m => ⟨(continuousAt_inverse (units x m)).comp cont.continuousAt, isUnit_nonsing_inv_iff.2 (units x m)⟩) (exp_pos (-n))
  let I := {i : ℕ × K × (whole P).Div // ∀ p, 0 < i.2.2.1 p → 0 < G p → dist (g p) i.2.1 ≤ ρ i.1}
  let S : Scope P I := ⟨κ, z, W, unit, concave, (·.1.1), (·.1.2.2), (·.1.2.2.2), fun _ => Δ⟩
  have hz : z ∈ (whole P).Div ∧ ∀ p, 0 ≤ z p := let ⟨_, a, _, e⟩ := unit; e ▸ ⟨Tests.Space.mem_div (Y := whole P) (a.max .zero), fun _ => le_sup_right⟩
  have firm {J : Type} {f : J → Mat k} (h : ∀ j, f j ∈ γ '' K) : IsRelativelyCompactInGL f := ⟨_, compact.image cont, Set.forall_mem_image.2 units, h⟩
  have zero := total_eq_zero (S := S) F (g₀ := (γ ·.1.2.1)) (K := |M| * C + 1) two div (moderate_const dΔ) (fun _ => pos) (le_add_of_nonneg_left (by positivity))
    (fun _ q (p : 0 < Δ q) => by
      have l : Δ q ≤ |M| * max (G q - z q) 0 := (le q).trans (mul_le_mul_of_nonneg_right (le_abs_self M) le_sup_right)
      have x : z q < G q := by by_contra! n; simpa [n] using p.trans_le l
      have y : 0 ≤ W q := by by_contra! n; simpa [n.le] using ((hz.2 q).trans_lt x).trans_le (below q)
      exact ⟨x, l.trans (by grw [max_eq_left (sub_pos.2 x).le, ← hz.2, below, max_eq_left y]; change _ ≤ _ * W q; linarith)⟩)
    (firm fun q => ⟨_, mem q q.2, rfl⟩) (units o base) (firm fun x => convex.add_smul_sub_mem ⟨o, base, rfl⟩ ⟨_, x.1.1.2.1.2, rfl⟩ x.2.2)
    fun i q x y => near _ _ i.1.2.1.2 _ (mem q y) ((dist_comm ..).trans_le (i.2 q x y))
  have eq (b) : u b = (2⁻¹ : ℝ) • (cond b F.η F.ξ - c • z) := funext fun q => by dsimp; rw [slots]; ring
  have du (b) : u b ∈ (whole P).Div := eq b ▸ Submodule.smul_mem _ _ (sub_mem (b.rec F.div_ξ F.div_η) (Submodule.smul_mem _ _ hz.1))
  have one : S.greens.a 1 = S.cl fun _ => z := by rw [← co_one]; simpa using! a_real (one_mem S.reals)
  have cls (b) : S.cl (fun _ => cond b F.η F.ξ) = 2 * S.cl (fun _ => u b) + (c : ℂ) • S.greens.a 1 := by
    rw [one, two_mul, Complex.coe_smul, ← map_smul, ← map_add, ← map_add]; exact congrArg _ (funext₂ fun _ q => (slots b q).trans (by rw [two_mul]; rfl))
  have thom := Flags.aeval_thom (S := S) F
  rw [show S.cl (fun _ => F.ξ) = _ from cls false, show S.cl (fun _ => F.η) = _ from cls true] at zero thom
  rw [add_sub_cancel_right, add_sub_cancel_right] at thom
  rw [show k - 2 + 1 = k - 1 by omega] at expand
  rw [expand (fun b => S.cl fun _ => u b) _ (S.greens.one 1) (by simp [Finset.mul_sum, ← mul_assoc, S.greens.one]), ← thom] at zero
  obtain ⟨Θ', e⟩ : ∃ Θ' : MvPolynomial (whole P).Div ℝ, Θ = rename Subtype.val Θ' := let ⟨v, e, _⟩ := F.thom; ⟨_, e.trans (rename_thom _ v).symm⟩
  obtain ⟨H, cv, tames⟩ := exists_tames (S := S) (u := fun (v : (whole P).Div) _ => v) (c := fun (_ : Unit) i => volume (γ i.1.2.1)) (moderate_const ·.2)
    (fun _ => let ⟨B, l⟩ := (firm fun i : I => ⟨_, i.1.2.1.2, rfl⟩).volumes; slow_of_le B 0 fun i => by simpa using l i) (moderate_const dΔ) (fun _ => pos)
    (Φ := rename .inl Θ' - X (.inl ⟨z, hz.1⟩) * (.C ((-2) ^ (k - 1))⁻¹ * (X (.inr ()) * rename (fun b => .inl ⟨_, du b⟩) R - rename (fun b => .inl ⟨_, du b⟩) Q))) <| by
    have inv : (algebraMap ℂ S.A).comp Complex.ofRealHom (((-2) ^ (k - 1))⁻¹ * (-2) ^ (k - 1)) = 1 := by rw [inv_mul_cancel₀ (by simp), _root_.map_one]
    rw [_root_.map_mul, map_pow, map_neg, map_ofNat] at inv
    simp only [e, MvPolynomial.eval₂_rename, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, one] at zero ⊢
    generalize (algebraMap ℂ S.A).comp Complex.ofRealHom _⁻¹ = s at inv ⊢; generalize MvPolynomial.eval₂ (S₁ := S.A) _ _ Θ' = θ at zero ⊢
    linear_combination s * zero - θ * inv
  refine ⟨H, cv, fun B _ ε p => ?_⟩
  obtain ⟨n, tames⟩ := (tames B ε p).exists
  filter_upwards [Ioc_mem_nhdsGT (pρ n)] with t small o on E dE close
  refine (tames ⟨(n, ⟨_, mem o on⟩, ⟨E, dE⟩), fun p x y => (close p x y).trans small.2⟩ rfl).mono fun T k fit nef => 
    Eventually.mono (k fit nef) fun _ => (·.mono fun _ k χ N test lies => ?_)
  refine le_of_eq_of_le (congrArg (fun θ => |T.op θ χ N|) ?_) ((k 1 χ N test lies).trans_eq (by ring))
  simp only [e, map_sub, _root_.map_mul, map_add, map_neg, MvPolynomial.aeval_rename, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.rename_C]
  simp only [MvPolynomial.rename_eq_aeval, Function.comp_def, Sum.elim_inl, Sum.elim_inr, MvPolynomial.algebraMap_eq, S]; ring

end FormsAsCovers.Summit.Height.Metric
