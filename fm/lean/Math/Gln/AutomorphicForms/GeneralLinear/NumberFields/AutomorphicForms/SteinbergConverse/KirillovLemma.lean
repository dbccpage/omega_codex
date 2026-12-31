import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.SphericalWhittaker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.HaarDensity

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Steinberg.Kirillov
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top HeckeEigenfunctionLastRow
open GeneralLinearForms.WhittakerRays (act)
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

lemma mean (V : Type) [NormedAddCommGroup V] [IsUltrametricDist V] [ProperSpace V] {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (x : ι → V), (∀ i, ‖x i‖ ≤ R) ∧
      ∀ F : V → ℂ, (∀ y z, ‖z‖ < ε → F (y + z) = F y) → ∀ z, ‖z‖ ≤ R → ∑ i, F (z + x i) = ∑ i, F (x i) := by
  let A := (IsUltrametricDist.closedBall_openAddSubgroup V hR).toAddSubgroup
  let B := (IsUltrametricDist.ball_openAddSubgroup V hε).toAddSubgroup.addSubgroupOf A
  have : CompactSpace A := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  have : Finite (A ⧸ B) := B.quotient_finite_of_isOpen (Metric.isOpen_ball.preimage continuous_subtype_val)
  have := Fintype.ofFinite (A ⧸ B)
  refine ⟨A ⧸ B, this, inferInstance, fun c => c.out.1, fun c => mem_closedBall_zero_iff.1 c.out.2, fun F h z hz => ?_⟩
  let a : A := ⟨z, mem_closedBall_zero_iff.2 hz⟩
  refine Fintype.sum_equiv (Equiv.addLeft (a : A ⧸ B)) _ _ fun c => ?_
  obtain ⟨b, e⟩ := QuotientAddGroup.mk_out_eq_mul B (a + c.out)
  rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq'] at e
  rw [Equiv.coe_addLeft]
  dsimp only
  rw [e]
  exact (h _ _ (mem_ball_zero_iff.1 b.2)).symm

lemma ps_nontrivial (v : Pl k) : ∃ t, ps v t ≠ 1 := by
  obtain ⟨D, -, -, h⟩ := adelic_analysis_aux_one k
  obtain ⟨⟨ϖ, hϖ⟩, -⟩ := s_Ve_uniformiserAndDetCompatibility k 1 v
  have B := adelic_analysis_basis_statement k
  by_contra! e
  have := (h v (ϖ ^ (-1 : ℤ)).val).1 fun x _ => by
    rw [← e (pv v D.val * ((ϖ ^ (-1 : ℤ)).val * x))]
    refine congrArg psi (B.ext _ _ ?_ fun w => ?_)
    · rw [map_mul, (B.ev v _).1, (B.ev v _).1, mul_zero]
    · by_cases hw : w = v
      · subst hw; rw [map_mul, (B.ev w _).2.1, (B.ev w _).2.1]
      · rw [map_mul, (B.ev v _).2.2 w hw, (B.ev v _).2.2 w hw, mul_zero]
  rw [norm_unif hϖ, neg_neg, zpow_one] at this
  exact this.not_gt (one_lt_q v)

lemma ps_one {x : v.adicCompletion k} (h : ‖x‖ ≤ 1) : ps v x = 1 := by
  have B := adelic_analysis_basis_statement k
  have : IsIntegralAdele₂ (ev v x) := fun w => by
    by_cases hw : w = v
    · subst hw; rwa [(B.ev w _).2.1]
    · rw [(B.ev v _).2.2 w hw]; simp
  exact ((adelic_analysis_additive_character k).2.2.2.2 _ this).trans (by simp [(B.ev v x).1, ee])

lemma dual (v : Pl k) (l : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ R > (0 : ℝ), ∀ r : Fin l → v.adicCompletion k, (∀ x, ‖x‖ ≤ R → ps v (r ⬝ᵥ x) = 1) → ‖r‖ < δ := by
  obtain ⟨t, ht⟩ := ps_nontrivial v
  have t0 : 0 < ‖t‖ := norm_pos_iff.2 fun e => ht (by simp [e])
  refine ⟨‖t‖ / δ, by positivity, fun r h => (pi_norm_lt_iff hδ).2 fun i => ?_⟩
  by_contra! e
  have := h (Pi.single i (t / r i)) (by rw [Pi.norm_single, norm_div]; gcongr)
  rw [dotProduct_single, mul_div_cancel₀ _ (norm_pos_iff.1 (hδ.trans_le e))] at this
  exact ht this

lemma rows {j : ℕ} (h : j + 1 ≤ m) {U : Set (AdicGeneralLinear v m)} (hU : U ∈ 𝓝 1) :
    ∃ δ > (0 : ℝ), ∀ r, ‖r - lastRow₄ 1‖ < δ → ∃ κ : AdicGeneralLinear v (j + 1), lastRow₄ κ = r ∧ up h κ ∈ U := by
  have c : Continuous (up h : AdicGeneralLinear v (j + 1) → AdicGeneralLinear v m) := Continuous.units_map _ (by
    show Continuous fun g : Matrix (Fin (j + 1)) (Fin (j + 1)) (v.adicCompletion k) =>
      (1 + inc (v.adicCompletion k) m (j + 1) * (g - 1) * (inc (v.adicCompletion k) m (j + 1))ᵀ : Matrix (Fin m) (Fin m) (v.adicCompletion k))
    fun_prop)
  have o : IsOpenEmbedding (Units.val : AdicGeneralLinear v (j + 1) → _) := Arcs.LocalHaarMeasure.openEmb
  have a := o.image_mem_nhds.2 (c.continuousAt.preimage_mem_nhds (x := 1) (by rwa [map_one]))
  have u : Continuous fun r => (1 : Matrix (Fin (j + 1)) (Fin (j + 1)) (v.adicCompletion k)).updateRow (Fin.last j) r :=
    continuous_const.update _ continuous_id
  obtain ⟨δ, d, b⟩ := Metric.mem_nhds_iff.1 (u.continuousAt.preimage_mem_nhds (x := lastRow₄ 1) (by rwa [lastRow_eq_row_last, Units.val_one, updateRow_eq_self]))
  refine ⟨δ, d, fun r hr => ?_⟩
  obtain ⟨κ, m, e⟩ := b (mem_ball_iff_norm.2 hr)
  exact ⟨κ, by rw [lastRow_eq_row_last, e]; exact updateRow_self, m⟩

def Upto (U : Set (AdicGeneralLinear v m)) (j : ℕ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (y : ι → AdicGeneralLinear v m) (c : ι → ℂ), (∀ i, Uni (y i)) ∧
  ∀ p, IsUnipotentFromRow j p → ∃ d, (p = 1 → d = 1) ∧ ∀ W, IsLocalWhittakerFunction v W → Fix v (.id _) U W → ∑ i, c i * W (p * y i) = W 1 * d

lemma upto_zero (U : Set (AdicGeneralLinear v m)) : Upto U 0 := by
  have M := reductionTheory_matrix_holds (v.adicCompletion k) m
  refine ⟨Unit, inferInstance, 1, 1, fun _ => (M.z0 _).1.2 (M.qs 0).1, fun p hp => ⟨ps v (sup 0 p), ?_, fun W w _ => ?_⟩⟩
  · rintro rfl
    have := M.sup 0 1 1 ((M.z0 _).1.2 hp) ((M.z0 _).1.2 hp)
    rw [mul_one, left_eq_add] at this
    simp [this]
  · have := w p 1 ((M.z0 _).1.2 hp)
    simp only [Finset.univ_unique, Finset.sum_singleton, Pi.one_apply, one_mul, this, mul_comm (W 1)]
    rfl

lemma upto_succ {U : Set (AdicGeneralLinear v m)} (hU : U ∈ 𝓝 1) {j : ℕ} (h : j + 1 < m) (H : Upto U j) : Upto U (j + 1) := by
  have M := reductionTheory_matrix_holds (v.adicCompletion k) m
  have M' := reductionTheory_matrix_holds (v.adicCompletion k) (j + 1)
  obtain ⟨ι, _, y, c, hy, H⟩ := H
  have hV : {x | ∀ i, (y i)⁻¹ * x * y i ∈ U} ∈ 𝓝 (1 : AdicGeneralLinear v m) := eventually_all.2 fun i =>
    ((continuous_mul_const (y i)).comp (continuous_const_mul (y i)⁻¹)).continuousAt.preimage_mem_nhds (by rwa [Function.comp, mul_one, inv_mul_cancel])
  obtain ⟨δ, d0, hδ⟩ := rows h.le hV
  obtain ⟨R, R0, hR⟩ := dual v (j + 1) d0
  have c0 : (RankinSelbergDefinitions.col (j + 1) 0 : AdicGeneralLinear v m) = 1 := by
    have := (M.col (j + 1) 0 0).2.1
    rwa [add_zero, left_eq_mul] at this
  obtain ⟨ε, e0, hε⟩ := Metric.mem_nhds_iff.1 (inter_mem ((Proofs₂.MirabolicExpansionPart1.cont_col (l := j + 1)).continuousAt.preimage_mem_nhds (x := 0) (by rwa [c0]))
    (Metric.ball_mem_nhds (0 : Fin (j + 1) → v.adicCompletion k) one_pos))
  obtain ⟨κ, _, _, x, hx, hm⟩ := mean (Fin (j + 1) → v.adicCompletion k) R0 e0
  have N : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set T : (AdicGeneralLinear v m → ℂ) → AdicGeneralLinear v m → ℂ := fun W g => ∑ i, c i * W (g * y i) with hT
  have TW : ∀ W, IsLocalWhittakerFunction v W → IsLocalWhittakerFunction v (T W) := fun W w z g hz => by
    simp only [hT, mul_assoc, w z _ hz, Finset.mul_sum, mul_left_comm]
  have TF : ∀ W, Fix v (.id _) U W → ∀ z, (∀ i, (y i)⁻¹ * z * y i ∈ U) → ∀ g, T W (g * z) = T W g := fun W f z hz g =>
    Finset.sum_congr rfl fun i _ => by rw [← f _ (hz i) (g * y i)]; simp [mul_assoc]
  set e : Fin (j + 1) → v.adicCompletion k := lastRow₄ 1 with he
  have F : ∀ W, IsLocalWhittakerFunction v W → ∀ a z, ps v (-e ⬝ᵥ z) * T W (up h.le a * RankinSelbergDefinitions.col (j + 1) z) = ps v ((lastRow₄ a - e) ⬝ᵥ z) * T W (up h.le a) := fun W w a z => by
    rw [(M.cj _ h.le a z).1, TW W w _ _ (M.col _ _ 0).1.1, (M.col _ _ 0).2.2, if_pos ⟨j.succ_pos, h⟩, (M.cj _ h.le a z).2, sub_eq_neg_add, add_dotProduct,
      AddChar.map_add_eq_mul, mul_assoc]
    rfl
  refine ⟨κ × ι, inferInstance, fun s => RankinSelbergDefinitions.col (j + 1) (x s.1) * y s.2, fun s => (Fintype.card κ : ℂ)⁻¹ * (ps v (-e ⬝ᵥ x s.1) * c s.2),
    fun s => (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 (M.col _ _ 0).1.1) ((M.z0 _).1.1 (hy _))), ?_⟩
  suffices S : ∀ a, ∃ d, (a = 1 → d = 1) ∧ ∀ W, IsLocalWhittakerFunction v W → Fix v (.id _) U W →
      (Fintype.card κ : ℂ)⁻¹ * ∑ s, ps v (-e ⬝ᵥ x s) * T W (up h.le a * RankinSelbergDefinitions.col (j + 1) (x s)) = W 1 * d by
    intro p hp
    simp only [hT, Finset.mul_sum, mul_assoc] at S
    simp only [Fintype.sum_prod_type, mul_assoc]
    by_cases p1 : p = 1
    · obtain ⟨d, d1, S⟩ := S 1
      exact ⟨d, fun _ => d1 rfl, by simpa only [p1, map_one] using S⟩
    · obtain ⟨z, a, hz, rfl⟩ := (M.qz _ h.le p).1 hp
      obtain ⟨d, -, S⟩ := S a
      refine ⟨psi (ev v (sup 0 z)) * d, fun e => absurd e p1, fun W w f => ?_⟩
      rw [mul_left_comm, ← S W w f]
      simp only [mul_assoc, w z _ hz.1, Finset.mul_sum, mul_left_comm _ (psi _)]
  intro a
  by_cases t : ∀ z, ‖z‖ ≤ R → ps v ((lastRow₄ a - e) ⬝ᵥ z) = 1
  · have S : ∀ W, IsLocalWhittakerFunction v W → (Fintype.card κ : ℂ)⁻¹ * ∑ s, ps v (-e ⬝ᵥ x s) * T W (up h.le a * RankinSelbergDefinitions.col (j + 1) (x s)) = T W (up h.le a) := fun W w => by
      simp only [F W w, t _ (hx _), one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ N]
    by_cases a1 : a = 1
    · obtain ⟨d, d1, H⟩ := H 1 (M.qs j).1
      exact ⟨d, fun _ => d1 rfl, fun W w f => by rw [S W w, a1, map_one]; exact H W w f⟩
    · obtain ⟨b, hb, m⟩ := hδ _ (hR _ t)
      obtain ⟨d, -, H⟩ := H (up h.le (a * b⁻¹)) (((M.up _ h.le _).2.1 j j.le_succ).2 (((M'.z0 _).2.2.2.2.2.1 j.succ_pos).2 (by
        rw [M'.lrow, ← hb, ← M'.lrow, mul_inv_cancel])))
      refine ⟨d, fun e => absurd e a1, fun W w f => ?_⟩
      rw [S W w, ← H W w f, ← inv_mul_cancel_right a b, map_mul, TF W f _ m, inv_mul_cancel_right]
  · refine ⟨0, fun e => absurd (by simp [e, he]) t, fun W w f => ?_⟩
    push Not at t
    obtain ⟨z, hz, t⟩ := t
    have := hm (fun z => ps v (-e ⬝ᵥ z) * T W (up h.le a * RankinSelbergDefinitions.col (j + 1) z)) (fun u z hz => by
      obtain ⟨m, n⟩ := hε (mem_ball_zero_iff.2 hz)
      rw [(M.col _ u z).2.1, ← mul_assoc, TF W f _ m, dotProduct_add, AddChar.map_add_eq_mul, ps_one (x := -e ⬝ᵥ z), mul_one]
      rw [he, lastRow_eq_row_last, neg_dotProduct, norm_neg]
      refine le_trans (le_of_eq ?_) ((norm_le_pi_norm z (Fin.last j)).trans (mem_ball_zero_iff.1 n).le)
      simp [dotProduct, one_apply]) z hz
    simp only [F W w] at this ⊢
    simp only [dotProduct_add, AddChar.map_add_eq_mul, mul_assoc, ← Finset.mul_sum] at this
    rw [mul_zero, mul_eq_zero]
    exact .inr (by_contra fun n => t (mul_right_cancel₀ n (this.trans (one_mul _).symm)))

end GeneralLinearForms.Steinberg.Kirillov

namespace GeneralLinearForms.Steinberg
open Kirillov GeneralLinearForms.RankinSelbergDefinitions

theorem steinbergKirillov_holds (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : SteinbergKirillov k := by
  intro v m U hU
  have H : ∀ j ≤ m - 1, Upto U j := fun j => by
    induction j with
    | zero => exact fun _ => upto_zero U
    | succ j ih => exact fun h => upto_succ hU (by omega) (ih (by omega))
  obtain ⟨ι, _, y, c, hy, H⟩ := H _ le_rfl
  choose! ξ h1 h2 using H
  refine ⟨∑ i, Finsupp.single (y i) (c i), fun z hz => ?_, ξ, h1 1 ((Main.Top.reductionTheory_matrix_holds _ m).qs _).1 rfl, fun W w f p hp => ?_⟩
  · obtain ⟨i, -, e⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hz)
    rw [(Finsupp.mem_support_single _ _ _).1 e |>.1]
    exact hy i
  · rw [← h2 p hp W w f, WhittakerRays.act, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
    exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (by simp)

end GeneralLinearForms.Steinberg
