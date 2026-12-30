import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Ring.Infinitesimal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.BMax.LocalData

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} (S : LocalData K)

inductive Bounded (r : ℝ) : S.Alg → Prop
  | term (c : K) (x : S.tilt) {a : S.Alg} :
    a ∈ S.inf → ‖c‖ * ‖x.1 0‖ ≤ r → Bounded r (c • (S.teich x * a))
  | add {a b : S.Alg} : Bounded r a → Bounded r b → Bounded r (a + b)

variable {S} {a b d : S.Alg} {r s : ℝ} {n : ℕ}

theorem bounded_smul (c : K) (ha : a ∈ S.inf) : S.Bounded ‖c‖ (c • a) := by
  simpa only [map_one, one_mul] using Bounded.term (r := ‖c‖) c 1 ha (by simp)

theorem bounded_one (ha : a ∈ S.inf) : S.Bounded 1 a := by simpa using bounded_smul 1 ha

theorem bounded_teich (x : S.tilt) : S.Bounded ‖x.1 0‖ (S.teich x) := by
  simpa using Bounded.term 1 x (one_mem _) le_rfl

theorem exists_bounded (d : S.Alg) : ∃ r, S.Bounded r d := by
  obtain ⟨n, hn⟩ := S.exists_pow_smul_mem d
  have := bounded_smul (S.π ^ n)⁻¹ hn
  rw [inv_smul_smul₀ (pow_ne_zero n S.ne_zero)] at this
  exact ⟨_, this⟩

namespace Bounded

theorem nonneg (h : S.Bounded r d) : 0 ≤ r := by
  induction h with
  | term c x _ h => exact le_trans (by positivity) h
  | add _ _ h => exact h

theorem mono (h : S.Bounded r d) (hr : r ≤ s) : S.Bounded s d := by
  induction h with
  | term c x ha h => exact term c x ha (h.trans hr)
  | add _ _ ha hb => exact ha.add hb

theorem mul (ha : S.Bounded r a) (hb : S.Bounded s b) : S.Bounded (r * s) (a * b) := by
  have hr := ha.nonneg
  induction ha with
  | add _ _ h h' => rw [add_mul]; exact h.add h'
  | term c x ha h =>
    induction hb with
    | add _ _ h h' => rw [mul_add]; exact h.add h'
    | term c' x' hb h' =>
      rw [smul_mul_smul_comm, mul_mul_mul_comm, ← map_mul]
      refine term _ _ (mul_mem ha hb) ?_
      rw [Submonoid.coe_mul, Pi.mul_apply, norm_mul, norm_mul, mul_mul_mul_comm]
      gcongr

theorem neg (h : S.Bounded r d) : S.Bounded r (-d) := by
  simpa using h.mul (bounded_one (neg_mem (one_mem _)))

theorem exists_div (h : S.Bounded 1 d) : ∃ b, S.Bounded 1 b ∧ d - S.param * b ∈ S.inf := by
  induction h with
  | add _ _ ha hb =>
    obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := And.intro ha hb
    exact ⟨_, ha.add hb, by rw [mul_add, add_sub_add_comm]; exact add_mem ea eb⟩
  | term c x ha h =>
    induction c using S.scalar_induction generalizing x with
    | integral c hc =>
      refine ⟨0, bounded_one (zero_mem _), ?_⟩
      rw [mul_zero, sub_zero]
      exact smul_mem hc (mul_mem (teich_mem x) ha)
    | step c hc ih =>
      have hπ := S.norm_le c⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)
      rw [norm_inv, ← one_div] at hπ
      obtain ⟨y, rfl⟩ := S.piFlat_dvd (((le_div_iff₀' (zero_lt_one.trans hc)).2 h).trans hπ)
      have hy : ‖S.π * c‖ * ‖y.1 0‖ ≤ 1 := by
        rw [Submonoid.coe_mul, Pi.mul_apply, norm_mul, piFlat_zero] at h
        rwa [norm_mul, mul_comm ‖S.π‖, mul_assoc]
      obtain ⟨b, hb, e⟩ := ih y hy
      refine ⟨_, hb.add (term _ y ha hy), ?_⟩
      convert e using 1
      simp only [map_mul, teich_piFlat, Algebra.smul_def]
      ring

theorem exists_div_pow (h : S.Bounded 1 d) (n : ℕ) :
    ∃ b, S.Bounded 1 b ∧ S.π ^ n • (d - S.param ^ n * b) ∈ S.inf := by
  induction n with
  | zero => exact ⟨d, h, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, ea⟩ := ih
    obtain ⟨b, hb, eb⟩ := ha.exists_div
    refine ⟨b, hb, ?_⟩
    convert smul_mem S.norm_lt_one.le (add_mem ea (mul_mem (pow_mem S.smul_param_mem n) eb)) using 1
    simp only [map_pow, Algebra.smul_def]
    ring

end Bounded

def gauss (d : S.Alg) : ℝ := sInf {r | S.Bounded r d}

theorem Bounded.gauss_le (h : S.Bounded r d) : gauss d ≤ r := csInf_le ⟨0, fun _ => nonneg⟩ h

theorem le_gauss (h : ∀ r, S.Bounded r d → s ≤ r) : s ≤ gauss d := le_csInf (exists_bounded d) h

theorem gauss_nonneg (d : S.Alg) : 0 ≤ gauss d := le_gauss fun _ => Bounded.nonneg

theorem bounded_of_lt (h : gauss d < r) : S.Bounded r d :=
  (exists_lt_of_csInf_lt (exists_bounded d) h).elim fun _ h => h.1.mono h.2.le

theorem gauss_add_le (a b : S.Alg) : gauss (a + b) ≤ max (gauss a) (gauss b) :=
  le_of_forall_gt_imp_ge_of_dense fun _ h =>
    ((bounded_of_lt (max_lt_iff.1 h).1).add (bounded_of_lt (max_lt_iff.1 h).2)).gauss_le

variable (S) in
def seminorm : AddGroupSeminorm S.Alg where
  toFun := gauss
  map_zero' := le_antisymm (by simpa using (bounded_smul 0 S.inf.zero_mem).gauss_le) (gauss_nonneg _)
  add_le' a b := (gauss_add_le a b).trans (max_le_add_of_nonneg (gauss_nonneg a) (gauss_nonneg b))
  neg' d := le_antisymm (le_gauss fun _ h => h.neg.gauss_le)
    (le_gauss fun _ h => by simpa using h.neg.gauss_le)

instance instSeminormedCommRingAlg : SeminormedCommRing S.Alg where
  __ : CommRing S.Alg := inferInstance
  __ := S.seminorm.toSeminormedAddCommGroup
  norm_mul_le _ _ := le_mul_of_forall_lt₀ fun _ ha _ hb =>
    ((bounded_of_lt ha).mul (bounded_of_lt hb)).gauss_le

theorem Bounded.norm_le (h : S.Bounded r d) : ‖d‖ ≤ r := h.gauss_le

instance instIsUltrametricDistAlg : IsUltrametricDist S.Alg := .isUltrametricDist_of_forall_norm_add_le_max_norm gauss_add_le

instance instNormedAlgebraSubtypePadicComplexMemIntermediateFieldPadicAlg : NormedAlgebra K S.Alg where
  norm_smul_le c d := by
    rw [← smul_one_mul]
    exact norm_mul_le_of_le (bounded_smul c (one_mem _)).norm_le le_rfl

theorem norm_ghost_le_norm (hn : n ≤ 1) (d : S.Alg) : ‖S.ghost n d‖ ≤ ‖d‖ := le_gauss fun r h => by
  induction h with
  | add _ _ ha hb => rw [map_add]; exact norm_add_le_of ha hb
  | term c x ha h =>
    rw [map_smul, norm_smul_complex, map_mul]
    refine (mul_le_mul_of_nonneg_left (norm_mul_le_of ?_ (norm_ghost_le ha n)) (norm_nonneg c)).trans h
    interval_cases n
    · rw [ghost_teich, norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) (x.2 0).1 S.q_ne_zero
    · rw [ghost_succ_teich]

instance instNormOneClassAlg : NormOneClass S.Alg :=
  ⟨le_antisymm (bounded_one (one_mem _)).norm_le (by simpa using norm_ghost_le_norm le_rfl (1 : S.Alg))⟩

theorem norm_le_max (hd : d ∈ S.inf) : ‖d‖ ≤ max ‖S.π‖ ‖S.ghost 1 d‖ := by
  obtain ⟨x, b, hb, rfl, hx⟩ := exists_teich hd
  exact norm_add_le_of ((bounded_teich x).norm_le.trans hx)
    (le_max_of_le_left (bounded_smul _ hb).norm_le)

theorem norm_param_le : ‖S.param‖ ≤ 1 := by
  have := norm_le_max S.smul_param_mem
  rwa [map_smul, ghost_param, smul_zero, norm_zero, max_eq_left S.norm_pos.le, norm_smul,
    mul_le_iff_le_one_right S.norm_pos] at this

theorem norm_quotient_le (hd : S.π ^ n • d ∈ S.inf) (h : ‖d - S.param ^ n * b‖ < 1) : ‖b‖ ≤ 1 := by
  obtain ⟨a, ha, e⟩ := (bounded_of_lt h).exists_div_pow n
  have : b + a ∈ S.inf := mem_of_param_pow_mul_mem (n := n) <| by
    convert sub_mem hd e using 1
    simp only [map_pow, Algebra.smul_def]
    ring
  simpa using norm_sub_le_of (bounded_one this).norm_le ha.norm_le

end MainClauses.AnabelianReciprocity.ProP.Comparison.BMax.LocalData
