import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.PrincipalSeriesCalculus

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.ArchimedeanSphericalSigns
namespace Proj
variable {n e : ℕ} {L : List CharacterEntry}

def Law (e : ℕ) (Φ : Fin n → Fin n → GL (Fin n) ℝ → ℂ) : Prop := ∀ o, IsUnitaryGL o → ∀ a b g,
  Φ a b (g * o) = ∑ r : Fin n × Fin n, ((o.val.det : ℝ) : ℂ) ^ e * o.val r.1 a * o.val r.2 b * Φ r.1 r.2 g
variable {Φ : Fin n → Fin n → GL (Fin n) ℝ → ℂ}

theorem Law.step (h : Law e Φ) (hs : ∀ a b, Sm (Φ a b)) : Law e fun a d => ∑ b, li (single a b 1) (Φ b d) := fun o ho a d g => by
  have h1 : ∀ q r, ∑ b, (o.val q b : ℂ) * o.val r b = if q = r then 1 else 0 := fun q r => by
    have := congrArg (fun M => ((M q r : ℝ) : ℂ)) ho
    simpa [mul_apply, one_apply, apply_ite] using this
  have h2 : ∀ b, li (single a b 1) (Φ b d) (g * o) = ∑ r : Fin n × Fin n, ((o.val.det : ℝ) : ℂ) ^ e * o.val r.1 b * o.val r.2 d *
      ∑ p, ∑ q, o.val p a * o.val q b * li (single p q 1) (Φ r.1 r.2) g := fun b => by
    have := (s_JacquetFunctionals_St_k1b ℝ n _ _ (hs b d) (hs b d) (o.val * single a b 1 * o⁻¹.val)).2.1 o g
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_right, funext (h o ho b d), lieDeriv_sum _ _ fun r => hs _ _] at this
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [li_eq_sum_single (hs _ _), inv_val ho]
    simp [mul_apply, single_apply, ite_and]
  simp only [Finset.sum_apply, h2]
  rw [Finset.sum_comm]
  have h3 : ∀ r : Fin n × Fin n, ∑ b, ((o.val.det : ℝ) : ℂ) ^ e * o.val r.1 b * o.val r.2 d * ∑ p, ∑ q, o.val p a * o.val q b * li (single p q 1) (Φ r.1 r.2) g =
      ∑ p, ((o.val.det : ℝ) : ℂ) ^ e * o.val p a * o.val r.2 d * li (single p r.1 1) (Φ r.1 r.2) g := fun r => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    trans ∑ q, ((o.val.det : ℝ) : ℂ) ^ e * o.val p a * o.val r.2 d * li (single p q 1) (Φ r.1 r.2) g * ∑ b, (o.val q b : ℂ) * o.val r.1 b
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp [h1]
  simp only [h3]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm, eq_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Law.lower (h : Law e Φ) (hs : ∀ a b, Φ a b ∈ NormalisedPrincipalSeries L) {c : Fin n → ℂ} (hc : ∀ a b, Φ a b 1 = if a = b then c a else 0) {a b : Fin n} (hab : b < a) (d) :
    li (single a b 1) (Φ b d) 1 = if a = d then c a - c b else 0 := by
  let K : Matrix (Fin n) (Fin n) ℝ := (-1 : ℝ) • single b a 1 + single a b 1
  have hK := rot (K := K) (by simp [K, transpose_single])
  have h1 := congrFun ((s_JacquetFunctionals_St_k1b ℝ n _ _ (hs b d).1 (hs b d).1 (single b a 1)).1 (single a b 1) (-1)) 1
  rw [Pi.add_apply, Pi.smul_apply, upper (hs b d) hab, smul_zero, zero_add] at h1
  have h2 : ∀ t, Φ b d (1 * oneParameterExp K t) = ∑ r, ((oneParameterExp K t).val r b : ℂ) * (oneParameterExp K t).val r d * c r := fun t => by
    simp [-one_mul, h _ (hK t).1, (hK t).2, hc, Fintype.sum_prod_type]; simp
  have h3 : ∀ p q, HasDerivAt (fun t => (((oneParameterExp K t).val p q : ℝ) : ℂ)) (K p q) 0 := fun p q => (exp_entry K p q).ofReal_comp
  rw [← h1, lieDeriv_eq_deriv, funext h2, (HasDerivAt.fun_sum fun r _ => ((h3 r b).fun_mul (h3 r d)).mul_const (c r)).deriv]
  simp [oneParameterCurve_zero, one_apply, apply_ite ((↑) : ℝ → ℂ), add_mul, Finset.sum_add_distrib, K, single_apply, hab.ne']
  split_ifs with h <;> simp [h, sub_eq_add_neg]

end Proj
open Proj

theorem s_proj (hc : St_cyc) : St_proj := by
  refine ⟨fun n L e h => (exists_sph h).imp fun s hs => ⟨hs, fun s' hs' => ext hs'.1 hs.1 fun o ho => by rw [hs.2 o ho, hs'.2 o ho]⟩, ?_⟩
  intro m L e U hA hU s hs hS
  let C : Submodule ℂ (Fin (m + 1) → ℂ) :=
    { carrier := {c | ∃ Φ, (∀ a b, Φ a b ∈ U) ∧ Law e Φ ∧ ∀ a b, Φ a b 1 = if a = b then c a else 0}
      zero_mem' := ⟨0, fun _ _ => U.zero_mem, fun _ _ _ _ _ => by simp, by simp⟩
      add_mem' := fun ⟨Φ, h1, h2, h3⟩ ⟨Ψ, k1, k2, k3⟩ => ⟨Φ + Ψ, fun a b => U.add_mem (h1 a b) (k1 a b),
        fun o ho a b g => by simp only [Pi.add_apply, h2 o ho, k2 o ho, mul_add, Finset.sum_add_distrib], fun a b => by by_cases h : a = b <;> simp [h3, k3, h]⟩
      smul_mem' := fun r _ ⟨Φ, h1, h2, h3⟩ => ⟨r • Φ, fun a b => U.smul_mem r (h1 a b),
        fun o ho a b g => by simp only [Pi.smul_apply, smul_eq_mul, h2 o ho, Finset.mul_sum, mul_left_comm r], fun a b => by simp [h3]⟩ }
  have hC : C = ⊤ := hc _ (fun a => (L.getD a 0).2 + m / 2) C (fun i j hij h => hA j j.2 i hij (by push_cast; linear_combination h))
    ⟨fun a b => if a = b then s else 0, fun a b => by dsimp only; split_ifs; exacts [hs, U.zero_mem], fun o ho a b g => by
      have := congrArg (fun M => ((M a b : ℝ) : ℂ)) (show o.valᵀ * o.val = 1 by rw [← inv_val ho, Units.inv_mul])
      simp only [mul_apply, transpose_apply, one_apply, apply_ite ((↑) : ℝ → ℂ), ofReal_sum, ofReal_mul] at this
      simp only [Fintype.sum_prod_type, ite_apply, Pi.zero_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Sph.right hS g ho,
        mul_assoc _ ((o.val _ a : ℝ) : ℂ), ← Finset.sum_mul, ← Finset.mul_sum, this]
      simp, fun a b => by simp [ite_apply, hS.2 1 (by simp [IsUnitaryGL])]⟩
    fun c ⟨Φ, h1, h2, h3⟩ => ⟨_, fun a d => U.sum_mem fun b _ => entryDeriv_eq_lieDeriv_single a b (Φ b d) ▸ (hU _ (h1 b d)).2 a b, h2.step fun a b => (hU _ (h1 a b)).1.1, fun a d => by
      have : ∀ b, li (single a b 1) (Φ b d) 1 = if a = d then (if b ∈ Finset.Iio a then c a - c b else 0) +
          if b = a then ((L.getD a 0).2 + (m / 2 - a.val)) * c a else 0 else 0 := fun b => by
        rcases lt_trichotomy a b with h | rfl | h
        · simp [upper (hU _ (h1 b d)).1 h, h.ne', h.not_gt]
        · simp [diag (hU _ (h1 a d)).1, h3]
        · simp [h2.lower (fun a b => (hU _ (h1 a b)).1) h3 h, h, h.ne]
      simp only [Finset.sum_apply, this]
      split_ifs
      · rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
        simp
        ring
      · simp⟩
  obtain ⟨Φ, h1, h2, h3⟩ : Pi.single (Fin.last m) 1 ∈ C := hC ▸ Submodule.mem_top
  intro a b
  have l := fun L => jacquetFunctionals_lst_holds m L 0 0
  have k1 := ((partition_of_unity_leibniz_rule ℝ m s hS.1.1).2.2.2 L hS.1 b).2
  have k2 := ((partition_of_unity_leibniz_rule ℝ m _ k1.1).2.2.2 _ k1 a).1
  rw [(l L _ _).2.2.2.2.2.1, (jacquetFunctionals_lst_holds (m + 1) L 0 0 0 0).2.2.2.2.2.2 ℝ _ fun i hi => by
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with h | rfl
    · exact (l L _ 0).2.2.2.2.1 i h
    · rw [(l L _ 0).2.2.2.1, neg_add_cancel, add_zero]] at k2
  rw [mul_assoc, show vv a * (ub b * s) = Φ a b from ext k2 (hU _ (h1 a b)).1 fun o ho => ?_]
  · exact h1 a b
  have hn : nv o = 1 := by simpa [realDiagonalUnit_one] using last_row_norm_iwasawa ℝ m 1 1 o uni_one ho
  rw [← one_mul o, h2 o ho, one_mul]
  simp [Fintype.sum_prod_type, h3, Pi.single_apply, hS.2 o ho, ub, vv, cc, hn]
  ring

end GeneralLinearForms.Least
