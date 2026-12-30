import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.FinitePlaces.ResidueField
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralHeckeOperators

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] (hB : AdeleComponentProperties k) (v : Pl k)
include hB

theorem le_unif (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (y : v.adicCompletion k) (hy : Valued.v y < 1) :
    ‖y‖ ≤ ‖ϖ.val‖ := by
  rw [((hB.nrm v y).2.2 ϖ.val).1, hϖ]
  by_cases h0 : Valued.v y = 0
  · rw [h0]; exact zero_le
  · rw [← WithZero.exp_log h0] at hy ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hy
    rw [WithZero.exp_le_exp]; omega

theorem norm_unif (_hq : 1 < q v) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by
  have := ((hB.nrm v ϖ.val).2.1 1).1 hϖ
  rw [this, _root_.zpow_neg, zpow_one]

theorem res_net (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) : ∃ P : Finset (v.adicCompletion k), (∀ c ∈ P, ‖c‖ ≤ 1) ∧
    (P.card : ℝ) ≤ q v ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ 1 → ∃ c ∈ P, ‖x - c‖ ≤ ‖ϖ.val‖ := by
  have : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers k)) := Fintype.ofFinite _
  refine ⟨Finset.univ.image fun ξ => ((GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.rep v ξ : v.adicCompletionIntegers k) : v.adicCompletion k), ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hc
    exact ((hB.nrm v _).1).2 (GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.rep v ξ).2
  · rw [← GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.card_res v, Nat.card_eq_fintype_card]
    exact_mod_cast Finset.card_image_le.trans (by simp)
  · intro x hx
    have hxO : x ∈ v.adicCompletionIntegers k := ((hB.nrm v x).1).1 hx
    set xo : v.adicCompletionIntegers k := ⟨x, hxO⟩
    refine ⟨_, Finset.mem_image.2 ⟨IsLocalRing.residue _ xo, Finset.mem_univ _, rfl⟩, le_unif hB v ϖ hϖ _ ?_⟩
    have h := (GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.res_zero v (xo - GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.rep v (IsLocalRing.residue _ xo))).1
      (by rw [map_sub, GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.res_rep, sub_self])
    simpa [xo] using h

theorem pow_net (hq : 1 < q v) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (j : ℕ) :
    ∃ P : Finset (v.adicCompletion k), (∀ c ∈ P, ‖c‖ ≤ 1) ∧
    (P.card : ℝ) ≤ q v ^ j ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ 1 → ∃ c ∈ P, ‖x - c‖ ≤ ‖ϖ.val‖ ^ j := by
  have hpn : ‖ϖ.val‖ = (q v)⁻¹ := norm_unif hB v hq ϖ hϖ
  have hp0 : 0 < ‖ϖ.val‖ := by rw [hpn]; positivity
  have hp1 : ‖ϖ.val‖ ≤ 1 := by rw [hpn]; exact inv_le_one_of_one_le₀ hq.le
  induction j with
  | zero => exact ⟨{0}, by simp, by simp, fun x hx => ⟨0, by simp, by simpa using hx⟩⟩
  | succ j ih =>
    obtain ⟨P, hP1, hPc, hP⟩ := ih
    obtain ⟨P1, hQ1, hQc, hQ⟩ := res_net hB v ϖ hϖ
    refine ⟨(P1 ×ˢ P).image fun rc => rc.1 + ϖ.val * rc.2, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨⟨r, c'⟩, hrc, rfl⟩ := Finset.mem_image.1 hc
      rw [Finset.mem_product] at hrc
      refine ((hB.nrm v _).2.2 _).2.trans (max_le (hQ1 r hrc.1) ?_)
      rw [norm_mul]; exact mul_le_one₀ hp1 (norm_nonneg _) (hP1 c' hrc.2)
    · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
      rw [Finset.card_product, Nat.cast_mul, pow_succ']
      exact mul_le_mul hQc hPc (by positivity) (by positivity)
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := hQ x hx
      have hϖ0 : ϖ.val ≠ 0 := ϖ.ne_zero
      set y := ϖ.val⁻¹ * (x - r)
      have hy : ‖y‖ ≤ 1 := by
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ hp0, mul_one]; exact hxr
      obtain ⟨c, hc, hyc⟩ := hP y hy
      refine ⟨r + ϖ.val * c, Finset.mem_image.2 ⟨(r, c), Finset.mem_product.2 ⟨hr, hc⟩, rfl⟩, ?_⟩
      have e : x - (r + ϖ.val * c) = ϖ.val * (y - c) := by
        simp only [y, mul_sub, ← mul_assoc, mul_inv_cancel₀ hϖ0, one_mul]; ring
      rw [e, norm_mul, pow_succ, mul_comm (‖ϖ.val‖ ^ j)]
      exact mul_le_mul_of_nonneg_left hyc (norm_nonneg _)

theorem sc_net (hq : 1 < q v) (m : v.adicCompletion k) (hm0 : m ≠ 0) (hm1 : ‖m‖ ≤ 1) :
    ∃ P : Finset (v.adicCompletion k), (∀ c ∈ P, ‖c‖ ≤ 1) ∧
    (P.card : ℝ) * ‖m‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ 1 → ∃ c ∈ P, ‖x - c‖ ≤ ‖m‖ := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  have hpn : ‖ϖ.val‖ = (q v)⁻¹ := norm_unif hB v hq ϖ hϖ
  have hv0 : Valued.v m ≠ 0 := by simpa using hm0
  set j : ℤ := -WithZero.log (Valued.v m)
  have hmj : ‖m‖ = q v ^ (-j) := ((hB.nrm v m).2.1 j).1 (by simp [j, WithZero.exp_log hv0])
  have hj : 0 ≤ j := by
    by_contra h
    have : 1 < q v ^ (-j) := one_lt_zpow₀ hq (by omega)
    linarith
  obtain ⟨J, hJ⟩ := Int.eq_ofNat_of_zero_le hj
  have hm : ‖m‖ = ‖ϖ.val‖ ^ J := by rw [hmj, hJ, hpn, inv_pow, _root_.zpow_neg, zpow_natCast]
  obtain ⟨P, hP1, hPc, hP⟩ := pow_net hB v hq ϖ hϖ J
  refine ⟨P, hP1, ?_, fun x hx => by rw [hm]; exact hP x hx⟩
  rw [hm, hpn, inv_pow]
  calc (P.card : ℝ) * (q v ^ J)⁻¹ ≤ q v ^ J * (q v ^ J)⁻¹ := mul_le_mul_of_nonneg_right hPc (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem sum_le {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) {C : ℝ} (hC0 : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.induction_on with
  | empty => simpa using hC0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hB.nrm v _).2.2 _).2.trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem mat_net {n : ℕ} (hC : AdelicGLComponentProperties k n) (hq : 1 < q v) (m : v.adicCompletion k) (hm0 : m ≠ 0) (hm1 : ‖m‖ ≤ 1) :
    ∃ R : Finset (GL (Fin n) (v.adicCompletion k)), (∀ r ∈ R, r ∈ KO v n) ∧ (R.card : ℝ) * ‖m‖ ^ (n * n) ≤ 1 ∧
    ∀ x ∈ KO v n, ∃ r ∈ R, r⁻¹ * x ∈ KO v n ∧ ∀ a b, ‖((r⁻¹ * x).val - 1) a b‖ ≤ ‖m‖ := by
  obtain ⟨P, hP1, hPc, hP⟩ := sc_net hB v hq m hm0 hm1
  let cl : v.adicCompletion k → v.adicCompletion k := fun x => if h : ‖x‖ ≤ 1 then (hP x h).choose else 0
  have hcl : ∀ x, ‖x‖ ≤ 1 → cl x ∈ P ∧ ‖x - cl x‖ ≤ ‖m‖ := fun x h => by
    simp only [cl, dif_pos h]; exact (hP x h).choose_spec
  let τ : GL (Fin n) (v.adicCompletion k) → Fin n → Fin n → v.adicCompletion k := fun x a b => cl (x.val a b)
  let T := Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n => P
  let ρ : (Fin n → Fin n → v.adicCompletion k) → GL (Fin n) (v.adicCompletion k) :=
    fun t => if h : ∃ x ∈ KO v n, τ x = t then h.choose else 1
  refine ⟨T.image ρ, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [ρ]
    split_ifs with h
    · exact h.choose_spec.1
    · exact one_mem _
  · have hT : (T.card : ℝ) = ((P.card : ℝ) ^ n) ^ n := by
      simp [T, Fintype.card_piFinset, Finset.prod_const]
    have hm0' : 0 ≤ ‖m‖ := norm_nonneg _
    calc ((T.image ρ).card : ℝ) * ‖m‖ ^ (n * n) ≤ T.card * ‖m‖ ^ (n * n) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 Finset.card_image_le) (by positivity)
      _ = ((P.card : ℝ) * ‖m‖) ^ (n * n) := by rw [hT, mul_pow, pow_mul, pow_mul]
      _ ≤ 1 := pow_le_one₀ (by positivity) hPc
  · intro x hx
    have hxe : ∀ a b, ‖x.val a b‖ ≤ 1 := fun a b => ((hC.ko v x).1 hx a b).1
    have ht : τ x ∈ T := Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => (hcl _ (hxe a b)).1
    have hex : ∃ x' ∈ KO v n, τ x' = τ x := ⟨x, hx, rfl⟩
    refine ⟨ρ (τ x), Finset.mem_image_of_mem _ ht, ?_⟩
    have hρ : ρ (τ x) = hex.choose := dif_pos hex
    obtain ⟨hr, hrτ⟩ := hex.choose_spec
    rw [hρ]
    set r := hex.choose
    have hre : ∀ a b, ‖(x.val - r.val) a b‖ ≤ ‖m‖ := fun a b => by
      have h1 := (hcl _ (hxe a b)).2
      have h2 := (hcl _ (((hC.ko v r).1 hr a b).1)).2
      have he : τ r a b = τ x a b := by rw [hrτ]
      simp only [τ] at he
      rw [Matrix.sub_apply, show x.val a b - r.val a b = (x.val a b - cl (x.val a b)) + (cl (r.val a b) - r.val a b) by
        rw [he]; ring]
      refine ((hB.nrm v _).2.2 _).2.trans (max_le h1 ?_)
      rwa [norm_sub_rev]
    refine ⟨mul_mem (inv_mem hr) hx, fun a b => ?_⟩
    have e : (r⁻¹ * x).val - 1 = r⁻¹.val * (x.val - r.val) := by
      rw [Matrix.mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [e, Matrix.mul_apply]
    refine sum_le hB v _ _ (norm_nonneg _) fun c _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (((hC.ko v r).1 hr a c).2)).trans (hre c b)

end GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
