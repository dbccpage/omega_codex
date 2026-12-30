import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IsobaricShifts.ShiftedMembers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.UnitaryTensorNoShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

lemma prod_smul (z : ℂ) (b : Multiset ℂ) : (b.map fun w => z * w).prod = z ^ b.card * b.prod := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons w b ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]; ring

lemma prod_ten_eq_pow_mul_pow (a b : Multiset ℂ) : (ten a b).prod = a.prod ^ b.card * b.prod ^ a.card := by
  induction a using Multiset.induction_on with
  | empty => simp [ten]
  | cons z a ih =>
    simp only [ten, Multiset.cons_bind, Multiset.prod_add] at ih ⊢
    rw [ih, prod_smul, Multiset.prod_cons, Multiset.card_cons]
    ring

lemma ps_le (b : Multiset ℂ) (hb : ∀ z ∈ b, ‖z‖ = 1) (j : ℕ) : ‖(b.map (· ^ j)).sum‖ ≤ b.card := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons w b ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := hb w (Multiset.mem_cons_self _ _)
    have h2 := ih fun z hz => hb z (Multiset.mem_cons_of_mem hz)
    calc _ ≤ ‖w ^ j‖ + ‖(b.map (· ^ j)).sum‖ := norm_add_le _ _
      _ ≤ 1 + b.card := by rw [norm_pow, h1, one_pow]; linarith
      _ = _ := by push_cast; ring

lemma Sq_ten_of_norm_eq_one (hps : EulerProductPoles.PowerSumTensorRules) {S : Finset (Pl k)} {a b e : Sys k} (n : ℕ) (he : ∀ v ∉ S, e v = ten (a v) (b v))
    (hb : ∀ v ∉ S, (b v).card = n ∧ ∀ z ∈ b v, ‖z‖ = 1) (ha : RankinSelbergSquareSummable S a) : RankinSelbergSquareSummable S e := by
  intro s hs
  have hQn : ∀ p : PlaceExponentPair k, 0 ≤ Qp p ^ (-s) := fun p => Real.rpow_nonneg (by unfold Qp; exact pow_nonneg (Nat.cast_nonneg _) _) _
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (hQn p)) (fun p => ?_) ((ha s hs).mul_left ((n : ℝ) ^ 2))
  have hQ := hQn p
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hQ
  unfold lw
  split_ifs with h
  · simp
  · have hpe : ps 1 e p = ps 1 a p * ps 1 b p := by unfold ps; rw [he _ h]; exact hps.powerSumTensor _ _ _
    have hb' : ‖ps 1 b p‖ ≤ n := by unfold ps; rw [← (hb _ h).1]; exact ps_le _ (hb _ h).2 _
    have h0 : 0 ≤ ‖ps 1 b p‖ := norm_nonneg _
    have hbb : ‖ps 1 b p‖ * ‖ps 1 b p‖ ≤ n * n := mul_le_mul hb' hb' h0 (Nat.cast_nonneg n)
    simp only [hpe, map_mul, norm_mul, Complex.norm_conj]
    have hA : 0 ≤ ‖ps 1 a p‖ * ‖ps 1 a p‖ * ‖((Real.log (q p.1) : ℝ) : ℂ)‖ := by positivity
    calc _ = (‖ps 1 b p‖ * ‖ps 1 b p‖) * (‖ps 1 a p‖ * ‖ps 1 a p‖ * ‖((Real.log (q p.1) : ℝ) : ℂ)‖) := by ring
      _ ≤ (n * n) * (‖ps 1 a p‖ * ‖ps 1 a p‖ * ‖((Real.log (q p.1) : ℝ) : ℂ)‖) := mul_le_mul_of_nonneg_right hbb hA
      _ = _ := by ring

lemma shift0 (hapi : RankinSelbergIntegrals.SatakeTheoryBasicProperties) (hps : EulerProductPoles.St_ps) (hsq : St_sq) (hns : CuspidalSumHasNoShift) {S : Finset (Pl k)} {c d : Form k}
    {a b : Sys k} (ha : Par c S a) (hb : Par d S b) (hu : ∀ v ∉ S, ∀ z ∈ b v, ‖z‖ = 1) (Y : RealIsobaricSum k)
    (hY : ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (ten (a v) (b v))) : ∀ p ∈ xs Y, p.1 = 0 := by
  let B : Pl k → Fin Y.r → Multiset ℂ := fun v => if h : v ∉ S then Classical.choose (hY v h) else fun _ => 0
  have hB : ∀ v (h : v ∉ S), (∀ i, Sat v (Y.f i).φ (B v i)) ∧
      ten (a v) (b v) = ∑ i, (B v i).map fun z : ℂ => z * ((q v ^ (-Y.x i) : ℝ) : ℂ) := by
    intro v h
    simp only [B, dif_pos h]
    exact Classical.choose_spec (hY v h)
  let m : Multiset (ℝ × Sys k) := (Finset.univ : Finset (Fin Y.r)).val.map fun i => (-Y.x i, fun v => B v i)
  have hev : ∀ v ∉ S, IsobaricUniqueness.ev m v = ten (a v) (b v) := by
    intro v h
    rw [(hB v h).2, ← bind_univ]
    simp only [IsobaricUniqueness.ev, m, Multiset.bind_map]
  have hcu : ∀ x ∈ m, satakeSystemTheory.Cusp S x.2 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact show ∃ f, Par f S fun v => B v i from ⟨Y.f i, fun v h => (hB v h).1 i⟩
  have hca : satakeSystemTheory.Cusp S a := show ∃ f, Par f S a from ⟨c, ha⟩
  have hcb : satakeSystemTheory.Cusp S b := show ∃ f, Par f S b from ⟨d, hb⟩
  have hsq' : RankinSelbergSquareSummable S (IsobaricUniqueness.ev m) := Sq_ten_of_norm_eq_one hps d.n hev (fun v h => ⟨(hb v h).1, hu v h⟩) (hsq k S a hca)
  have hnrm : ∀ v ∉ S, ‖(IsobaricUniqueness.ev m v).prod‖ = 1 := by
    intro v h
    rw [hev v h, prod_ten_eq_pow_mul_pow, norm_mul, norm_pow, norm_pow, ((hapi k).nrm S a hca v h).1, ((hapi k).nrm S b hcb v h).1]
    simp
  have h0 := hns k S m hcu hsq' hnrm
  intro p hp
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
  exact h0 _ (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _, rfl⟩)

end GeneralLinearForms.GodementJacquet.UnitaryTensorNoShift
