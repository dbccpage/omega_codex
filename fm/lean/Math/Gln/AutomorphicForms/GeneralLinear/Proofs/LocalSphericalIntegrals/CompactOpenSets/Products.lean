import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.CompactOpenSets.Bounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
variable (hq : 1 < q v) {θ r r' : ℤ} {g g' : SpinorGL (kv v) n}
include hq

theorem compactOpenSet_one : Kv θ 0 (1 : SpinorGL (kv v) n) := ⟨bd_one hq, by simpa using bd_one hq⟩
theorem compactOpenSet_mul (h : Kv θ r g) (h' : Kv θ r' g') : Kv θ (r + r') (g * g') :=
  ⟨bd_mul hq h.1 h'.1, by
    rw [_root_.mul_inv_rev, Units.val_mul]
    have := bd_mul hq h'.2 h.2
    rwa [show -r' + -r = -(r + r') by ring] at this⟩
omit hq in
theorem compactOpenSet_inv (h : Kv θ r g) : Kv θ (-r) g⁻¹ := ⟨h.2, by rw [inv_inv, neg_neg]; exact h.1⟩
theorem one_bd {s : ℤ} (h : bd θ s (1 : SpinorMatrix (kv v) n)) : s ≤ 0 := by
  have := h ∅ ∅
  rw [Matrix.one_apply_eq, norm_one, one_pow, ← zpow_zero (q v)] at this
  have := qle hq this
  simp at this; omega
theorem compactOpenSet_degree_unique (h : Kv θ r g) (h' : Kv θ r' g) : r = r' := by
  have a := bd_mul hq h.1 h'.2
  have b := bd_mul hq h'.1 h.2
  rw [Units.mul_inv] at a b
  have := one_bd hq a
  have := one_bd hq b
  omega

section dia
variable (hod : ∀ c : (kv v)ˣ, ‖c.val‖ = q v ^ (-od c.val)) (hM : LeviEmbeddingProperties (kv v) n)
include hod
theorem nsq (z : (kv v)ˣ) : ‖z.val‖ ^ 2 = q v ^ (-(2 * od z.val)) := by
  rw [hod z, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring
theorem norm_inv_sq_eq_zpow_two_mul_ord (z : (kv v)ˣ) : ‖(z⁻¹).val‖ ^ 2 = q v ^ (2 * od z.val) := by
  rw [Units.val_inv_eq_inv_val, norm_inv, inv_pow, nsq hq hod z, ← _root_.zpow_neg, neg_neg]
include hM
omit hq hod in
theorem scalar_inv_spinor (z : (kv v)ˣ) : (blockScalarDiagonal (2 ^ n) z : SpinorGL (kv v) n)⁻¹ = blockScalarDiagonal (2 ^ n) z⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← ((hM.mem false 1 z).2.2.2.2 z⁻¹), mul_inv_cancel]
  exact Units.ext (by rw [(hM.mem false 1 1).2.2.1]; simp)
theorem Kv_two_mul_od_dia (z : (kv v)ˣ) : Kv θ (2 * od z.val) (blockScalarDiagonal (2 ^ n) z : SpinorGL (kv v) n) := by
  constructor
  · rw [(hM.mem false 1 z).2.2.1]
    simpa using bd_smul hq z.val (2 * od z.val) (nsq hq hod z).le (bd_one hq (θ := θ))
  · rw [scalar_inv_spinor hM, (hM.mem false 1 z⁻¹).2.2.1]
    simpa using bd_smul hq (z⁻¹).val (-(2 * od z.val)) (by rw [neg_neg]; exact (norm_inv_sq_eq_zpow_two_mul_ord hq hod z).le) (bd_one hq (θ := θ))
end dia

theorem bd_zero_lv_of_norm_le_one (hM : LeviEmbeddingProperties (kv v) n) (h : GL (Fin n) (kv v)) (hh : ∀ i j, ‖h.val i j‖ ≤ 1) : bd θ 0 (lv h).val := by
  have h0 : ∀ I : Finset (Fin n), bd 0 0 (pr (fun i => lc (fM (kv v)) (h.val i)) I) := fun I => by
    refine bd_list hq _ fun A hA => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hA
    refine bd_sum hq _ _ fun j _ => ?_
    simpa using bd_smul hq (h.val i j) 0 (by rw [neg_zero, zpow_zero]; exact pow_le_one₀ (norm_nonneg _) (hh i j)) (bd_f hq (θ := 0) j)
  intro I J
  by_cases hc : I.card = J.card
  · have := h0 I ∅ J
    rw [hM.val]
    simp only [cliffordProductRowMatrix, of_apply, Equiv.symm_apply_apply]
    simpa [hc] using this
  · rw [hM.deg h I J hc]; simpa using (qp hq _).le

theorem Kv_zero_lv_of_mem_KO (hC : AdelicGLComponentProperties k n) (hM : LeviEmbeddingProperties (kv v) n) (h : GL (Fin n) (kv v)) (hh : h ∈ KO v n) : Kv θ 0 (lv h) := by
  have e : (lv h)⁻¹ = lv h⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← hM.mul.2, mul_inv_cancel, hM.mul.1]
  have hk := (hC.ko v h).1 hh
  exact ⟨bd_zero_lv_of_norm_le_one hq hM h fun i j => (hk i j).1, by rw [e, neg_zero]; exact bd_zero_lv_of_norm_le_one hq hM h⁻¹ fun i j => (hk i j).2⟩

section uni
variable {d : Bool}
theorem fac_bd (σ : ℤ) (γ : Fin n → SpinorMatrix (kv v) n) (hγ : ∀ i, bd θ (-σ) (γ i)) (h2 : ∀ i, γ i * γ i = 0) (x : RadicalRoot d n → kv v)
    (hx : ∀ α, ‖x α‖ ^ 2 ≤ q v ^ (-σ * ({α.1.1, α.1.2} : Finset _).card)) :
    bd θ 0 (lc γ (sh x)) ∧ bd θ 0 (Finset.univ.toList.map fun α : RadicalRoot d n => 1 + x α • (γ α.1.1 * γ α.1.2)).prod := by
  constructor
  · refine bd_sum hq _ _ fun i _ => ?_
    have : ‖sh x i‖ ^ 2 ≤ q v ^ (-σ) := by
      unfold sh; split_ifs with hd
      · simpa using hx ⟨(i, i), .inr ⟨rfl, hd⟩⟩
      · simpa using (qp hq _).le
    simpa using bd_smul hq _ σ this (hγ i)
  · refine bd_list hq _ fun A hA => ?_
    obtain ⟨α, -, rfl⟩ := List.mem_map.1 hA
    refine bd_add hq (bd_one hq) ?_
    by_cases e : α.1.1 = α.1.2
    · rw [e, h2, smul_zero]; exact bd_zero hq
    · have h3 := hx α
      rw [Finset.card_pair e] at h3
      have := bd_smul hq (x α) (2 * σ) (by convert h3 using 2; push_cast; ring) (bd_mul hq (hγ α.1.1) (hγ α.1.2))
      rwa [show -σ + -σ + 2 * σ = 0 by ring] at this

variable (hR : Rel (kv v) n) (hN : UnipotentElementProperties (kv v) n d)
include hR hN
theorem nn_bd (x : RadicalRoot d n → kv v) (hx : ∀ α, ‖x α‖ ^ 2 ≤ q v ^ (-θ * ({α.1.1, α.1.2} : Finset _).card)) : bd θ 0 (nn x).val := by
  obtain ⟨a, b⟩ := fac_bd hq θ (eM (kv v)) (fun i => bd_e hq i) (fun i => (hR.ee i i).2) x hx
  rw [(hN.val x).1, nM]
  simpa using bd_mul hq (bd_add hq (bd_one hq) (by simpa using bd_mul hq a (bd_p hq))) b
theorem bd_zero_nb_of_norm_sq_le (x : RadicalRoot d n → kv v) (hx : ∀ α, ‖x α‖ ^ 2 ≤ q v ^ (θ * ({α.1.1, α.1.2} : Finset _).card)) : bd θ 0 (nb x).val := by
  obtain ⟨a, b⟩ := fac_bd hq (-θ) (fM (kv v)) (fun i => by rw [neg_neg]; exact bd_f hq i) (fun i => (hR.ff i i).2) x
    (by simpa using hx)
  rw [(hN.nb x).1]
  simpa using bd_mul hq (bd_sub hq (bd_one hq) (by simpa using bd_mul hq a (bd_p hq))) b
theorem compactOpenSet_unipotent (x : RadicalRoot d n → kv v) (hx : ∀ α, ‖x α‖ ^ 2 ≤ q v ^ (-θ * ({α.1.1, α.1.2} : Finset _).card)) : Kv θ 0 (nn x) :=
  ⟨nn_bd hq hR hN x hx, by rw [(hN.val x).2, neg_zero]; exact nn_bd hq hR hN (-x) (by simpa using hx)⟩
theorem compactOpenSet_oppositeUnipotent (x : RadicalRoot d n → kv v) (hx : ∀ α, ‖x α‖ ^ 2 ≤ q v ^ (θ * ({α.1.1, α.1.2} : Finset _).card)) : Kv θ 0 (nb x) := by
  have e : (nb x)⁻¹ = nb (-x) := by unfold nb; rw [← (hN.val x).2]; group
  exact ⟨bd_zero_nb_of_norm_sq_le hq hR hN x hx, by rw [e, neg_zero]; exact bd_zero_nb_of_norm_sq_le hq hR hN (-x) (by simpa using hx)⟩
end uni

end GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
