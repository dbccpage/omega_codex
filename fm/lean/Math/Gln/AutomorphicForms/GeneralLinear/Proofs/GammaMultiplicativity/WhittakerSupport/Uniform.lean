import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdentityCharacterSums
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.ConeInvariance

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.TorusLaurentExpansion

namespace GeneralLinearForms.Proofs₂.WhittakerSupportUniform

theorem norm_finsetSum_le_of_le (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (((hbas k).nrm v (f a)).2.2 _).2 (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem one_norm {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := by
  by_cases h : a = b
  · subst h; rw [Matrix.one_apply_eq, norm_one]
  · rw [Matrix.one_apply_ne h, norm_zero]; exact zero_le_one

theorem tri (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hX : ∀ i j, ‖X i j‖ ≤ x) (hY : ∀ i j, ‖Y i j‖ ≤ y) (i j : Fin n) : ‖(A * X * Y) i j‖ ≤ a * x * y := by
  rw [Matrix.mul_apply]
  apply norm_finsetSum_le_of_le hbas v _ _ _ (by positivity)
  intro c _
  rw [norm_mul]
  apply mul_le_mul _ (hY c j) (norm_nonneg _) (by positivity)
  rw [Matrix.mul_apply]
  apply norm_finsetSum_le_of_le hbas v _ _ _ (by positivity)
  intro d _
  rw [norm_mul]
  exact mul_le_mul (hA i d) (hX d c) (norm_nonneg _) ha

section el
variable {R : Type} [CommRing R] {n : ℕ}

def el (i j : Fin n) (h : i ≠ j) (x : R) : GL (Fin n) R :=
  ⟨transvection i j x, transvection i j (-x), by rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same i j h, neg_add_cancel, transvection_zero]⟩

theorem elementary_val₂ (i j : Fin n) (h : i ≠ j) (x : R) (a b : Fin n) : (el i j h x).val a b = (1 : Matrix (Fin n) (Fin n) R) a b + if i = a ∧ j = b then x else 0 := by
  show (transvection i j x) a b = _
  simp [transvection, Matrix.single_apply]

theorem elementary_unipotent (i j : Fin n) (h : i < j) (x : R) : Uni (el i j h.ne x) := by
  intro a b hab
  rw [elementary_val₂, if_neg (by rintro ⟨rfl, rfl⟩; exact absurd hab (not_le.mpr h)), add_zero, Matrix.one_apply]

theorem superdiagonal_conj_elementary (t : Fin n → Rˣ) (i j : Fin n) (h : i.val + 1 = j.val) (hij : i ≠ j) (x : R) : sup 0 (dg t * el i j hij x * (dg t)⁻¹) = t i * x * ((t j)⁻¹ : Rˣ) := by
  unfold sup
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [if_pos ⟨Nat.zero_le _, h⟩, diagonal_conj_apply₄, elementary_val₂, if_pos ⟨rfl, rfl⟩, Matrix.one_apply_ne hij, zero_add]
  · intro b _ hb
    rw [if_neg]; rintro ⟨-, e⟩; exact hb (Fin.ext (by omega))
  · intro hh; exact absurd (Finset.mem_univ j) hh
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with e
    · have hab : a ≠ b := fun e' => by rw [e'] at e; omega
      rw [diagonal_conj_apply₄, elementary_val₂, if_neg (by rintro ⟨e1, -⟩; exact ha e1.symm), Matrix.one_apply_ne hab]; simp
    · rfl
  · intro hh; exact absurd (Finset.mem_univ i) hh
end el

theorem wsU (hcmp : AdelicAnalysis.St_cmp) (hbas : AdelicAnalysis.St_bas) (hdif : AdelicAnalysis.St_dif) {k : Type} [Field k] [NumberField k] (u : Pl k) (n : ℕ) (c : k) (ϖ : (u.adicCompletion k)ˣ) (t : u.adicCompletion k)
    (hc : c ≠ 0) (hϖ : Unif u ϖ) (ht : t ≠ 0) : ∃ C : ℤ, ∀ w, IsLocalWhittakerType u c w → IsCongruenceRightInvariant u t w →
    ∀ (l : Fin n → ℤ), ∀ κ ∈ KO u n, w (dg (fun j => ϖ ^ l j) * κ) ≠ 0 → ∀ i j : Fin n, i.val + 1 = j.val → -C ≤ l i - l j := by
  have B := hbas k
  have hq := q_gt u
  have hq0 : (0 : ℝ) < q u := by linarith
  have hko := (hcmp k n).ko u
  have hmul : ∀ (a : Ad k) (x : u.adicCompletion k), a * ev u x = ev u (pv u a * x) := by
    intro a x
    apply B.ext
    · rw [map_mul, (B.ev u x).1, (B.ev u _).1, mul_zero]
    · intro w
      by_cases hw : w = u
      · subst hw; rw [map_mul, (B.ev w x).2.1, (B.ev w _).2.1]
      · rw [map_mul, (B.ev u x).2.2 w hw, (B.ev u _).2.2 w hw, mul_zero]
  obtain ⟨D, hD⟩ := hdif k
  have hDv : pv u D.val ≠ 0 := (D.isUnit.map (pv u)).ne_zero
  have hcv : pv u (algebraMap k (Ad k) c) ≠ 0 := by
    rw [(B.alg c).2.1 u]; exact (map_ne_zero _).mpr hc
  obtain ⟨τ, hτ0, hτ1, hτt⟩ : ∃ τ : u.adicCompletion k, τ ≠ 0 ∧ ‖τ‖ ≤ 1 ∧ ‖τ‖ ≤ ‖t‖ := by
    by_cases h : ‖t‖ ≤ 1
    · exact ⟨t, ht, h, le_rfl⟩
    · exact ⟨1, one_ne_zero, by simp, by simpa using (not_le.mp h).le⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖pv u D.val‖ / (‖pv u (algebraMap k (Ad k) c)‖ * ‖τ‖)) hq
  refine ⟨N, fun w hW hS l κ hκ hne i j hij => ?_⟩
  have hlt : i < j := Fin.lt_def.mpr (by omega)
  have key : ∀ z : u.adicCompletion k, ‖z‖ ≤ 1 → psi (algebraMap k _ c * ev u ((ϖ ^ l i : (u.adicCompletion k)ˣ) * (τ * z) * ((ϖ ^ l j)⁻¹ : (u.adicCompletion k)ˣ))) = 1 := by
    intro z hz
    have hx : ‖τ * z‖ ≤ ‖τ‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hz
    have bd : ∀ (s : u.adicCompletion k), ‖s‖ ≤ ‖τ‖ → ∀ a b, ‖((κ⁻¹ * el i j hlt.ne s * κ).val - 1) a b‖ ≤ ‖τ‖ := by
      intro s hs a b
      have e1 : (κ⁻¹ * el i j hlt.ne s * κ).val - 1 = (κ⁻¹).val * ((el i j hlt.ne s).val - 1) * κ.val := by
        have : (κ⁻¹).val * κ.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, this]
      rw [e1]
      have := tri hbas u (κ⁻¹).val ((el i j hlt.ne s).val - 1) κ.val 1 ‖τ‖ 1 zero_le_one (norm_nonneg _) zero_le_one (fun a b => ((hko κ).mp hκ a b).2)
        (fun a b => by
          rw [Matrix.sub_apply, elementary_val₂, add_sub_cancel_left]
          split_ifs
          · exact hs
          · simp) (fun a b => ((hko κ).mp hκ a b).1) a b
      simpa using this
    have le1 : ∀ (Z : Matrix (Fin n) (Fin n) (u.adicCompletion k)), (∀ a b, ‖(Z - 1) a b‖ ≤ ‖τ‖) → ∀ a b, ‖Z a b‖ ≤ 1 := by
      intro Z hZ a b
      have : Z a b = (Z - 1) a b + (1 : Matrix (Fin n) (Fin n) (u.adicCompletion k)) a b := by simp
      rw [this]
      exact le_trans ((B.nrm u _).2.2 _).2 (max_le (le_trans (hZ a b) hτ1) (one_norm u a b))
    have hinv : (κ⁻¹ * el i j hlt.ne (τ * z) * κ)⁻¹ = κ⁻¹ * el i j hlt.ne (-(τ * z)) * κ := by
      have : (el i j hlt.ne (τ * z))⁻¹ = el i j hlt.ne (-(τ * z)) := by
        apply Units.ext; rfl
      rw [← this]; group
    have hK : κ⁻¹ * el i j hlt.ne (τ * z) * κ ∈ KO u n := (hko _).mpr fun a b =>
      ⟨le1 _ (bd _ hx) a b, by
        show ‖((κ⁻¹ * el i j hlt.ne (τ * z) * κ)⁻¹).val a b‖ ≤ 1
        rw [hinv]; exact le1 _ (bd _ (by rw [norm_neg]; exact hx)) a b⟩
    have h1 := hS _ hK (fun a b => le_trans (bd _ hx a b) hτt) (dg (fun j => ϖ ^ l j) * κ)
    have e2 : dg (fun j => ϖ ^ l j) * κ * (κ⁻¹ * el i j hlt.ne (τ * z) * κ) = (dg (fun j => ϖ ^ l j) * el i j hlt.ne (τ * z) * (dg (fun j => ϖ ^ l j))⁻¹) * (dg (fun j => ϖ ^ l j) * κ) := by group
    rw [e2, hW _ _ (unipotent_diagonal_conj₂ _ (elementary_unipotent i j hlt _)), superdiagonal_conj_elementary _ i j hij hlt.ne] at h1
    exact mul_right_cancel₀ hne (by rw [h1, one_mul])
  have h2 : ‖pv u (algebraMap k (Ad k) c) * ((ϖ ^ l i : (u.adicCompletion k)ˣ) * τ * ((ϖ ^ l j)⁻¹ : (u.adicCompletion k)ˣ)) / pv u D.val‖ ≤ 1 := by
    apply (hD.2.2 u _).mp
    intro z hz
    have := key z hz
    rw [hmul] at this
    rw [hmul, ← this]; congr 2; field_simp
  have hn : ‖ϖ.val‖ = (q u)⁻¹ := nrm_unif hbas u hϖ
  rw [norm_div, norm_mul, norm_mul, norm_mul, div_le_one (norm_pos_iff.mpr hDv)] at h2
  have e3 : ‖((ϖ ^ l i : (u.adicCompletion k)ˣ) : u.adicCompletion k)‖ * ‖(((ϖ ^ l j)⁻¹ : (u.adicCompletion k)ˣ) : u.adicCompletion k)‖ = (q u) ^ (-(l i - l j)) := by
    rw [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, norm_inv, norm_zpow, norm_zpow, hn, _root_.inv_zpow', _root_.inv_zpow', ← _root_.zpow_neg, ← zpow_add₀ hq0.ne']
    congr 1; ring
  have hcp : 0 < ‖pv u (algebraMap k (Ad k) c)‖ * ‖τ‖ := mul_pos (norm_pos_iff.mpr hcv) (norm_pos_iff.mpr hτ0)
  have h3 : (q u) ^ (-(l i - l j)) ≤ ‖pv u D.val‖ / (‖pv u (algebraMap k (Ad k) c)‖ * ‖τ‖) := by
    rw [le_div_iff₀ hcp, ← e3]
    calc _ = ‖pv u (algebraMap k (Ad k) c)‖ * (‖((ϖ ^ l i : (u.adicCompletion k)ˣ) : u.adicCompletion k)‖ * ‖τ‖ * ‖(((ϖ ^ l j)⁻¹ : (u.adicCompletion k)ˣ) : u.adicCompletion k)‖) := by ring
      _ ≤ _ := h2
  have h4 : (q u) ^ (-(l i - l j)) < (q u) ^ (N : ℤ) := by
    rw [zpow_natCast]; exact lt_of_le_of_lt h3 hN
  have := (zpow_lt_zpow_iff_right₀ hq).mp h4
  omega

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ReductionTheory.St_mat → UniformWhittakerSupportBound := by
  intro hcmp hbas _ hdif _ k _ _ u n c ϖ t hc hϖ ht
  exact wsU hcmp hbas hdif u n c ϖ t hc hϖ ht

end GeneralLinearForms.Proofs₂.WhittakerSupportUniform
