import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Recurrence.BernsteinBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.SphericalUniqueness.PermutationMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.ZonalFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.ConeInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {t : v.adicCompletion k}

theorem n_one (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem kl_of (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (ht : ‖t‖ < 1) {z : GL (Fin n) (v.adicCompletion k)} (h : ∀ a b, ‖(z.val - 1) a b‖ ≤ ‖t‖) : z ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine ⟨(C.ko v z).2 fun a b => ⟨?_, ?_⟩, h⟩
  · have : z.val a b = (z.val - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
    rw [this]; exact norm_add_le_of_le_adicCompletion Bs _ _ ((h a b).trans ht.le) (n_one a b)
  · obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ (fun p : Fin n × Fin n => ‖z.inv p.1 p.2‖) ⟨(a, b), Finset.mem_univ _⟩
    refine (hp (a, b) (Finset.mem_univ _)).trans (not_lt.1 fun h1 => ?_)
    have e : z.inv = 1 + z.inv * (-(z.val - 1)) := by rw [mul_neg, mul_sub, z.inv_val, mul_one]; abel
    have : ‖z.inv p.1 p.2‖ ≤ max 1 (‖z.inv p.1 p.2‖ * ‖t‖) := by
      conv_lhs => rw [e, Matrix.add_apply, Matrix.mul_apply]
      refine norm_add_le_of_le_adicCompletion Bs _ _ ((n_one _ _).trans (le_max_left _ _)) (norm_sum_le_ultrametric Bs _ _ (by positivity) fun c _ => le_trans ?_ (le_max_right _ _))
      rw [norm_mul, Matrix.neg_apply, norm_neg]
      exact mul_le_mul (hp (p.1, c) (Finset.mem_univ _)) (h _ _) (norm_nonneg _) (norm_nonneg _)
    rcases le_max_iff.1 this with h2 | h2
    · linarith
    · nlinarith

theorem diagonal_conj_mem_Kl (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (ht : ‖t‖ < 1) {z : GL (Fin n) (v.adicCompletion k)} (h : z ∈ PrincipalCongruenceSubgroup₉ v n t) (s : Fin n → (v.adicCompletion k)ˣ)
    (hs : ∀ a b, ‖(s a).val‖ ≤ ‖(s b).val‖ ∨ z.val a b = 0) : dg s * z * (dg s)⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine kl_of Bs C ht fun a b => ?_
  have hb : 0 < ‖(s b).val‖ := norm_pos_iff.2 (s b).ne_zero
  rw [Matrix.sub_apply, diagonal_conj_apply₄]
  by_cases hab : a = b
  · subst hab
    rw [mul_right_comm, Units.mul_inv, one_mul]; exact h.2 a a
  · have := h.2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero] at this
    rw [Matrix.one_apply_ne hab, sub_zero]
    rcases hs a b with h1 | h1
    · rw [norm_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hb, mul_comm ‖t‖]
      exact mul_le_mul h1 this (norm_nonneg _) hb.le
    · simp [h1]

theorem iwahori_factorisation_congruence₃ (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : St_mat) (hg : IwahoriForms.St_g1) (ht : ‖t‖ < 1) {κ : GL (Fin n) (v.adicCompletion k)} (h : κ ∈ PrincipalCongruenceSubgroup₉ v n t) :
    ∃ y ∈ PrincipalCongruenceSubgroup₉ v n t, ∃ l ∈ PrincipalCongruenceSubgroup₉ v n t, Uni y ∧ (∀ a b, a < b → l.val a b = 0) ∧ κ = y * l := by
  obtain ⟨y, d, l, -, hy, -, hl, hl1, hl2, e⟩ := hg k v n t κ ht h.1 fun a b hab => by
    have := h.2 a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at this
  have M := hm (v.adicCompletion k) n
  have u : Uni (transposeInverse₃ l)⁻¹ := (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 hl1))
  have u' : ∀ a b : Fin n, a ≤ b → l.val a b = if b = a then 1 else 0 := fun a b hab => u b a hab
  have lk : l ∈ KlS Bs C v t := ⟨hl, fun a b => by
    rw [Matrix.sub_apply]
    rcases lt_or_ge b a with hab | hab
    · rw [Matrix.one_apply_ne hab.ne', sub_zero]; exact hl2 a b hab
    · rw [u' a b hab, Matrix.one_apply, if_congr eq_comm rfl rfl, sub_self, norm_zero]; exact norm_nonneg _⟩
  have bk : y * dg d ∈ KlS Bs C v t := by
    have : y * dg d = κ * l⁻¹ := by rw [e]; group
    rw [this]; exact mul_mem h (inv_mem lk)
  have dv : (dg d : GL (Fin n) (v.adicCompletion k)).val = diagonal fun i => (d i).val := rfl
  have dk : dg d ∈ KlS Bs C v t := kl_of Bs C ht fun a b => by
    by_cases hab : a = b
    · subst hab
      have := bk.2 a a
      rw [Matrix.sub_apply, Units.val_mul, dv, mul_diagonal, hy a a le_rfl, if_pos rfl, one_mul] at this
      rwa [Matrix.sub_apply, dv, diagonal_apply_eq]
    · rw [Matrix.sub_apply, dv, diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]; simp
  refine ⟨y, ?_, dg d * l, mul_mem dk lk, hy, fun a b hab => ?_, by rw [e, mul_assoc]⟩
  · have : y = y * dg d * (dg d)⁻¹ := by group
    rw [this]; exact (KlS Bs C v t).mul_mem bk (inv_mem dk)
  · rw [Units.val_mul, dv, diagonal_mul, u' a b hab.le, if_neg hab.ne', mul_zero]

def IsDominantDiagonal₆ (a : GL (Fin n) (v.adicCompletion k)) : Prop := ∃ s : Fin n → (v.adicCompletion k)ˣ, a = dg s ∧ ∀ i j, i ≤ j → ‖(s i).val‖ ≤ ‖(s j).val‖

theorem diagonalUnit_inv₈ (s : Fin n → (v.adicCompletion k)ˣ) : (dg s : GL (Fin n) (v.adicCompletion k))⁻¹ = dg s⁻¹ := Units.ext rfl

theorem low (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (ht : ‖t‖ < 1) {l a : GL (Fin n) (v.adicCompletion k)} (h : l ∈ PrincipalCongruenceSubgroup₉ v n t) (hl : ∀ a b, a < b → l.val a b = 0) (ha : IsDominantDiagonal₆ a) :
    a⁻¹ * l * a ∈ PrincipalCongruenceSubgroup₉ v n t := by
  obtain ⟨s, rfl, hs⟩ := ha
  have := diagonal_conj_mem_Kl Bs C ht h s⁻¹ fun a b => (lt_or_ge a b).elim (fun h => Or.inr (hl a b h)) fun h => Or.inl (by
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 (s b).ne_zero) (hs b a h))
  rwa [← diagonalUnit_inv₈, inv_inv] at this

theorem dom (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : St_mat) (hg : IwahoriForms.St_g1) (ht : ‖t‖ < 1) {a a' : GL (Fin n) (v.adicCompletion k)} (ha : IsDominantDiagonal₆ a) (ha' : IsDominantDiagonal₆ a') :
    ∀ κ ∈ KlS Bs C v t, ∃ b ∈ KlS Bs C v t, ∃ b' ∈ KlS Bs C v t, a * κ * a' = b * (a * a') * b' := fun κ hκ => by
  obtain ⟨y, hy, l, hl, h1, h2, rfl⟩ := iwahori_factorisation_congruence₃ Bs C hm hg ht hκ
  refine ⟨a * y * a⁻¹, ?_, _, low Bs C ht hl h2 ha', by group⟩
  obtain ⟨s, rfl, hs⟩ := ha
  exact diagonal_conj_mem_Kl Bs C ht hy s fun a b => (le_or_gt a b).elim (fun h => Or.inl (hs a b h)) fun h => Or.inr (by rw [h1 a b h.le, if_neg h.ne'])

theorem IsDominantDiagonal₆.mul (hm : St_mat) {a a' : GL (Fin n) (v.adicCompletion k)} (ha : IsDominantDiagonal₆ a) (ha' : IsDominantDiagonal₆ a') : IsDominantDiagonal₆ (a * a') := by
  obtain ⟨s, rfl, hs⟩ := ha
  obtain ⟨s', rfl, hs'⟩ := ha'
  refine ⟨s * s', ((hm _ n).dg.1 s s').symm, fun i j h => ?_⟩
  simp only [Pi.mul_apply, Units.val_mul, norm_mul]
  exact mul_le_mul (hs i j h) (hs' i j h) (norm_nonneg _) (norm_nonneg _)

theorem dominant_dia_of_norm_le_one (hm : St_mat) (i : ℕ) {z : (v.adicCompletion k)ˣ} (hz : ‖z.val‖ ≤ 1 ∨ n ≤ i) : IsDominantDiagonal₆ (blockScalarDiagonal i z : GL (Fin n) _) := by
  refine ⟨_, (hm _ n).dg.2.2.1 i z, fun a b h => ?_⟩
  have := Fin.le_def.1 h
  have := b.2
  split_ifs
  · exact le_rfl
  · rcases hz with hz | hz
    · simpa using hz
    · omega
  · omega
  · exact le_rfl

theorem whittaker_congruenceSubgroup_mul_partialScalar (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : St_mat) (hg : IwahoriForms.St_g1) (ht : ‖t‖ < 1) {χ : v.adicCompletion k → ℂ} (h1 : ∀ x y, χ (x + y) = χ x * χ y) (h2 : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {w : GL (Fin n) (v.adicCompletion k) → ℂ} (hw : TyN χ w) (hl : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ g, w (g * κ) = w g) (i : ℕ) (s : Fin n → (v.adicCompletion k)ˣ)
    (hs : ∀ a b : Fin n, a.val + 1 = i → b.val = i → ‖(s a).val‖ ≤ ‖(s b).val‖) {z : (v.adicCompletion k)ˣ} (hz : ‖z.val‖ ≤ 1) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t) :
    w (dg s * (κ * blockScalarDiagonal i z)) = w (dg s * blockScalarDiagonal i z) := by
  obtain ⟨y, hy, l, hl', u, h3, rfl⟩ := iwahori_factorisation_congruence₃ Bs C hm hg ht hκ
  have e1 : dg s * (y * l * blockScalarDiagonal i z) = dg s * y * (dg s)⁻¹ * (dg s * blockScalarDiagonal i z) * ((blockScalarDiagonal i z)⁻¹ * l * blockScalarDiagonal i z) := by group
  rw [e1, hl _ (low Bs C ht hl' h3 (dominant_dia_of_norm_le_one hm i (Or.inl hz))), hw _ _ (unipotent_diagonal_conj₂ s u)]
  let Y : Matrix (Fin n) (Fin n) (v.adicCompletion k) := Matrix.of fun a b => if (a.val < i ↔ b.val < i) then y.val a b else 0
  have Yu : ∀ a b : Fin n, b ≤ a → Y a b = if a = b then 1 else 0 := fun a b h => by
    simp only [Y, Matrix.of_apply, u a b h]
    by_cases hab : a = b <;> simp [hab]
  have Yd : Y.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular fun a b h => (Yu a b (le_of_lt h)).trans (if_neg (ne_of_gt (show b < a from h)))]
    simp [Yu]
  let m : GL (Fin n) (v.adicCompletion k) := GeneralLinearGroup.mkOfDetNeZero Y Yd
  have mv : m.val = Y := rfl
  have mu : Uni m := Yu
  have mk : m ∈ PrincipalCongruenceSubgroup₉ v n t := kl_of Bs C ht fun a b => by
    have := hy.2 a b
    rw [Matrix.sub_apply] at this ⊢
    simp only [mv, Y, Matrix.of_apply]
    split_ifs with h
    · exact this
    · rw [Matrix.one_apply_ne (by rintro rfl; exact h Iff.rfl)]; simp
  have mc : blockScalarDiagonal i z * m = m * blockScalarDiagonal i z := Units.ext (by
    ext a b
    have dv : (blockScalarDiagonal i z : GL (Fin n) (v.adicCompletion k)).val = diagonal fun a => if a.val < i then z.val else 1 := rfl
    simp only [Units.val_mul, dv, diagonal_mul, mul_diagonal, mv, Y, Matrix.of_apply]
    by_cases ha : a.val < i <;> by_cases hb : b.val < i <;> simp [ha, hb, mul_comm])
  have e2 : w (dg s * blockScalarDiagonal i z) = χ (sup 0 (dg s * m * (dg s)⁻¹)) * w (dg s * blockScalarDiagonal i z) := by
    rw [← hw _ _ (unipotent_diagonal_conj₂ s mu), ← hl _ mk (dg s * blockScalarDiagonal i z), mul_assoc (dg s), mc]; congr 1; group
  have e3 : ‖sup 0 (dg s * y * (dg s)⁻¹) - sup 0 (dg s * m * (dg s)⁻¹)‖ ≤ 1 := by
    unfold sup
    rw [← Finset.sum_sub_distrib]
    refine norm_sum_le_ultrametric Bs _ _ zero_le_one fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine norm_sum_le_ultrametric Bs _ _ zero_le_one fun b _ => ?_
    split_ifs with h
    · simp only [diagonal_conj_apply₄, mv, Y, Matrix.of_apply]
      split_ifs with h'
      · simp
      · have hb : 0 < ‖(s b).val‖ := norm_pos_iff.2 (s b).ne_zero
        rw [mul_zero, zero_mul, sub_zero, norm_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ← div_eq_mul_inv, div_le_one hb]
        exact (mul_le_of_le_one_right (norm_nonneg _) ((C.ko v y).1 hy.1 a b).1).trans (hs a b (by omega) (by omega))
    · simp
  rw [← sub_add_cancel (sup 0 (dg s * y * (dg s)⁻¹)) (sup 0 (dg s * m * (dg s)⁻¹)), h1, h2 _ e3, one_mul, ← e2]

end GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
