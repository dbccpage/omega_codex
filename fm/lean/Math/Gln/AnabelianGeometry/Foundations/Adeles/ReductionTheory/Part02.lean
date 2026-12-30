import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part08
import Gln.AnabelianGeometry.Foundations.Adeles.ReductionTheory.Part03
import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.Iwasawa
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem valuation_diagonal_le_of_triangular {V : P ka K} {g b c : GL (Fin k) K} (hb : b⁻¹ * g ∈ Kx k V) (hc : c⁻¹ * g ∈ Kx k V)
    (tb : ∀ i j, j < i → b.val i j = 0) (tc : ∀ i j, j < i → c.val i j = 0) (i : Fin k) :
    V.1.valuation (c.val i i) ≤ V.1.valuation (b.val i i) := by
  have hx : b⁻¹ * c ∈ Kx k V := by
    have := mul_mem hb (inv_mem hc)
    rwa [show b⁻¹ * g * (c⁻¹ * g)⁻¹ = b⁻¹ * c by group] at this
  have t1 : b.val.BlockTriangular id := fun i j h => tb i j h
  have t2 : c.val.BlockTriangular id := fun i j h => tc i j h
  have t3 : (b⁻¹ * c).val.BlockTriangular id := by
    let _ := b.invertible
    rw [Units.val_mul, Matrix.coe_units_inv]
    exact (Matrix.blockTriangular_inv_of_blockTriangular t1).mul t2
  have e : c.val i i = b.val i i * (b⁻¹ * c).val i i := by
    conv_lhs => rw [← mul_inv_cancel_left b c]
    rw [Units.val_mul b, Matrix.mul_apply, Finset.sum_eq_single i]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [tb i j h, zero_mul]
      · rw [t3 (show id i < id j from h), mul_zero]
    · simp
  rw [e, map_mul]
  exact mul_le_of_le_one_right' (valuation_entry_le_one_of_mem_Kx hx i i)

theorem triangular_divisor_unique (hu : ∀ V : P ka K, ∃ t : K, B.IsUnif V t) {g : Fam ka K k} {D D'} (h : Tri g D) (h' : Tri g D') : D = D' := by
  ext i V
  obtain ⟨t, ht⟩ := hu V
  obtain ⟨b, b1, b2, b3⟩ := h.2 V
  obtain ⟨c, c1, c2, c3⟩ := h'.2 V
  refine (strictAnti_valuation_zpow_of_isUnif ht).injective ?_
  show V.1.valuation t ^ D i V = V.1.valuation t ^ D' i V
  rw [← b3 i t ht, ← c3 i t ht]
  exact le_antisymm (valuation_diagonal_le_of_triangular c1 b1 c2 b2 i) (valuation_diagonal_le_of_triangular b1 c1 b2 c2 i)

theorem iwasawa_type_of_decomposition {g n h : Fam ka K k} {D} {pi : P ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (hg : IsAdelicFamily g)
    (hn : Up n) (hh : IsInPrincipalCongruenceLevel 0 h) (e : g = n * tp pi D * h) : Tri g D := by
  refine ⟨hg, fun V => ?_⟩
  have en : ∀ i j, (n V * tp pi D V).val i j = (n V).val i j * (pi V : K) ^ D j V := fun i j => by
    rw [Units.val_mul]; exact Matrix.mul_diagonal _ _ _ _
  refine ⟨n V * tp pi D V, ?_, fun i j q => ?_, fun i t ht => ?_⟩
  · rw [e, Pi.mul_apply, Pi.mul_apply, inv_mul_cancel_left]; exact (hh V).1
  · rw [en, hn.2 V i j q.le, if_neg q.ne', zero_mul]
  · rw [en, hn.2 V i i le_rfl, if_pos rfl, one_mul, map_zpow₀, valuation_eq_of_isUniformizer₃ (hpi V) ht]

theorem isDeg_of_triangular {g : Fam ka K k} {D} (h : Tri g D) : IsDeg g (hd D k) := by
  refine ⟨∑ i, D i, ?_, fun V t ht => ?_⟩
  · simp only [hd, Fin.is_lt, if_true]
    exact map_sum (B.degHom ka K) D _
  · obtain ⟨b, b1, b2, b3⟩ := h.2 V
    have t1 : b.val.BlockTriangular id := fun i j h => b2 i j h
    rw [← mul_inv_cancel_left b (g V), Units.val_mul b, Matrix.det_mul, map_mul, valuation_det_eq_one_of_mem_Kx b1, mul_one,
      Matrix.det_of_isUpperTriangular t1, map_prod, Finsupp.finsetSum_apply, ← prod_zpow_eq_zpow_sum₅ (B.Voc_unif_ne_zero V ht)]
    exact Finset.prod_congr rfl fun i _ => b3 i t ht

theorem iwasawa_type_holds : T0 := by
  intro ka K Om _ _ _ _ gen K0 om ψ k fr g hg
  have hu := fr.2.2.2.2.1.2.2.1
  have ex : ∀ pi : P ka K → Kˣ, (∀ V, B.IsUnif V (pi V : K)) → ∃ D n h, Up n ∧ IsInPrincipalCongruenceLevel 0 h ∧ g = n * tp pi D * h := fun pi hpi => by
    have : ∀ V, ∃ n a, ∃ h ∈ Kx k V, Lo.Up n ∧ g V = n * Lo.pw (pi V) a * h ∧ (g V ∈ Kx k V → n = 1 ∧ a = 0) := fun V => by
      by_cases H : g V ∈ Kx k V
      · refine ⟨1, 0, g V, H, fun a b _ => by simp [Matrix.one_apply], ?_, fun _ => ⟨rfl, rfl⟩⟩
        rw [show Lo.pw (pi V) (0 : Fin k → ℤ) = 1 from Units.ext (by simp [Lo.pw]), one_mul, one_mul]
      · obtain ⟨-, ψ', f, -⟩ := (cuspFormsGLn_auxiliary_holds ka K Om gen K0 om ψ k fr).1 V (pi V) (hpi V)
        obtain ⟨n, a, h, h1, h2, h3⟩ := (Lo.iwasawa_holds K V.1 (pi V) Om ψ' k f (g V)).1
        exact ⟨n, a, h, h1, h2, h3, fun q => absurd q H⟩
    choose n a h h1 h2 h3 h4 using this
    refine ⟨fun i => Finsupp.ofSupportFinite (fun V => a V i) (Set.Finite.subset hg fun V hV H => hV (congrFun (h4 V H).2 i)),
      n, h, ⟨Set.Finite.subset hg fun V hV H => hV (by rw [(h4 V H).1]; exact one_mem _), h2⟩, fun V => cong_zero_of_mem_Kx (h1 V), funext h3⟩
  refine ⟨?_, fun D pi hpi => ⟨⟨fun H => ?_, fun ⟨n, h, a, b, c⟩ => iwasawa_type_of_decomposition hpi hg a b c⟩, isDeg_of_triangular⟩⟩
  · choose t ht using id hu
    have h0 : ∀ V, t V ≠ 0 := fun V e => B.Voc_unif_ne_zero V (ht V) (by rw [e, map_zero])
    obtain ⟨D, n, h, a, b, c⟩ := ex (fun V => Units.mk0 (t V) (h0 V)) ht
    have := iwasawa_type_of_decomposition (pi := fun V => Units.mk0 (t V) (h0 V)) ht hg a b c
    exact ⟨D, this, fun D' H => triangular_divisor_unique hu H this⟩
  · obtain ⟨D', n, h, a, b, c⟩ := ex pi hpi
    rw [triangular_divisor_unique hu H (iwasawa_type_of_decomposition hpi hg a b c)]
    exact ⟨n, h, a, b, c⟩
end PadicSections.G.FunctionFieldLanglands.B2
