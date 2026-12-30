import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.MatrixPoissonSummation
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.IndexCount
import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.Iwasawa
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
section
open Matrix Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ}
private theorem neg_div_mem_and_add_mul_eq_zero_of_valuation_le {x y : K} (h : O.valuation x ≤ O.valuation y) : -x / y ∈ O ∧ x + y * (-x / y) = 0 := by
  by_cases e : y = 0
  · subst e
    have : x = 0 := by simpa using h
    simp [this]
  · refine ⟨?_, by field_simp; ring⟩
    rw [← O.valuation_le_one_iff, map_div₀, Valuation.map_neg]
    exact div_le_one_of_le₀ h zero_le
private theorem exists_integral_column_elimination (g : GL (Fin k) K) (r : Fin k) (h : ∀ b < r, O.valuation (g.val r b) ≤ O.valuation (g.val r r)) :
    ∃ u ∈ IntegralGeneralLinearSubgroup O k, ∀ a b, (g * u).val a b = g.val a b + g.val a r * (if b < r then -g.val r b / g.val r r else 0) := by
  refine ⟨oneAddSqZeroUnit (vecMulVec (Pi.single r 1) fun b => if b < r then -g.val r b / g.val r r else 0) (vecMulVec_mul_self_eq_zero (by simp)),
    oneAddSqZeroUnit_mem_maximalCompact _ _ fun a b => ?_, fun a b => ?_⟩
  · rw [vecMulVec_apply, Pi.single_apply]
    split_ifs with h1 h2 <;> simp
    exact (neg_div_mem_and_add_mul_eq_zero_of_valuation_le (h b h2)).1
  · rw [Units.val_mul, oneAddSqZeroUnit_val, mul_add, mul_one, mul_vecMulVec, Matrix.add_apply, vecMulVec_apply]; simp
private theorem swap_apply_le {c r b : Fin k} (h : c ≤ r) (h' : b ≤ r) : Equiv.swap c r b ≤ r := by
  rw [Equiv.swap_apply_def]; split_ifs <;> omega
private theorem swap_apply_of_gt {c r b : Fin k} (h : c ≤ r) (h' : r < b) : Equiv.swap c r b = b := by
  rw [Equiv.swap_apply_def]; split_ifs <;> omega
private theorem tri (r : ℕ) : ∀ g : GL (Fin k) K, (∀ a b : Fin k, r ≤ a → b < a → g.val a b = 0) →
    ∃ h ∈ IntegralGeneralLinearSubgroup O k, (g * h).val.BlockTriangular id := by
  induction r with
  | zero => exact fun g h => ⟨1, one_mem _, fun a b l => by rw [mul_one]; exact h a b (Nat.zero_le _) l⟩
  | succ r ih =>
    intro g h
    by_cases hr : r < k
    swap
    · exact ih g fun a b l => by omega
    obtain ⟨ρ, rfl⟩ : ∃ ρ : Fin k, ρ.val = r := ⟨⟨r, hr⟩, rfl⟩
    obtain ⟨c, hc, hm⟩ := Finset.exists_max_image (Finset.Iic ρ) (fun c => O.valuation (g.val ρ c)) ⟨ρ, by simp⟩
    simp only [Finset.mem_Iic] at hc hm
    set g1 := submatrixPermGL g 1 (Equiv.swap c ρ) with e1
    have h1 : ∀ b < ρ, O.valuation (g1.val ρ b) ≤ O.valuation (g1.val ρ ρ) := fun b l => by
      simpa [e1, submatrixPermGL_val_apply] using hm _ (swap_apply_le hc l.le)
    have h2 : ∀ a b, ρ < a → b < a → g1.val a b = 0 := fun a b l l' => by
      refine h a _ l ?_
      rcases le_or_gt b ρ with t | t
      · exact (swap_apply_le hc t).trans_lt l
      · rwa [swap_apply_of_gt hc t]
    obtain ⟨u, hu, e⟩ := exists_integral_column_elimination g1 ρ h1
    obtain ⟨w, hw, t⟩ := ih (g1 * u) fun a b l l' => by
      rw [e]
      rcases (show ρ ≤ a from l).eq_or_lt with rfl | l
      · rw [if_pos l', (neg_div_mem_and_add_mul_eq_zero_of_valuation_le (h1 b l')).2]
      · rw [h2 a b l l', h2 a ρ l l]; simp
    exact ⟨_, mul_mem (submatrixPermGL_one_mem_Kg 1 (Equiv.swap c ρ)) (mul_mem hu hw), by rwa [← mul_assoc, ← mul_assoc, mul_submatrixPermGL_one]⟩
end
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {a b : ℕ}

theorem blockDiagonal_apply_place (x : Fam ka K a) (y : Fam ka K b) (V) : bd x y V = BlockUpperTriangularGL (x V) 0 (y V) := rfl

theorem blockDiagonal_mem_maximalCompact_iff {V : P ka K} {c : GL (Fin a) K} {d : GL (Fin b) K} : BlockUpperTriangularGL c 0 d ∈ Kx (a + b) V ↔ c ∈ Kx a V ∧ d ∈ Kx b V :=
  (blockUpperTriangularGL_mem_kg_iff (O := V.1)).trans ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ _ => zero_mem _, h.2⟩⟩

theorem isAdelicFamily_blockDiagonal_iff {x : Fam ka K a} {y : Fam ka K b} : IsAdelicFamily (bd x y) ↔ IsAdelicFamily x ∧ IsAdelicFamily y := by
  unfold IsAdelicFamily
  rw [← Set.finite_union]
  simp only [blockDiagonal_apply_place, blockDiagonal_mem_maximalCompact_iff, not_and_or]
  rfl

theorem blockDiagonal_congruent_iff {V : P ka K} {n : ℤ} {c : GL (Fin a) K} {d : GL (Fin b) K} : Cong V n (BlockUpperTriangularGL c 0 d) ↔ Cong V n c ∧ Cong V n d := by
  have e : (BlockUpperTriangularGL c 0 d).val - 1 = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (c.val - 1) 0 0 (d.val - 1)) := by
    rw [← Units.val_one, ← blockUpperTriangularGL_one, blockUpperTriangularGL_val, blockUpperTriangularGL_val]
    ext s t
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s <;> refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;> simp [Matrix.one_apply, Fin.ext_iff] <;> omega
  unfold Cong
  rw [e, blockDiagonal_mem_maximalCompact_iff]
  generalize c.val - 1 = C
  generalize d.val - 1 = D
  simp only [Fin.forall_fin_add]
  simp [forall_and]
  tauto

theorem blockUpperTriangular_decomposition (V : P ka K) (g : GL (Fin (a + b)) K) : ∃ u c d, ∃ h ∈ Kx (a + b) V, g = BlockUpperTriangularGL 1 u 1 * BlockUpperTriangularGL c 0 d * h ∧
    (g ∈ Kx (a + b) V → BlockUpperTriangularGL 1 u 1 ∈ Kx (a + b) V ∧ BlockUpperTriangularGL c 0 d ∈ Kx (a + b) V) := by
  by_cases hg : g ∈ Kx (a + b) V
  · exact ⟨0, 1, 1, g, hg, by simp [blockUpperTriangularGL_one], fun _ => by simp [blockUpperTriangularGL_one, one_mem]⟩
  obtain ⟨h, hh, t⟩ := tri (O := V.1) (a + b) g fun a b l => by omega
  obtain ⟨c, u, d, e⟩ := exists_eq_blockUpperTriangularGL_of_upperTriangular (g * h) fun i j l => t l
  refine ⟨u * d⁻¹.val, c, d, h⁻¹, inv_mem hh, ?_, fun q => (hg q).elim⟩
  rw [blockUpperTriangularGL_mul, Matrix.mul_assoc, Units.inv_mul, eq_mul_inv_iff_mul_eq, e]
  simp

theorem blockDiagonal_properties_holds : B0 := by
  intro ka K Om _ _ _ _ gen K0 om ψ a fr b x x' y y'
  refine ⟨?_, isAdelicFamily_blockDiagonal_iff, fun N => ?_, fun D D' h h' => ⟨isAdelicFamily_blockDiagonal_iff.2 ⟨h.1, h'.1⟩, fun V => ?_⟩, fun g hg => ?_⟩
  · funext V
    simp [blockDiagonal_apply_place, blockUpperTriangularGL_mul]
  · simp only [IsInPrincipalCongruenceLevel, blockDiagonal_apply_place, blockDiagonal_congruent_iff, forall_and]
  · obtain ⟨c, c1, c2, c3⟩ := h.2 V
    obtain ⟨d, d1, d2, d3⟩ := h'.2 V
    refine ⟨BlockUpperTriangularGL c 0 d, ?_, fun s t => ?_, fun s => ?_⟩
    · rw [blockDiagonal_apply_place, blockUpperTriangularGL_inv, blockUpperTriangularGL_mul]
      simpa using blockDiagonal_mem_maximalCompact_iff.2 ⟨c1, d1⟩
    · rw [blockUpperTriangularGL_val]
      refine Fin.addCases (fun s => ?_) (fun s => ?_) s <;> refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;>
        intro l <;> simp
      · exact c2 _ _ l
      · exact d2 _ _ (Nat.lt_of_add_lt_add_left l)
    · rw [blockUpperTriangularGL_val]
      refine Fin.addCases (fun s => ?_) (fun s => ?_) s
      · simpa using c3 s
      · simpa using d3 s
  · choose u c d h hh e q using fun V => blockUpperTriangular_decomposition V (g V)
    have an : IsAdelicFamily (fun V => BlockUpperTriangularGL 1 (u V) 1 : Fam ka K (a + b)) := hg.subset fun V l r => l (q V r).1
    have ab : IsAdelicFamily (bd c d) := hg.subset fun V l r => l (q V r).2
    refine ⟨fun p V => (BlockUpperTriangularGL 1 (u V) 1).val p.1 p.2, c, d, h, fun p => matrix_entry_mem_RrAA fr.2.1 an _ _,
      (isAdelicFamily_blockDiagonal_iff.1 ab).1, (isAdelicFamily_blockDiagonal_iff.1 ab).2, kn_zero_iff_forall_mem_kx.2 hh, ?_⟩
    rw [← eq_uj_of_blockUpperTriangularGL_one (n := fun V => BlockUpperTriangularGL 1 (u V) 1) fun V => ⟨_, rfl⟩]
    exact funext e
end PadicSections.G.FunctionFieldLanglands.B2
