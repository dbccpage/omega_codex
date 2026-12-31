import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Iwasawa.ModulusRules

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ModulusCharacterTriangular
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {K : Type} [NormedField K] {n : ℕ}

def UpperTriangularSet (n : ℕ) (K : Type) [NormedField K] : Set (GL (Fin n) K) := {b | ∀ a c : Fin n, c < a → b.val a c = 0}
def dl (b : GL (Fin n) K) : ℝ := ∏ i : Fin n, ‖b.val i i‖ ^ (((n : ℝ) - 1) / 2 - i.val)

theorem cont_entry (a c : Fin n) : Continuous fun b : GL (Fin n) K => b.val a c :=
  Units.continuous_val.matrix_elem a c

theorem isClosed_upperTriangularSet : IsClosed (UpperTriangularSet n K) := by
  have : UpperTriangularSet n K = ⋂ a : Fin n, ⋂ c : Fin n, ⋂ _ : c < a, {b : GL (Fin n) K | b.val a c = 0} := by
    ext b; simp [UpperTriangularSet]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_eq (cont_entry a c) continuous_const

theorem upperTriangularSet_diag_ne_zero {b : GL (Fin n) K} (hb : b ∈ UpperTriangularSet n K) (i : Fin n) : b.val i i ≠ 0 := by
  have h1 : b.val.det = ∏ i, b.val i i := det_of_isUpperTriangular (fun a c h => hb a c h)
  have h2 : b.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
  rw [h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

theorem continuousOn_borelModulus : ContinuousOn (dl : GL (Fin n) K → ℝ) (UpperTriangularSet n K) := by
  unfold dl
  refine continuousOn_finsetProd _ fun i _ => ?_
  refine ContinuousOn.rpow_const (cont_entry i i).norm.continuousOn fun b hb => Or.inl ?_
  exact norm_ne_zero_iff.2 (upperTriangularSet_diag_ne_zero hb i)

theorem unipotent_mul_diagonal_mem_and_modulus_eq {y : GL (Fin n) K} (t : Fin n → Kˣ) (hy : Uni y) : y * dg t ∈ UpperTriangularSet n K ∧ dl (y * dg t) = dh t := by
  constructor
  · intro a c h
    simp only [Units.val_mul, diagonalUnit_val₉, mul_diagonal]
    rw [hy a c h.le, if_neg h.ne', zero_mul]
  · unfold dl dh
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Units.val_mul, diagonalUnit_val₉, mul_diagonal]
    rw [hy i i le_rfl, if_pos rfl, one_mul]

theorem exists_unipotent_mul_diagonal_eq {b : GL (Fin n) K} (hb : b ∈ UpperTriangularSet n K) : ∃ y t, Uni y ∧ b = y * dg t := by
  refine ⟨b * (dg fun i => Units.mk0 _ (upperTriangularSet_diag_ne_zero hb i))⁻¹, fun i => Units.mk0 _ (upperTriangularSet_diag_ne_zero hb i), ?_, by group⟩
  intro a c h
  simp only [Units.val_mul, diagonalUnit_inv_val₃, mul_diagonal]
  split_ifs with e
  · subst e
    simp [upperTriangularSet_diag_ne_zero hb a]
  · rw [hb a c (lt_of_le_of_ne h (Ne.symm e)), zero_mul]

theorem exists_D (hm : MatApi K n) (J : Subgroup (GL (Fin n) K)) (hJ : ∀ κ ∈ J, HasEntriesBoundedBy 1 κ)
    (hc : IsCompact (J : Set (GL (Fin n) K)))
    (hdec : ∀ g : GL (Fin n) K, ∃ y t κ, Uni y ∧ κ ∈ J ∧ g = y * dg t * κ) : ∃ D, IsIwasawaHalfModulus J D := by
  choose Y T Q hY hQ hg using hdec
  have key : ∀ (y : GL (Fin n) K) (t : Fin n → Kˣ), ∀ κ ∈ J, Uni y → dh (T (y * dg t * κ)) = dh t := by
    intro y t κ hκ hy
    exact torusModulus_eq_of_iwasawa_eq hm J hJ (hY _) hy (hQ _) hκ (hg _).symm
  refine ⟨fun g => dh (T g), ?_, key⟩
  rw [continuous_iff_isClosed]
  intro F hF
  have e : (fun g => dh (T g)) ⁻¹' F = (UpperTriangularSet n K ∩ dl ⁻¹' F) * (J : Set (GL (Fin n) K)) := by
    ext g
    rw [Set.mem_mul]
    constructor
    · intro h
      refine ⟨Y g * dg (T g), ⟨(unipotent_mul_diagonal_mem_and_modulus_eq _ (hY g)).1, ?_⟩, Q g, hQ g, (hg g).symm⟩
      show dl (Y g * dg (T g)) ∈ F
      rw [(unipotent_mul_diagonal_mem_and_modulus_eq _ (hY g)).2]
      exact h
    · rintro ⟨b, ⟨hb, hbF⟩, κ, hκ, rfl⟩
      obtain ⟨y, t, hy, rfl⟩ := exists_unipotent_mul_diagonal_eq hb
      show dh (T (y * dg t * κ)) ∈ F
      rw [key y t κ hκ hy, ← (unipotent_mul_diagonal_mem_and_modulus_eq t hy).2]
      exact hbF
  rw [e]
  exact (continuousOn_borelModulus.preimage_isClosed_of_isClosed isClosed_upperTriangularSet hF).mul_right_of_isCompact hc

end GeneralLinearForms.GodementJacquet.ModulusCharacterTriangular
