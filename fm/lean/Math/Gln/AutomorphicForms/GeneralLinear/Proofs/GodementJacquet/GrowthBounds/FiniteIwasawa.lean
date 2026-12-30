import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness

open Matrix Topology
open scoped Pointwise

namespace GeneralLinearForms.GodementJacquet.FinitePlaceIwasawaHeight
open GeneralLinearForms.SatakeSystemBackground RamanujanSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {K : Type} [Field K] {n : ℕ}

theorem dg_mul_dg (t s : Fin n → Kˣ) : dg t * dg s = dg (t * s) := by
  apply Units.ext
  simp [dg, diagonal_mul_diagonal]

theorem unipotent_conj_diagonalUnit (t : Fin n → Kˣ) {y : GL (Fin n) K} (hy : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  intro a b hba
  have e : ((dg t * y * (dg t)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      diagonal (fun i => (t i : K)) * y.val * diagonal (fun i => ((t i)⁻¹ : Kˣ).val) := rfl
  rw [e, mul_diagonal, diagonal_mul, hy a b hba]
  split_ifs with h
  · subst h; simp
  · simp

theorem simpleRoot_mul₂ (t s : Fin n → Kˣ) (i : Fin n) : rt (t * s) i = rt t i * rt s i := by
  unfold rt
  split_ifs <;> simp only [Pi.mul_apply, mul_inv, inv_one, mul_one] <;> exact mul_mul_mul_comm _ _ _ _

end

theorem sum_le_of_mem {ι κ : Type} [Fintype κ] (S : Finset ι) (g : ι → κ → ℝ) (hg : ∀ a b, 0 ≤ g a b)
    {l : ι} (hl : l ∈ S) (i : κ) : g l i ≤ ∑ l' ∈ S, ∑ i', g l' i' :=
  (Finset.single_le_sum (f := fun i' => g l i') (fun _ _ => hg _ _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun l' => ∑ i', g l' i') (fun _ _ => Finset.sum_nonneg fun _ _ => hg _ _) hl)

section
variable {K : Type} [NormedField K] {n : ℕ}

theorem max_norm_inv_mul_le {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    max ‖a * b‖ ‖a * b‖⁻¹ ≤ max ‖a‖ ‖a‖⁻¹ * max ‖b‖ ‖b‖⁻¹ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [norm_mul, mul_inv]
  apply max_le
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hb'.le (ha'.le.trans (le_max_left _ _))
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (inv_pos.mpr hb').le
      ((inv_pos.mpr ha').le.trans (le_max_right _ _))

theorem torusHeight_nonneg (t : Fin n → Kˣ) : 0 ≤ hgt t :=
  Finset.prod_nonneg fun _ _ => (norm_nonneg _).trans (le_max_left _ _)

theorem torusHeight_mul_le (t s : Fin n → Kˣ) : hgt (t * s) ≤ hgt t * hgt s := by
  unfold hgt
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun j _ => (norm_nonneg _).trans (le_max_left _ _))
  intro j _
  exact max_norm_inv_mul_le (t j).ne_zero (s j).ne_zero

end

section
variable {k : Type} [Field k] [NumberField k]

theorem exists_finset_iwasawa_exponents (hiwa : GeneralLinearForms.SymmetricFunctions.LocalIwasawaDecomposition₃) (hf1 : GeneralLinearForms.ConverseTheoremPreliminaries.St_f1) (v : Pl k) (n : ℕ) (ϖ : (v.adicCompletion k)ˣ)
    (hϖ : Unif v ϖ) (y : GL (Fin n) (v.adicCompletion k)) :
    ∃ Sl : Finset (Fin n → ℤ), ∀ o ∈ KO v n, ∃ l ∈ Sl, ∃ y'' x, Uni y'' ∧ x ∈ KO v n ∧
      o * y = y'' * dg (fun j => ϖ ^ l j) * x := by
  obtain ⟨-, hc, hJ⟩ := hf1 k v n
  obtain ⟨J, -, hJo, hJK, -⟩ := hJ (1 / 2) (by norm_num) (by norm_num)
  have hKo : IsOpen (KO v n : Set (GL (Fin n) (v.adicCompletion k))) := Subgroup.isOpen_mono hJK hJo
  choose lf hlf using fun g : GL (Fin n) (v.adicCompletion k) => (hiwa k v n ϖ hϖ g).exists
  have hC : IsCompact ((fun o => o * y) '' (KO v n : Set (GL (Fin n) (v.adicCompletion k)))) :=
    hc.image (continuous_id.mul continuous_const)
  obtain ⟨T, -, hT⟩ := hC.elim_nhds_subcover (fun g => (fun x => g * x) '' (KO v n : Set (GL (Fin n) (v.adicCompletion k))))
    (fun g _ => (isOpenMap_mul_left g _ hKo).mem_nhds ⟨1, (KO v n).one_mem, mul_one g⟩)
  refine ⟨T.image lf, fun o ho => ?_⟩
  obtain ⟨g, hg, hog⟩ := Set.mem_iUnion₂.mp (hT ⟨o, ho, rfl⟩)
  obtain ⟨x0, hx0, he⟩ := hog
  obtain ⟨y'', x, hy'', hx, hgd⟩ := hlf g
  refine ⟨lf g, Finset.mem_image_of_mem lf hg, y'', x * x0, hy'', (KO v n).mul_mem hx hx0, ?_⟩
  have he' : g * x0 = o * y := he
  rw [← he']
  conv_lhs => rw [hgd]
  group

end

end GeneralLinearForms.GodementJacquet.FinitePlaceIwasawaHeight
