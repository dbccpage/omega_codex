import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.UnipotentBlockDecomposition

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

def pw (n : ℕ) (E : ℕ → ℝ) (t : Fin n → ℝˣ) : ℝ := ∏ i : Fin n, md (t i).val ^ (E i.val + ((n : ℝ) - 1) / 2 - i.val)

def Sp (n : ℕ) (E : ℕ → ℝ) (f : GL (Fin n) ℝ → ℂ) : Prop :=
  ∀ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ), Uni y → IsUnitaryGL o → f (y * dg t * o) = ((pw n E t : ℝ) : ℂ)

theorem md_pos (t : ℝˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _

theorem torusPower_pos (n : ℕ) (E : ℕ → ℝ) (t : Fin n → ℝˣ) : 0 < pw n E t :=
  Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (md_pos _) _

theorem exists_entryBound₃ {n : ℕ} (g : GL (Fin n) ℝ) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
  have h2 : ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a)
  constructor <;> linarith [norm_nonneg (g.val a b), norm_nonneg (g.inv a b)]

theorem exists_iwasawa_decomposition_real (hk2 : JacquetFunctionals.St_k2) {n : ℕ} (g : GL (Fin n) ℝ) : ∃ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ), Uni y ∧ IsUnitaryGL o ∧ g = y * dg t * o := by
  obtain ⟨C, hC⟩ := exists_entryBound₃ g
  obtain ⟨y, t, o, h1, h2, h3, -⟩ := (hk2 ℝ n).2.2 g C hC
  exact ⟨y, t, o, h1, h2, h3⟩

theorem spherical_ne_zero (hk2 : JacquetFunctionals.St_k2) {n : ℕ} {E : ℕ → ℝ} {f : GL (Fin n) ℝ → ℂ} (hf : Sp n E f) (g : GL (Fin n) ℝ) : f g ≠ 0 := by
  obtain ⟨y, t, o, h1, h2, rfl⟩ := exists_iwasawa_decomposition_real hk2 g
  rw [hf y t o h1 h2]
  exact_mod_cast (torusPower_pos n E t).ne'

theorem sp_mul_right_invariant_of_uk (hk2 : JacquetFunctionals.St_k2) {n : ℕ} {E : ℕ → ℝ} {f : GL (Fin n) ℝ → ℂ} (hf : Sp n E f) (x o : GL (Fin n) ℝ) (ho : IsUnitaryGL o) : f (x * o) = f x := by
  obtain ⟨y, t, o', h1, h2, rfl⟩ := exists_iwasawa_decomposition_real hk2 x
  rw [mul_assoc, hf y t _ h1 ((hk2 ℝ n).2.1 o' o h2 ho).2.2, hf y t o' h1 h2]

theorem pw_addCases (n₁ n₂ : ℕ) (E' E₁ E₂ : ℕ → ℝ) (h1 : ∀ i, i < n₁ → E' i = E₁ i - (n₂ : ℝ) / 2) (h2 : ∀ k, k < n₂ → E' (n₁ + k) = E₂ k + (n₁ : ℝ) / 2)
    (t₁ : Fin n₁ → ℝˣ) (t₂ : Fin n₂ → ℝˣ) : pw (n₁ + n₂) E' (Fin.addCases t₁ t₂) = pw n₁ E₁ t₁ * pw n₂ E₂ t₂ := by
  unfold pw
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    beta_reduce
    rw [Fin.addCases_left, Fin.val_castAdd, h1 i i.2]; congr 1; push_cast; ring
  · refine Finset.prod_congr rfl fun k _ => ?_
    beta_reduce
    rw [Fin.addCases_right, Fin.val_natAdd, h2 k k.2]; congr 1; push_cast; ring

theorem ac_eta {n₁ n₂ : ℕ} (t : Fin (n₁ + n₂) → ℝˣ) : (Fin.addCases (fun i => t (Fin.castAdd n₂ i)) (fun k => t (Fin.natAdd n₁ k)) : Fin (n₁ + n₂) → ℝˣ) = t := by
  funext a
  induction a using Fin.addCases with
  | left x => simp
  | right x => simp

theorem blk (hk2 : JacquetFunctionals.St_k2) (n₁ n₂ : ℕ) (E' E₁ E₂ : ℕ → ℝ) (h1 : ∀ i, i < n₁ → E' i = E₁ i - (n₂ : ℝ) / 2) (h2 : ∀ k, k < n₂ → E' (n₁ + k) = E₂ k + (n₁ : ℝ) / 2)
    {f' : GL (Fin (n₁ + n₂)) ℝ → ℂ} {s₁ : GL (Fin n₁) ℝ → ℂ} {s₂ : GL (Fin n₂) ℝ → ℂ} (hf : Sp (n₁ + n₂) E' f') (hs₁ : Sp n₁ E₁ s₁) (hs₂ : Sp n₂ E₂ s₂)
    (y : GL (Fin (n₁ + n₂)) ℝ) (hy : Uni y) : ∃ (y₁ : GL (Fin n₁) ℝ) (y₂ : GL (Fin n₂) ℝ), Uni y₁ ∧ Uni y₂ ∧
      ∀ (m₁ : GL (Fin n₁) ℝ) (m₂ : GL (Fin n₂) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ), IsUnitaryGL o →
        f' (bl m₁ m₂ * (y * dg t * o)) = s₁ (m₁ * (y₁ * dg (fun i => t (Fin.castAdd n₂ i)) * 1)) * s₂ (m₂ * (y₂ * dg (fun k => t (Fin.natAdd n₁ k)) * 1)) := by
  obtain ⟨u, y₁, y₂, hy₁, hy₂, rfl⟩ := uni_dec y hy
  refine ⟨y₁, y₂, hy₁, hy₂, fun m₁ m₂ t o ho => ?_⟩
  obtain ⟨u', hu'⟩ := exists_blockDiag_mul_upperBlock m₁ m₂ u
  obtain ⟨ya, ta, oa, a1, a2, a3⟩ := exists_iwasawa_decomposition_real hk2 (m₁ * (y₁ * dg (fun i => t (Fin.castAdd n₂ i)) * 1))
  obtain ⟨yb, tb, ob, b1, b2, b3⟩ := exists_iwasawa_decomposition_real hk2 (m₂ * (y₂ * dg (fun k => t (Fin.natAdd n₁ k)) * 1))
  have e : bl m₁ m₂ * (hi u * bl y₁ y₂ * dg t * o) = (hi u' * bl ya yb) * dg (Fin.addCases ta tb) * (bl oa ob * o) := by
    conv_lhs => rw [← ac_eta t, ← blockDiag_torusDiag_addCases]
    calc _ = (bl m₁ m₂ * hi u) * (bl y₁ y₂ * bl (dg fun i => t (Fin.castAdd n₂ i)) (dg fun k => t (Fin.natAdd n₁ k))) * o := by simp only [mul_assoc]
      _ = hi u' * bl (m₁ * (y₁ * dg (fun i => t (Fin.castAdd n₂ i)) * 1)) (m₂ * (y₂ * dg (fun k => t (Fin.natAdd n₁ k)) * 1)) * o := by
          rw [hu', blockDiag_mul₃, mul_assoc (hi u'), blockDiag_mul₃, mul_one, mul_one]
      _ = _ := by rw [a3, b3, ← blockDiag_torusDiag_addCases, ← blockDiag_mul₃, ← blockDiag_mul₃]; simp only [mul_assoc]
  rw [e, hf _ _ _ (GeneralLinearForms.Proofs₂.ModulusPowerProductNorm.uni_mul (uni_hi u') (unipotent_blockDiag₂ a1 b1)) ((hk2 ℝ _).2.1 _ _ (uk_bl_of_uk a2 b2) ho).2.2, a3, b3, hs₁ _ _ _ a1 a2, hs₂ _ _ _ b1 b2,
    pw_addCases n₁ n₂ E' E₁ E₂ h1 h2]
  push_cast; ring

end GeneralLinearForms.Proofs₂.JacquetIntegralConvergence
