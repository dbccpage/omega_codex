import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.UnipotentMeansShear

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (blockDiag_mul₄ blockDiag_one₃)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ}

theorem van_bd {ε : ℝ} (hε : 0 < ε) {F : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} (hV : Van 1 ε F) (u : Blk (i + 1) i → v.adicCompletion k)
    (A : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)) (x : Blk (i + 1) 1 → v.adicCompletion k)
    (h : F (uni u * bl A d * wb i 1 * uni x) ≠ 0) (p : Blk (i + 1) 1) : ‖x p‖ ≤ 1 / ε := by
  by_contra hc
  push Not at hc
  obtain ⟨s, rfl⟩ := blk_ex p
  refine h (hV _ ⟨s.succ, by simp, fun j hj => ?_⟩)
  have : j = 0 := Fin.ext (by show j.val = 0; omega)
  subst this
  unfold lr
  rw [cell_l0, bigCell_last_succ_entry, norm_mul]
  have h1 : 1 ≤ ε * ‖xm x 0 s‖ := by
    have : 1 / ε < ‖xm x 0 s‖ := hc
    rw [div_lt_iff₀ hε] at this
    linarith
  nlinarith [norm_nonneg (d.val 0 0)]

theorem van_cell {ε : ℝ} (hε : 0 < ε) {F : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} (hV : Van 1 ε F) (g : GL (Fin (i + 1)) (v.adicCompletion k)) (h : F g ≠ 0) :
    ∃ (u : Blk (i + 1) i → v.adicCompletion k) (A : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)) (x : Blk (i + 1) 1 → v.adicCompletion k),
      g = uni u * bl A d * wb i 1 * uni x := by
  refine cell_ex g fun h0 => ?_
  obtain ⟨b, hb⟩ := GeneralLinearForms.Proofs₂.SupportCuttingStep.row_ne g
  have hb0 : b ≠ 0 := by rintro rfl; exact hb h0
  refine h (hV _ ⟨b, Nat.one_le_iff_ne_zero.2 fun e => hb0 (Fin.ext e), fun j hj => ?_⟩)
  have : j = 0 := Fin.ext (by show j.val = 0; omega)
  subst this
  have : lr g 0 = 0 := h0
  rw [this, norm_zero]
  positivity

theorem asm {R : Type} [CommRing R] (u : Blk (i + 1) i → R) (d : GL (Fin 1) R) (y₂ y₃ : GL (Fin i) R) (t₂ : Fin i → Rˣ) :
    ∃ t' : Fin (i + 1) → Rˣ, uni u * bl (y₂ * dg t₂ * wl i * y₃) d * wb i 1 = (uni u * bl y₂ 1) * dg t' * wl (i + 1) * io y₃ := by
  obtain ⟨t', ht'⟩ := exists_blockDiagonal_diagonal_eq_diagonal t₂ d
  refine ⟨t', ?_⟩
  have e : bl (y₂ * dg t₂ * wl i * y₃) d = bl y₂ 1 * bl (dg t₂) d * bl (wl i) 1 * bl y₃ 1 := by
    rw [← blockDiag_mul₄, ← blockDiag_mul₄, ← blockDiag_mul₄]; simp
  rw [e, ht', ← bl_wl_mul_wb_eq_wl_succ, io]
  group

theorem supp_bd {K : Type} [NormedField K] (m : GL (Fin n) K →₀ ℂ) : ∃ B : ℝ, ∀ y ∈ m.support, ∀ a b, ‖y.val a b‖ ≤ B := by
  refine ⟨∑ y ∈ m.support, ∑ a, ∑ b, ‖y.val a b‖, fun y hy a b => ?_⟩
  calc ‖y.val a b‖ ≤ ∑ b, ‖y.val a b‖ := Finset.single_le_sum (f := fun b => ‖y.val a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
    _ ≤ ∑ a, ∑ b, ‖y.val a b‖ := Finset.single_le_sum (f := fun a => ∑ b, ‖y.val a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    _ ≤ _ := Finset.single_le_sum (f := fun y : GL (Fin n) K => ∑ a, ∑ b, ‖y.val a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hy

def P (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) : Prop := ∀ (c : k) (t : v.adicCompletion k), c ≠ 0 → t ≠ 0 → ∃ r₀ : ℤ, ∀ r ≥ r₀, ∀ J ν, IsNr v r J → IsHaarProbabilityOn J ν →
  ∀ F : GL (Fin n) (v.adicCompletion k) → ℂ, (∀ y g, Uni y → F (y * g) = F g) → HasLevelAlong v (MonoidHom.id _) t F → ∀ g, eN v c ν F g ≠ 0 → InC v J g

theorem P0 (hm : St_mat) : P k v 0 := by
  intro c t _ _
  refine ⟨0, fun r _ J ν _ _ F _ _ g _ => ⟨1, fun _ => 1, 1, J.one_mem, U_one (hm _ 0), Units.ext (Subsingleton.elim _ _)⟩⟩

def FirstRowCharacterIntegral (c : k) (μ : Measure (v.adicCompletion k)) (F : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ) (d : GL (Fin 1) (v.adicCompletion k)) (a : GL (Fin i) (v.adicCompletion k)) : ℂ :=
  ∫ x : Blk (i + 1) 1 → v.adicCompletion k, F (bl a d * wb i 1 * uni x) * conj (psN v c (uni x)) ∂Measure.pi fun _ => μ

theorem lastRowIntegral_unipotent_mul {c : k} {μ : Measure (v.adicCompletion k)} {F : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} (hF : ∀ y g, Uni y → F (y * g) = F g)
    (d : GL (Fin 1) (v.adicCompletion k)) (y a : GL (Fin i) (v.adicCompletion k)) (hy : Uni y) : FirstRowCharacterIntegral c μ F d (y * a) = FirstRowCharacterIntegral c μ F d a := by
  unfold FirstRowCharacterIntegral
  have e : bl (y * a) d = bl y 1 * bl a d := by rw [← blockDiag_mul₄, one_mul]
  simp only [e, mul_assoc, hF _ _ (unipotent_blockDiagonal_one hy)]

theorem Lj_id_Gf (hB : AdeleComponentProperties k) {c : k} {μ : Measure (v.adicCompletion k)} {F : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} {ε : ℝ} (hε : 0 < ε) (hV : Van 1 ε F)
    {t t' : v.adicCompletion k} (hL : HasLevelAlong v (MonoidHom.id _) t' F) {A : ℝ} (hA : 1 ≤ A) (hAε : 1 / ε ≤ A) (h1 : A * ‖t‖ * A ≤ 1) (h2 : A * ‖t‖ * A ≤ ‖t'‖)
    (d : GL (Fin 1) (v.adicCompletion k)) : HasLevelAlong v (MonoidHom.id _) t (FirstRowCharacterIntegral c μ F d) := by
  intro κ hκ a
  unfold FirstRowCharacterIntegral
  congr 1
  funext x
  congr 1
  show F (bl (a * κ) d * wb i 1 * uni x) = _
  have z : ∀ a' : GL (Fin i) (v.adicCompletion k), (¬ ∀ p, ‖x p‖ ≤ A) → F (bl a' d * wb i 1 * uni x) = 0 := by
    intro a' hx
    by_contra hne
    refine hx fun p => (van_bd hε hV 0 a' d x ?_ p).trans hAε
    rwa [unipotentBlock_zero, one_mul]
  by_cases hx : ∀ p, ‖x p‖ ≤ A
  · have := hL _ (levelsAndContinuity_congruence_aux hB hA h1 h2 hκ x hx) (bl a d * wb i 1 * uni x)
    rw [← this, ← bl_mul_wb_mul_io]
    congr 1
    simp only [MonoidHom.id_apply]
    group
  · rw [z _ hx, z _ hx]

end GeneralLinearForms.Proofs₂.BigCellSupportInduction
