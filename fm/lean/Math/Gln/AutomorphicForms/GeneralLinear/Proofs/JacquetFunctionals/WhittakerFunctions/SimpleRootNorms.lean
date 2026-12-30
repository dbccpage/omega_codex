import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerGrowth

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def RightDifference (y : GL (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := fun x => f (x * y) - f x

theorem rightDifference_eq (y : GL (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) : RightDifference y f = (-1 : ℂ) • f + fun x => f (x * y) := by
  funext x; simp [RightDifference]; ring

theorem V_tr (k1d : InducedSpaceStability) {P : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries P) (g : GL (Fin n) 𝕜) : (fun x => f (x * g)) ∈ NormalisedPrincipalSeries P :=
  (k1d 𝕜 n P f f hf hf).2.2.2.2 g

theorem V_D (k1d : InducedSpaceStability) {P : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries P) (y : GL (Fin n) 𝕜) : RightDifference y f ∈ NormalisedPrincipalSeries P := by
  rw [rightDifference_eq]
  exact (k1d 𝕜 n P f _ hf (V_tr k1d hf y)).1 (-1)

theorem V_iter (k1d : InducedSpaceStability) {P : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries P) (y : GL (Fin n) 𝕜) (m : ℕ) : (RightDifference y)^[m] f ∈ NormalisedPrincipalSeries P := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact V_D k1d ih y

theorem iterate_Dl_comp_mul_right {u g y : GL (Fin n) 𝕜} (h : g * y = u * g) (F : GL (Fin n) 𝕜 → ℂ) (m : ℕ) :
    (RightDifference u)^[m] (fun x => F (x * g)) = fun x => ((RightDifference y)^[m] F) (x * g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x; simp only [RightDifference]; rw [mul_assoc x u g, ← h, mul_assoc]

theorem PBk_mono_bound {N : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {B B' : ℝ} (h : PBk N f B) (hB : B ≤ B') : PBk N f B' :=
  fun w hw x hx => (h w hw x hx).trans hB
theorem PBk_of_order_le {N N' : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {B : ℝ} (h : PBk N f B) (hN : N' ≤ N) : PBk N' f B :=
  fun w hw x hx => h w (hw.trans hN) x hx
theorem derivBound_constant_nonneg {N : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {B : ℝ} (h : PBk N f B) : 0 ≤ B :=
  (norm_nonneg _).trans (h [] (Nat.zero_le _) 1 (by simp [IsUnitaryGL]))

theorem sq_S {i j : Fin n} (hij : i ≠ j) (c : 𝕜) : single i j c * single i j c = 0 :=
  Matrix.single_mul_single_of_ne c i j i hij.symm c

def uu (i j : Fin n) (hij : i ≠ j) (c : 𝕜) : GL (Fin n) 𝕜 :=
  ⟨1 + single i j c, 1 - single i j c, by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, sq_S hij]; abel, by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, sq_S hij]; abel⟩

theorem unipotent_elementaryMatrix {i j : Fin n} (hij : i < j) (c : 𝕜) : Uni (uu i j hij.ne c) := by
  intro a b hba
  have : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact absurd hba (not_le.2 hij)
  show (1 + single i j c : Matrix (Fin n) (Fin n) 𝕜) a b = _
  rw [Matrix.add_apply, Matrix.single_apply, if_neg this, add_zero, Matrix.one_apply]

theorem superdiagonalSum_elementaryMatrix {i j : Fin n} (hij : i.val + 1 = j.val) (h : i ≠ j) (c : 𝕜) : SymmetricFunctions.sup 0 (uu i j h c) = c := by
  unfold SymmetricFunctions.sup
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · show (if 0 ≤ i.val ∧ i.val + 1 = j.val then (1 + single i j c : Matrix (Fin n) (Fin n) 𝕜) i j else 0) = c
    rw [if_pos ⟨Nat.zero_le _, hij⟩, Matrix.add_apply, Matrix.one_apply_ne h, Matrix.single_apply_same, zero_add]
  · intro b _ hb; rw [if_neg]; rintro ⟨-, e⟩; exact hb (Fin.ext (e.symm.trans hij))
  · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with e
    · show (1 + single i j c : Matrix (Fin n) (Fin n) 𝕜) a b = 0
      have hab : a ≠ b := fun e' => by subst e'; have := e.2; omega
      rw [Matrix.add_apply, Matrix.one_apply_ne hab, Matrix.single_apply, if_neg (fun e' => ha e'.1.symm), zero_add]
    · rfl
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem conj_ent (g : GL (Fin n) 𝕜) {i j : Fin n} (h : i ≠ j) (c : 𝕜) (a b : Fin n) :
    ((g⁻¹ * uu i j h c * g).val - 1) a b = g.inv a i * c * g.val j b := by
  have : (g⁻¹ * uu i j h c * g).val - 1 = g.inv * single i j c * g.val := by
    show g.inv * (1 + single i j c) * g.val - 1 = _
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, g.inv_val]; abel
  rw [this, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]
  · intro b' _ hb; rw [Matrix.mul_single_apply_of_ne (hbj := hb), zero_mul]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem dgo_val (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜) (a b : Fin n) : (dg t * o).val a b = (t a).val * o.val a b := by
  show (diagonal (fun i => (t i : 𝕜)) * o.val) a b = _
  rw [Matrix.diagonal_mul]

theorem dgo_inv (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜) (a b : Fin n) :
    (dg t * o).inv a b = o.inv a b * ((t b)⁻¹ : 𝕜ˣ).val := by
  show (o.inv * diagonal fun i => ((t i)⁻¹ : 𝕜ˣ).val) a b = _
  rw [Matrix.mul_diagonal]

theorem one_le_max_self_inv₂ (x : ℝ) (hx : 0 < x) : 1 ≤ max x x⁻¹ := by
  rcases le_total 1 x with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((one_le_inv₀ hx).2 h)

theorem max_norm_inv_norm_le_hgt₂ (t : Fin n → 𝕜ˣ) (a : Fin n) : max ‖(t a).val‖ ‖(t a).val‖⁻¹ ≤ hgt t := by
  have hp : ∀ j, 1 ≤ max ‖(t j).val‖ ‖(t j).val‖⁻¹ := fun j => one_le_max_self_inv₂ _ (norm_pos_iff.2 (t j).ne_zero)
  calc max ‖(t a).val‖ ‖(t a).val‖⁻¹ = ∏ j, (if j = a then max ‖(t j).val‖ ‖(t j).val‖⁻¹ else 1) := by
        rw [Finset.prod_ite_eq' Finset.univ a, if_pos (Finset.mem_univ _)]
    _ ≤ hgt t := by
        unfold hgt
        refine Finset.prod_le_prod₀ (fun j _ => by split_ifs <;> linarith [hp j]) fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact hp j

theorem one_le_torusHeight₂ (t : Fin n → 𝕜ˣ) : 1 ≤ hgt t := by
  unfold hgt
  calc (1 : ℝ) = ∏ _j : Fin n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ => one_le_max_self_inv₂ _ (norm_pos_iff.2 (t j).ne_zero)

theorem Bn_mul_hgt_dg_mul {t : Fin n → 𝕜ˣ} {o : GL (Fin n) 𝕜} {C : ℝ} (ho : HasEntriesBoundedBy C o) (hC : 0 ≤ C) : HasEntriesBoundedBy (C * hgt t) (dg t * o) := by
  intro a b
  have ha := max_norm_inv_norm_le_hgt₂ t a
  have hb := max_norm_inv_norm_le_hgt₂ t b
  refine ⟨?_, ?_⟩
  · rw [dgo_val, norm_mul]
    calc ‖(t a).val‖ * ‖o.val a b‖ ≤ hgt t * C :=
          mul_le_mul ((le_max_left _ _).trans ha) (ho a b).1 (norm_nonneg _) (by linarith [one_le_torusHeight₂ t])
      _ = C * hgt t := mul_comm _ _
  · rw [dgo_inv, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
    exact mul_le_mul (ho a b).2 ((le_max_right _ _).trans hb) (inv_nonneg.2 (norm_nonneg _)) hC

theorem norm_simpleRoot (t : Fin n → 𝕜ˣ) (i : Fin n) (hi : i.val + 1 < n) :
    ‖(rt t i).val‖ = ‖(t i).val‖ * ‖(t ⟨i.val + 1, hi⟩).val‖⁻¹ := by
  simp only [rt, dif_pos hi, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv]

end GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth
