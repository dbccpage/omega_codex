import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.MapsIntoGraded
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Laws
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP ValLat Classical PeriodBoundGradedLattices.Gd
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)]
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset in
theorem triangular_contraction_identity {A : Type} [Ring A] {D : ℕ → A} {ϱ : A} {m n y : ℕ} (z : ℕ) (h : ∀ i i', D i * D i' = (i + i').choose i • D (i + i'))
    (c : ∀ i, Commute ϱ (D i)) (o : ϱ ^ m = 0) (l : y + m < n) :
    ∑ k ∈ range n, ϱ ^ (k - y) * k.choose y * (if z ≤ k then D (k - z) else 0) =
      ∑ k ∈ range n, (if k ≤ y then D (y - k) else 0) * ((∑ i ∈ range m, ϱ ^ i * D i) * (ϱ ^ (z - k) * z.choose k)) := by
  have sh : ∀ (f : ℕ → A) (a p q : ℕ), (∀ k < a, f k = 0) → (∀ k, min p (a + q) ≤ k → f k = 0) → ∑ k ∈ range p, f k = ∑ i ∈ range q, f (a + i) :=
    fun f a p q u w => by
      have e : ∀ r, min p (a + q) ≤ r → ∑ k ∈ range r, f k = ∑ k ∈ range (min p (a + q)), f k := fun r k =>
        (sum_subset (range_mono k) fun i _ j => w i (not_lt.1 fun k => j (mem_range.2 k))).symm
      rw [e _ (min_le_left _ _), ← e _ (min_le_right _ _), sum_range_add, sum_eq_zero fun k j => u k (mem_range.1 j), zero_add]
  have F : ∀ u ≤ y, (∑ i ∈ range n, (X + C ϱ) ^ i * C (D i)).coeff u = D u * ∑ i ∈ range m, ϱ ^ i * D i := fun u k => by
    simp only [finset_sum_coeff, coeff_mul_C, coeff_X_add_C_pow]
    rw [sh _ u n m (fun k j => by simp [Nat.choose_eq_zero_of_lt j]) fun k j => by rw [pow_eq_zero_of_le (by omega) o, zero_mul, zero_mul], mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← ((c u).pow_left i).eq, mul_assoc, mul_assoc, h, nsmul_eq_mul, Nat.add_sub_cancel_left]
  have cm : ∀ i, Commute (C (D i)) (X + C ϱ) := fun i => (commute_X _).symm.add_right ((c i).symm.map C)
  calc _ = ((∑ i ∈ range n, (X + C ϱ) ^ i * C (D i)) * (X + C ϱ) ^ z).coeff y := by
        rw [sh _ z n n (fun k j => by rw [if_neg j.not_ge, mul_zero]) fun k j => by rw [pow_eq_zero_of_le (by omega) o, zero_mul, zero_mul],
          sum_mul, finset_sum_coeff]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_assoc _ (C _), ((cm i).pow_right z).eq, ← mul_assoc, ← pow_add, coeff_mul_C, coeff_X_add_C_pow, if_pos le_self_add,
          Nat.add_sub_cancel_left, add_comm i]
    _ = _ := by
        rw [coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sh _ 0 n (y + 1) (by simp) fun k j => by rw [if_neg (by omega), zero_mul]]
        refine sum_congr rfl fun k j => ?_
        simp only [Prod.fst_swap, Prod.snd_swap, zero_add]
        rw [F _ (Nat.sub_le _ _), coeff_X_add_C_pow, if_pos (Nat.lt_succ_iff.1 (mem_range.1 j)), mul_assoc]
namespace UltrafilterModuleSystem
variable {S : UltrafilterModuleSystem b R G} {ι κ ν : ExponentialSizeIndexSets b} {j : ℕ}
theorem rk_rows {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix κ ι (R j)) (f : μ → κ) (h : ∀ y, t y ≠ 0 → y ∈ Set.range f) :
    S.rk t ≤ card μ := by
  have : t = mx (R j) (Subtype.val : Set.range f → κ) * t.submatrix Subtype.val id := by
    ext y x
    by_cases e : y ∈ Set.range f
    · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨y, e⟩ (fun c _ n => by rw [mx, if_neg fun k => n (Subtype.ext k.symm), zero_mul]) (by simp)]; simp [mx]
    · rw [by_contra fun n => e (h y n), Matrix.mul_apply, Finset.sum_eq_zero fun c _ => by rw [mx, if_neg fun k => e (by rw [k]; exact c.2), zero_mul]]; rfl
  rw [this]
  exact ((S.rk_mul _ _).1.trans (S.rk_le _).1).trans (Nat.cast_le.2 (card_range_le f))
theorem AsymptoticMatrixCondition.of_kron1 {θ : Mat R κ ι} (h : S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := κ.mul ν) fun j => θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) : S.AsymptoticMatrixCondition θ :=
  Tendsto.congr (fun j => by
    have := (ν.pos j).ne'
    have := (ι.pos j).ne'
    beta_reduce
    rw [show θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _) = blockDiagonal fun _ => θ j from by ext; simp [blockDiagonal_apply, one_apply], S.rk_bd]
    simp only [card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp) h
theorem ct (L : S.Laws) (n : ℕ → ℕ) (en : ∀ j, ν.ι j ≃ Fin (n j)) (D : ∀ j, ℕ → Matrix (ι.ι j) (ι.ι j) (R j)) (ϱ : Mat R ι ι) (m : ℕ → ℕ) (x : S.X ι)
    (h : ∀ᶠ j in (b.U : Filter ℕ), D j 0 = 1 ∧ (∀ i i', D j i * D j i' = (i + i').choose i • D j (i + i')) ∧ (∀ i, Commute (ϱ j) (D j i)) ∧ ϱ j ^ m j = 0)
    (hm : ν.Lil fun j => m j) (hx : S.Into (RenamingMatrixPairSets.of fun j => Set.range fun i : ℕ => ϱ j ^ i) x x) (Θ : Mat R (ι.mul ν) (ι.mul ν))
    (hΘ : ∀ j y z, Θ j y z = if en j z.2 ≤ en j y.2 then D j (en j y.2 - en j z.2) y.1 z.1 else 0) (f : S.op Θ (S.cp 1 x) = S.cp 1 x) :
    S.op (fun j => ∑ i ∈ Finset.range (m j), ϱ j ^ i * D j i) x = x := by
  obtain ⟨c, hc⟩ : ∃ c : Mat R (ι.mul ν) (ι.mul ν), ∀ j y z, c j y z = (ϱ j ^ ((en j z.2 : ℕ) - en j y.2) *
    (((en j z.2 : ℕ).choose (en j y.2) : ℕ) : Matrix (ι.ι j) (ι.ι j) (R j))) y.1 z.1 := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Mat R ι ι, ∀ j, ∑ i ∈ Finset.range (m j), ϱ j ^ i * D j i = E j := ⟨_, fun _ => rfl⟩
  rw [funext hE]
  have qΘ : S.AsymptoticMatrixCondition Θ := AsymptoticMatrixCondition.tri (ι := ι.mul ν) (κ := ι.mul ν) (h := AsymptoticMatrixCondition.one) (d := fun j y => en j y.2) (d' := fun j y => en j y.2) (h.mono fun j a y z => by
    rw [hΘ]
    refine ⟨fun l => if_neg (not_le.2 l), ?_⟩
    by_cases e : y.2 = z.2 <;> simp [e, a.1, one_apply, Prod.ext_iff, Fin.val_inj])
  have qc : S.AsymptoticMatrixCondition c := AsymptoticMatrixCondition.tri (ι := ι.mul ν) (κ := ι.mul ν) (h := AsymptoticMatrixCondition.one) (d := fun j y => n j - en j y.2) (d' := fun j y => n j - en j y.2)
    (.of_forall fun j y z => by
      have := (en j y.2).2
      have := (en j z.2).2
      beta_reduce
      refine ⟨fun l => by simp [hc, Nat.choose_eq_zero_of_lt (show (en j z.2 : ℕ) < en j y.2 by omega)], ?_⟩
      by_cases e : y.2 = z.2
      · simp [hc, e, one_apply, Prod.ext_iff]
      · rw [if_neg fun k => e ((en j).injective (Fin.ext (by omega))), one_apply_ne fun k => e (congrArg _ k)])
  have fc := (hx.tn (ν := ν) (ν' := ν) 1 1).eq (g := 1) (.of_forall fun j => ⟨rfl, fun q' q => by
    have k : ϱ j ^ ((en j q : ℕ) - en j q') * (((en j q : ℕ).choose (en j q') : ℕ) : Matrix (ι.ι j) (ι.ι j) (R j)) =
      Matrix.of fun a' a => c j (a', q') (a, q) := Matrix.ext fun _ _ => (hc j (_, q') (_, q)).symm
    change (Matrix.of fun a' a => c j (a', q') (a, q)) ∈ Submodule.span (R j) _
    rw [← k, ← nsmul_eq_mul']; refine nsmul_mem (Submodule.subset_span ?_) _; exact And.intro (inv_mul_cancel _) ⟨_, rfl⟩⟩) qc le_rfl
  rw [L.rename_one₂ 1 (.of_forall fun _ => rfl)] at fc
  obtain ⟨E', hE'⟩ : ∃ E' : Mat R (ι.mul ν) (ι.mul ν), E' = fun j => E j ⊗ₖ (1 : Matrix (ν.ι j) _ _) := ⟨_, rfl⟩
  have N : S.AreNearMatrices (fun j => c j * Θ j) fun j => Θ j * (E' j * c j) := by
    refine ExponentialSizeIndexSets.Lil.of_le (hm.mul ι).2 (h.mono fun j a => ⟨S.rk_nn _, le_of_le_of_eq (rk_rows _ (fun p : Fin (m j) × ι.ι j => (p.2, (en j).symm
      ⟨n j - 1 - p.1, by have := (en j (Classical.arbitrary _)).pos; omega⟩)) fun y k => by_contra fun u => k (funext fun z => ?_))
      (by rw [card_prod, card_fin, Nat.cast_mul])⟩)
    have l : en j y.2 + m j < n j := not_le.1 fun l => u ⟨(⟨n j - 1 - en j y.2, by have := (en j y.2).2; omega⟩, y.1),
      Prod.ext rfl ((en j).symm_apply_eq.2 (Fin.ext (by have := (en j y.2).2; simp only; omega)))⟩
    have := Matrix.ext_iff.2 (triangular_contraction_identity (en j z.2) a.2.1 a.2.2.1 a.2.2.2 l) y.1 z.1
    rw [hE, Finset.sum_range, Finset.sum_range, ← (en j).sum_comp, ← (en j).sum_comp, Matrix.sum_apply, Matrix.sum_apply] at this
    have t : ∀ y z, Θ j y z = (if (en j z.2 : ℕ) ≤ en j y.2 then D j (en j y.2 - en j z.2) else 0) y.1 z.1 := fun y z => by
      rw [hΘ]; simp only [Fin.le_def]; split_ifs <;> rfl
    refine sub_eq_zero.2 ((Matrix.mul_apply.trans (Fintype.sum_prod_type_right _)).trans (Eq.trans ?_ (this.trans
      (Eq.trans ?_ (Matrix.mul_apply.trans (Fintype.sum_prod_type_right _)).symm)))) <;> refine Finset.sum_congr rfl fun q _ => ?_
    · simp only [hc, t]; exact Matrix.mul_apply.symm
    · refine Matrix.mul_apply.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [t, Matrix.mul_apply (M := E j), Matrix.mul_apply, Fintype.sum_prod_type]
      simp [hE', one_apply, hc]
  have q := (AsymptoticMatrixCondition.of_mul (φ := Θ) (θ := fun j => E' j * c j) ((qc.mul qΘ).nr N) (.refl _)).2
  have qE := (AsymptoticMatrixCondition.of_mul (φ := E') (θ := c) q (.refl _)).1
  have := congrFun (L.op_nr _ _ (qc.mul qΘ) N) (S.cp 1 x)
  rw [L.op_mul _ _ qΘ q, L.op_mul _ _ qE qc, L.op_mul _ _ qc qΘ, f, fc] at this
  subst hE'
  exact (L.cp_iso 1).1.injective ((L.copies_operator_compat 1 1 E (fun _ => 1) qE.of_kron1 AsymptoticMatrixCondition.one (.of_forall fun _ _ _ _ => rfl) x).symm.trans
    ((L.op_iso _ qΘ).1.1.injective (this.trans f.symm)))
end UltrafilterModuleSystem

end JetModuleSystems
