import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BruhatCellSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev IncreasingIndexPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def ShearTerm (i0 : IncreasingIndexPair n) (x : IncreasingIndexPair n → 𝕜) (i : IncreasingIndexPair n) : 𝕜 :=
  if h : i.1.1 = i0.1.1 ∧ i0.1.2 < i.1.2 then x i0 * x ⟨(i0.1.2, i.1.2), h.2⟩ else 0
def ShearMap₂ (i0 : IncreasingIndexPair n) (x : IncreasingIndexPair n → 𝕜) : IncreasingIndexPair n → 𝕜 := fun i => x i + ShearTerm i0 x i
def ShI (i0 : IncreasingIndexPair n) (x : IncreasingIndexPair n → 𝕜) : IncreasingIndexPair n → 𝕜 := fun i => x i - ShearTerm i0 x i

theorem Gs_congr_of_eq_on_row (i0 : IncreasingIndexPair n) {x x' : IncreasingIndexPair n → 𝕜} (h0 : x i0 = x' i0)
    (h1 : ∀ b h, x ⟨(i0.1.2, b), h⟩ = x' ⟨(i0.1.2, b), h⟩) : ShearTerm i0 x = ShearTerm i0 x' := by
  funext i; unfold ShearTerm; split_ifs with h
  · rw [h0, h1]
  · rfl
theorem Gs_apply_self_eq_zero (i0 : IncreasingIndexPair n) (x : IncreasingIndexPair n → 𝕜) : ShearTerm i0 x i0 = 0 := by
  unfold ShearTerm; rw [dif_neg]; rintro ⟨_, h⟩; exact lt_irrefl _ h
theorem Gs_apply_row_eq_zero (i0 : IncreasingIndexPair n) (x : IncreasingIndexPair n → 𝕜) (b h) : ShearTerm i0 x ⟨(i0.1.2, b), h⟩ = 0 := by
  unfold ShearTerm; rw [dif_neg]; rintro ⟨h', _⟩; exact (ne_of_gt i0.2) h'
theorem Gs_Sh_eq_Gs (i0 : IncreasingIndexPair n) (x : IncreasingIndexPair n → 𝕜) : ShearTerm i0 (ShearMap₂ i0 x) = ShearTerm i0 x :=
  Gs_congr_of_eq_on_row i0 (by simp [ShearMap₂, Gs_apply_self_eq_zero]) fun b h => by simp [ShearMap₂, Gs_apply_row_eq_zero]
theorem Gs_ShI_eq_Gs (i0 : IncreasingIndexPair n) (x : IncreasingIndexPair n → 𝕜) : ShearTerm i0 (ShI i0 x) = ShearTerm i0 x :=
  Gs_congr_of_eq_on_row i0 (by simp [ShI, Gs_apply_self_eq_zero]) fun b h => by simp [ShI, Gs_apply_row_eq_zero]
theorem shearMap_shearInverse (i0 : IncreasingIndexPair n) (x : IncreasingIndexPair n → 𝕜) : ShearMap₂ i0 (ShI i0 x) = x := by
  funext i; show ShI i0 x i + ShearTerm i0 (ShI i0 x) i = x i; rw [Gs_ShI_eq_Gs]; simp [ShI]
theorem shearInverse_shearMap (i0 : IncreasingIndexPair n) (x : IncreasingIndexPair n → 𝕜) : ShI i0 (ShearMap₂ i0 x) = x := by
  funext i; show ShearMap₂ i0 x i - ShearTerm i0 (ShearMap₂ i0 x) i = x i; rw [Gs_Sh_eq_Gs]; simp [ShearMap₂]

theorem nN_lt (hN : ∀ u, Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) (z : IncreasingIndexPair n → 𝕜) {a b : Fin n} (h : a < b) :
    (nN z).val a b = z ⟨(a, b), h⟩ := congrFun (hN z).2 ⟨(a, b), h⟩
theorem nN_ge (hN : ∀ u, Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) (z : IncreasingIndexPair n → 𝕜) {a b : Fin n} (h : b ≤ a) :
    (nN z).val a b = if a = b then 1 else 0 := (hN z).1 a b h

theorem key (el : ElementaryMatricesGenerateUnipotent) (hN : ∀ u, Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) (i0 : IncreasingIndexPair n)
    (hadj : i0.1.1.val + 1 = i0.1.2.val) (x : IncreasingIndexPair n → 𝕜) (t : 𝕜) :
    ex (single i0.1.1 i0.1.2 t) * nN (ShearMap₂ i0 x) = nN (ShearMap₂ i0 (Function.update x i0 (x i0 + t))) := by
  obtain ⟨⟨p, q⟩, hpq⟩ := i0
  simp only at hadj hpq
  apply Units.ext; ext a b
  rw [Units.val_mul, (el 𝕜 n).1 p q t (ne_of_lt hpq), add_mul, one_mul, Matrix.add_apply]
  have hG : ∀ i : IncreasingIndexPair n, i.1.1 ≠ p → ShearMap₂ ⟨(p, q), hpq⟩ (Function.update x ⟨(p, q), hpq⟩ (x ⟨(p, q), hpq⟩ + t)) i = ShearMap₂ ⟨(p, q), hpq⟩ x i := by
    intro i hi
    have : i ≠ ⟨(p, q), hpq⟩ := fun e => hi (by rw [e])
    simp [ShearMap₂, ShearTerm, hi, Function.update_of_ne this]
  by_cases ha : a = p
  · subst ha
    rw [single_mul_apply_same]
    rcases lt_or_ge a b with hab | hab
    · rw [nN_lt hN _ hab, nN_lt hN _ hab]
      rcases lt_trichotomy q b with hqb | hqb | hqb
      · rw [nN_lt hN _ hqb]
        have n1 : (⟨(a, b), hab⟩ : IncreasingIndexPair n) ≠ ⟨(a, q), hpq⟩ := fun e => (ne_of_gt hqb) (congrArg (fun i : IncreasingIndexPair n => i.1.2) e)
        simp [ShearMap₂, ShearTerm, hqb, Function.update_of_ne n1, (ne_of_gt hpq)]
        ring
      · subst hqb
        rw [nN_ge hN _ le_rfl]
        simp [ShearMap₂, ShearTerm]
      · exfalso; have := Fin.lt_def.1 hab; have := Fin.lt_def.1 hqb; omega
    · rw [nN_ge hN _ hab, nN_ge hN _ hab, nN_ge hN _ (le_of_lt (lt_of_le_of_lt hab hpq)), if_neg (ne_of_gt (lt_of_le_of_lt hab hpq))]
      simp
  · rw [single_mul_apply_of_ne _ _ _ _ _ (by exact ha), add_zero]
    rcases lt_or_ge a b with hab | hab
    · rw [nN_lt hN _ hab, nN_lt hN _ hab, hG _ ha]
    · rw [nN_ge hN _ hab, nN_ge hN _ hab]

theorem sup_nN (hN : ∀ u, Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) (z : IncreasingIndexPair n → 𝕜) :
    sup 0 (nN z) = ∑ i : IncreasingIndexPair n, if i.1.1.val + 1 = i.1.2.val then z i else 0 := by
  unfold sup
  rw [← Fintype.sum_prod_type' (f := fun a b : Fin n => if 0 ≤ a.val ∧ a.val + 1 = b.val then (nN z).val a b else 0)]
  rw [← Finset.sum_filter_of_ne (p := fun p : Fin n × Fin n => p.1 < p.2) (fun p _ hp => by
    by_contra hlt
    apply hp
    rw [if_neg]; rintro ⟨_, h⟩; exact hlt (Fin.lt_def.2 (by omega)))]
  rw [Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (p := fun p : Fin n × Fin n => p.1 < p.2) (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nN_lt hN z i.2]
  simp

theorem sup_Sh (hN : ∀ u, Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) (i0 : IncreasingIndexPair n) (hadj : i0.1.1.val + 1 = i0.1.2.val) (x : IncreasingIndexPair n → 𝕜) :
    sup 0 (nN (ShearMap₂ i0 x)) = ∑ i : IncreasingIndexPair n, if i.1.1.val + 1 = i.1.2.val then x i else 0 := by
  rw [sup_nN hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have : ShearTerm i0 x i = 0 := by
      unfold ShearTerm; rw [dif_neg]; rintro ⟨h1, h2⟩
      have := Fin.lt_def.1 h2; rw [h1] at h; omega
    simp [ShearMap₂, this]
  · rfl

end GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
