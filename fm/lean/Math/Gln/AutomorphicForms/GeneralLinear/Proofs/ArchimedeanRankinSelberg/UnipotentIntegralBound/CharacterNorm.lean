import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.ModulusCharacter

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ModulusPowerProductNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma uni_mul {y y' : GL (Fin n) 𝕜} (h : Uni y) (h' : Uni y') : Uni (y * y') := by
  intro a b hab
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [h a a le_rfl, if_pos rfl, one_mul, h' a b hab]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with l | l
    · rw [h a k l.le, if_neg (ne_of_gt l), zero_mul]
    · rw [h' k b (hab.trans l.le), if_neg (ne_of_gt (lt_of_le_of_lt hab l)), mul_zero]
  · simp

lemma longElement_mul_torusDiag (t : Fin n → 𝕜ˣ) : wl n * dg t = dg (fun i => t (Fin.rev i)) * wl n := by
  ext a b
  show (((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix Fin.revPerm (Equiv.refl _) : Matrix (Fin n) (Fin n) 𝕜) * diagonal fun i => (t i : 𝕜)) a b =
    ((diagonal fun i => (t (Fin.rev i) : 𝕜)) * ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix Fin.revPerm (Equiv.refl _) : Matrix (Fin n) (Fin n) 𝕜)) a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [submatrix_apply, Equiv.refl_apply, Fin.revPerm_apply, Matrix.one_apply]
  split_ifs with e
  · subst e; ring
  · ring

lemma unipotent_mul_torusDiag (h1 : ∀ u, Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) (z : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) (t : Fin n → 𝕜ˣ) :
    nN z * dg t = dg t * nN fun p => (t p.1.2).val / (t p.1.1).val * z p := by
  ext a b
  show ((nN z : GL (Fin n) 𝕜).val * diagonal fun i => (t i : 𝕜)) a b = ((diagonal fun i => (t i : 𝕜)) * (nN _ : GL (Fin n) 𝕜).val) a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases le_or_gt b a with h | h
  · rw [(h1 _).1 a b h, (h1 _).1 a b h]
    split_ifs with e
    · subst e; ring
    · ring
  · have e1 := congrFun (h1 z).2 ⟨(a, b), h⟩
    have e2 := congrFun (h1 fun p => (t p.1.2).val / (t p.1.1).val * z p).2 ⟨(a, b), h⟩
    simp only [cN] at e1 e2
    rw [e1, e2]
    field_simp

lemma f_cont (f : GL (Fin n) 𝕜 → ℂ) (hf : SmoothAt (MonoidHom.id _) f) : Continuous f := by
  obtain ⟨Φ, h1, h2⟩ := hf 1
  have : f = fun h => Φ h.val := by funext h; simpa using h2 h
  rw [this]
  have hv : Continuous (fun h : GL (Fin n) 𝕜 => (h.val : Matrix (Fin n) (Fin n) 𝕜)) := Units.continuous_val
  refine h1.continuousOn.comp_continuous hv fun h => ?_
  exact (Matrix.GeneralLinearGroup.det h).ne_zero

lemma mp_norm (t : 𝕜) (ht : t ≠ 0) (s : ℂ) : ‖mp t s‖ = md t ^ s.re := by
  have : 0 < md t := by unfold md; have := norm_pos_iff.2 ht; positivity
  unfold mp
  rw [Complex.norm_exp, Real.rpow_def_of_pos this]
  congr 1
  simp [mul_comm]

lemma P_norm (hch : ModulusCharacterKernelRules) (L : List CharacterEntry) (t : Fin n → 𝕜ˣ) :
    ‖∏ i : Fin n, ch (L.getD i 0) (t (Fin.rev i)) * mp (t (Fin.rev i)).val (((n : ℂ) - 1) / 2 - i.val)‖ =
      ∏ i : Fin n, md (t i).val ^ ((L.getD (n - 1 - i.val) 0).2.re + ((n : ℝ) - 1) / 2 - ((n : ℝ) - 1 - i.val)) := by
  obtain ⟨-, mpos, -, chr, -⟩ := hch 𝕜
  rw [norm_prod, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := i.2
  have e : (Fin.rev i).val = n - 1 - i.val := by rw [Fin.val_rev]; omega
  rw [Fin.revPerm_apply, Fin.rev_rev, norm_mul, ((chr _).2.2 (t i) (t i)).2.2.2.2.1, mp_norm _ (t i).ne_zero, ← Real.rpow_add (mpos _ (t i).ne_zero), e]
  congr 1
  have : ((n - 1 - i.val : ℕ) : ℝ) = (n : ℝ) - 1 - i.val := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  simp [this]
  ring

end GeneralLinearForms.Proofs₂.ModulusPowerProductNorm
