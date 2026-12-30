import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnFourierInversion.SelfDualMeasure
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_four
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer LocalHarmonicAnalysis.WeilRepresentationPresentation AdelicSymplecticBasics

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

theorem det_one_tri {m : ℕ} (M : Matrix (Fin m) (Fin m) Q.x.K) (h1 : ∀ i, M i i = 1)
    (h0 : ∀ i j, j < i → M i j = 0) : M.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j hji => h0 i j hji)]
  simp [h1]

theorem cMat_eq {a r : ℕ} (c : Fin a → Q.x.K) : cMat Q r c = 1 + Matrix.of (fun i m : Fin r =>
    if h : i.val < a ∧ m.val = a then c ⟨i.val, h.1⟩ else 0) := by
  ext i m
  simp only [cMat, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases him : i = m
  · subst him
    rw [if_pos rfl, if_pos rfl, dif_neg (fun h => by omega), add_zero]
  · rw [if_neg him, if_neg him, zero_add]

theorem upperLeftEmbedSplit_glue {a b r : ℕ} (hab : a + 1 = b) (hb : b ≤ r) (U : QL.Tri a → Q.x.K) (c : Fin a → Q.x.K) :
    Q.upperLeftEmbedSplit b r (Q.uT (extendByColumn Q hab U c)) = cMat Q r c * Q.upperLeftEmbedSplit a r (Q.uT U) := by
  rw [cMat_eq, Matrix.add_mul, Matrix.one_mul]
  ext i m
  rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨a, by omega⟩]
  · simp only [QS.upperLeftEmbedSplit, QS.uT, extendByColumn, Matrix.of_apply, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | rfl | (simp_all; done) | (simp; done) | skip
  · intro k _ hk
    simp only [Matrix.of_apply]
    rw [dif_neg (fun h => hk (Fin.ext h.2)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem det_upperLeftEmbedSplit {a r : ℕ} (U : QL.Tri a → Q.x.K) : (Q.upperLeftEmbedSplit a r (Q.uT U)).det = 1 := by
  refine det_one_tri Q _ (fun i => ?_) (fun i j hji => ?_)
  · simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
    split_ifs <;> simp_all
  · simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
    have h1 : i ≠ j := fun e => by subst e; exact lt_irrefl _ hji
    have hv : j.val < i.val := hji
    have h1' : i.val ≠ j.val := fun e => h1 (Fin.ext e)
    simp only [Fin.mk.injEq, Fin.mk_lt_mk]
    split_ifs <;> first | rfl | (exfalso; omega) | (simp_all; done)

theorem det_cMat {a r : ℕ} (c : Fin a → Q.x.K) : (cMat Q r c).det = 1 := by
  refine det_one_tri Q _ (fun i => ?_) (fun i j hji => ?_)
  · simp [cMat]
  · have h1 : i ≠ j := fun e => by subst e; exact lt_irrefl _ hji
    simp only [cMat, Matrix.of_apply, if_neg h1]
    rw [dif_neg]
    rintro ⟨h2, h3⟩
    rw [Fin.lt_def] at hji
    omega

def eS {a b r : ℕ} (h : a + b = r) : Fin a ⊕ Fin b ≃ Fin r where
  toFun x := Sum.elim (fun i : Fin a => (⟨i.val, by have := i.2; omega⟩ : Fin r))
    (fun i : Fin b => ⟨a + i.val, by have := i.2; omega⟩) x
  invFun i := if hi : i.val < a then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - a, by have := i.2; omega⟩
  left_inv x := by
    rcases x with i | i
    · simp [i.2]
    · simp
  right_inv i := by
    by_cases hi : i.val < a
    · simp [hi]
    · simp only [hi, dite_false, Sum.elim_inr]
      ext; simp; omega

def spl {a b r : ℕ} (h : a + b = r) (p : (Fin a → Q.x.K) × (Fin b → Q.x.K)) : Fin r → Q.x.K := fun i =>
  if hi : i.val < a then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - a, by have := i.2; omega⟩

theorem spl_eq {a b r : ℕ} (h : a + b = r) :
    spl Q h = (MeasurableEquiv.piCongrLeft (fun _ : Fin r => Q.x.K) (eS h)) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => Q.x.K)).symm := by
  funext p i
  obtain ⟨x, rfl⟩ := (eS h).surjective i
  simp only [Function.comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rcases x with i | i
  · simp [spl, eS] <;> rfl
  · simp [spl, eS] <;> rfl

theorem spl_mp {a b r : ℕ} (h : a + b = r) :
    MeasurePreserving (spl Q h) ((Measure.pi fun _ : Fin a => Q.D.dx).prod (Measure.pi fun _ : Fin b => Q.D.dx))
      (Measure.pi fun _ : Fin r => Q.D.dx) := by
  rw [spl_eq]
  exact (measurePreserving_piCongrLeft (fun _ : Fin r => Q.D.dx) (eS h)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b => Q.D.dx))

theorem dot_key {A B r l : ℕ} (h : A + B = r) (hl : l = A) (hA : 0 < A) (c : Fin A → Q.x.K)
    (p : (Fin A → Q.x.K) × (Fin B → Q.x.K)) :
    (fun i : Fin r => (if i.val + 1 = l then 2 * Q.dv else 0) - 2 * Q.dv * spl Q h p i) ⬝ᵥ cHat Q r c =
      c ⟨A - 1, by omega⟩ - p.1 ⬝ᵥ c := by
  have t2 : (2 : Q.x.K) * Q.dv ≠ 0 := ArtinGaloisProofs.a5x_xs2.tw_ne Q
  simp only [dotProduct]
  rw [← (eS h).sum_comp, Fintype.sum_sum_type]
  have z2 : ∀ i : Fin B, cHat Q r c (eS h (Sum.inr i)) = 0 := fun i => by
    simp [cHat, eS]
  simp only [z2, mul_zero, Finset.sum_const_zero, add_zero]
  have e1 : ∀ i : Fin A, ((if (eS h (Sum.inl i)).val + 1 = l then 2 * Q.dv else 0) -
      2 * Q.dv * spl Q h p (eS h (Sum.inl i))) * cHat Q r c (eS h (Sum.inl i)) =
      (if i.val + 1 = l then c i else 0) - p.1 i * c i := fun i => by
    have hv : (eS h (Sum.inl i)).val = i.val := rfl
    have sp : spl Q h p (eS h (Sum.inl i)) = p.1 i := by
      unfold spl; rw [dif_pos (by rw [hv]; exact i.2)]; rfl
    have ch : cHat Q r c (eS h (Sum.inl i)) = c i / (2 * Q.dv) := by
      unfold cHat; rw [dif_pos (by rw [hv]; exact i.2)]; rfl
    rw [sp, ch, hv]
    have d0 : Q.dv ≠ 0 := by intro e; apply t2; rw [e, mul_zero]
    split_ifs <;> field_simp <;> ring
  simp only [e1, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single ⟨A - 1, by omega⟩]
  · simp only [show A - 1 + 1 = l by omega, if_true]
  · intro i _ hi
    rw [if_neg]
    intro e; exact hi (Fin.ext (by simp; omega))
  · intro h'; exact absurd (Finset.mem_univ _) h'

end ArtinGaloisProofs.a5x_four
