import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitInductiveStep.StabiliserCriterion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

def triSumLastColumnEquiv (l : ℕ) : Tri l ⊕ Fin l ≃ Tri (l + 1) where
  toFun s := Sum.elim (fun p : Tri l => (⟨(p.1.1.castSucc, p.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.2 p.2⟩ : Tri (l + 1)))
      (fun i : Fin l => (⟨(i.castSucc, Fin.last l), Fin.castSucc_lt_last i⟩ : Tri (l + 1))) s
  invFun p := if h : p.1.2.val = l then Sum.inr ⟨p.1.1.val, by have := p.2; rw [Fin.lt_def] at this; omega⟩
    else Sum.inl ⟨(⟨p.1.1.val, by have := p.2; rw [Fin.lt_def] at this; omega⟩,
      ⟨p.1.2.val, by omega⟩), by have := p.2; rw [Fin.lt_def] at this; rw [Fin.lt_def]; exact this⟩
  left_inv s := by
    rcases s with ⟨⟨a, b⟩, h⟩ | i
    · have hb : b.val < l := b.2
      simp [Fin.castSucc, hb.ne]
    · simp
  right_inv p := by
    obtain ⟨⟨a, b⟩, h⟩ := p
    by_cases hb : b.val = l
    · simp only [hb, dif_pos, Sum.elim_inr]
      refine Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext ?_))
      simp [hb]
    · simp only [hb, dif_neg, not_false_eq_true, Sum.elim_inl]
      rfl

variable {Y : Type} [MeasurableSpace Y]

def joinLastColumn (l : ℕ) (U' : Tri l → Y) (c : Fin l → Y) : Tri (l + 1) → Y :=
  MeasurableEquiv.piCongrLeft (fun _ => Y) (triSumLastColumnEquiv l) ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Tri l ⊕ Fin l => Y)).symm (U', c))

theorem joinLastColumn_apply (l : ℕ) (U' : Tri l → Y) (c : Fin l → Y) (p : Tri (l + 1)) :
    joinLastColumn l U' c p = Sum.elim U' c ((triSumLastColumnEquiv l).symm p) := by
  rw [← (triSumLastColumnEquiv l).apply_symm_apply p]
  simp only [joinLastColumn, Equiv.symm_apply_apply]
  rcases (triSumLastColumnEquiv l).symm p with q | i
  · exact MeasurableEquiv.piCongrLeft_apply_apply (triSumLastColumnEquiv l) _ (Sum.inl q)
  · exact MeasurableEquiv.piCongrLeft_apply_apply (triSumLastColumnEquiv l) _ (Sum.inr i)

theorem integral_joinLastColumn (l : ℕ) (μ : Measure Y) [SigmaFinite μ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Tri (l + 1) → Y) → E) :
    (∫ U, f U ∂Measure.pi fun _ => μ) =
      ∫ q : (Tri l → Y) × (Fin l → Y), f (joinLastColumn l q.1 q.2) ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm (fun _ : Tri l ⊕ Fin l => μ)
  have h2 := measurePreserving_piCongrLeft (fun _ : Tri (l + 1) => μ) (triSumLastColumnEquiv l)
  have h3 := h2.comp h1
  exact (h3.integral_comp' (f := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Tri l ⊕ Fin l => Y)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Y) (triSumLastColumnEquiv l))) f).symm


theorem triSumLastColumnEquiv_symm_apply (l : ℕ) (p : Tri (l + 1)) : (triSumLastColumnEquiv l).symm p = if h : p.1.2.val = l then
    Sum.inr ⟨p.1.1.val, by have := p.2; rw [Fin.lt_def] at this; omega⟩
    else Sum.inl ⟨(⟨p.1.1.val, by have := p.2; rw [Fin.lt_def] at this; omega⟩,
      ⟨p.1.2.val, by omega⟩), by have := p.2; rw [Fin.lt_def] at this; rw [Fin.lt_def]; exact this⟩ := rfl

theorem joinLastColumn_apply_mk (l : ℕ) (U' : Tri l → Y) (c : Fin l → Y) (a b : Fin (l + 1)) (h : a < b) :
    joinLastColumn l U' c ⟨(a, b), h⟩ = if hb : b.val = l then c ⟨a.val, by rw [Fin.lt_def] at h; omega⟩
      else U' ⟨(⟨a.val, by rw [Fin.lt_def] at h; omega⟩, ⟨b.val, by omega⟩), by rw [Fin.lt_def] at h ⊢; exact h⟩ := by
  rw [joinLastColumn_apply, triSumLastColumnEquiv_symm_apply]
  by_cases hb : b.val = l
  · simp only [hb, dif_pos, Sum.elim_inr]
  · simp only [hb, dif_neg, not_false_eq_true, Sum.elim_inl]

theorem joinLastColumn_inl (l : ℕ) (U' : Tri l → Y) (c : Fin l → Y) (p : Tri l) : joinLastColumn l U' c (triSumLastColumnEquiv l (Sum.inl p)) = U' p := by
  rw [joinLastColumn_apply, Equiv.symm_apply_apply]; rfl

theorem joinLastColumn_inr (l : ℕ) (U' : Tri l → Y) (c : Fin l → Y) (i : Fin l) : joinLastColumn l U' c (triSumLastColumnEquiv l (Sum.inr i)) = c i := by
  rw [joinLastColumn_apply, Equiv.symm_apply_apply]; rfl

def DeltaColumnMatrix (r l : ℕ) (c : Fin l → Q.y.K) : Matrix (Fin r) (Fin r) Q.x.K := of fun i k =>
  if h : i.val < l ∧ k.val = l then Q.δv * Q.e.f (c ⟨i.val, h.1⟩) else 0

theorem eq_one_add_deltaColumnMatrix (r l : ℕ) (c : Fin l → Q.y.K) : uR Q r l c = 1 + DeltaColumnMatrix Q r l c := by
  refine Matrix.ext fun i k => ?_
  simp only [uR, DeltaColumnMatrix, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = k
  · subst h; split_ifs <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]

theorem upperLeftEmbed_pU_join {l r : ℕ} (hlr : l < r) (U' : Tri l → Q.y.K) (c : Fin l → Q.y.K) :
    Q.upperLeftEmbed (l + 1) r (Q.unipotentQuotientRepresentative (joinLastColumn l U' c)) = uR Q r l c * Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U') := by
  refine Matrix.ext fun i k => ?_
  rw [eq_one_add_deltaColumnMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_eq_single (⟨l, hlr⟩ : Fin r)]
  · simp only [QL.upperLeftEmbed, QL.unipotentQuotientRepresentative, DeltaColumnMatrix, of_apply, joinLastColumn_apply_mk, Fin.mk.injEq, Fin.mk_lt_mk, lt_self_iff_false, false_and,
      dite_false]
    by_cases hik : i = k
    · subst hik; split_ifs <;> (try simp only [Fin.ext_iff, and_true, true_and, not_true_eq_false] at *) <;> first | (exfalso; omega) | simp
    · have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
      simp only [hik, hik', if_false]
      split_ifs <;> (try simp only [Fin.ext_iff, and_true, true_and, not_true_eq_false] at *) <;> first | (exfalso; omega) | simp | rfl
  · intro t _ ht
    have : t.val ≠ l := fun h => ht (Fin.ext h)
    simp only [DeltaColumnMatrix, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  · simp

theorem unipotentCharacter_joinLastColumn {l : ℕ} (hl : 0 < l) (U' : Tri l → Q.y.K) (c : Fin l → Q.y.K) :
    Q.inertBaseUnipotentCharacter (joinLastColumn l U' c) = Q.inertBaseUnipotentCharacter U' * (Q.Dy.ψ (c ⟨l - 1, by omega⟩) : ℂ) := by
  unfold QL.inertBaseUnipotentCharacter
  rw [← Fintype.sum_equiv (triSumLastColumnEquiv l) (fun s => if ((triSumLastColumnEquiv l) s).1.1.val + 1 = ((triSumLastColumnEquiv l) s).1.2.val then
      joinLastColumn l U' c ((triSumLastColumnEquiv l) s) else 0) _ (fun s => rfl), Fintype.sum_sum_type]
  simp only [joinLastColumn_inl, joinLastColumn_inr]
  have e1 : ∀ p : Tri l, ((triSumLastColumnEquiv l) (Sum.inl p)).1.1.val = p.1.1.val := fun p => rfl
  have e2 : ∀ p : Tri l, ((triSumLastColumnEquiv l) (Sum.inl p)).1.2.val = p.1.2.val := fun p => rfl
  have e3 : ∀ i : Fin l, ((triSumLastColumnEquiv l) (Sum.inr i)).1.1.val = i.val := fun i => rfl
  have e4 : ∀ i : Fin l, ((triSumLastColumnEquiv l) (Sum.inr i)).1.2.val = l := fun i => rfl
  simp only [e1, e2, e3, e4]
  rw [Finset.sum_eq_single (⟨l - 1, by omega⟩ : Fin l)]
  · simp only [show l - 1 + 1 = l by omega, if_true, AddChar.map_add_eq_mul, Circle.coe_mul]
  · intro t _ ht
    have : t.val ≠ l - 1 := fun h => ht (Fin.ext h)
    rw [if_neg (by omega)]
  · simp

end ArtinGaloisProofs.InertOrbitStepPositive
