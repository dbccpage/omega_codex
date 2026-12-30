import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ColumnGluing
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnReduction
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

instance sigmaFiniteAdditiveMeasure (Q : QS G) : SigmaFinite Q.D.dx := by have := Q.D.haar; infer_instance
instance auxiliary_property_holds₂ (Q : QS G) : SigmaFinite Q.splitQuotientMeasure := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have e : Q.splitQuotientMeasure = (Real.toNNReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ)))) • Q.D.dx := by
    rw [QS.splitQuotientMeasure, ENNReal.smul_def]; rfl
  rw [e]; infer_instance
instance sigmaFinite_mixM (Q : QS G) (n r j : ℕ) : SigmaFinite (MixedParameterMeasure Q n r j) := by unfold MixedParameterMeasure; infer_instance

def triangularIndexSuccEquiv (a : ℕ) : QL.Tri a ⊕ Fin a ≃ QL.Tri (a + 1) where
  toFun s := match s with
    | .inl p => ⟨(⟨p.1.1.val, Nat.lt_succ_of_lt p.1.1.isLt⟩, ⟨p.1.2.val, Nat.lt_succ_of_lt p.1.2.isLt⟩), by
        have := p.2; simp only [Fin.lt_def] at this ⊢; exact this⟩
    | .inr i => ⟨(⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨a, Nat.lt_succ_self a⟩), by simp only [Fin.lt_def]; exact i.isLt⟩
  invFun p := if h : p.1.2.val < a then
      .inl ⟨(⟨p.1.1.val, by have := p.2; simp only [Fin.lt_def] at this; omega⟩, ⟨p.1.2.val, h⟩),
        by have := p.2; simp only [Fin.lt_def] at this ⊢; exact this⟩
    else .inr ⟨p.1.1.val, by have := p.2; have := p.1.2.isLt; simp only [Fin.lt_def] at *; omega⟩
  left_inv s := by
    rcases s with p | i
    · dsimp only
      rw [dif_pos p.1.2.isLt]
    · dsimp only
      rw [dif_neg (lt_irrefl a)]
  right_inv p := by
    rcases p with ⟨⟨i, m⟩, hp⟩
    by_cases h : m.val < a
    · dsimp only
      rw [dif_pos h]
    · dsimp only
      rw [dif_neg h]
      have hm : m.val = a := by have := m.isLt; omega
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Fin.ext hm.symm

theorem triangularIndexSuccEquiv_inl_fst {a : ℕ} (p : QL.Tri a) : (triangularIndexSuccEquiv a (.inl p)).1.1.val = p.1.1.val := rfl
theorem triangularIndexSuccEquiv_inl_snd {a : ℕ} (p : QL.Tri a) : (triangularIndexSuccEquiv a (.inl p)).1.2.val = p.1.2.val := rfl
theorem triangularIndexSuccEquiv_inr_fst {a : ℕ} (i : Fin a) : (triangularIndexSuccEquiv a (.inr i)).1.1.val = i.val := rfl
theorem triangularIndexSuccEquiv_inr_snd {a : ℕ} (i : Fin a) : (triangularIndexSuccEquiv a (.inr i)).1.2.val = a := rfl

theorem glue_apply_triangularIndexSuccEquiv (Q : QS G) {a : ℕ} (U : QL.Tri a → Q.x.K) (c : Fin a → Q.x.K) (s : QL.Tri a ⊕ Fin a) :
    extendByColumn Q rfl U c (triangularIndexSuccEquiv a s) = Sum.elim U c s := by
  rcases s with p | i
  · unfold extendByColumn
    rw [dif_pos (show (triangularIndexSuccEquiv a (.inl p)).1.2.val < a from p.1.2.isLt)]
    rfl
  · unfold extendByColumn
    rw [dif_neg (show ¬ (triangularIndexSuccEquiv a (.inr i)).1.2.val < a from lt_irrefl a)]
    rfl

theorem split (Q : QS G) (a b : ℕ) (hab : a + 1 = b) (Ψ : (QL.Tri b → Q.x.K) → ℂ)
    (hΨ : Integrable Ψ (Measure.pi fun _ => Q.splitQuotientMeasure)) :
    ∫ U, Ψ U ∂(Measure.pi fun _ => Q.splitQuotientMeasure) =
      ∫ U₀, ∫ c, Ψ (extendByColumn Q hab U₀ c) ∂(Measure.pi fun _ => Q.splitQuotientMeasure) ∂(Measure.pi fun _ => Q.splitQuotientMeasure) := by
  subst hab
  let Φ := (MeasurableEquiv.sumPiEquivProdPi fun _ : QL.Tri a ⊕ Fin a => Q.x.K).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : QL.Tri (a + 1) => Q.x.K) (triangularIndexSuccEquiv a))
  have hΦ : MeasurePreserving Φ ((Measure.pi fun _ : QL.Tri a => Q.splitQuotientMeasure).prod (Measure.pi fun _ : Fin a => Q.splitQuotientMeasure))
      (Measure.pi fun _ : QL.Tri (a + 1) => Q.splitQuotientMeasure) :=
    (measurePreserving_piCongrLeft (fun _ : QL.Tri (a + 1) => Q.splitQuotientMeasure) (triangularIndexSuccEquiv a)).comp
      (measurePreserving_sumPiEquivProdPi_symm fun _ : QL.Tri a ⊕ Fin a => Q.splitQuotientMeasure)
  have hj : ∀ U c, Φ (U, c) = extendByColumn Q rfl U c := fun U c => by
    funext t
    obtain ⟨s, rfl⟩ := (triangularIndexSuccEquiv a).surjective t
    show MeasurableEquiv.piCongrLeft (fun _ : QL.Tri (a + 1) => Q.x.K) (triangularIndexSuccEquiv a) _ (triangularIndexSuccEquiv a s) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply, glue_apply_triangularIndexSuccEquiv]
    rcases s with p | i <;> rfl
  have hi : Integrable (fun z => Ψ (Φ z)) ((Measure.pi fun _ : QL.Tri a => Q.splitQuotientMeasure).prod (Measure.pi fun _ : Fin a => Q.splitQuotientMeasure)) :=
    (hΦ.integrable_comp_emb Φ.measurableEmbedding).mpr hΨ
  rw [← hΦ.integral_comp Φ.measurableEmbedding, integral_prod _ hi]
  simp only [hj]

theorem unitriangularChar_glue (Q : QS G) (m b : ℕ) (hab : m + 1 + 1 = b) (U : QL.Tri (m + 1) → Q.x.K) (c : Fin (m + 1) → Q.x.K) :
    Q.splitUnipotentCharacter (extendByColumn Q hab U c) = Q.splitUnipotentCharacter U * (Q.D.ψ (c ⟨m, Nat.lt_succ_self m⟩) : ℂ) := by
  subst hab
  unfold QS.splitUnipotentCharacter
  rw [← Equiv.sum_comp (triangularIndexSuccEquiv (m + 1)), Fintype.sum_sum_type]
  simp only [glue_apply_triangularIndexSuccEquiv, Sum.elim_inl, Sum.elim_inr, triangularIndexSuccEquiv_inl_fst, triangularIndexSuccEquiv_inl_snd, triangularIndexSuccEquiv_inr_fst, triangularIndexSuccEquiv_inr_snd]
  have hs : (∑ i : Fin (m + 1), if i.val + 1 = m + 1 then c i else 0) = c ⟨m, Nat.lt_succ_self m⟩ := by
    rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
    · simp
    · intro i _ hi
      rw [if_neg]
      intro h'
      exact hi (Fin.ext (by simp only; omega))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hs, AddChar.map_add_eq_mul, Circle.coe_mul]

end ArtinGaloisProofs.ColumnReduction
