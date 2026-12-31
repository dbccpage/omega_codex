import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

abbrev StrictUpperIndexPair₂ (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def sgF : StrictUpperIndexPair₂ m ⊕ Fin m → StrictUpperIndexPair₂ (m + 1)
  | Sum.inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.2 p.2⟩
  | Sum.inr j => ⟨(j.castSucc, Fin.last m), Fin.castSucc_lt_last j⟩

theorem bijective_strictUpperIndexPair_succ : Function.Bijective (sgF : StrictUpperIndexPair₂ m ⊕ Fin m → StrictUpperIndexPair₂ (m + 1)) := by
  constructor
  · rintro (⟨⟨a, b⟩, h⟩ | j) (⟨⟨a', b'⟩, h'⟩ | j') e
    · simp only [sgF, Subtype.mk.injEq, Prod.mk.injEq, Fin.castSucc_inj] at e
      obtain ⟨rfl, rfl⟩ := e; rfl
    · simp only [sgF, Subtype.mk.injEq, Prod.mk.injEq] at e
      exact absurd e.2 (Fin.castSucc_lt_last _).ne
    · simp only [sgF, Subtype.mk.injEq, Prod.mk.injEq] at e
      exact absurd e.2.symm (Fin.castSucc_lt_last _).ne
    · simp only [sgF, Subtype.mk.injEq, Prod.mk.injEq, Fin.castSucc_inj] at e
      rw [e.1]
  · rintro ⟨⟨a, b⟩, h⟩
    have ha : a ≠ Fin.last m := fun e => by
      subst e; exact absurd (Fin.le_last b) (not_le.2 h)
    obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha
    by_cases hb : b = Fin.last m
    · subst hb; exact ⟨Sum.inr a', rfl⟩
    · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 hb
      exact ⟨Sum.inl ⟨(a', b'), Fin.castSucc_lt_castSucc_iff.1 h⟩, rfl⟩

def indexSuccEquiv : StrictUpperIndexPair₂ m ⊕ Fin m ≃ StrictUpperIndexPair₂ (m + 1) := Equiv.ofBijective sgF bijective_strictUpperIndexPair_succ
def glue (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) : StrictUpperIndexPair₂ (m + 1) → 𝕜 := fun p => Sum.elim u b (indexSuccEquiv.symm p)
theorem glue_s (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) (s) : glue u b (sgF s) = Sum.elim u b s := by
  have : indexSuccEquiv.symm (sgF s) = s := indexSuccEquiv.symm_apply_apply s
  rw [glue, this]

section ent
variable (h1 : ∀ u : StrictUpperIndexPair₂ m → 𝕜, Uni (nN u) ∧ cN (nN u) = u) (h2 : ∀ u : StrictUpperIndexPair₂ (m + 1) → 𝕜, Uni (nN u) ∧ cN (nN u) = u)
include h2
theorem N_l (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) (c : Fin (m + 1)) : (nN (glue u b)).val (Fin.last m) c = if Fin.last m = c then 1 else 0 :=
  (h2 _).1 _ _ (Fin.le_last c)
theorem N_cl (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) (i : Fin m) : (nN (glue u b)).val i.castSucc (Fin.last m) = b i := by
  have := congrFun (h2 (glue u b)).2 (sgF (Sum.inr i))
  rw [glue_s] at this; exact this
include h1
theorem N_cc (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) (i k : Fin m) : (nN (glue u b)).val i.castSucc k.castSucc = (nN u).val i k := by
  by_cases h : i < k
  · have := congrFun (h2 (glue u b)).2 (sgF (Sum.inl ⟨(i, k), h⟩))
    rw [glue_s] at this
    exact this.trans (congrFun (h1 u).2 ⟨(i, k), h⟩).symm
  · rw [(h2 _).1 _ _ (Fin.castSucc_le_castSucc_iff.2 (not_lt.1 h)), (h1 _).1 _ _ (not_lt.1 h)]
    simp
theorem nN_glue (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) (a : GL (Fin m) 𝕜) :
    (nN (glue u b)).val * (up m.le_succ a).val = of (AppendLastRow el (AppendLastColumn₂ (of.symm ((nN u).val * a.val)) b)) := by
  have hne : ∀ i : Fin m, Fin.last m ≠ i.castSucc := fun i => (Fin.castSucc_lt_last i).ne'
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) r <;> refine Fin.lastCases ?_ (fun j => ?_) c
  · simp [N_l h2, upper_left_embedding_last_last, up_cl, el]
  · simp [N_l h2, up_lc, hne, el]
  · simp [N_cl h2, upper_left_embedding_last_last, up_cl]
  · simp [N_cl h2, N_cc h1 h2, up_lc, up_cc, Matrix.mul_apply]
end ent

variable [MeasurableSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ]

theorem mp_glue : MeasurePreserving (fun p : (StrictUpperIndexPair₂ m → 𝕜) × (Fin m → 𝕜) => glue p.1 p.2)
    ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  have h := (measurePreserving_piCongrLeft (fun _ : StrictUpperIndexPair₂ (m + 1) => μ) indexSuccEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : StrictUpperIndexPair₂ m ⊕ Fin m => μ))
  have e : (fun p : (StrictUpperIndexPair₂ m → 𝕜) × (Fin m → 𝕜) => glue p.1 p.2) = (MeasurableEquiv.piCongrLeft (fun _ : StrictUpperIndexPair₂ (m + 1) => 𝕜) indexSuccEquiv) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : StrictUpperIndexPair₂ m ⊕ Fin m => 𝕜)).symm := by
    funext p q
    obtain ⟨s, rfl⟩ := indexSuccEquiv.surjective q
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    have : glue p.1 p.2 (indexSuccEquiv s) = Sum.elim p.1 p.2 s := glue_s _ _ s
    rw [this]
    cases s <;> rfl
  rw [e]; exact h

def SnocRow {k l : ℕ} (y : Fin l → 𝕜) (Z : Fin k → Fin l → 𝕜) : Fin (k + 1) → Fin l → 𝕜 := fun a => Fin.lastCases (motive := fun _ => Fin l → 𝕜) y Z a

instance (k l : ℕ) : SigmaFinite (muM μ k l) := by unfold muM; infer_instance

theorem mp_rows (k l : ℕ) : MeasurePreserving (fun p : (Fin l → 𝕜) × (Fin k → Fin l → 𝕜) => SnocRow p.1 p.2)
    ((Measure.pi fun _ => μ).prod (muM μ k l)) (muM μ (k + 1) l) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => Measure.pi fun _ : Fin l => μ) (Fin.last k)).symm
  have e : (fun p : (Fin l → 𝕜) × (Fin k → Fin l → 𝕜) => SnocRow p.1 p.2) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin l → 𝕜) (Fin.last k)).symm := by
    funext p a
    show _ = Fin.insertNth (α := fun _ : Fin (k + 1) => Fin l → 𝕜) (Fin.last k) p.1 p.2 a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp [SnocRow]
    · rw [← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]; simp [SnocRow, Fin.succAbove_last_apply]
  rw [e]; exact h

theorem lint_N (f : (StrictUpperIndexPair₂ (m + 1) → 𝕜) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v, f v ∂(Measure.pi fun _ => μ) = ∫⁻ u, ∫⁻ b, f (glue u b) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) := by
  rw [← (mp_glue μ).lintegral_comp hf]
  exact lintegral_prod _ (hf.comp (mp_glue μ).measurable).aemeasurable

theorem lint_M (Φ : Mx (m + 1) 𝕜 → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ X, Φ X ∂muM μ (m + 1) (m + 1) = ∫⁻ y, ∫⁻ Z, Φ (AppendLastRow y Z) ∂muM μ m (m + 1) ∂(Measure.pi fun _ => μ) := by
  rw [← (mp_rows μ m (m + 1)).lintegral_comp hΦ]
  exact lintegral_prod _ (hΦ.comp (mp_rows μ m (m + 1)).measurable).aemeasurable

theorem measurePreserving_appendLastColumn (ht : ∀ k l, MeasurePreserving (fun (x : Fin k → Fin l → 𝕜) a b => x b a) (muM μ k l) (muM μ l k)) :
    MeasurePreserving (fun p : (Fin m → 𝕜) × Mx m 𝕜 => AppendLastColumn₂ p.2 p.1) ((Measure.pi fun _ => μ).prod (muM μ m m)) (muM μ m (m + 1)) := by
  have h := (ht (m + 1) m).comp ((mp_rows μ m m).comp ((MeasurePreserving.id (Measure.pi fun _ : Fin m => μ)).prod (ht m m)))
  have e : (fun p : (Fin m → 𝕜) × Mx m 𝕜 => AppendLastColumn₂ p.2 p.1) = (fun (x : Fin (m + 1) → Fin m → 𝕜) a b => x b a) ∘
      ((fun p : (Fin m → 𝕜) × (Fin m → Fin m → 𝕜) => SnocRow p.1 p.2) ∘ Prod.map id (fun (x : Fin m → Fin m → 𝕜) a b => x b a)) := by
    funext p i j
    refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [SnocRow]
  rw [e]; exact h

theorem lint_Z (ht : ∀ k l, MeasurePreserving (fun (x : Fin k → Fin l → 𝕜) a b => x b a) (muM μ k l) (muM μ l k))
    (Ψ : (Fin m → Fin (m + 1) → 𝕜) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ Z, Ψ Z ∂muM μ m (m + 1) = ∫⁻ x, ∫⁻ b, Ψ (AppendLastColumn₂ x b) ∂(Measure.pi fun _ => μ) ∂muM μ m m := by
  rw [← (measurePreserving_appendLastColumn μ ht).lintegral_comp hΨ]
  exact lintegral_prod_symm _ (hΨ.comp (measurePreserving_appendLastColumn μ ht).measurable).aemeasurable
end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
