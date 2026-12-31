import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix

namespace ArtinAllFieldsLemmas.KoszulModelRhoShift
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsProofs.P3_11.KosM ArtinAllFieldsProofs.P3_11.KosC ArtinAllFieldsProofs.P3_11.KosQ AutomorphicCohomology.UnipotentRadicalStructureProof

theorem rhoShift_eq_wr_zero {n : ℕ} (w : Fin n → ℤ) : KosA.rs w = wr w 0 := by
  funext x; simp [KosA.rs, wr]

theorem rhoShift_append_castAdd {a b : ℕ} (u : Fin a → ℤ) (v : Fin b → ℤ) (x : Fin a) :
    KosA.rs (Fin.append u v) (Fin.castAdd b x) = wr u b x := by
  have h := x.isLt
  simp only [KosA.rs, wr, Fin.append_left, Fin.val_castAdd]
  omega

theorem rhoShift_append_natAdd {a b : ℕ} (u : Fin a → ℤ) (v : Fin b → ℤ) (y : Fin b) :
    KosA.rs (Fin.append u v) (Fin.natAdd a y) = wr v 0 y := by
  have h := y.isLt
  simp only [KosA.rs, wr, Fin.append_right, Fin.val_natAdd]
  omega

theorem rhoShift_append {a b : ℕ} (u : Fin a → ℤ) (v : Fin b → ℤ) :
    KosA.rs (Fin.append u v) = Fin.append (wr u b) (wr v 0) := by
  funext k
  induction k using Fin.addCases with
  | left x => rw [rhoShift_append_castAdd, Fin.append_left]
  | right y => rw [rhoShift_append_natAdd, Fin.append_right]

theorem map_rhoShift_append {a b : ℕ} (u : Fin a → ℤ) (v : Fin b → ℤ) :
    Multiset.map (KosA.rs (Fin.append u v)) Finset.univ.val =
      Multiset.map (wr u b) Finset.univ.val + Multiset.map (wr v 0) Finset.univ.val := by
  simp [rhoShift_append, Fin.univ_val_map, List.ofFn_fin_append]

theorem glue_of (hA : KostantHalfMultiBlock) (hBr : KoszulBlockDifferentialEq) {E : CharactersWithLocalConditions.Fld} [NumberField E] [NumberField.IsTotallyComplex E] {a b : ℕ}
    (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (l₁ : ArtinGalois.RCt.WeightWithModels E a) (l₂ : ArtinGalois.RCt.WeightWithModels E b) (i : ℕ)
    (hgl : (∀ t, GlRel (EbM l t)) ∧ BlocksCommute (EbM l)) (hhw : IsJointIrreducibleHighestWeight (EbM l) fun t => l.a (eT E t))
    (ψ : Finset (Fin (rE E * (a * b))) × l.δ → ℂ)
    (hdeg : Deg i ψ) (hc : koszulOperatorMatrix (KoszulModelOperators l) *ᵥ ψ = 0) (hnb : ∀ u, koszulOperatorMatrix (KoszulModelOperators l) *ᵥ u ≠ ψ)
    (hw : (∀ t x, GxM (EbM l) t x x (toF ψ) = (muA l₁ l₂ t (Fin.castAdd b x) : ℂ) • toF ψ) ∧
      (∀ t y, GyM (EbM l) t y y (toF ψ) = (muA l₁ l₂ t (Fin.natAdd a y) : ℂ) • toF ψ) ∧
      (∀ t x x', x < x' → GxM (EbM l) t x x' (toF ψ) = 0) ∧
      (∀ t y y', y < y' → GyM (EbM l) t y y' (toF ψ) = 0)) :
    (∀ τ : E →+* ℂ, Multiset.map (wr (l.a τ) 0) Finset.univ.val =
      Multiset.map (wr (l₁.a τ) b) Finset.univ.val + Multiset.map (wr (l₂.a τ) 0) Finset.univ.val) ∧
    i = ∑ τ : E →+* ℂ, (Finset.univ.filter fun q : Fin a × Fin b =>
      wr (l₁.a τ) b q.1 < wr (l₂.a τ) 0 q.2).card := by
  have hbr : ∀ u : Finset (Fin (rE E * (a * b))) × l.δ → ℂ,
      toF (koszulOperatorMatrix (KoszulModelOperators l) *ᵥ u) = multiBlockKoszulDifferential (EbM l) (toF u) :=
    fun u => hBr (rE E) a b l.δ (fun t => Ebm l (eT E t)) u
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have key := hA (l.δ → ℂ) (rE E) a b (EbM l) (fun t => l.a (eT E t)) (muA l₁ l₂) i (toF ψ) hgl.1 hgl.2 hhw
    (fun S hS => funext fun p => hdeg S p hS)
    (by rw [← hbr, hc]; rfl)
    (fun χ hχ => hnb (fun P => χ P.1 P.2) (by
      have e := (hbr fun P => χ P.1 P.2).trans hχ
      funext P
      exact congrFun (congrFun e P.1) P.2))
    h1 h2 h3 h4
  refine ⟨fun τ => ?_, ?_⟩
  · have h := key.1 ((eT E).symm τ)
    simp only [muA, Equiv.apply_symm_apply] at h
    rw [map_rhoShift_append, rhoShift_eq_wr_zero] at h
    exact h.symm
  · rw [key.2]
    refine Fintype.sum_equiv (eT E) _ _ fun t => ?_
    simp only [muA, rhoShift_append_castAdd, rhoShift_append_natAdd]

end ArtinAllFieldsLemmas.KoszulModelRhoShift

namespace ArtinAllFieldsProofs.P3_11
open KosG KosC KosM KosQ KosA

theorem glJ_holds : ArtinAllFieldsProofs.P3_11.GlJ := by
  unfold ArtinAllFieldsProofs.P3_11.GlJ
  intro hA hDer hCj hCh hGl hHw hDUL hBr hLevD hLeviBorelEigenvectorWeight hComm hExt hTr hCR hRc hLR hM
  intro E _ _ a b l κ _ _ U W' hlv i δ'' _ _ W'' z hmod l₁ l₂ P P' hP hint
  obtain ⟨zc, z1, z2, z3⟩ := hM hCh hDUL E a b l κ U W' hlv i δ'' W'' z hmod
  obtain ⟨ψ, hdeg, hc, hnb, hbor⟩ := hExt hTr hCR hRc hLR (hComm) hCj E a b l i δ'' W'' zc z1 z2 z3 l₁ l₂ P P' hP hint
  exact ArtinAllFieldsLemmas.KoszulModelRhoShift.glue_of hA hBr l l₁ l₂ i (hGl hDer E (a + b) l) (hHw hDer E (a + b) l) ψ hdeg hc hnb
    (hLeviBorelEigenvectorWeight hLevD E a b l l₁ l₂ ψ hbor)

end ArtinAllFieldsProofs.P3_11
