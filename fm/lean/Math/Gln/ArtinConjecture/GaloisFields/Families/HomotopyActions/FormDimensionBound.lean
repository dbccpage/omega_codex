import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FormOccurrence
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)

lemma By_le_GE (i : ℕ) : ∀ x ∈ C.Bc (f.comp (prT D c n)) i, x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i := by
  intro x hx
  refine ⟨?_, fun t => ⟨0, by rw [pow_zero, Matrix.one_mulVec]; exact hx⟩⟩
  show matrixFamilyAtPoint (f.comp (prT D c n)) (fun m => C.d m i) *ᵥ x = 0
  cases i with
  | zero =>
    have h0 : x = 0 := (Submodule.mem_bot _).1 hx
    rw [h0, Matrix.mulVec_zero]
  | succ j =>
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hx
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ArtinGaloisProofs.F8E_7a.matrixAtPoint_comp_levelProj_padic, ArtinGaloisProofs.F8E_7a.matrixAtPoint_comp_levelProj_padic,
      Matrix.submatrix_mul_equiv, ← Matrix.map_mul, C.dd, Matrix.map_zero _ (map_zero _)]
    simp

lemma of_dimH2 (i : ℕ) (h : 0 < C.dimH2 (f.comp (prT D c n)) i) : C.OccursInDegree i (f.comp (prT D c n)) := by
  by_contra hc
  have hle : Submodule.span (Ql B.p) (C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i) ≤ C.Bc (f.comp (prT D c n)) i :=
    Submodule.span_le.2 fun x hx => Classical.byContradiction fun hb => hc ⟨x, hx, hb⟩
  have := Submodule.finrank_mono hle
  exact absurd h (not_lt.2 (Nat.sub_eq_zero_iff_le.2 this).le)

lemma not_occ_of_dimH2_eq_zero (i : ℕ) (h : C.dimH2 (f.comp (prT D c n)) i = 0) : ¬ C.OccursInDegree i (f.comp (prT D c n)) := by
  rintro ⟨x, hx, hxB⟩
  have hle : C.Bc (f.comp (prT D c n)) i ≤ Submodule.span (Ql B.p) (C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i) :=
    fun z hz => Submodule.subset_span (By_le_GE C f i z hz)
  have he := Submodule.eq_of_le_of_finrank_le hle (Nat.sub_eq_zero_iff_le.1 h)
  apply hxB
  have hm : x ∈ Submodule.span (Ql B.p) (C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i) := Submodule.subset_span hx
  rw [← he] at hm
  exact hm

theorem H0_form_of : MuZero → FormDim → SpecializedCohomologyLowDegrees → CmpHIn → FormPartHeckeIrreducible → H0_form := by
  intro hM hF h53 hC hI B D c W0 C hOK hS n χ φ f y hμ hform hsp hev hy
  subst hy
  obtain ⟨hN, hNe⟩ := hOK
  have hm := hM B D χ hμ
  have hcu : RamanujanSelberg.IsCuspForm φ := hform.1
  have hL : χ.Lev n := hform.2.1
  obtain ⟨hlow, hdeg⟩ := (h53 B D c W0 C hNe hN hS n χ f φ hμ hm hL hcu hsp hev).1 hform
  obtain ⟨d, hd0, hd⟩ := hF B D hNe hN n χ φ hform hsp
  refine ⟨fun i hi => not_occ_of_dimH2_eq_zero C f i (hlow i hi), of_dimH2 C f D.β (hd0.trans_eq (hdeg d hd).symm), ?_⟩
  intro W hB hG hst
  obtain ⟨πU, hπ, c0, h1⟩ := hC B D c W0 C hNe hN hS n χ f φ hμ hm hL hcu hsp hev
  obtain ⟨c1, h2⟩ := hI B D c W0 hNe hN n χ f φ hμ hm hform hsp hev πU hπ
  obtain ⟨o, ψ, hψ, ι, hin, hsur, hker, hop⟩ := h1 (c0 + c1) (by omega)
  have hWle : W.map ι ≤ UnitPartEigenspace o D.β := by
    rintro z ⟨x, hx, rfl⟩
    exact hin x (hG x hx)
  have hWst : ∀ h, ∀ z ∈ W.map ι, cohomologyEndomorphism D.β (cochainMapOfHom D (ψ h)) z ∈ W.map ι := by
    rintro h z ⟨x, hx, rfl⟩
    exact ⟨C.hY (f.comp (prT D c n)) h D.β *ᵥ x, hst h x hx, hop h x (hG x hx)⟩
  rcases h2 (c0 + c1) (by omega) o ψ hψ (W.map ι) hWle hWst with h | h
  · refine Or.inl fun x hx => ?_
    have h0 : ι x = 0 := by
      have hmem : ι x ∈ W.map ι := Submodule.mem_map_of_mem hx
      rwa [h, Submodule.mem_bot] at hmem
    have hh : x - 0 ∈ C.Bc (f.comp (prT D c n)) D.β :=
      (hker x (hG x hx) 0 (hG 0 W.zero_mem)).1 (h0.trans (map_zero ι).symm)
    rwa [sub_zero] at hh
  · refine Or.inr fun x hx => ?_
    have hmem : ι x ∈ W.map ι := h.symm ▸ hin x hx
    obtain ⟨w, hw, e⟩ := Submodule.mem_map.1 hmem
    have hB' := hB _ ((hker x hx w (hG w hw)).1 e.symm)
    exact sub_add_cancel x w ▸ W.add_mem hB' hw

end ArtinGaloisProofs.FormOccurrence
