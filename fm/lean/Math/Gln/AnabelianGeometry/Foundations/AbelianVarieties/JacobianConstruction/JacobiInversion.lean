import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence

noncomputable section

open Classical

namespace PadicSections.G.JacobiInversion

open PadicSections.G.ThetaVarieties PadicSections.G.JacobianThetaData PadicSections.G.JacobianGoodData PadicSections.G.JacobianThetaDegree

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {C : Cv K Ω}

theorem deg_sum (hF : B.IsFunField Ω C.F) (E : C.Dv) :
    B.degHom Ω C.F E = ∑ V ∈ E.support, E V := by
  change B.HDiv.deg E = _
  unfold B.HDiv.deg Finsupp.sum
  exact Finset.sum_congr rfl fun V _ => by show E V * (V.deg : ℤ) = E V; rw [PadicSections.V.CPDeg1_main Ω C.F hF V]; simp

theorem decomp (hF : B.IsFunField Ω C.F) : ∀ (n : ℕ) (E : C.Dv), (∀ V, 0 ≤ E V) →
    B.degHom Ω C.F E = n → ∃ Q : Fin n → C.CurvePlace₂, ∑ j, Finsupp.single (Q j) (1 : ℤ) = E := by
  have hpos : ∀ E : C.Dv, E ≠ 0 → (∀ V, 0 ≤ E V) → ∃ V, 0 < E V := fun E hE0 hE => by
    obtain ⟨V, hV⟩ := Finsupp.ne_iff.1 hE0
    exact ⟨V, lt_of_le_of_ne (hE V) (Ne.symm hV)⟩
  intro n
  induction n with
  | zero =>
    intro E hE hd
    refine ⟨Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    by_contra hne
    obtain ⟨V, hV⟩ := hpos E (Ne.symm hne) hE
    have hVs : V ∈ E.support := Finsupp.mem_support_iff.2 hV.ne'
    have := Finset.single_le_sum (fun W _ => hE W) hVs
    rw [← deg_sum hF, hd] at this
    push_cast at this
    omega
  | succ n ih =>
    intro E hE hd
    have hE0 : E ≠ 0 := fun h0 => by rw [h0, map_zero] at hd; push_cast at hd; omega
    obtain ⟨V, hV⟩ := hpos E hE0 hE
    obtain ⟨Q', hQ'⟩ := ih (E - Finsupp.single V 1) (fun W => by
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with hW
      · subst hW; omega
      · have := hE W; omega) (by rw [map_sub, hd, deg_single hF]; push_cast; ring)
    refine ⟨Fin.cons V Q', ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hQ']
    abel

end

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {C : Cv K Ω} {D : Dat C}

theorem jac_inv (h : Good p k D) (hGn : PlaceDivisorTowerClause) (Y : C.Dv) (hY : Y ∈ B.DegreeZeroDivisors Ω C.F) :
    ∃ Q : Fin C.g → C.CurvePlace₂, Y - (C.PlaceSumDivisor₂ Q - C.nInf C.g) ∈ B.Prin Ω C.F := by
  have : IsAlgClosed Ω := h.hU.2.2.1
  have hm := h.md.1
  have hdeg : B.degHom Ω C.F (Y + C.nInf C.g) = C.g := by
    rw [map_add, (AddMonoidHom.mem_ker).1 hY, Cv.nInf, map_zsmul, deg_single hm.1]
    simp
  obtain ⟨hfin, hge⟩ := hm.2.1.1 (Y + C.nInf C.g)
  have hdeg' : (Y + C.nInf C.g).deg = C.g := hdeg
  have hpos : 0 < Module.finrank Ω (B.LSp (Y + C.nInf C.g)) := by
    rw [hdeg'] at hge
    omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hf0 : (x : C.F) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hInL := PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 x.2
  obtain ⟨Df, hDf⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω C.F hm.1 (x : C.F) hf0
  have hDfP : Df ∈ B.Prin Ω C.F := ⟨x, hf0, hDf⟩
  have hE : ∀ V, 0 ≤ (Y + C.nInf C.g + Df) V := by
    intro V
    obtain ⟨t0, -, -, ht⟩ := (hGn p K k Ω h.hp h.hU C hm).1 V
    have h1 := hInL V _ ht
    rw [hDf V _ ht] at h1
    have ht0 : 0 < V.1.valuation (t0 - algebraMap Ω C.F (C.vl V t0)) :=
      zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
    rw [zpow_le_zpow_iff_right_of_lt_one₀ ht0 ht.1] at h1
    rw [Finsupp.add_apply]
    linarith
  have hEdeg : B.degHom Ω C.F (Y + C.nInf C.g + Df) = C.g := by
    rw [map_add, hdeg, show B.degHom Ω C.F Df = 0 from PadicSections.K.deg_principal_eq_zero Ω C.F hm.1 Df hDfP, add_zero]
  obtain ⟨Q, hQ⟩ := decomp hm.1 C.g _ hE hEdeg
  refine ⟨Q, ?_⟩
  have e : Y - (C.PlaceSumDivisor₂ Q - C.nInf C.g) = -Df := by
    rw [Cv.PlaceSumDivisor₂, hQ]; abel
  rw [e]
  exact neg_mem hDfP

end PadicSections.G.JacobiInversion
