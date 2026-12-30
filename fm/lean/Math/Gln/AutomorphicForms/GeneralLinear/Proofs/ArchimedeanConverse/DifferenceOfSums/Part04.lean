import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GluingIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferenceOfSumsFourthPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → St_blk → ArchimedeanConverse.CongruenceTranslatePrescribedContent → ContentFunctionRules → St_hk1 → HeckeEigenfunctionContentDifference := by
  intro _ hcmp hblk hln hph hhk k _ _ m T M A u ϖ l hm hT hM fx g1 hu hϖ hl c c' y hN
  have C := hcmp k (m + 1)
  have P := hph k m T M A hm hT hM fx g1
  have hk := hhk k u (m + 1) ϖ hϖ (by omega)
  have lmul : ∀ (v : Pl k) (x y : GL (Fin (m + 1)) (v.adicCompletion k)), lastRow₄ (x * y) = lastRow₄ x ᵥ* y.val :=
    fun v => (hblk _ m 1 0 0).2.2.2.2.2.2
  have key : ∀ h ∈ O1 u (m + 1) ϖ, ContentDifference T M A c c' (y * finitePlaceEmbedding u h.out) =
      l * TranslateValueAtContent T M A c y - ∑ x ∈ hk.1.toFinset, TranslateValueAtContent T M A c (y * finitePlaceEmbedding u x.out) := by
    intro h hh
    obtain ⟨ℓ, hℓ1, hℓ⟩ := hk.2.2.2.2 h hh
    obtain ⟨γ, c1, c2, c3⟩ := hln k m T M y c u ℓ hm hT hM hu hℓ1
    set v := lastRow₄ (gv u (rat γ * y)) with hvdef
    have nv : ‖v‖ = ‖pv u c.val‖ := c2 u hu
    have hc0 : pv u c.val ≠ 0 := (c.isUnit.map (pv u)).ne_zero
    have hv : v ≠ 0 := by
      rw [← norm_ne_zero_iff, nv]; exact norm_ne_zero_iff.2 hc0
    have hh1 : ‖v ᵥ* h.out.val‖ = ‖v‖ / q u := hℓ v _ c3
    obtain ⟨hor, h₀, -, huniq⟩ := hk.2.2.2.1 v hv
    have row : ∀ (x : GL (Fin (m + 1)) (u.adicCompletion k)), lastRow₄ (gv u (rat γ * (y * finitePlaceEmbedding u x))) = v ᵥ* x.val := fun x => by
      rw [← mul_assoc, map_mul, lmul, (C.jF u x).2.1]
    have row' : ∀ (x : GL (Fin (m + 1)) (u.adicCompletion k)) w, w ≠ u → lastRow₄ (gv w (rat γ * (y * finitePlaceEmbedding u x))) = lastRow₄ (gv w (rat γ * y)) := fun x w hw => by
      rw [← mul_assoc, map_mul, (C.jF u x).2.2 w hw, mul_one]
    have coh : IsLastRowContentOff T (rat γ * (y * finitePlaceEmbedding u h.out)) c' := fun w hw => by
      by_cases e : w = u
      · subst e; rw [row, hh1, nv, hN.1]
      · rw [row' _ w e, c2 w hw, hN.2 w e]
    have cox : ∀ x ∈ O1 u (m + 1) ϖ, x ≠ h → IsLastRowContentOff T (rat γ * (y * finitePlaceEmbedding u x.out)) c := fun x hx hxh w hw => by
      by_cases e : w = u
      · subst e
        rw [row]
        rcases hor x hx with h1 | h1
        · rw [h1, nv]
        · exact absurd ((huniq x ⟨hx, h1⟩).trans (huniq h ⟨hh, hh1⟩).symm) hxh
      · rw [row' _ w e, c2 w hw]
    have e0 : TranslateValueAtContent T M A c y = A (rat γ * y) := ((P c y).1 γ c1).1 c2
    have hs : ∑ x ∈ hk.1.toFinset, A (rat γ * y * finitePlaceEmbedding u x.out) = l * A (rat γ * y) := by
      rw [← hl (rat γ * y)]
      exact (finsum_mem_eq_finite_toFinset_sum _ hk.1).symm
    have ht : ∀ x ∈ hk.1.toFinset, A (rat γ * y * finitePlaceEmbedding u x.out) =
        TranslateValueAtContent T M A c (y * finitePlaceEmbedding u x.out) + if x = h then ContentDifference T M A c c' (y * finitePlaceEmbedding u h.out) else 0 := by
      intro x hx
      have hx' : x ∈ O1 u (m + 1) ϖ := hk.1.mem_toFinset.1 hx
      by_cases e : x = h
      · subst e
        rw [if_pos rfl, ContentDifference, ((P c' _).1 γ c1).1 coh, mul_assoc]; ring
      · rw [if_neg e, add_zero, ((P c _).1 γ c1).1 (cox x hx' e), mul_assoc]
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_ite_eq' , if_pos (hk.1.mem_toFinset.2 hh), ← e0] at hs
    rw [← hs]; ring
  intro h hh h' hh'
  rw [key h hh, key h' hh']

end GeneralLinearForms.Proofs₂.DifferenceOfSumsFourthPart
