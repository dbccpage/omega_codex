import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties CharacterProjectionAdditive ProjectionEigenSubmodule

theorem fixedFormsDualClasses_of_mittagLeffler (hFix : CartierFixedBasis) (hCo : ComplementBasis) (hDual : ClassesWithPrescribedPairing) (hTvD : MittagLefflerDescent) (hRs : ResidueStatement)
    (hCa0 : CartierOperatorStatement) (hAu0 : CurveAutomorphismProperties) : FixedFormsDualClasses := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ G _ _ ρ ε hG hρ hOd T
  have : CharP K p := hU.1
  have hcF : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hCa := hCa0 p K k Ω hp hU C hC Δ
  set n := Fintype.card G
  have hn0 : (n : C.F) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff C.F p]; exact hG
  obtain ⟨m, h, hh, hli, hsp⟩ := hFix p K k Ω hp hU C hC Δ G ρ ε hG hρ hOd
  obtain ⟨r, h', hh', hli', hsp'⟩ := hCo p K k Ω hp hU C hC Δ G ρ ε hG hρ hOd
  have hES : Submodule.span Ω (Set.range h) ≤ EigenSubmodule₂ Δ ρ ε (n : Ω) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    show Δ.eh ρ ε (h i) = (n : Ω) • h i
    rw [(hh i).2.2.2, Nat.cast_smul_eq_nsmul]
  have hES' : Submodule.span Ω (Set.range h') ≤ EigenSubmodule₂ Δ ρ ε 0 := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    show Δ.eh ρ ε (h' i) = (0 : Ω) • h' i
    rw [(hh' i).2.2, zero_smul]
  have hdisj : Disjoint (Submodule.span Ω (Set.range h)) (Submodule.span Ω (Set.range h')) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have e1 : Δ.eh ρ ε x = (n : Ω) • x := hES hx
    have e2 : Δ.eh ρ ε x = (0 : Ω) • x := hES' hx'
    rw [e2, zero_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at e1
    exact (mul_eq_zero.1 e1.symm).resolve_left hn0
  let u : Fin m ⊕ Fin r → C.F := Sum.elim h h'
  have hu : ∀ l, u l ∈ Δ.FormsWithBoundedPoles 0 ∧ u l ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
    rintro (i | i)
    · exact ⟨(hh i).1, (hh i).2.1⟩
    · exact ⟨(hh' i).1, (hh' i).2.1⟩
  have hliu : LinearIndependent Ω u := hli.sum_type hli' hdisj
  let c : Fin m → Fin m ⊕ Fin r → Ω := fun i => Sum.elim (fun j => if i = j then 1 else 0) 0
  have hc : ∀ i l, c i l ∈ k0 K k Ω := by
    intro i l
    rcases l with j | j
    · show (if i = j then (1 : Ω) else 0) ∈ k0 K k Ω
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact zero_mem _
  choose ξ hξX hξT hξv using fun i => hDual p K k Ω hp hU C hC Δ (Fin m ⊕ Fin r) u hu hliu (c i)
    (hc i) T
  have hξh : ∀ i j, Δ.pr (ξ i) (h j) = if i = j then 1 else 0 := fun i j => hξv i (Sum.inl j)
  have hξh' : ∀ i j, Δ.pr (ξ i) (h' j) = 0 := fun i j => hξv i (Sum.inr j)
  have hkill' : ∀ i, ∀ w ∈ Submodule.span Ω (Set.range h'), Δ.pr (ξ i) w = 0 := by
    intro i w hw
    have : Submodule.span Ω (Set.range h') ≤ LinearMap.ker (ResiduePairingLinearMap hp hU hC Δ (ξ i)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      exact hξh' i j
    exact this hw
  have hCaS' : ∀ w ∈ Δ.FormsWithBoundedPoles 0, Δ.eh ρ ε w = 0 → Δ.eh ρ ε (Δ.CartierOperator p w) = 0 ∧ Δ.CartierOperator p w ∈ Δ.FormsWithBoundedPoles 0 := by
    intro w hw he
    refine ⟨?_, ?_⟩
    · rw [← cartier_characterSum_comm hCa0 hAu0 hp hU hC Δ ρ ε hρ, he]
      have h0 := hCa.2.1.1 0 0
      rw [add_zero] at h0
      exact (left_eq_add.1 h0).symm ▸ rfl
    · have := hCa.2.2.2.2.1 0 w (by simpa using hw)
      exact this
  have hfrob : ∀ i, ∀ w ∈ Δ.FormsWithBoundedPoles (-0), Δ.pr (FrobeniusValues p (ξ i) - ξ i) w = 0 := by
    intro i w hw
    rw [neg_zero] at hw
    let g : C.F →ₗ[Ω] Ω := ResiduePairingLinearMap hp hU hC Δ (FrobeniusValues p (ξ i)) -
      ResiduePairingLinearMap hp hU hC Δ (ξ i)
    have hg : ∀ x, g x = Δ.pr (FrobeniusValues p (ξ i) - ξ i) x := fun x => by
      show Δ.pr _ x - Δ.pr _ x = _
      rw [residuePairing_sub_left hp hU hC Δ]
    rw [← hg]
    have hew := characterSum_characterSum hAu0 p K k Ω hp hU C hC Δ ρ ε hρ hOd w
    have hεw := characterSum_mem_regularForms hAu0 p K k Ω hp hU C hC Δ ρ ε hρ w hw
    set x := ((n : Ω)⁻¹) • Δ.eh ρ ε w with hx
    have hcΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
    have hn0' : (n : Ω) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hG
    have hxS : x ∈ Submodule.span Ω (Set.range h) := by
      refine hsp x (Submodule.smul_mem _ _ hεw) ?_
      rw [hx, eh_map_smul, hew, smul_comm]
    have hyS : w - x ∈ Submodule.span Ω (Set.range h') := by
      refine hsp' _ (Submodule.sub_mem _ hw (Submodule.smul_mem _ _ hεw)) ?_
      rw [eh_map_sub, hx, eh_map_smul, hew, ← Nat.cast_smul_eq_nsmul Ω, smul_smul,
        inv_mul_cancel₀ hn0', one_smul, sub_self]
    have hg1 : Submodule.span Ω (Set.range h) ≤ LinearMap.ker g := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      show g (h j) = 0
      rw [hg, residuePairing_sub_left hp hU hC Δ, pairing_frobenius_eq_cartier_pow hCa0 hp hU hC Δ, (hh j).2.2.1, hξh]
      split_ifs
      · rw [one_pow, sub_self]
      · rw [zero_pow hp.ne_zero, sub_self]
    have hg2 : Submodule.span Ω (Set.range h') ≤ LinearMap.ker g := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      show g (h' j) = 0
      rw [hg, residuePairing_sub_left hp hU hC Δ, pairing_frobenius_eq_cartier_pow hCa0 hp hU hC Δ, hξh']
      obtain ⟨e1, e2⟩ := hCaS' (h' j) (hh' j).1 (hh' j).2.2
      rw [hkill' i _ (hsp' _ e2 e1), zero_pow hp.ne_zero, sub_self]
    have e : w = x + (w - x) := by abel
    rw [e, map_add, hg1 hxS, hg2 hyS, add_zero]
  have hfex : ∀ i, ∃ f ∈ C.FunctionSubfieldOver (k0 K k Ω), IsCongruentModAdeles C 0 (FrobeniusValues p (ξ i) - ξ i) f := by
    intro i
    obtain ⟨φ, hφ⟩ := (((hRs p K k Ω hp hU C hC Δ).2.2.2 0).1 (FrobeniusValues p (ξ i) - ξ i)).2
      (hfrob i)
    refine hTvD p K k Ω hp hU C hC _ (fun U => ?_) (fun U hU' => ?_) φ hφ
    · rw [Finsupp.sub_apply]
      refine sub_mem ?_ ((hξX i U).1)
      unfold FrobeniusValues
      rw [Finsupp.onFinset_apply]
      split_ifs
      · exact zero_mem _
      · exact pow_mem (hξX i U).1 p
    · have hs : (FrobeniusValues p (ξ i) - ξ i).support ⊆ (ξ i).support :=
        Finsupp.support_sub.trans (Finset.union_subset Finsupp.support_onFinset_subset le_rfl)
      exact (hξX i U).2 (Finsupp.mem_support_iff.1 (hs hU'))
  choose f hfk hfT using hfex
  refine ⟨m, h, ξ, f, fun i => ⟨(hh i).1, (hh i).2.1⟩, fun i => ⟨hξX i, hξT i⟩, hξh, ?_,
    fun i => ⟨hfk i, hfT i⟩, hsp⟩
  intro i w hw he
  exact hkill' i w (hsp' w hw he)

end PadicSections.G.Mv
