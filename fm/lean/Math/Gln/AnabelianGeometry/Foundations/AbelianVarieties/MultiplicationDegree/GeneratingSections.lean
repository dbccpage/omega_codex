import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GeneratingRatios

noncomputable section

open Classical

namespace PadicSections.G.SectionGeneratorExistence

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.SectionRatioAlgebraic PadicSections.G.SectionGeneratorsGradedCount PadicSections.G.SectionPowerFiniteSup PadicSections.G.SectionGeneratorData
  IntermediateField

theorem basePointFreeSectionGenerators_of (hPp : MultiplicationByIntegerProperty) : BasePointFreeSectionGenerators := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT Z
  have hc0 := Products₂.c0 p K k Ω hp hU
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hc0.1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hS : ∀ (N : ℕ) (F : Finset T.M), 2 ≤ N →
      ∃ B : Fin N → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0 :=
    fun N F hN => (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.2.2 N 0 F hN hF0
  have hmul : ∀ (n n' : ℕ) (f f' : T.M → Ω), 2 ≤ n → 2 ≤ n' → f ∈ T.Sec (k0 K k Ω) n 0 →
      f' ∈ T.Sec (k0 K k Ω) n' 0 → f * f' ∈ T.Sec (k0 K k Ω) (n + n') 0 := by
    intro n n' f f' hn hn' hf hf'
    have := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.1 n n' 0 0 f f' hn hn' hF0 hF0 hf hf'
    rwa [add_zero] at this
  have hQs : ∀ (Nn : ℕ) (f g : T.M → Ω), 2 ≤ Nn → f ∈ T.Sec (k0 K k Ω) Nn 0 →
      g ∈ T.Sec (k0 K k Ω) Nn 0 → g Z ≠ 0 → f Z / g Z ∈ SectionRatioField K k Ω T Z :=
    fun Nn f g hN hf hg hgZ => le_sup_right (a := k0 K k Ω)
      (subset_adjoin K _ ⟨Nn, f, g, hN, hf, hg, hgZ, rfl⟩)
  obtain ⟨q, Nq, fq, gq, hq, hQ⟩ := gens_data hPp hp hU T hT Z
  obtain ⟨m, hm, hmp⟩ := m_cop hp
  obtain ⟨N, ψ, hψ, hψ0, -⟩ := Products₂.ps p K k Ω hp hU h T hT m hm hmp
  have hm4 : 4 ≤ m ^ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> norm_num
  have hm2 : 2 ≤ m ^ 2 := le_trans (by norm_num) hm4
  obtain ⟨j0, hj0⟩ := hψ0 Z
  set e := 1 + ∑ i, Nq i with he
  set M := m ^ 2 * e with hMdef
  have he1 : 1 ≤ e := by omega
  have hM2 : 2 ≤ M := le_trans hm2 (Nat.le_mul_of_pos_right _ he1)
  have hNqM : ∀ i, Nq i + 2 ≤ M := by
    intro i
    have h1 : Nq i ≤ ∑ j, Nq j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : 4 * e ≤ M := Nat.mul_le_mul_right e hm4
    omega
  have hpad : ∀ i, ∃ B : Fin (M - Nq i) → T.M, (∀ l, T.IsFixedOverSubfield (k0 K k Ω) (B l)) ∧ ∑ l, B l = 0 ∧
      T.ThetaTranslateProduct B Z ≠ 0 := by
    intro i
    obtain ⟨B, hB, hBs, hBZ⟩ := hS (M - Nq i) {Z} (by have := hNqM i; omega)
    exact ⟨B, hB, hBs, hBZ Z (Finset.mem_singleton_self Z)⟩
  choose Bq hBq hBqs hBqZ using hpad
  have hDq : ∀ i, T.ThetaTranslateProduct (Bq i) ∈ T.Sec (k0 K k Ω) (M - Nq i) 0 := by
    intro i
    have := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).1 (M - Nq i) (Bq i)
      (by have := hNqM i; omega) (hBq i)
    rwa [hBqs i] at this
  have hprod : ∀ (i : Fin q) (f : T.M → Ω), f ∈ T.Sec (k0 K k Ω) (Nq i) 0 →
      f * T.ThetaTranslateProduct (Bq i) ∈ T.Sec (k0 K k Ω) M 0 := by
    intro i f hf
    have := hmul (Nq i) (M - Nq i) f (T.ThetaTranslateProduct (Bq i)) (hq i).1 (by have := hNqM i; omega) hf (hDq i)
    rwa [Nat.add_sub_cancel' (by have := hNqM i; omega)] at this
  have hpsi : ∀ j, (fun Y => ψ j Y ^ e) ∈ T.Sec (k0 K k Ω) M 0 :=
    fun j => pow_mem_sections_zero hp hU T hT (ψ j) (m ^ 2) hm2 (hψ j) e he1
  let g : Fin (N + (q + q) + 1) → T.M → Ω := Fin.cons (fun Y => ψ j0 Y ^ e)
    (Fin.append (fun j Y => ψ j Y ^ e)
      (Fin.append (fun i => fq i * T.ThetaTranslateProduct (Bq i)) (fun i => gq i * T.ThetaTranslateProduct (Bq i))))
  have hsec : ∀ i, g i ∈ T.Sec (k0 K k Ω) M 0 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hpsi j0
    · refine Fin.addCases (fun j => ?_) (fun j => Fin.addCases (fun l => ?_) (fun l => ?_) j) i
      · simp only [g, Fin.cons_succ, Fin.append_left]; exact hpsi j
      · simp only [g, Fin.cons_succ, Fin.append_right, Fin.append_left]
        exact hprod l (fq l) (hq l).2.1
      · simp only [g, Fin.cons_succ, Fin.append_right]
        exact hprod l (gq l) (hq l).2.2.1
  have hg0 : g 0 Z ≠ 0 := by
    simp only [g, Fin.cons_zero]; exact pow_ne_zero _ hj0
  refine ⟨M, N + (q + q), g, hM2, hsec, hg0, ?_, le_antisymm ?_ ?_⟩
  · intro Y
    obtain ⟨j, hj⟩ := hψ0 Y
    refine ⟨Fin.succ (Fin.castAdd (q + q) j), ?_⟩
    simp only [g, Fin.cons_succ, Fin.append_left]
    exact pow_ne_zero _ hj
  · refine hQ.trans (sup_le le_sup_left (adjoin_le_iff.2 ?_))
    rintro _ ⟨i, rfl⟩
    have ha : g (Fin.succ (Fin.natAdd N (Fin.castAdd q i))) = fq i * T.ThetaTranslateProduct (Bq i) := by
      simp only [g, Fin.cons_succ, Fin.append_right, Fin.append_left]
    have hb : g (Fin.succ (Fin.natAdd N (Fin.natAdd q i))) = gq i * T.ThetaTranslateProduct (Bq i) := by
      simp only [g, Fin.cons_succ, Fin.append_right]
    have m1 : g (Fin.succ (Fin.natAdd N (Fin.castAdd q i))) Z / g 0 Z ∈
        k0 K k Ω ⊔ adjoin K (Set.range fun i => g i Z / g 0 Z) :=
      le_sup_right (a := k0 K k Ω) (subset_adjoin K _ ⟨_, rfl⟩)
    have m2 : g (Fin.succ (Fin.natAdd N (Fin.natAdd q i))) Z / g 0 Z ∈
        k0 K k Ω ⊔ adjoin K (Set.range fun i => g i Z / g 0 Z) :=
      le_sup_right (a := k0 K k Ω) (subset_adjoin K _ ⟨_, rfl⟩)
    have e1 : fq i Z / gq i Z = (g (Fin.succ (Fin.natAdd N (Fin.castAdd q i))) Z / g 0 Z) /
        (g (Fin.succ (Fin.natAdd N (Fin.natAdd q i))) Z / g 0 Z) := by
      rw [ha, hb]
      have h1 := hBqZ i
      have h2 := (hq i).2.2.2
      simp only [Pi.mul_apply]
      field_simp
    show fq i Z / gq i Z ∈ _
    rw [e1]
    exact div_mem m1 m2
  · refine sup_le le_sup_left (adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact hQs M (g i) (g 0) hM2 (hsec i) (hsec 0) hg0

end PadicSections.G.SectionGeneratorExistence
