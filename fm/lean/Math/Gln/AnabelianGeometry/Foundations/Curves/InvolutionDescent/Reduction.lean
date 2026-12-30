import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.DescentStatements
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.OrderBound
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace InvolutionExclusionAssembly

theorem glue (hA : NIa) (hB : NIb) (hP : PuP) : NIc := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT N hN hNn χ hχN hs hgen Z hZ hZf hkeep hfix ω hω n hn H
  obtain ⟨s, hs⟩ := hs
  obtain ⟨Z₂, h2, ω₂, f, u, D, e, hZ₂f, hdeg, hf, hu, hωf, hdiv, hord, he, hωe, hpue⟩ :=
    hA p l K k hlp hK 𝒯 hT N hN hNn χ hχN s hs hgen Z hZ hZf hkeep hfix ω hω n hn H
  have hk : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have hck : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have hFf : B.IsFunField k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := by
    have h := (hT.1.2 ∅).1
    rwa [Finset.coe_empty] at h
  have hl : l.Prime := Fact.out
  let _ : Algebra Z₂ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := (IntermediateField.inclusion h2).toRingHom.toAlgebra
  set d := Field.finSepDegree Z₂ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) with hd
  set b := Nat.log l d with hbdef
  have hb1 : d < l ^ (b + 1) := Nat.lt_pow_succ_log_self hl.one_lt d
  have hbs : b ≤ s := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [hbdef, h0, Nat.log_zero_right]; exact Nat.zero_le _
    · have h3 : l ^ b ≤ d := Nat.pow_log_le_self l h0.ne'
      have h4 : d < l ^ s := by nlinarith [hdeg]
      exact ((Nat.pow_lt_pow_iff_right hl.one_lt).1 (lt_of_le_of_lt h3 h4)).le
  obtain ⟨hfr, hram⟩ := hB p l k hk hlp Z₂ _ hZ₂f hFf (IntermediateField.inclusion h2) b s hbs hb1
  obtain ⟨E, hEdiv, hEpu⟩ := hram f D hf hdiv
  obtain ⟨hPu, -, -, -, hPhPu, -, -⟩ :=
    hP k Z₂ _ _ hk hZ₂f hFf hFf (IntermediateField.inclusion h2) (AlgHom.id k _)
  have hB0 := PadicSections.V.CBaseT_base k Z₂ hZ₂f
  obtain ⟨U, hU⟩ := hB0.2.2.1 u hu
  have hE : (QuotientAddGroup.mk E : B.Pic k Z₂) ∈ AddCommGroup.primaryComponent (B.Pic k Z₂) l := by
    refine AddCommGroup.mem_primaryComponent.2 ⟨s - b, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨f, hf, hEdiv⟩
  have hπE : pu (IntermediateField.inclusion h2) (QuotientAddGroup.mk E) =
      l ^ b • (QuotientAddGroup.mk D : B.Pic k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) := by
    rw [hPu E (l ^ b • D) hEpu, QuotientAddGroup.mk_nsmul]
  have hr : ∀ w, pu (IntermediateField.inclusion h2) w = 0 →
      Module.finrank Z₂ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) • w = 0 := by
    intro w hw
    rw [← hPhPu w, hw, map_zero]
  have hσE : B.Pic.push (kaA ω₂) (QuotientAddGroup.mk E) = QuotientAddGroup.mk E := by
    have h5 := B.CutNOPushA_push (kaA ω₂) hEdiv
    have h6 := B.CutNOPushA_mul (B.CutNOPushA_pow hU (l ^ s)) hEdiv
    have h7 : (kaA ω₂).σ f = u ^ (l ^ s) * f := hωf
    rw [h7] at h5
    have h8 := DivisorAutomorphismAction.isDivOf_unique hZ₂f h5 h6
    rw [map_nsmul] at h8
    have h9 : l ^ (s - b) • (B.HDiv.push (kaA ω₂) E - E) = l ^ (s - b) • (l ^ b • U) := by
      rw [smul_sub, h8, smul_smul, ← pow_add, Nat.sub_add_cancel hbs]
      abel
    have h10 := smul_right_injective (B.HDiv k Z₂) (pow_ne_zero (s - b) hl.ne_zero) h9
    have h11 : B.HDiv.push (kaA ω₂) E = E + l ^ b • U := by rw [← h10]; abel
    have hU0 : (QuotientAddGroup.mk U : B.Pic k Z₂) = 0 := (QuotientAddGroup.eq_zero_iff U).2 ⟨u, hu, hU⟩
    change (QuotientAddGroup.mk (B.HDiv.push (kaA ω₂) E) : B.Pic k Z₂) = _
    rw [h11, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, hU0, smul_zero, add_zero]
  have hdiv2 := ClassAnnihilation.alg (B.Pic.push (kaA ω₂)) (pu (IntermediateField.inclusion h2))
    (QuotientAddGroup.mk E) e (QuotientAddGroup.mk D) l b s _ hl hE he hωe hσE hpue hπE hr hfr hord
  have hfr0 : Module.finrank Z₂ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) ≠ 0 := fun h0 => hfr (by rw [h0]; exact dvd_zero _)
  have hfd : FiniteDimensional Z₂ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfr0)
  have hd0 : d ≠ 0 := NeZero.ne _
  have h3 : l ^ b ≤ d := Nat.pow_log_le_self l hd0
  have h12 : l ^ s ≤ 2 * l ^ (2 * b) := Nat.le_of_dvd (Nat.mul_pos two_pos (pow_pos hl.pos _)) hdiv2
  have h13 : l ^ (2 * b) ≤ d ^ 2 := by
    rw [show l ^ (2 * b) = (l ^ b) ^ 2 by ring]
    exact Nat.pow_le_pow_left h3 2
  omega

end InvolutionExclusionAssembly

end PadicSections.G.Mv
