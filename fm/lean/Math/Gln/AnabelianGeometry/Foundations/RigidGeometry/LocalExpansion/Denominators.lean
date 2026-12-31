import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.Statement
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace LocalExpansionCoefficients
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F}
section H
variable (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hH : IsDiscParameter M k τ wj tj)
include h1 h2 hCn hH
theorem kill {P : HPlace Ω F} (hP : M.PlaceReducesTo₂ P wj) (x : F) : ∃ (kk : ℕ) (z : Ω), ‖b.j z‖ < 1 ∧ Val P tj z ∧
    (tj - algebraMap Ω F z) ^ kk * x ∈ P.1 := by
  obtain ⟨z, hz, hv, hu, -⟩ := pt h1 h2 hCn hH hP
  by_cases hx0 : x = 0
  · exact ⟨0, z, hz, hv, by rw [hx0, mul_zero]; exact P.1.zero_mem⟩
  obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω F M.ff.1 x hx0
  have hvx := hE P _ hu
  have hu0 := Voc_unif_ne_zero P hu
  have hlt := hu.1
  refine ⟨(-(E P)).toNat, z, hz, hv, ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_pow, hvx, ← zpow_natCast, ← zpow_add₀ hu0]
  exact (LtL_D1_PtA.zpow_le_one_lt_one_eq_self_iff hu0 hlt _).1.2 (by omega)
theorem aux : ∀ (S : Finset (HPlace Ω F)) (x : F), (∀ P, M.PlaceReducesTo₂ P wj → P ∉ S → x ∈ P.1) → (∀ P ∈ S, M.PlaceReducesTo₂ P wj) →
    ∃ (m : ℕ) (z : Fin m → Ω), (∀ s, ‖b.j (z s)‖ < 1) ∧ IsRegularOverDisc M wj ((∏ s, (tj - algebraMap Ω F (z s))) * x) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x hx _
    exact ⟨0, Fin.elim0, fun s => s.elim0, fun P hP => by simpa using hx P hP (Finset.notMem_empty P)⟩
  | insert P S hPS ih =>
    intro x hx hS
    have hP : M.PlaceReducesTo₂ P wj := hS P (Finset.mem_insert_self P S)
    obtain ⟨kk, zP, hzP, -, hkill⟩ := kill h1 h2 hCn hH hP x
    have hx' : ∀ Q, M.PlaceReducesTo₂ Q wj → Q ∉ S → (tj - algebraMap Ω F zP) ^ kk * x ∈ Q.1 := by
      intro Q hQ hQS
      by_cases hQP : Q = P
      · rw [hQP]; exact hkill
      · have hQx := hx Q hQ (by simp [hQP, hQS])
        exact Q.1.mul_mem _ _ (Q.1.pow_mem (sub_mem (t_mem hH hQ) (Q.2.1 _)) _) hQx
    obtain ⟨m', z', hz', hL'⟩ := ih _ hx' (fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ))
    refine ⟨kk + m', Fin.append (fun _ : Fin kk => zP) z', fun s => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) s
      · rw [Fin.append_left]; exact hzP
      · rw [Fin.append_right]; exact hz' i
    · have e : (∏ s, (tj - algebraMap Ω F (Fin.append (fun _ : Fin kk => zP) z' s))) * x =
          (∏ s, (tj - algebraMap Ω F (z' s))) * ((tj - algebraMap Ω F zP) ^ kk * x) := by
        rw [Fin.prod_univ_add]
        simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      rw [e]
      exact hL'
end H
theorem polesOverDiscCleared_holds (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) : PolesOverDiscCleared := by
  intro l _ Ω κ F _ _ _ _ b M k τ wj tj hH a
  by_cases ha0 : a = 0
  · exact ⟨0, Fin.elim0, fun s => s.elim0, fun P _ => by rw [ha0, mul_zero]; exact P.1.zero_mem⟩
  obtain ⟨D, hD⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω F M.ff.1 a ha0
  refine aux h1 h2 hCn hH (D.support.filter (fun P => M.PlaceReducesTo₂ P wj)) a (fun P hP hPS => ?_) (fun P hP => (Finset.mem_filter.1 hP).2)
  have hP0 : D P = 0 := by
    by_contra h
    exact hPS (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hP⟩)
  obtain ⟨s, hs⟩ := PadicSections.V.Sec4RUnifB_unif.{0} Ω F M.ff.1 P
  have h3 := hD P s hs
  rw [hP0, zpow_zero] at h3
  exact (ValuationSubring.valuation_le_one_iff _ _).1 h3.le
end LocalExpansionCoefficients
end PadicSections.G.LocalCurveModels
