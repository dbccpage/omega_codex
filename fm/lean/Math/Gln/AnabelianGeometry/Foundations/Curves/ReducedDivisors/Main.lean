import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.LoweringMultiplicities
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma

namespace PadicSections
namespace G

open B V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_reduced_sub_mem_closure_reduced_principal (hF : IsFunField k F) (Z : HDiv k F) : ∀ n : ℕ, ∀ D : HDiv k F,
    MultiplicityExcess D = n → (∀ V, Z V ≠ 0 → D V = 0) → ∃ R : HDiv k F, IsReducedDivisor₂ R ∧
      R - D ∈ AddSubgroup.closure {E | IsReducedDivisor₂ E ∧ E ∈ Prin k F} ∧ ∀ V, Z V ≠ 0 → R V = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn hoff
  by_cases hr : IsReducedDivisor₂ D
  · exact ⟨D, hr, by rw [sub_self]; exact zero_mem _, hoff⟩
  obtain ⟨R0, hred, hP, σ, hlt, hoff1⟩ := exists_multiplicityExcess_sub_smul_lt hF Z D hoff hr
  obtain ⟨R, hR, hG, hoffR⟩ := ih _ (hn ▸ hlt) (D - σ • R0) rfl hoff1
  refine ⟨R, hR, ?_, hoffR⟩
  have e : R - D = (R - (D - σ • R0)) - σ • R0 := by abel
  rw [e]
  exact sub_mem hG (zsmul_mem (AddSubgroup.subset_closure (show R0 ∈ {E : HDiv k F | IsReducedDivisor₂ E ∧ E ∈ Prin k F} from ⟨hred, hP⟩)) σ)

end G

open B V

theorem G.reducedPrincipalDivisorsGenerate_holds : G.ReducedPrincipalDivisorsGenerate := by
  intro k F _ _ _ _ hF
  have hGP : AddSubgroup.closure {D | G.IsReducedDivisor₂ D ∧ D ∈ Prin k F} ≤ Prin k F :=
    (AddSubgroup.closure_le _).2 fun E hE => hE.2
  refine le_antisymm (fun D hD => ?_) hGP
  obtain ⟨R, hR, hG, -⟩ := G.exists_reduced_sub_mem_closure_reduced_principal hF 0 _ D rfl (by simp)
  have hRP : R ∈ Prin k F := by
    have := add_mem (hGP hG) hD
    rwa [sub_add_cancel] at this
  have e : D = R - (R - D) := by abel
  rw [e]
  exact sub_mem (AddSubgroup.subset_closure ⟨hR, hRP⟩) hG

theorem G.existsReducedDivisorThroughPlace_holds : G.ExistsReducedDivisorThroughPlace := by
  intro k F _ _ _ _ hF
  refine ⟨fun x Z => G.exists_reduced_principal_divisor_through_place hF x Z, fun D Z _ => ?_⟩
  obtain ⟨-, -, -, -, hinf, -, -⟩ := CBaseT_base k F hF
  obtain ⟨h, E, h0, hE, hS⟩ := PadicSections.K.moving_lemma_curve k F hF D Z.support
  have hoff : ∀ V, Z V ≠ 0 → (D + E) V = 0 := fun V hZ => hS V (Finsupp.mem_support_iff.2 hZ)
  obtain ⟨R, hR, hG, hoffR⟩ := G.exists_reduced_sub_mem_closure_reduced_principal hF Z _ (D + E) rfl hoff
  have hGP : AddSubgroup.closure {D | G.IsReducedDivisor₂ D ∧ D ∈ Prin k F} ≤ Prin k F :=
    (AddSubgroup.closure_le _).2 fun E hE => hE.2
  have hRD : R - D ∈ Prin k F := by
    have e : R - D = (R - (D + E)) + E := by abel
    rw [e]; exact add_mem (hGP hG) ⟨h, h0, hE⟩
  by_cases hR0 : R = 0
  · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset Z.support
    obtain ⟨h1, R1, h10, hR1, hred1, hx1, hoff1⟩ := G.exists_reduced_principal_divisor_through_place hF x Z
    refine ⟨R1, hred1, fun e => hx1 (by simp [e]), fun V hZ => hoff1 V ?_ hZ, ?_⟩
    · rintro rfl; exact hx (Finsupp.mem_support_iff.2 hZ)
    · rw [hR0] at hRD
      have e : R1 - D = R1 + (0 - D) := by abel
      rw [e]; exact add_mem ⟨h1, h10, hR1⟩ hRD
  · exact ⟨R, hR, hR0, hoffR, hRD⟩

end PadicSections
