import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.LocalExpansions

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_injective_places_of_isReducedNonspecial {g : ℕ} {B : HDiv k F} (hB : IsReducedNonspecial g B) :
    ∃ b : Fin g → HPlace k F, Function.Injective b ∧ B = DivisorOfPlaces b := by
  classical
  obtain ⟨-, h01, hdeg1, hdeg, -⟩ := hB
  have hB1 : ∀ V ∈ B.support, B V = 1 := fun V hV =>
    (h01 V).resolve_left (Finsupp.mem_support_iff.1 hV)
  have hsum : B = ∑ V ∈ B.support, Finsupp.single V (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single B]
    exact Finset.sum_congr rfl fun V hV => by rw [hB1 V hV]
  have hcard : B.support.card = g := by
    have h2 : HDiv.deg B = B.support.card := by
      unfold HDiv.deg Finsupp.sum
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_congr rfl fun V hV => by
        simp only [hB1 V hV, hdeg1 V (Finsupp.mem_support_iff.1 hV)]; simp
    exact_mod_cast h2.symm.trans hdeg
  let e : B.support ≃ Fin g := B.support.equivFin.trans (finCongr hcard)
  refine ⟨fun j => (e.symm j).1, fun i j h => e.symm.injective (Subtype.ext h), ?_⟩
  unfold DivisorOfPlaces
  calc B = ∑ V ∈ B.support, Finsupp.single V (1 : ℤ) := hsum
    _ = ∑ x : B.support, Finsupp.single x.1 (1 : ℤ) := (Finset.sum_coe_sort _ _).symm
    _ = ∑ j, Finsupp.single (e.symm j).1 (1 : ℤ) :=
        (e.symm.sum_comp (fun x : B.support => Finsupp.single x.1 (1 : ℤ))).symm

theorem finrank_riemannRochSpace_char_smul_nonspecial [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] (hF : IsFunField k F) {g : ℕ}
    (hg : IsGenus k F (g : ℤ)) {B : HDiv k F} (hB : IsReducedNonspecial g B) :
    Module.finrank k (LSp ((p : ℤ) • B)) = g * (p - 1) + 1 := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hdB : HDiv.deg B = g := hB.2.2.2.1
  have hdp : HDiv.deg ((p : ℤ) • B) = p * g := by
    change degHom k F _ = _
    rw [map_zsmul]
    change (p : ℤ) • HDiv.deg B = _
    rw [hdB, smul_eq_mul]
  have hle : B ≤ (p : ℤ) • B := by
    rw [Finsupp.le_def]
    intro V
    have h0 : 0 ≤ B V := Finsupp.le_def.1 hB.1 V
    rw [Finsupp.smul_apply, smul_eq_mul]
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp1
    nlinarith
  have hup := finrank_riemannRochSpace_le_add_deg_sub CBaseT_base laurentExpansion_at_places hF (g * (p - 1)) ((p : ℤ) • B) B hle (by
    rw [hdp, hdB]; push_cast [Nat.cast_sub hp1]; ring)
  have hlow := (hg.1 ((p : ℤ) • B)).2
  rw [hdp] at hlow
  rw [hB.2.2.2.2] at hup
  push_cast [Nat.cast_sub hp1] at hup
  have : (Module.finrank k (LSp ((p : ℤ) • B)) : ℤ) = (g : ℤ) * ((p : ℤ) - 1) + 1 := by
    nlinarith
  have h2 : ((g * (p - 1) + 1 : ℕ) : ℤ) = (g : ℤ) * ((p : ℤ) - 1) + 1 := by
    push_cast [Nat.cast_sub hp1]; ring
  exact_mod_cast this.trans h2.symm

end G
end PadicSections
