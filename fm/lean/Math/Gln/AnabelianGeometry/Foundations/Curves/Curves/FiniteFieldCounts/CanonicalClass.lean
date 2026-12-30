import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.DivisorLemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.FrobeniusOnPlaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.Lines
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.SemilinearFixedVectorsSpan
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B

theorem canonical_deg_and_finrank_LSp {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (g : ℕ) (K : HDiv k F)
    (hK : ∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) =
      HDiv.deg D + 1 - g) :
    HDiv.deg K = 2 * (g : ℤ) - 2 ∧ (Module.finrank k (LSp K) : ℤ) = g := by
  obtain ⟨-, -, -, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hd0 : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]
  have h0 := hK 0
  have hKK := hK K
  rw [sub_zero, hL0, hd0] at h0
  rw [sub_self, hL0] at hKK
  constructor <;> omega

theorem push_canonical_sub_mem_prin {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (g : ℕ) (K : HDiv k F)
    (hK : ∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) =
      HDiv.deg D + 1 - g) (β : ConstantPreservingAut₃ k F) : HDiv.push β K - K ∈ Prin k F := by
  obtain ⟨-, hu, hdiv, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdp := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  obtain ⟨hdK, hlK⟩ := canonical_deg_and_finrank_LSp hF g K hK
  have hKp := hK (HDiv.push β K)
  rw [finrank_riemannRochSpace_push, PadicSections.O.divisor_deg_push_of_place_deg_one hdeg] at hKp
  have hl1 : Module.finrank k (LSp (K - HDiv.push β K)) = 1 := by omega
  have hne : LSp (K - HDiv.push β K) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hl1
    omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨X, hX⟩ := hdiv f hf0
  have hXle := PadicSections.V.le_of_InL hu hX (PadicSections.V.inL_of_mem_LSp₂ hf)
  have hdX : HDiv.deg X = 0 := hdp k F hF X ⟨f, hf0, hX⟩
  have hdsum : HDiv.deg (X + (K - HDiv.push β K)) = 0 := by
    have e : HDiv.deg (X + (K - HDiv.push β K)) = degHom k F (X + (K - HDiv.push β K)) := rfl
    rw [e, map_add, map_sub]
    change HDiv.deg X + (HDiv.deg K - HDiv.deg (HDiv.push β K)) = 0
    rw [PadicSections.O.divisor_deg_push_of_place_deg_one hdeg, hdX]
    ring
  have hz := PadicSections.O.divisor_eq_zero_of_nonneg_of_deg_eq_zero₇ hdeg hXle hdsum
  have e : HDiv.push β K - K = X := by
    rw [← neg_sub]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  rw [e]
  exact ⟨f, hf0, hX⟩

theorem exists_invariant_canonical_divisor (p : ℕ) {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hp : p.Prime) [CharP k p] (hbar : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) (g : ℕ)
    (hg : IsGenus k F g) (hg1 : 1 ≤ g) (K : HDiv k F)
    (hK : ∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) =
      HDiv.deg D + 1 - g) (m : PadicSections.O.FrobeniusModel p k F) (r : ℕ) (hr : 1 ≤ r) :
    ∃ K0 : HDiv k F, Inv (PlacePermOfAut m.pi ^ r) K0 ∧ K0 - K ∈ Prin k F := by
  obtain ⟨-, hlK⟩ := canonical_deg_and_finrank_LSp hF g K hK
  have hfx : HDiv.push (m.pow r hr).pi K - K ∈ Prin k F :=
    push_canonical_sub_mem_prin hF g K hK (PadicSections.O.ConstantPreservingAutPowers.pow m.pi r)
  have hne : LSp K ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hlK
    omega
  have hL := PadicSections.O.fixedLinesCountCastEqOne_of_lang p (PadicSections.O.langSemilinearFixedSpan_holds p) PadicSections.V.CBaseT_base k F hp
    (frobenius_exists_pow_prime_pow_eq_self_of_algebraic p k hp hbar) hF g hg (m.pow r hr) K hfx hne
  obtain ⟨⟨E0, hE0⟩⟩ : Nonempty {E : HDiv k F // (m.pow r hr).IsRat E ∧ (∀ V, 0 ≤ E V) ∧
      E - K ∈ Prin k F} := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h2 := hL.2
    rw [Nat.card_of_isEmpty, Nat.cast_zero] at h2
    exact zero_ne_one h2
  refine ⟨E0, fun x => ?_, hE0.2.2⟩
  rw [placePermOfAut_pow_apply₂]
  have hrat : HDiv.push (PadicSections.O.ConstantPreservingAutPowers.pow m.pi r) E0 = E0 := hE0.1
  conv_lhs => rw [← hrat]
  exact HDiv.push_apply _ E0 x

end K
end PadicSections
