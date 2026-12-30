import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.Uniqueness
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.WholeDisc
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Part02
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem exists_isUnif_of_isFunField [IsAlgClosed k] (hF : IsFunField k L) (V : HPlace k L) : ∃ t : L, IsUnif V t := by
  obtain ⟨x, hx, halg⟩ := hF.2.1
  letI : Algebra (RatFunc k) L := (PadicSections.V.CPBase_lift hx).toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) L :=
    IsScalarTower.of_algebraMap_eq fun c => ((PadicSections.V.CPBase_lift hx).commutes c).symm
  haveI : FiniteDimensional (RatFunc k) L := PadicSections.V.CPBase_findim hF (PadicSections.V.CPBase_lift_X hx) halg
  exact PadicSections.V.CPBase_unif (k := k) (F := L) V

theorem mem_place_iff_nonneg_of_isDivOf {f : L} {E : HDiv k L} (hE : IsDivOf k L f E) (V : HPlace k L) {π : L} (hπ : IsUnif V π) :
    f ∈ V.1 ↔ 0 ≤ E V := by
  rw [← V.1.valuation_le_one_iff, hE V π hπ]
  exact (LtL_D1_PtA.zpow_le_one_lt_one_eq_self_iff (Voc_unif_ne_zero V hπ) hπ.1 (E V)).1

theorem pos_of_isDivOf_of_valuation_lt_one {f : L} {E : HDiv k L} (hE : IsDivOf k L f E) (V : HPlace k L) {π : L} (hπ : IsUnif V π)
    (hf : V.1.valuation f < 1) : 0 < E V := by
  rw [hE V π hπ] at hf
  exact (LtL_D1_PtA.zpow_le_one_lt_one_eq_self_iff (Voc_unif_ne_zero V hπ) hπ.1 (E V)).2.1.1 hf

theorem exists_pow_mul_mem_place [IsAlgClosed k] (hF : IsFunField k L) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) (V : HPlace k L)
    (hgV : V.1.valuation g < 1) : ∃ m : ℕ, g ^ m * f ∈ V.1 := by
  obtain ⟨E, hE⟩ := exists_isDivOf_of_ne_zero₂ hF hf
  obtain ⟨E', hE'⟩ := exists_isDivOf_of_ne_zero₂ hF hg
  obtain ⟨π, hπ⟩ := exists_isUnif_of_isFunField hF V
  have h1 := pos_of_isDivOf_of_valuation_lt_one hE' V hπ hgV
  refine ⟨(-E V).toNat, ?_⟩
  have hm : IsDivOf k L (g ^ (-E V).toNat * f) ((-E V).toNat • E' + E) := by
    have hp : ∀ n : ℕ, IsDivOf k L (g ^ n) (n • E') := by
      intro n
      induction n with
      | zero =>
        intro W t ht
        have h0 : W.1.valuation t ≠ 0 := Voc_unif_ne_zero W ht
        simp
      | succ n ih =>
        rw [pow_succ, succ_nsmul]; exact isDivOf_mul_add₉ ih hE'
    exact isDivOf_mul_add₉ (hp _) hE
  rw [mem_place_iff_nonneg_of_isDivOf hm V hπ, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  have : (0 : ℤ) ≤ ((-E V).toNat : ℤ) * E' V + E V := by
    have h2 : ((-E V).toNat : ℤ) ≥ -E V := Int.self_le_toNat _
    have h3 : ((-E V).toNat : ℤ) * E' V ≥ ((-E V).toNat : ℤ) := by
      have := Int.natCast_nonneg (-E V).toNat
      nlinarith
    linarith
  simpa using this
end
end PadicSections.G.LocalCurveModels
