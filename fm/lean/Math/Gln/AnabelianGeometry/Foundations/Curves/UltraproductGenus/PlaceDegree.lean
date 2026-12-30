import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

def PlaceDegreeOne : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F → ∀ V : B.HPlace K F, V.deg = 1
def RiemannRochUpperBound : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F → ∀ D : B.HDiv K F, (Module.finrank K (B.LSp D) : ℤ) ≤ max 0 (D.deg + 1)
def RiemannRochDegreeGeTwoGenusSubOne : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F → ∀ g : ℤ, B.IsGenus K F g → ∀ D : B.HDiv K F, 2 * g - 1 ≤ D.deg → (Module.finrank K (B.LSp D) : ℤ) = D.deg + 1 - g
def FunFieldHasPlace₂ : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F → Nonempty (B.HPlace K F)
def BoundedDegreeMemRiemannRochSpace : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F → ∀ (f : F) (N : ℕ), functionDegree₂ K F f ≤ N → ∃ Q : Fin N → B.HPlace K F, f ∈ B.LSp (∑ j, Finsupp.single (Q j) (1 : ℤ))

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem deg_divAt {g : ℤ} (hs : Std (k := k) (L := L) g) (h1 : PlaceDegreeOne) {r : ℕ}
    (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) (i : ℕ) :
    HDiv.deg (divAt P n i) = ∑ j, n j := by
  unfold divAt
  rw [RiemannRochSpaceMul.deg_sum_single]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1 _ _ (hs i).1 (hs i).2.1 (P j i)]
  simp

set_option synthInstance.maxHeartbeats 400000 in
theorem finrank_divLim {g : ℤ} (hs : Std (k := k) (L := L) g) (h1 : PlaceDegreeOne) (h2 : RiemannRochUpperBound)
    {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}
    (h4 : A4 S pl) {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) :
    FiniteDimensional (UP U k) (LSp (divLim pl P n)) ∧ ∃ d : ℕ,
      Module.finrank (UP U k) (LSp (divLim pl P n)) = d ∧
      (∀ᶠ i in (U : Filter ℕ), Module.finrank (k i) (LSp (divAt P n i)) = d) ∧
      (d : ℤ) ≤ max 0 (∑ j, n j + 1) := by
  have hb : ∀ i, (Module.finrank (k i) (LSp (divAt P n i)) : ℤ) ≤ max 0 (∑ j, n j + 1) := by
    intro i
    have := h2 _ _ (hs i).1 (hs i).2.1 (divAt P n i)
    rwa [deg_divAt hs h1] at this
  have hev : ∀ᶠ i in (U : Filter ℕ), ∃ a ∈ (Finset.range ((max 0 (∑ j, n j + 1)).toNat + 1) : Set ℕ),
      Module.finrank (k i) (LSp (divAt P n i)) = a := by
    refine Filter.Eventually.of_forall fun i => ⟨_, ?_, rfl⟩
    have := hb i
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  obtain ⟨d, hd, hdi⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).1 hev
  have hdS := (h4 r P n).2 d hdi
  have hdb : (d : ℤ) ≤ max 0 (∑ j, n j + 1) := by
    simp only [Finset.coe_range, Set.mem_Iio] at hd
    omega
  refine ⟨?_, d, hdS, hdi, hdb⟩
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · have hbot : LSp (divLim pl P n) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨f, hf, hfi⟩ := ((h4 r P n).1 x).1 hx
      have hz : ∀ᶠ i in (U : Filter ℕ), f i = 0 := by
        filter_upwards [hfi, hdi] with i hi hi'
        have := ((hs i).2.2.1 (divAt P n i)).1
        have hb0 : LSp (divAt P n i) = ⊥ := Submodule.finrank_eq_zero.1 (hi'.trans h0)
        rw [hb0] at hi
        exact (Submodule.mem_bot _).1 hi
      have hmk : mk U f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hz
      rw [hmk] at hf
      exact Subtype.ext hf.symm
    rw [hbot]
    infer_instance
  · exact Module.finite_of_finrank_pos (hdS.symm ▸ hpos)

end UltralimitFunctionField
end G
end PadicSections
