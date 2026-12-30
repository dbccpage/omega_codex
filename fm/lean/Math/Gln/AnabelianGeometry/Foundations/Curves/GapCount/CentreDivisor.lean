import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.GaloisInvariance
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace PolarDivisorDegree
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem disc_eq (h2 : M2) (X : DiscExpansionDatum M k τ r) {P : HPlace Ω F} {j j' : Fin (r + 1)}
    (h : M.PlaceReducesTo₂ P (X.w j)) (h' : M.PlaceReducesTo₂ P (X.w j')) : j = j' := by
  have hSm := (((h2 l Ω κ F b M).2.2 (X.w j)).2.1 P (X.w j') h).mp h'
  exact (X.pl.2.1 ((X.pl.2.2.2 j).1.1 (X.w j') hSm)).symm

theorem mem_Ob_of_fixed (hAx : AxLemma₄) {x : ℂ_[l]} (hx1 : ‖x‖ ≤ 1) (hfix : ∀ σ, IsIsometryFixingField k σ → σ x = x) : x ∈ IntegerSubring₃ k := by
  obtain ⟨c, hc⟩ := hAx l
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  have halg : Algebra.IsAlgebraic ℚ_[l] k.1 := Algebra.IsAlgebraic.of_finite ℚ_[l] k.1
  have hcl : x ∈ closure (k.1 : Set ℂ_[l]) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hD : 0 < ε / (|c| + 1) := div_pos hε (by positivity)
    obtain ⟨y, hy, hxy⟩ := hc k.1 halg x _ hD (fun σ hI hK => by
      rw [hfix σ ⟨hI, hK⟩, sub_self, norm_zero]; exact hD.le)
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ c * (ε / (|c| + 1)) := hxy
      _ ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_right (le_abs_self c) hD.le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg c]
  have hclosed : IsClosed (k.1 : Set ℂ_[l]) := by
    have : FiniteDimensional ℚ_[l] k.1.toSubalgebra.toSubmodule := k.2
    exact Submodule.closed_of_finiteDimensional k.1.toSubalgebra.toSubmodule
  have hk : x ∈ (k.1 : Set ℂ_[l]) := hclosed.closure_subset hcl
  exact Subring.subset_closure ⟨hk, hx1⟩

theorem e_eq_zero (h0 : L0) (X : DiscExpansionDatum M k τ r) {a : F} (ha : ∀ j n, X.e a j n = 0) : a = 0 := by
  obtain ⟨K, _, ⟨L⟩⟩ := h0 r ℂ_[l] (ul_padicComplex l)
  obtain ⟨ex, hex⟩ := X.rg K L
  have h0' : ‖ex a‖ ≤ 0 := (L.nr (ex a) 0 le_rfl).2 (fun j i => by rw [hex, ha, norm_zero])
  have hz : ex a = 0 := norm_le_zero_iff.1 h0'
  have hnt : Nontrivial K := by
    refine ⟨⟨ex 1, 0, fun h => ?_⟩⟩
    have h3 := congrArg (fun x => L.co x 0 0) h
    simp only [hex, map_zero] at h3
    have h1 := X.xp.1 1
    rw [map_one] at h1
    rw [h1] at h3
    simp at h3
  exact (injective_iff_map_eq_zero ex).1 ex.injective a hz

def CentreDivisorMultiple (Q : Fin (r + 1) → Ω → HPlace Ω F) (n : ℕ) : HDiv Ω F := ∑ j, Finsupp.single (Q j 0) (n : ℤ)

theorem Dn_apply (Q : Fin (r + 1) → Ω → HPlace Ω F) (n : ℕ) (V : HPlace Ω F) :
    CentreDivisorMultiple Q n V = ∑ j, if Q j 0 = V then (n : ℤ) else 0 := by
  unfold CentreDivisorMultiple; rw [Finsupp.finsetSum_apply]; simp only [Finsupp.single_apply]

theorem Dn_off (Q : Fin (r + 1) → Ω → HPlace Ω F) (n : ℕ) (V : HPlace Ω F) (h : ∀ j, Q j 0 ≠ V) :
    CentreDivisorMultiple Q n V = 0 := by
  rw [Dn_apply]; exact Finset.sum_eq_zero fun j _ => if_neg (h j)

theorem Dn_at (Q : Fin (r + 1) → Ω → HPlace Ω F) (n : ℕ) (hinj : Function.Injective fun j => Q j 0)
    (j : Fin (r + 1)) : CentreDivisorMultiple Q n (Q j 0) = n := by
  rw [Dn_apply]
  have e : ∀ j', (Q j' 0 = Q j 0) ↔ j' = j := fun j' => hinj.eq_iff
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem ov_and_val_centre (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (j : Fin (r + 1)) :
    M.PlaceReducesTo₂ (Q j 0) (X.w j) ∧ Val (Q j 0) (X.ta j) 0 :=
  ((hQ j 0 (by simp)).1 (Q j 0)).1 rfl

theorem unif_Q (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (j : Fin (r + 1)) :
    IsUnif (Q j 0) (X.ta j) := by
  have h := (hQ j 0 (by simp)).2.1
  simpa using h

theorem Q_inj (h2 : M2) (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) :
    Function.Injective fun j => Q j 0 := by
  intro j j' h
  have h' : M.PlaceReducesTo₂ (Q j 0) (X.w j') := by
    have := (ov_and_val_centre X Q hQ j').1
    simp only at h
    rw [h]; exact this
  exact disc_eq h2 X (ov_and_val_centre X Q hQ j).1 h'

end PolarDivisorDegree
end PadicSections.G.LocalCurveModels
