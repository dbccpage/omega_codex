import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.Reduction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections.G

open B V

theorem orbit_lt {α : Type} (f : α → α) (hf : Function.Injective f) (x : α)
    {i j n : ℕ} (hij : i < j) (hjn : j ≤ n) (h : f^[i] x = f^[j] x) : f^[n.factorial] x = x := by
  have e : f^[j] x = f^[i] (f^[j - i] x) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  rw [e] at h
  have hp : Function.IsPeriodicPt f (j - i) x := ((hf.iterate i) h).symm
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega : 0 < j - i) (by omega : j - i ≤ n)
  rw [hc]
  exact hp.mul_const c

theorem iterate_factorial_eq_self_of_mapsTo {α : Type} [DecidableEq α] (f : α → α) (hf : Function.Injective f)
    (S : Finset α) (hS : ∀ y ∈ S, f y ∈ S) (x : α) (hx : x ∈ S) (n : ℕ) (hn : S.card ≤ n) :
    f^[n.factorial] x = x := by
  have all : ∀ i : ℕ, f^[i] x ∈ S := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have maps : ∀ i ∈ Finset.range (S.card + 1), f^[i] x ∈ S := fun i _ => all i
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  have hi' : i < S.card + 1 := by simpa using hi
  have hj' : j < S.card + 1 := by simpa using hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact orbit_lt f hf x h (by omega) heq
  · exact orbit_lt f hf x h (by omega) heq.symm

theorem isDivOf_mul₅ {K F : Type} [Field K] [Field F] [Algebra K F] {f g : F}
    {D E : HDiv K F} (hf : IsDivOf K F f D) (hg : IsDivOf K F g E) :
    IsDivOf K F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem place_valuation_const_eq_one₆ {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F)
    {c : K} (hc : c ≠ 0) : V.1.valuation (algebraMap K F c) = 1 := by
  have h1 : algebraMap K F c ∈ V.1 := V.2.1 c
  have h2 : (algebraMap K F c)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 _
  have hne : algebraMap K F c ≠ 0 := by simpa using hc
  have hu : IsUnit (⟨algebraMap K F c, h1⟩ : V.1) :=
    isUnit_iff_exists_inv.2 ⟨⟨_, h2⟩, Subtype.ext (by simp [mul_inv_cancel₀ hne])⟩
  exact (V.1.valuation_eq_one_iff _).1 hu

end PadicSections.G
