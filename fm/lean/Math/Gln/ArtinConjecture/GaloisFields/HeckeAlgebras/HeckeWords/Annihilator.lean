import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeConvolutionCommute
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeParameters.AnnulusBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SatakeParameters.StrongMultiplicityOne
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ParameterAnnulus
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem tup {n : ℕ} (a : Multiset ℂ) (h : Multiset.card a = n) :
    ∃ t : Fin n → ℂ, (Finset.univ : Finset (Fin n)).val.map t = a := by
  induction a using Multiset.induction_on generalizing n with
  | empty => subst h; exact ⟨Fin.elim0, rfl⟩
  | cons z s ih =>
    obtain ⟨t, ht⟩ := ih (n := Multiset.card s) rfl
    subst h
    refine ⟨fun i => (Fin.cons z t : Fin (Multiset.card s + 1) → ℂ) (i.cast (by simp)), ?_⟩
    simp only [Fin.univ_val_map]
    rw [List.ofFn_congr (by simp : Multiset.card (z ::ₘ s) = Multiset.card s + 1)]
    simp [← Multiset.cons_coe, ← Fin.univ_val_map, ht]

theorem one_le_q' {k : Type} [Field k] [NumberField k] (v : RamanujanSelberg.Pl k) : (1 : ℝ) ≤ RamanujanSelberg.q v :=
  ArtinGaloisProofs.StrongMultiplicityOnePairs.one_le_q v

theorem main {k : Type} [Field k] [NumberField k] {r : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {S : RamanujanSelberg.RealIsobaricSum k} {x : Dat k}
    (hx : IsDatumOfIsobaricSum Sg r S x) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) : ∃ t : Fin r → ℂ,
    (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m := by
  obtain ⟨⟨hU, -⟩, hr, -, hS⟩ := hx
  obtain ⟨a, ⟨b, hb, ha⟩, hm⟩ := hS v hv
  have hq := one_le_q' v
  have ha' : a = ∑ i, b i := by
    rw [ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hU i]
  have hc : Multiset.card a = r := by
    rw [ha', Multiset.card_sum, ← hr]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨ψ, -, -, h⟩ := hb i
    exact h.1
  have hann : ∀ z ∈ a, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖z‖ ∧ ‖z‖ ≤ RamanujanSelberg.q v ^ (r : ℝ) := by
    intro z hz
    rw [ha', Multiset.mem_sum] at hz
    obtain ⟨i, -, hi⟩ := hz
    obtain ⟨ψ, hψ, h0, h⟩ := hb i
    obtain ⟨t, ht⟩ := tup (b i) h.1
    rw [← ht] at h hi
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
    obtain ⟨h1, h2⟩ :=
      ArtinGaloisProofs.SatakeDataUniqueness.sat_ann (ArtinGaloisProofs.SatakeDataUniqueness.exists_norm_le_of_mem_sp hψ) h0 (Nat.one_le_of_lt j.isLt) h j
    have hle : (((S.f i).n : ℕ) : ℝ) ≤ r := by
      rw [← hr]
      exact_mod_cast Finset.single_le_sum (f := fun i => (S.f i).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hle)).trans h1,
      h2.trans (Real.rpow_le_rpow_of_exponent_le hq hle)⟩
  obtain ⟨t, ht⟩ := tup a hc
  refine ⟨t, fun i => hann _ (by rw [← ht]; exact Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩), fun m => ?_⟩
  rw [hm m, ps, ← ht, Multiset.map_map]
  rfl

end ArtinGaloisProofs.ParameterAnnulus

namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises

theorem xAnn_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.XAnn := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.XAnn
  intro k _ _ r Sg S x hx v hv
  exact ArtinGaloisProofs.ParameterAnnulus.main hx hv

end ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises
