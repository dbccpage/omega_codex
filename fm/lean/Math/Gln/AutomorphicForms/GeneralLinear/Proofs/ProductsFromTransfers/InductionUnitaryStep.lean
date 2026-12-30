import Gln.AutomorphicForms.GeneralLinear.Proofs.ProductsFromTransfers.AdjunctionProducts
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.RiemannHypothesisAscent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferInductionShifts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.Proofs₂.TransferAdjunction

theorem main : RankinSelbergIntegrals.St_ok0 → WeakTransferTowers.EulerProductLiftInduction → AutomorphicSumClosureProperties → LiftsOfSumsAreSums → CuspidalLiftHasNoShift → St_sh → ShiftedPairsEulerProduct → PoleProductShiftComparison → InductionShiftsNonneg := by
  intro _ hfr ha0 haR hls hsh heP hpo k K _ _ _ _ _ T T' b m' hSt hO hb hm' hind x hx
  have hshift := hsh k K T T' b _ hO hb hm' hind
  obtain ⟨n', c', rfl⟩ := enum m'
  have hc' : ∀ j, c' j ∈ Finset.univ.val.map c' := fun j => Multiset.mem_map_of_mem c' (Finset.mem_univ_val j)
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hx
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => (c' j).1) ⟨i, Finset.mem_univ i⟩
  have he := (hm' _ (hc' j₀)).1
  obtain ⟨m, hm, hres⟩ := haR k K T T' (c' j₀).2 hSt hO ((ha0 k T).2.2.1 _ he)
  have hz := hls k K T T' (c' j₀).2 m hO he hm hres
  obtain ⟨n, c, rfl⟩ := enum m
  have hc : ∀ j, c j ∈ Finset.univ.val.map c := fun j => Multiset.mem_map_of_mem c (Finset.mem_univ_val j)
  obtain ⟨H, u, p, hH, -, -, -, hprod⟩ := heP K T' n (fun j => (c j).2) (fun _ => b) (fun _ => 0)
    (fun j => (hm _ (hc j)).1) (fun _ => hb)
  obtain ⟨H', u', p', hH', hH1', hp1, -, hprod'⟩ := heP k T n' (fun _ => (c' j₀).2) (fun j => (c' j).2) (fun j => -(c' j).1)
    (fun _ => he) (fun j => (hm' _ (hc' j)).1)
  have hE : IsEuler T' (fun w => eulerFactorPolynomial (ten (res K (c' j₀).2 w) ((b w).map (·⁻¹)))) (fun s => ∏ j, H j s / (s - 1 - u j * I) ^ p j) := by
    intro s hs
    have h := hprod s (fun _ => by simpa using hs)
    simp only [Complex.ofReal_zero, sub_zero] at h
    convert h using 4 with w
    rw [← hres w.1 w.2]
    exact (unshifted_family_eq_multisetTensor_eval c (fun j => hz _ (hc j)) w.1 _).symm
  have hE2 := hfr k K T T' (c' j₀).2 b _ hO hE
  have hp := hp1 j₀ (fun v _ => rfl)
  have key := hpo (Fin n) (Fin n') H u p H' u' p' (fun j => -(c' j).1) (-(c' j₀).1) j₀ hH hH' hH1'
    (fun j => neg_le_neg (hj₀ j (Finset.mem_univ j)))
    (by have := abs_lt.1 (hshift _ (hc' j₀)); linarith [this.1])
    (by
      intro s hs
      have h1 := hE2 s (by linarith)
      have h2 := hprod' s (fun j => by
        have := abs_lt.1 (hshift _ (hc' j))
        linarith [this.1, this.2])
      refine HasProd.unique h1 ?_
      convert h2 using 4 with v
      rw [← hind v.1 v.2]
      exact (tensor_inv_shifted_family_eq c' v.1 (by unfold q; positivity) _).symm)
    (by rw [hp.1]; exact one_ne_zero) hp.2 rfl
  have := hj₀ i (Finset.mem_univ i)
  rw [← hi]
  linarith

end GeneralLinearForms.Proofs₂.TransferInductionShifts
