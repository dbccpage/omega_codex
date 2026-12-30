import Gln.AutomorphicForms.GeneralLinear.Proofs.ProductsFromTransfers.AdjunctionProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferAdjunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : RankinSelbergIntegrals.St_ok0 → WeakTransferTowers.EulerProductLiftInduction → CuspidalLiftHasNoShift → St_sh → PoleComparisonOfProducts → ShiftedPairsEulerProduct → St_adj := by
  intro _ hfr hls hsh hpo heP k K _ _ _ _ _ T T' e m x m' hO he hm hres hx hm' hind
  have hz := hls k K T T' e m hO he hm hres
  refine ⟨hz x hx, ?_⟩
  obtain ⟨n, c, rfl⟩ := enum m
  obtain ⟨n', c', rfl⟩ := enum m'
  have hc : ∀ j, c j ∈ Finset.univ.val.map c := fun j => Multiset.mem_map_of_mem c (Finset.mem_univ_val j)
  have hc' : ∀ j, c' j ∈ Finset.univ.val.map c' := fun j => Multiset.mem_map_of_mem c' (Finset.mem_univ_val j)
  obtain ⟨i₀, -, hi₀⟩ := Multiset.mem_map.1 hx
  have hshift := hsh k K T T' x.2 _ hO (hm x hx).1 hm' hind
  obtain ⟨H, u, p, hH, hH1, hp1, -, hprod⟩ := heP K T' n (fun j => (c j).2) (fun _ => x.2) (fun _ => 0)
    (fun j => (hm _ (hc j)).1) (fun _ => (hm x hx).1)
  obtain ⟨H', u', p', hH', -, -, hp2, hprod'⟩ := heP k T n' (fun _ => e) (fun j => (c' j).2) (fun j => -(c' j).1)
    (fun _ => he) (fun j => (hm' _ (hc' j)).1)
  have hE : IsEuler T' (fun w => eulerFactorPolynomial (ten (res K e w) ((x.2 w).map (·⁻¹)))) (fun s => ∏ j, H j s / (s - 1 - u j * I) ^ p j) := by
    intro s hs
    have h := hprod s (fun _ => by simpa using hs)
    simp only [Complex.ofReal_zero, sub_zero] at h
    convert h using 4 with w
    rw [← hres w.1 w.2]
    exact (unshifted_family_eq_multisetTensor_eval c (fun j => hz _ (hc j)) w.1 _).symm
  have hE2 := hfr k K T T' e x.2 _ hO hE
  obtain ⟨j, hj1, hj2, hj3⟩ := hpo (Fin n) (Fin n') H u p H' u' p' (fun j => -(c' j).1) hH (fun i => hH1 i 1 (by simp)) hH'
    (fun j => by rw [abs_neg]; exact hshift _ (hc' j))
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
    ⟨i₀, by
      have := hp1 i₀ (by rw [hi₀]; intro v _; rfl)
      exact ⟨by rw [this.1]; exact one_ne_zero, this.2⟩⟩
  exact ⟨c' j, hc' j, fun v hv => (hp2 j hj1 hj2 v hv).symm⟩

end GeneralLinearForms.Proofs₂.TransferAdjunction
