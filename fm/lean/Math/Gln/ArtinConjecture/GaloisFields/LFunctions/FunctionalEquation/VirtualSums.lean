import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.InfinitePlaces
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Filter ArtinGalois.EL ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.Pair
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.FunctionalEquationOperations
variable {F : Type} [Field F] [NumberField F]

theorem functional_equation_virtual_sum {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (hdual : ∀ φ : Fam F, ∃ η, Dual φ η) {k l : ℕ} {φ : Fam F}
    {θ : Fin k → Fam F} {θ' : Fin l → Fam F}
    (hs : SumEq (fun o : Option (Fin l) => o.elim φ θ') θ) (hθ : ∀ i, ArtinGalois.Par.FamilySelfFunctionalEquation ε (θ i)) (hθ' : ∀ i, ArtinGalois.Par.FamilySelfFunctionalEquation ε (θ' i)) :
    ArtinGalois.Par.FamilySelfFunctionalEquation ε φ := by
  intro D Φ φ' hD hΦ hφ
  choose η hη using fun i => hdual (θ i)
  choose η' hη' using fun i => hdual (θ' i)
  obtain ⟨htr, hre, hco⟩ := hs
  have etr : ∀ v, (φ.fin v).tr + ∑ i, ((θ' i).fin v).tr = ∑ i, ((θ i).fin v).tr := fun v => by
    rw [← htr v, Fintype.sum_option]; rfl
  have hI : VirtualIdentityAtInfinity φ θ θ' := ⟨fun w hw => by rw [← hre w hw, Fintype.sum_option]; rfl,
    fun w hw => by rw [← hco w hw, Fintype.sum_option]; rfl⟩
  have hI' := hI.dual hφ hη hη'
  have bad : ∀ ψ : Fam F, {v | (ψ.fin v).N ≠ 0}.Finite := fun ψ => by
    refine Filter.eventually_cofinite.1 ψ.unr |>.subset fun v hv hu => hv hu.1
  obtain ⟨T, hT⟩ : ∃ T : Finset (RamanujanSelberg.Pl F), ∀ v, v ∉ T → (φ.fin v).N = 0 ∧ (∀ i, ((θ i).fin v).N = 0) ∧ ∀ i, ((θ' i).fin v).N = 0 := by
    refine ⟨(bad φ).toFinset ∪ Finset.univ.biUnion (fun i => (bad (θ i)).toFinset) ∪
      Finset.univ.biUnion (fun i => (bad (θ' i)).toFinset), fun v hv => ?_⟩
    simpa [not_or] using hv
  filter_upwards [eventually_ge_atTop T, eventually_all.2 fun i => hθ i D Φ (η i) hD hΦ (hη i),
    eventually_all.2 fun i => hθ' i D Φ (η' i) hD hΦ (hη' i)] with S hS hA hB
  choose A A' mA mA' lA lA' eA using hA
  choose B B' mB mB' lB lB' eB using hB
  have out : ∀ v, v ∉ S → ∀ s, ((φ.fin v).WeilDeligneLFactorInv (Φ v) s * ∏ i, ((θ' i).fin v).WeilDeligneLFactorInv (Φ v) s = ∏ i, ((θ i).fin v).WeilDeligneLFactorInv (Φ v) s) ∧
      ((φ'.fin v).WeilDeligneLFactorInv (Φ v) s * ∏ i, ((η' i).fin v).WeilDeligneLFactorInv (Φ v) s = ∏ i, ((η i).fin v).WeilDeligneLFactorInv (Φ v) s) := fun v hv s => by
    obtain ⟨n0, n1, n2⟩ := hT v fun h => hv (hS h)
    have e1 : ∀ {ψ ψd : Fam F}, Dual ψ ψd → (ψ.fin v).N = 0 → (ψd.fin v).WeilDeligneLFactorInv (Φ v) s = T2 (ψ.fin v) (Φ v) (1 - s) :=
      fun {ψ ψd} h hN => by
        obtain ⟨U, hU, hL⟩ := dual_loc h v
        rw [hL, inverse_lFactor_dual_of_monodromy_zero hU hN (hΦ v)]
    constructor
    · rw [inverse_lFactor_of_monodromy_zero n0 (hΦ v), Finset.prod_congr rfl fun i _ => inverse_lFactor_of_monodromy_zero (n1 i) (hΦ v) s,
        Finset.prod_congr rfl fun i _ => inverse_lFactor_of_monodromy_zero (n2 i) (hΦ v) s]
      exact (prod_eq_of_trace_eq hE (D v) (hΦ v) _ _ _ (etr v) s).2.1
    · rw [e1 hφ n0, Finset.prod_congr rfl fun i _ => e1 (hη i) (n1 i),
        Finset.prod_congr rfl fun i _ => e1 (hη' i) (n2 i)]
      exact (prod_eq_of_trace_eq hE (D v) (hΦ v) _ _ _ (etr v) (1 - s)).2.2
  refine ⟨fun s => (∏ i, A i s) / ∏ i, B i s, fun s => (∏ i, A' i s) / ∏ i, B' i s, ?_, ?_,
    isLS_virtual_sum lA lB (fun v hv s => (out v hv s).1), isLS_virtual_sum lA' lB' (fun v hv s => (out v hv s).2), ?_⟩
  · exact fun s _ => (MeromorphicAt.fun_prod (fun (i : Fin k) (_ : i ∈ Finset.univ) => mA i s trivial)).div (MeromorphicAt.fun_prod (fun (i : Fin l) (_ : i ∈ Finset.univ) => mB i s trivial))
  · exact fun s _ => (MeromorphicAt.fun_prod (fun (i : Fin k) (_ : i ∈ Finset.univ) => mA' i s trivial)).div (MeromorphicAt.fun_prod (fun (i : Fin l) (_ : i ∈ Finset.univ) => mB' i s trivial))
  filter_upwards [eventually_all.2 eA, eventually_all.2 eB, nz_all Finset.univ fun i _ => nz_den Φ S (η i),
    nz_all Finset.univ fun i _ => nz_den Φ S (η' i), nz_all Finset.univ fun i _ => (nonvanishingCodiscrete_lSeries (mB i) (lB i)).1,
    nz_all Finset.univ fun i _ => (nonvanishingCodiscrete_lSeries (mB' i) (lB' i)).2,
    nz_all S fun v _ => nz_T2 (φ.fin v) (Φ v),
    nz_all S fun v _ => nz_all Finset.univ fun i _ => nz_T2 ((θ' i).fin v) (Φ v)]
    with s ea eb da db b0 b0' t0 t1
  have loc : ∀ v ∈ S, G ε (φ.fin v) (Φ v) (D v).ψ s * (∏ i, G ε ((θ' i).fin v) (Φ v) (D v).ψ s) *
      (∏ i, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 - s)) = (∏ i, G ε ((θ i).fin v) (Φ v) (D v).ψ s) *
        ((φ'.fin v).WeilDeligneLFactorInv (Φ v) (1 - s) * ∏ i, ((η' i).fin v).WeilDeligneLFactorInv (Φ v) (1 - s)) := fun v hv => by
    obtain ⟨U, hU, hL⟩ := dual_loc hφ v
    choose Ua hUa hLa using fun i => dual_loc (hη i) v
    choose Ub hUb hLb using fun i => dual_loc (hη' i) v
    rw [hL, Finset.prod_congr rfl fun i _ => hLa i (Φ v) (1 - s), Finset.prod_congr rfl fun i _ => hLb i (Φ v) (1 - s)]
    exact gamma_equation_virtual_sum hE (D v) (hΦ v) hU hUa hUb (etr v) s
      (mul_ne_zero (Finset.prod_ne_zero_iff.1 t0 v hv) (Finset.prod_ne_zero_iff.1 t1 v hv))
  have glob : num ε D Φ S φ s * (∏ i, num ε D Φ S (θ' i) s) * ∏ i, den Φ S (η i) s =
      (∏ i, num ε D Φ S (θ i) s) * (den Φ S φ' s * ∏ i, den Φ S (η' i) s) := by
    have L := Finset.prod_congr rfl loc
    have i1 := invLFactorInfinite_sum hI s
    have i2 := epsilon_infinite_virtual_sum hI
    have i3 := invLFactorInfinite_sum hI' (1 - s)
    simp only [num_eq, den, Finset.prod_mul_distrib] at L ⊢
    rw [Finset.prod_comm (t := (Finset.univ : Finset (Fin l))) (f := fun v i => G ε ((θ' i).fin v) (Φ v) (D v).ψ s),
      Finset.prod_comm (t := (Finset.univ : Finset (Fin k))) (f := fun v i => ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 - s)),
      Finset.prod_comm (t := (Finset.univ : Finset (Fin k))) (f := fun v i => G ε ((θ i).fin v) (Φ v) (D v).ψ s),
      Finset.prod_comm (t := (Finset.univ : Finset (Fin l))) (f := fun v i => ((η' i).fin v).WeilDeligneLFactorInv (Φ v) (1 - s))] at L
    rw [← i1, ← i2, ← i3]
    linear_combination (epsilonInfinite φ * invLFactorInfinite φ s * (∏ i, epsilonInfinite (θ' i)) * (∏ i, invLFactorInfinite (θ' i) s) * invLFactorInfinite φ' (1 - s) *
      (∏ i, invLFactorInfinite (η' i) (1 - s))) * L
  have pa : (∏ i, A i s) * ∏ i, den Φ S (η i) s = (∏ i, num ε D Φ S (θ i) s) * ∏ i, A' i (1 - s) := by
    simp only [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => ea i
  have pb : (∏ i, B i s) * ∏ i, den Φ S (η' i) s = (∏ i, num ε D Φ S (θ' i) s) * ∏ i, B' i (1 - s) := by
    simp only [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => eb i
  rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff b0 b0']
  refine mul_right_cancel₀ (mul_ne_zero db da) ?_
  generalize ∏ i, A i s = a0 at *
  generalize ∏ i, A' i (1 - s) = a1 at *
  generalize ∏ i, B i s = c0 at *
  generalize ∏ i, B' i (1 - s) = c1 at *
  generalize ∏ i, den Φ S (η i) s = d0 at *
  generalize ∏ i, den Φ S (η' i) s = d1 at *
  generalize ∏ i, num ε D Φ S (θ i) s = n0 at *
  generalize ∏ i, num ε D Φ S (θ' i) s = n1 at *
  linear_combination (den Φ S φ' s * c1 * d1) * pa - (num ε D Φ S φ s * a1 * d0) * pb - (a1 * c1) * glob

end ArtinGaloisProofs.FunctionalEquationOperations
end
