import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Vanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senDeriv_function_eq_zero_of_eq_zero_atEveryPrime (hp : 2 ≤ p) {X I : Type} [Fintype I] [DecidableEq I] {a : padicInertiaSubgroup p → X → X}
    {H : Subgroup (padicInertiaSubgroup p)} {ν : X → I → ℤ_[p]} {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]}
    {Θ : I → I → ℂ_[p]} (hD : Dat p a H ν B) (hΘ : isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ)
    {d : I → ℂ_[p]} (h0 : co p d ν = 0) : co p (fun i' => ∑ i, d i * Θ i i') ν = 0 := by
  obtain ⟨m, ν', B', L, hD', hL, hint, hsp⟩ := ext_red p X I a H ν B hD
  obtain ⟨Θ', hΘ'⟩ := continuousRep_has_derivative_atEveryPrime p (Fin m) H B' hp hD'.1 hD'.2.1
  have hnat := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main (p := p) (Fin m) I H H H (repMatrixComplexPadic p B') (repMatrixComplexPadic p B) Θ' Θ L
    hD.1 le_rfl le_rfl (by
      intro σ hσ j l
      have h := congrArg (padicIntToComplexPadic p) (hint σ hσ j l)
      simpa only [repMatrixComplexPadic, map_sum, map_mul] using h) hΘ' hΘ
  have hA : ∀ (e : I → ℂ_[p]) (y : X),
      co p e ν y = ∑ l, (∑ i, e i * padicIntToComplexPadic p (L i l)) * padicIntToComplexPadic p (ν' y l) := by
    intro e y
    simp only [co, hL y, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring)
  have hker : ∀ e : Fin m → ℂ_[p], (∀ y, ∑ l, e l * padicIntToComplexPadic p (ν' y l) = 0) → ∀ l, e l = 0 := by
    intro e he l
    let φ : (Fin m → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
      { toFun := fun w => ∑ l, e l * w l
        map_add' := by
          intro x y
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c x
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring }
    have hle : Submodule.span ℂ_[p] (Set.range fun (y : X) (l : Fin m) => padicIntToComplexPadic p (ν' y l)) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (he y)
    rw [hsp] at hle
    have h1 := LinearMap.mem_ker.mp (hle (Submodule.mem_top : Pi.single l (1 : ℂ_[p]) ∈ ⊤))
    have h2 : φ (Pi.single l 1) = e l := by
      show ∑ l', e l' * (Pi.single l (1 : ℂ_[p]) : Fin m → ℂ_[p]) l' = e l
      simp [Pi.single_apply]
    rw [← h2]; exact h1
  have he := hker (fun l => ∑ i, d i * padicIntToComplexPadic p (L i l)) (fun y => by
    rw [← hA]; exact congrFun h0 y)
  funext y
  rw [hA, Pi.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have e2 : ∑ i, (∑ i0, d i0 * Θ i0 i) * padicIntToComplexPadic p (L i l) =
      ∑ l', (∑ i, d i * padicIntToComplexPadic p (L i l')) * Θ' l' l := by
    calc _ = ∑ i0, d i0 * ∑ i, Θ i0 i * padicIntToComplexPadic p (L i l) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm.trans
              (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      _ = ∑ i0, d i0 * ∑ l', padicIntToComplexPadic p (L i0 l') * Θ' l' l :=
            Finset.sum_congr rfl fun i0 _ => by rw [hnat]
      _ = _ := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm.trans
              (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [e2]
  simp [he]

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
