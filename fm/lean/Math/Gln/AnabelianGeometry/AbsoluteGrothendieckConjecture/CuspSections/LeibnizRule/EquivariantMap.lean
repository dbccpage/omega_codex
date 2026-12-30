import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.LeibnizRule.BilinearProductRule

namespace AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem leib_ext {I X : Type} [Fintype I] (m : X → I → ℂ_[p])
    (hs : Submodule.span ℂ_[p] (Set.range m) = ⊤) (a a' : I → ℂ_[p])
    (h : ∀ v, ∑ w, a w * m v w = ∑ w, a' w * m v w) : a = a' := by
  classical
  let φ : (I → ℂ_[p]) → (I → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := fun a => ∑ w, a w • LinearMap.proj w
  have hφ : ∀ a u, φ a u = ∑ w, a w * u w := by
    intro a u
    simp [φ, LinearMap.sum_apply]
  have e : φ a = φ a' := by
    apply LinearMap.ext_on hs
    rintro _ ⟨v, rfl⟩
    rw [hφ, hφ, h]
  funext w
  have := congrArg (fun f => f (Pi.single w 1)) e
  simpa [hφ, Pi.single_apply] using this

theorem padicInt_coeff_eq_of_magnus_sum_eq {V : Type} {R : ℕ} (μ : V → List (Fin R) → ℤ_[p]) (n : ℕ)
    (hs : Submodule.span ℂ_[p] (Set.range (mu0 p μ n)) = ⊤) (a a' : W0 R n → ℤ_[p])
    (h : ∀ v, ∑ w, a w * μ v w.1 = ∑ w, a' w * μ v w.1) (w : W0 R n) :
    padicIntToComplexPadic p (a w) = padicIntToComplexPadic p (a' w) := by
  have := leib_ext p (mu0 p μ n) hs (fun w => padicIntToComplexPadic p (a w)) (fun w => padicIntToComplexPadic p (a' w))
    (fun v => by
      have e := congrArg (padicIntToComplexPadic p) (h v)
      simpa only [map_sum, map_mul, mu0] using e)
  exact congrFun this w

theorem leib_trans_of (hS : SpanningStatement p) : DerivativeCommutesEquivariant p := by
  intro H' V' _ _ ρ' R' b' μ' hμ' H V _ ρ R μ ι n n' L hL f f' c c' Θ Θ' hN hD hD' u
  obtain ⟨H2, h2o, h2H, h2H', hN⟩ := hN
  obtain ⟨H1, B, h1o, h1H, hB, -, hBD⟩ := hD
  obtain ⟨H1', B', h1o', h1H', hB', -, hBD'⟩ := hD'
  have hsp := hS V' R' b' μ' hμ' n'
  have hHo : IsOpen ((H2 ⊓ H1 ⊓ H1' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (h2o.inter h1o).inter h1o'
  have hI : ∀ σ ∈ H2 ⊓ H1 ⊓ H1', ∀ j i, ∑ i', padicIntToComplexPadic p (L j i') * repMatrixComplexPadic p B' σ i' i =
      ∑ j', repMatrixComplexPadic p B σ j j' * padicIntToComplexPadic p (L j' i) := by
    intro σ hσ j i
    obtain ⟨hσ21, hσ1'⟩ := Subgroup.mem_inf.1 hσ
    obtain ⟨hσ2, hσ1⟩ := Subgroup.mem_inf.1 hσ21
    have hz : ∀ v, ∑ i, (∑ i', L j i' * B' σ i' i) * μ' v i.1 =
        ∑ i, (∑ j', B σ j j' * L j' i) * μ' v i.1 := by
      intro v
      have e1 := hL (c ⟨σ, h2H' hσ2⟩ * ρ' ⟨σ, h2H' hσ2⟩ v * (c' ⟨σ, h2H' hσ2⟩)⁻¹) j
      rw [hN ⟨σ, h2H hσ2⟩ ⟨σ, h2H' hσ2⟩ rfl hσ2 v, hB ⟨σ, h2H hσ2⟩ hσ1 (ι v) j] at e1
      simp only [hB' ⟨σ, h2H' hσ2⟩ hσ1' v, hL v] at e1
      simp only [Finset.sum_mul, Finset.mul_sum] at e1 ⊢
      simp only [mul_assoc]
      rw [Finset.sum_comm, ← e1, Finset.sum_comm]
    have := padicInt_coeff_eq_of_magnus_sum_eq p μ' n' hsp _ _ hz i
    simpa only [map_sum, map_mul, repMatrixComplexPadic] using this
  have hN := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p (W0 R' n') (W0 R n) (H2 ⊓ H1 ⊓ H1') H1' H1 (repMatrixComplexPadic p B')
    (repMatrixComplexPadic p B) Θ' Θ L hHo inf_le_right (inf_le_left.trans inf_le_right) hI hBD' hBD
  funext j
  simp only [app_eq, linZ, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hN j i
  calc _ = (∑ j', Θ j j' * padicIntToComplexPadic p (L j' i)) * u i := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ i', padicIntToComplexPadic p (L j i') * Θ' i' i) * u i := by rw [h]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

end

end AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule
