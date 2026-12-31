import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.LeibnizRule.EquivariantMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.SpanUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.OpenSubgroupAbelianization
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem two_TT {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) (u : I → ℂ_[p]) :
    TT p Θ u = infiniteMatrixMulVec p Θ u := by
  funext i
  rw [app_eq]
  rfl

theorem two_nat {H H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
    {ρ : H →* MulAut V} {R : ℕ} {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}
    (hμ : IsMagnusSeries₂ p b μ) {J : Type} [Fintype J] {j : ℕ} (ι : V → J → ℤ_[p]) (L : J → W0 R j → ℤ_[p])
    (hL : ∀ v q, ι v q = ∑ s, L q s * μ v s.1) (B : padicInertiaSubgroup p → Matrix J J ℤ_[p]) (h10 : H ≤ H0)
    {Θ : J → J → ℂ_[p]} (hBD : isSenDerivMatrix p H0 (repMatrixComplexPadic p B) Θ) {f : H → V}
    {Θ' : W0 R j → W0 R j → ℂ_[p]} (hD' : Der p ρ μ j f (fun _ => 1) Θ')
    (hN : Near p H fun σ => ∀ v, ι (f σ * ρ σ v) = B σ *ᵥ ι v) (u : W0 R j → ℂ_[p]) :
    infiniteMatrixMulVec p Θ (linZ p L u) = linZ p L (infiniteMatrixMulVec p Θ' u) := by
  obtain ⟨H2, h2o, h2H, hN⟩ := hN
  obtain ⟨H1', B', h1o', h1H', hB', -, hBD'⟩ := hD'
  have hsp := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_span p V R b μ hμ j
  have hHo : IsOpen ((H2 ⊓ H1' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact h2o.inter h1o'
  have hI : ∀ σ ∈ H2 ⊓ H1', ∀ q i, ∑ i', padicIntToComplexPadic p (L q i') * repMatrixComplexPadic p B' σ i' i =
      ∑ j', repMatrixComplexPadic p B σ q j' * padicIntToComplexPadic p (L j' i) := by
    intro σ hσ q i
    obtain ⟨hσ2, hσ1'⟩ := Subgroup.mem_inf.1 hσ
    have hz : ∀ v, ∑ i, (∑ i', L q i' * B' σ i' i) * μ v i.1 =
        ∑ i, (∑ j', B σ q j' * L j' i) * μ v i.1 := by
      intro v
      have e1 := hL (f ⟨σ, h2H hσ2⟩ * ρ ⟨σ, h2H hσ2⟩ v) q
      rw [hN ⟨σ, h2H hσ2⟩ hσ2 v] at e1
      have e2 := fun w => hB' ⟨σ, h2H hσ2⟩ hσ1' v w
      simp only [inv_one, mul_one] at e2
      simp only [e2, hL v, Matrix.mulVec, dotProduct] at e1
      simp only [Finset.sum_mul, Finset.mul_sum] at e1 ⊢
      simp only [mul_assoc]
      rw [Finset.sum_comm, ← e1, Finset.sum_comm]
    have := AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.padicInt_coeff_eq_of_magnus_sum_eq p μ j hsp _ _ hz i
    simpa only [map_sum, map_mul, repMatrixComplexPadic] using this
  have hN := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p (W0 R j) J (H2 ⊓ H1') H1' H0 (repMatrixComplexPadic p B')
    (repMatrixComplexPadic p B) Θ' Θ L hHo inf_le_right (inf_le_left.trans (h2H.trans h10)) hI hBD' hBD
  funext q
  simp only [app_eq, linZ, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hN q i
  calc _ = (∑ j', Θ q j' * padicIntToComplexPadic p (L j' i)) * u i := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ i', padicIntToComplexPadic p (L q i') * Θ' i' i) * u i := by rw [h]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

def two_lin {I J : Type} [Fintype I] (L : J → I → ℤ_[p]) : (I → ℂ_[p]) →ₗ[ℂ_[p]] (J → ℂ_[p]) :=
  (Matrix.of fun q s => padicIntToComplexPadic p (L q s)).mulVecLin

theorem two_lin_apply {I J : Type} [Fintype I] (L : J → I → ℤ_[p]) (u : I → ℂ_[p]) :
    two_lin p L u = linZ p L u := rfl

theorem two_deep {h m R j : ℕ} (n : ℕ) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p]))
    (L : Fin h × Fin m → W0 R j → ℤ_[p]) (Y : W0 R j → Fin h → padicIntMvPowerSeries p h)
    (hL : ∀ s : W0 R j, s.1 ≠ [] → ∀ q, L q s = pc p π (Y s) q)
    (hY : ∀ s : W0 R j, s.1 ≠ [] → ∀ r, Y s r ∈ OmegaIdeal p h n ^ (s.1.length - 1)) (a : ℕ)
    (u : W0 R j → ℂ_[p]) (hu : ∀ s : W0 R j, s.1.length ≤ a → u s = 0) :
    linZ p L u ∈ GG p n h π a := by
  have e : linZ p L u = ∑ s, u s • fun q => padicIntToComplexPadic p (L q s) := by
    funext q
    simp only [linZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : s.1.length ≤ a
  · rw [hu s hs, zero_smul]; exact Submodule.zero_mem _
  · have hne : s.1 ≠ [] := by
      intro h0; rw [h0] at hs; simp at hs
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y s, fun r => ?_, ?_⟩)
    · exact Ideal.pow_le_pow_right (by omega) (hY s hne r)
    · funext q; rw [hL s hne q]; rfl

def two_V {F : Type} [Group F] {h : ℕ} (n : ℕ) (ab : F → Fin h → ℤ_[p])
    (hab : ∀ g g', ab (g * g') = ab g + ab g') : Subgroup F where
  carrier := {g | ∀ i, (p : ℤ_[p]) ^ n ∣ ab g i}
  mul_mem' := fun {a b} ha hb i => by rw [hab]; exact dvd_add (ha i) (hb i)
  one_mem' := fun i => by
    have h1 : ab 1 = 0 := by
      have := hab 1 1
      rw [mul_one] at this
      exact left_eq_add.mp this
    rw [h1]; exact dvd_zero _
  inv_mem' := fun {a} ha i => by
    have h1 : ab 1 = 0 := by
      have := hab 1 1
      rw [mul_one] at this
      exact left_eq_add.mp this
    have h2 := hab a a⁻¹
    rw [mul_inv_cancel, h1] at h2
    have h3 : ab a⁻¹ = - ab a := (neg_eq_of_add_eq_zero_right h2.symm).symm
    rw [h3]; exact (dvd_neg).2 (ha i)

theorem two_V_normal {F : Type} [Group F] {h : ℕ} (n : ℕ) (ab : F → Fin h → ℤ_[p])
    (hab : ∀ g g', ab (g * g') = ab g + ab g') : (two_V p n ab hab).Normal := by
  refine ⟨fun v hv g i => ?_⟩
  have h1 : ab 1 = 0 := by
    have := hab 1 1
    rw [mul_one] at this
    exact left_eq_add.mp this
  have h2 := hab g g⁻¹
  rw [mul_inv_cancel, h1] at h2
  have h3 : ab (g * v * g⁻¹) = ab v := by
    rw [hab, hab, add_right_comm, ← h2, zero_add]
  rw [h3]; exact hv i

theorem two_V_open {F : Type} [Group F] [TopologicalSpace F] {h : ℕ} (n : ℕ) (ab : F → Fin h → ℤ_[p])
    (hab : ∀ g g', ab (g * g') = ab g + ab g') (hc : ∀ i, Continuous fun g => ab g i) :
    IsOpen (two_V p n ab hab : Set F) := by
  have e : (two_V p n ab hab : Set F) =
      ⋂ i, (fun g => ab g i) ⁻¹' {x | PadicInt.toZModPow n x = 0} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    rfl
  rw [e]
  exact isOpen_iInter_of_finite fun i =>
    ((AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ n).isOpen_fiber 0).preimage (hc i)

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.OpenSubgroupAbelianization
