import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.VanishingOrder.OrderPreservation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_drop {I M : Type} [AddCommGroup M] [Module ℂ_[p] M] (Z : Set M) (h0 : (0 : M) ∈ Z)
    (J : (I → ℂ_[p]) →ₗ[ℂ_[p]] M) (k : ℕ) (Q : ℤ → (I → ℂ_[p]) → Prop)
    (hQ : Q 0 0) {w : ℤ} {x : I → ℂ_[p]} (hx : Q w x) (hZ : w < 0 ∨ (k = 0 ∧ 1 < w) → J x ∈ Z) :
    ∃ (x' : I → ℂ_[p]) (w' : ℕ), Q w' x' ∧ J x - J x' ∈ Z ∧ (k = 0 → w' ≤ 1) := by
  by_cases hb : w < 0 ∨ (k = 0 ∧ 1 < w)
  · exact ⟨0, 0, hQ, by simpa using hZ hb, fun _ => zero_le_one⟩
  · refine ⟨x, w.toNat, ?_, by simpa using h0, fun hk => by omega⟩
    rwa [Int.toNat_of_nonneg (by omega)]

variable (p) in
theorem functionsToModulesAssembly_holds : FunctionsToModulesAssembly p := by
  intro hMAT hSEN hWTP hJM hJF hO3 B c hU hn hat V hV hNV d e R b hb act ab hP hk cc up D U T hF hB
  have p2 : p ≠ 2 := c.hyp.1.1
  obtain ⟨T0, hT0⟩ := SenOperatorOnFunctions.SenOperatorExistence.ext_main p p2 c.F (SenOperatorOnFunctions.ac p c.ρ)
  have hSt : IsOneCuspSenDerivative p c T0 := ⟨⟨hn, hat⟩, hT0⟩
  have hJ0 := hJM B c T0 hSt (hJF B c T0 hSt (hO3 B c T0 hU hT0))
    ⟨V, d, e, R, b, act, ab, cc, up, D, U, T, hV, hNV, hb, hP, hk, hF, hB⟩
  dsimp only at hJ0
  obtain ⟨lam, hlam, hJ⟩ := hJ0
  refine ⟨lam, hlam, fun t u hL n ζ hζ => ?_⟩
  obtain ⟨y, hy⟩ := hJ t u hL n ζ hζ
  refine ⟨y, fun k => ?_⟩
  obtain ⟨m, π, H, A, Θ, J, hM⟩ := hMAT p2 d e R act cc up U T hB t u hL n ζ hζ k
  obtain ⟨L, hW⟩ := hWTP B c hSt.1 ⟨V, d, e, R, b, act, ab, cc, up, D, U, T, hV, hNV, hb, hP, hk, hF, hB⟩
    t n ζ k m π H A Θ J hM
  replace hy := hy k m π H A Θ J hM
  dsimp only at hW
  obtain ⟨hπ, hH, hHG, hGam, hrep, hpc, hder, hJ1, hJ2, hJ3⟩ := hM
  obtain ⟨H', N, x0, w0, hH', hle, hsp, hx0⟩ := hSEN p2 _ H A Θ L hH hrep hder hW
  have hS := foxDerivation_preserves_order hb hP hF hNV hk ⟨n, hζ⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = D '' (ClosedSurfaceGroupGalois.Up.L0.Rad c.x : Set c.F) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = fun r : Fin R => ab (b r) := ⟨_, rfl⟩
  obtain ⟨la, hla⟩ : ∃ la, la = OpenSubgroupModule.lg p lam := ⟨_, rfl⟩
  rw [← hSd, ← hδ] at hS
  rw [← hSd, ← hδ, ← hla] at hy ⊢
  choose x w hx hxZ hw using fun l : Fin N => as_drop (as_Z S ζ k : Set _) (zero_mem _) J k
    (fun w x => ((TT p Θ - (w : Module.End ℂ_[p] (Fin R × Fin m → ℂ_[p]))) ^ L) x = 0 ∧
      ∀ σ ∈ H', (fun i => ∑ j, padicIntToComplexPadic p (A σ i j) * σ • x j) =
        ∑ i ∈ Finset.range L, (chi p (σ : padicAbsGaloisGroup p) ^ w *
          AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) ^ i / (i.factorial : ℂ_[p])) •
            ((TT p Θ - (w : Module.End ℂ_[p] (Fin R × Fin m → ℂ_[p]))) ^ i) x)
    ⟨map_zero _, fun σ _ => by
      have h0 : σ • (0 : ℂ_[p]) = 0 := smul_zero (σ : padicAbsGaloisGroup p)
      funext i
      simp [h0]⟩ (hx0 l) fun hbad => as_iff.1 ((hy _ L _ (hx0 l).1).2 hbad)
  obtain ⟨mq, hmq⟩ := as_lift (R := R) hπ
  obtain ⟨ε⟩ : Nonempty (Fin (Fintype.card (Fin R × Fin m)) ≃ Fin R × Fin m) := ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin N → Fin R → padicComplexPowerSeries p (d + 1 + e), v = fun l => ∑ q, x l q • vectorAtPoint p ζ (mq q) := ⟨_, rfl⟩
  have hvJ : ∀ l, v l - J (x l) ∈ as_P p (d + 1 + e) R k := fun l => by
    rw [hv]
    refine as_comb hJ1 _ _ _ fun i => ?_
    simp [complexPadicCoordinates, hmq, Pi.single_apply, apply_ite (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι]
  have hit := fun l => as_iter (y := y) hS (fun z hz => (hy (w l) L z hz).1) (hx l).1 (hvJ l)
  refine ⟨H', hH', hle.trans hHG, fun σ hσ => hGam σ (hle hσ), N, _, L, fun l q => x l (ε q), fun _ q => mq (ε q),
    w, v, fun l => ?_, fun h0 l => hw l h0, fun v' => ?_, fun l => ?_, fun l => ?_, fun σ hσ l => ?_⟩
  · simp only [as_Csmul, hv]
    exact (ε.sum_comp fun q => x l q • vectorAtPoint p ζ (mq q)).symm
  · obtain ⟨z, hz⟩ := hJ2 v'
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hsp ▸ Submodule.mem_top (x := z))
    refine ⟨a, as_iff.2 ?_⟩
    have h1 : ∑ l, (MvPowerSeries.C (a l) : padicComplexPowerSeries p (d + 1 + e)) • (J (x0 l) - v l) ∈ as_Z S ζ k :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (by
        simpa using sub_mem (hxZ l) (mem_vanishing_of_mem_highOrder (S := S) (ζ := ζ) (hvJ l)))
    have h2 := add_mem (mem_vanishing_of_mem_highOrder (mem_highOrder_of_jet_vanishing_empty hz)) h1
    simp only [as_Csmul, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel] at h2 ⊢
    exact h2
  · have h1 := mem_vanishing_of_mem_highOrder (S := S) (ζ := ζ) (as_Th hB.1 hL (T.map (shift p ζ)) (hvJ l))
    have h2 := mem_vanishing_of_mem_highOrder (S := S) (ζ := ζ) (mem_highOrder_of_jet_vanishing_empty (hJ3 (x l)))
    have h3 := hit l 1
    have h4 := Submodule.smul_mem _ (w l : padicComplexPowerSeries p (d + 1 + e)) (mem_vanishing_of_mem_highOrder (S := S) (ζ := ζ) (hvJ l))
    refine as_iff.2 ?_
    convert add_mem (sub_mem (sub_mem h1 h2) h4) h3 using 1
    have e1 : J (((w l : ℤ) : Module.End ℂ_[p] (Fin R × Fin m → ℂ_[p])) (x l)) =
        (w l : padicComplexPowerSeries p (d + 1 + e)) • J (x l) := by
      rw [Int.cast_natCast, Module.End.natCast_apply, map_nsmul, Nat.cast_smul_eq_nsmul]
    simp only [pow_one, LinearMap.sub_apply, map_sub, e1, Function.iterate_one, Nil, Thc, zero_smul, add_zero,
      smul_sub]
    abel
  · have h1 := neg_mem (hit l L)
    rw [(hx l).1, map_zero, zero_sub, neg_neg] at h1
    exact as_iff.2 h1
  · have h1 := as_comb hJ1 (fun q => σ • x l q) (fun q => auxiliaryActionDatum p act U σ (mq q))
      (fun i => ∑ j, padicIntToComplexPadic p (A σ i j) * σ • x l j) fun i => by
        simp only [complexPadicCoordinates, hpc σ (hle hσ), hmq, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [(hx l).2 σ hσ, map_sum] at h1
    have h2 := Submodule.sum_mem (as_Z S ζ k) (t := Finset.range L) fun i _ => Submodule.smul_mem _
      (MvPowerSeries.C (chi p (σ : padicAbsGaloisGroup p) ^ w l * AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) ^ i /
        (i.factorial : ℂ_[p])) : padicComplexPowerSeries p (d + 1 + e)) (hit l i)
    have h3 := add_mem (mem_vanishing_of_mem_highOrder h1) h2
    simp only [as_Csmul, map_smul, smul_sub, Finset.sum_sub_distrib, zpow_natCast, sub_add_sub_cancel] at h3 ⊢
    rw [ε.sum_comp fun q => (σ • x l q) • vectorAtPoint p ζ (auxiliaryActionDatum p act U σ (mq q))]
    exact as_iff.2 h3

end
end AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
