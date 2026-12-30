import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.CosetEigenvectors.Coset
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.CosetEigenvectors.TwistedDiagonalisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Cusps.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Main
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem base_dif_comp {G K A : Type} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
    [AddCommGroup A] (φ : G →* K) (l : List G) (h : K → A) :
    dif l (fun y => h (φ y)) = dif (l.map φ) h := by
  induction l generalizing h with
  | nil => simp [dif]
  | cons v l ih =>
    simp only [dif, List.map_cons]
    rw [← ih]
    congr 1
    funext y
    rw [map_mul]

theorem base_main_of (hMAG : MagnusExpansion p) : BaseStep₂ p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc T hT V hVn hVo f hf
  have hp : p ≠ 2 := hM.1.1
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨H1, h10, ρ1, g', m', α', β', y, hρ1, hM1, hW1, hc1, hq⟩ :=
    AbsoluteGrothendieck.IwasawaAlgebraModules.CuspCocycles.cuspDifferenceLowersWeight_holds p H0 F ρ g n α β x hM hW c hc V hVo hVn
  obtain ⟨R, b1, hb1⟩ := hM1.1.2.2.2.1
  have hBH : IsFreeProPContinuousAction p H1 V ρ1 b1 := ⟨hM1.1.1, hM1.1.2.1, hM1.1.2.2.1, hb1, hM1.1.2.2.2.2.1⟩
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H1 V ρ1 _ _ hBH
  have hGB := eigenvectorLinearPartsSpan_holds p H1 V ρ1 g' (m' + 1) α' β' y hM1 hW1 _ hc1 R b1 μ hBH hμ
  obtain ⟨Θ0, hΘ0⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H1 V ρ1 R b1 μ hBH hμ 2 (fun _ => 1) (fun _ => 1)
    (cocycle_const_one p hBH.2.1) (cocycle_const_one p hBH.2.1)
  have hss0 := isDiagonalisableIntEigen_of_untwisted p hBH hμ hΘ0 (hGB.1 Θ0 hΘ0)
  have hcos : ∀ (q : F) (d : W0 R 2 → ℂ_[p]), co p d (base_nu p V q μ) ∈ IntegerEigenvectorSpan T Set.univ := by
    intro q d
    obtain ⟨fc, c', v, hfc, hat, hnear⟩ := hq q
    obtain ⟨Θ, hΘ⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H1 V ρ1 R b1 μ hBH hμ 2 fc (fun _ => 1) hfc
      (cocycle_const_one p hBH.2.1)
    obtain ⟨u, hu0, hu, -⟩ := hGB.2 fc c' v hfc hat Θ hΘ
    exact base_coset p hp hT h10 hρ1 q hnear hΘ (isDiagonalisableIntEigen_of_twisted_derivative p hμ hΘ0 hss0 hΘ hu0 hu) d
  have hexp := ((hMAG V R b1 hBH.2.2.1 hb1).2.2 μ hμ 2).1
  have hpart : ∀ q : F, (fun z => if q⁻¹ * z ∈ V then f z else 0) ∈ IntegerEigenvectorSpan T Set.univ := by
    intro q
    let φ : V →* F :=
      { toFun := fun v => q * (v : F) * q⁻¹
        map_one' := by simp
        map_mul' := fun a b => by simp only [Subgroup.coe_mul]; group }
    have hg : Continuous fun v : V => f (q * (v : F)) :=
      hf.1.comp (continuous_const.mul continuous_subtype_val)
    have hdif : ∀ l : List V, l.length = 2 + 1 → dif l (fun v : V => f (q * (v : F))) = 0 := by
      intro l hl
      have e : (fun v : V => f (q * (v : F))) = fun v => (fun z => f (z * q)) (φ v) := by
        funext v; simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk]; congr 1; group
      rw [e]
      refine (base_dif_comp φ l (fun z => f (z * q))).trans ?_
      refine hf.2 _ (fun w hw => ?_) (by rw [List.length_map, hl]) q
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
      exact hVn.conj_mem _ v.2 q
    have hE := hexp _ hg hdif
    convert hcos q (fun s => dif (s.1.map fun r => (b1 r : V)) fun v : V => f (q * (v : F))) using 1
    funext z
    simp only [co, base_nu]
    by_cases hz : q⁻¹ * z ∈ V
    · rw [if_pos hz]
      simp only [dif_pos hz]
      have := hE ⟨q⁻¹ * z, hz⟩
      simp only [mul_inv_cancel_left] at this
      exact this
    · rw [if_neg hz]
      simp [dif_neg hz]
  have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  let _ : Fintype (F ⧸ V) := Fintype.ofFinite _
  have hsum : f = ∑ Q : F ⧸ V, fun z => if (Q.out)⁻¹ * z ∈ V then f z else 0 := by
    funext z
    rw [Finset.sum_apply, Finset.sum_eq_single (QuotientGroup.mk z : F ⧸ V)]
    · rw [if_pos]
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    · intro Q _ hQ
      rw [if_neg]
      intro h
      apply hQ
      rw [← QuotientGroup.out_eq' Q]
      exact QuotientGroup.eq.2 h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  exact Submodule.sum_mem _ fun Q _ => hpart Q.out

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors
