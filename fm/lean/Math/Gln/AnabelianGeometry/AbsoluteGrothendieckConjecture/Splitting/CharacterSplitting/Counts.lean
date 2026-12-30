import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Decomposition

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W N : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {M : Subgroup F} {k : ℕ} {Ξ : Set (Fin h → ℂ_[p])}
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
set_option linter.unusedSectionVars false

theorem rank_and_radical_eq_finsum_over_points (hH : sh_H W N g h s ab ψ) (hL : sh_L W ab M k Ξ) :
    Ξ.Finite ∧ Ξ.ncard = M.relIndex W ∧ kap p M N = ∑ᶠ ζ ∈ Ξ, (al p s ab ψ N).kz ζ ∧
      finrank ℂ_[p] (Rad p M N) + Ξ.ncard = 1 + ∑ᶠ ζ ∈ Ξ, finrank ℂ_[p] ((al p s ab ψ N).radicalAt ζ) := by
  classical
  have hf := sh_fin hL
  haveI : Fintype Ξ := hf.fintype
  obtain ⟨r, hon, hk, hq, hrd, -⟩ := sh_decomp hH hL
  let e : Ξ ≃ Ξ :=
    { toFun := fun i => ⟨(i : Fin h → ℂ_[p])⁻¹, sh_inv_mem hL i.2⟩
      invFun := fun i => ⟨(i : Fin h → ℂ_[p])⁻¹, sh_inv_mem hL i.2⟩
      left_inv := fun i => Subtype.ext (inv_inv _)
      right_inv := fun i => Subtype.ext (inv_inv _) }
  let Φ : (Ξ → Fin (al p s ab ψ N).R → ℂ_[p]) →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p M := ∑ i, (r i).comp (LinearMap.proj i)
  have hΦ : ∀ x, Φ x = ∑ i, r i (x i) := by
    intro x
    simp [Φ]
  obtain ⟨c1, c2⟩ := sh_count (K := ℂ_[p]) (R := (al p s ab ψ N).R) Φ (FormsVanishingOn p M N) (Rad p M N)
    (fun i : Ξ => (al p s ab ψ N).SpanOfValuesAt (i : Fin h → ℂ_[p])) (fun i : Ξ => (al p s ab ψ N).orthogonalComplementAt (i : Fin h → ℂ_[p]))
    (fun i : Ξ => (al p s ab ψ N).ρz (i : Fin h → ℂ_[p])) (fun i : Ξ => (al p s ab ψ N).dz (i : Fin h → ℂ_[p])) e
    (fun i => relation_at_point_mem_values _ hH.Ok _) (fun i => sh_r_dim _ hH.Ok (sh_tor hL i.2)) (fun i => boundary_mem_annihilator_sup_orthogonalComplementAt _ hH.Ok (sh_tor hL i.2))
    (fun i => sh_r_rho_d _ hH.Ok (sh_tor hL i.2))
    (fun φ => by obtain ⟨x, hx, he⟩ := hon φ; exact ⟨x, hx, by rw [hΦ]; exact he⟩)
    (fun x hx => by rw [hΦ]; exact hk x hx) (fun x hx => by rw [hΦ]; exact hq x hx)
    (fun x hx => by rw [hΦ]; exact hrd x hx)
  have hsum : ∀ f : (Fin h → ℂ_[p]) → ℕ, ∑ᶠ ζ ∈ Ξ, f ζ = ∑ i : Ξ, f i := fun f => by
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  have hn : Ξ.ncard = Fintype.card Ξ := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h1 : (Finset.univ.filter fun i : Ξ => (al p s ab ψ N).dz (i : Fin h → ℂ_[p]) ≠ 0) =
      Finset.univ.erase ⟨1, sh_one_mem hL⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq]
    exact not_congr ((boundary_at_point_eq_zero_iff _ hH.Ok (sh_tor hL i.2)).trans (Subtype.ext_iff (a1 := i) (a2 := ⟨1, sh_one_mem hL⟩)).symm)
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at c2
  have hpos : 0 < Fintype.card Ξ := Fintype.card_pos_iff.2 ⟨⟨1, sh_one_mem hL⟩⟩
  refine ⟨hf, hn.trans (sh_orth hH.Wo hH.C hL).1, ?_, ?_⟩
  · exact c1.trans (hsum fun ζ => (al p s ab ψ N).kz ζ).symm
  · have c3 : finrank ℂ_[p] (Rad p M N) + (Fintype.card Ξ - 1) =
        ∑ᶠ ζ ∈ Ξ, finrank ℂ_[p] ((al p s ab ψ N).radicalAt ζ) :=
      c2.trans (hsum fun ζ => finrank ℂ_[p] ((al p s ab ψ N).radicalAt ζ)).symm
    rw [← c3, hn]
    omega

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
