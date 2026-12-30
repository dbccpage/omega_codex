import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.DetPart01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.AbelianHomomorphisms

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm
open scoped commutatorElement IsMulCommutative
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isPGroup_prod_pi_heisenberg (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) (κ : Type) [Fintype κ] :
    IsPGroup p (P × (κ → AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis p)) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
  apply IsPGroup.of_card (n := n + 3 * Fintype.card κ)
  rw [Nat.card_prod, Nat.card_pi, hn, Finset.prod_const, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_card, Finset.card_univ,
    pow_add, pow_mul]

theorem map_mem_commutator_of_heisenberg_maps_kill {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → V) (hx : a3_Free p x)
    (l : ι → V → ZMod p) (hlH : ∀ i, l i ∈ locallyConstantHomsZMod p V)
    (hlx : ∀ i j, l i (x j) = if i = j then 1 else 0)
    (T : ι → ι → V → ZMod p) (hTlc : ∀ i j, IsLocallyConstant (T i j))
    (hTm : ∀ i j a b, T i j (a * b) = T i j a + T i j b + l i a * l j b)
    (z : V) (hz : ∀ f, IsHom p (⊤ : Subgroup V) f → f z = 0) (hTz : ∀ i j, T i j z = 0)
    (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) (π : V →* P) (hπ : IsLocallyConstant π) :
    π z ∈ ⁅lam p P 1, (⊤ : Subgroup P)⁆ := by
  have hfin := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_finite p
  let θ : ι × ι → V →* AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis p := fun q =>
    a3_theta p (l q.1) (l q.2) (T q.1 q.2) (hlH q.1).2 (hlH q.2).2 (hTm q.1 q.2)
  have hθ : ∀ q, IsLocallyConstant (θ q) := fun q =>
    a3_theta_lc p _ _ _ _ _ _ (hlH q.1).1 (hlH q.2).1 (hTlc q.1 q.2)
  let Φ : V →* P × (ι × ι → AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis p) := π.prod (MonoidHom.pi θ)
  let G : Subgroup (P × (ι × ι → AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis p)) := Φ.range
  let Ψ : V →* G := Φ.rangeRestrict
  have hΨs : Function.Surjective Ψ := Φ.rangeRestrict_surjective
  have hG : IsPGroup p G := (isPGroup_prod_pi_heisenberg p P hP (ι × ι)).to_subgroup G
  have hΨ : IsLocallyConstant Ψ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    have h1 := (IsLocallyConstant.iff_eventually_eq _).1 hπ v
    have h2 : ∀ᶠ y in nhds v, ∀ q, θ q y = θ q v :=
      Filter.eventually_all.2 fun q => (IsLocallyConstant.iff_eventually_eq _).1 (hθ q) v
    filter_upwards [h1, h2] with y e1 e2
    exact Subtype.ext (Prod.ext e1 (funext e2))
  have hgen : Subgroup.closure (Set.range fun i => Ψ (x i)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨v, rfl⟩ := hΨs g
    exact a3_gen p x hx hG Ψ hΨ v
  have hzc : Ψ z ∈ commutator G := by
    have hf : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
    have hA : IsPGroup p (Abelianization G) := hG.to_quotient (commutator G)
    have h := a3_ab p x hx z hz (Abelianization G) hA (Abelianization.of.comp Ψ)
      (hΨ.comp Abelianization.of)
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    exact h
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hdet := a3_det p (fun i => Ψ (x i)) hgen
    (fun i g => ((g : P × (ι × ι → AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis p)).2 (i, i)).a)
    (fun i a b => rfl)
    (fun i j => by
      show l i (x j) = _
      rw [hlx]
      by_cases h : i = j
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h])
    (fun i j g => ((g : P × (ι × ι → AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis p)).2 (i, j)).c)
    (fun i j a b => by
      obtain ⟨u, rfl⟩ := hΨs a
      obtain ⟨w, rfl⟩ := hΨs b
      rfl)
    (Ψ z) hzc (fun i j => hTz i j)
  let pr : G →* P := (MonoidHom.fst P _).comp G.subtype
  have h3 : pr (Ψ z) ∈ (⁅lam p G 1, (⊤ : Subgroup G)⁆).map pr := Subgroup.mem_map_of_mem pr hdet
  rw [Subgroup.map_commutator] at h3
  exact Subgroup.commutator_mono (lowerPCentralSeries_map_le p pr 1) le_top h3

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
