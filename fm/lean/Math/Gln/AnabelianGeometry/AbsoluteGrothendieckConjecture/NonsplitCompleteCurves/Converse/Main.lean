import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Converse.CyclotomicCharacterOnForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.WeightsFromJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.GroupIsomorphism

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem H2E_of_isCurveE (hp : p ≠ 2) (pr : E →* Γ) (hpc : Continuous pr) {g : ℕ} {a0 b0 : Fin g → (⊤ : Subgroup pr.ker)}
    (hab : SurfSys p ⊤ g a0 b0) (hX : CrossedProductExtension.IsCurveE p pr.ker.subtype pr (Fin.elim0 : Fin 0 → pr.ker) g) :
    H2E p pr a0 b0 := by
  classical
  have : CompactSpace pr.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p pr hpc
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, Φ, rfl, -, hS, hc, hsu, hk, hσ, hΦi, -, hΦγ, hΦa, -, hε, -⟩ := hX
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => by
    obtain ⟨c, -⟩ := (hS V).1 hV
    exact c.elim0
  have hπ : CurveSurfaceGroup.Grp p ∅ π := ⟨hc, hsu, fun γ => (hk γ).trans (CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ ∅ γ)⟩
  intro e l l' hl hl'
  obtain ⟨T, hT⟩ := SmoothCurveNoNode.LocalSection.exists_algebraicClosure_aut_extending (CrossedProductExtension.Fx π) (Φ e)
  have hTM : ∀ z : M, T (algebraMap M (AlgebraicClosure M) z) =
      algebraMap M (AlgebraicClosure M) (a (pr e) z) := fun z => by
    have h1 := hT (algebraMap M (CrossedProductExtension.Fx π) z)
    rw [hΦa] at h1
    exact h1
  exact semilinear_acts_on_form_by_cyclotomic_character hp π hπ hε hab (pr e : padicAbsGaloisGroup p) (a (pr e)) (hσ (pr e)).1 T hTM (MulAut.conjNormal e)
    (fun γ γ' h => Subtype.ext (by
      rw [MulAut.conjNormal_apply]
      exact SmoothCurveNoNode.LocalSection.lift_conj_galois_action pr.ker.subtype Φ hΦi hΦγ T e (fun z => (hT z).symm) γ γ' h)) l l' hl hl'

theorem exists_section_action_eq_conj (π : E →* Γ) (hπ : Continuous π) (hZ : ∀ f : π.ker, (∀ y, f * y = y * f) → f = 1)
    {G : Type} [Group G] [TopologicalSpace G] (s : G →* E) (hs : Continuous s) (ρ : G →* MulAut π.ker)
    (hρ : Continuous fun q : G × π.ker => ρ q.1 q.2)
    (h : ∀ τ : G, ∃ u : π.ker, ∀ y : π.ker, ((ρ τ y : π.ker) : E) = u * (s τ * y * (s τ)⁻¹) * (u : E)⁻¹) :
    ∃ s' : G →* E, Continuous s' ∧ (∀ τ, π (s' τ) = π (s τ)) ∧
      ∀ (τ : G) (y : π.ker), ((ρ τ y : π.ker) : E) = s' τ * y * (s' τ)⁻¹ := by
  have uq : ∀ e e' : E, π e = π e' → (∀ y : π.ker, e * y * e⁻¹ = e' * y * e'⁻¹) → e = e' := fun e e' h1 h2 => by
    have hk : e'⁻¹ * e ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
    have h3 := hZ ⟨_, hk⟩ fun y => Subtype.ext (by
      show e'⁻¹ * e * y = y * (e'⁻¹ * e)
      calc e'⁻¹ * e * y = e'⁻¹ * (e * y * e⁻¹) * e := by group
        _ = _ := by rw [h2]; group)
    exact (inv_mul_eq_one.1 (congrArg Subtype.val h3)).symm
  choose u hu using h
  have h1 : ∀ τ, π ((u τ : E) * s τ) = π (s τ) := fun τ => by rw [map_mul, (u τ).2, one_mul]
  have h2 : ∀ (τ : G) (y : π.ker), ((ρ τ y : π.ker) : E) = (u τ : E) * s τ * y * ((u τ : E) * s τ)⁻¹ :=
    fun τ y => by rw [hu]; group
  refine ⟨MonoidHom.mk' (fun τ => (u τ : E) * s τ) fun τ τ' => uq _ _ ?_ fun y => ?_, ?_, h1, h2⟩
  · rw [h1, map_mul π (_ * _), h1, h1, map_mul, map_mul]
  · rw [← h2, map_mul, MulAut.mul_apply, h2 τ, h2 τ']
    group
  · show Continuous fun τ => (u τ : E) * s τ
    let D : Set (G × E) := {q | π q.2 = π (s q.1) ∧ ∀ y : π.ker, ((ρ q.1 y : π.ker) : E) = q.2 * y * q.2⁻¹}
    have hD : IsClosed D := by
      refine (isClosed_eq (hπ.comp continuous_snd) (hπ.comp (hs.comp continuous_fst))).inter ?_
      show IsClosed {q : G × E | ∀ y : π.ker, ((ρ q.1 y : π.ker) : E) = q.2 * y * q.2⁻¹}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun y => isClosed_eq
        (continuous_subtype_val.comp (hρ.comp (continuous_fst.prodMk continuous_const)))
        ((continuous_snd.mul continuous_const).mul continuous_snd.inv)
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have h3 := isClosedMap_fst_of_compactSpace _ (hD.inter (hC.preimage continuous_snd))
    convert h3 using 1
    ext τ
    refine ⟨fun h => ⟨(τ, _), ⟨⟨h1 τ, h2 τ⟩, h⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨hq, hqC⟩, rfl⟩
    have : (u q.1 : E) * s q.1 = q.2 := uq _ _ ((h1 _).trans hq.1.symm) fun y => (h2 _ y).symm.trans (hq.2 y)
    show (u q.1 : E) * s q.1 ∈ C
    rw [this]
    exact hqC

theorem closedSurfaceExtension_converse (p : ℕ) [Fact p.Prime] : Conv_Of p := by
  intro hNSC hp Γ E _ _ _ _ _ _ π g a b hΓ hπ hsu _ hab hX
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨-, G3, H0, ρ3, ρ, hS, hA, hC⟩ := SmoothCurveNoNode.curve_group_section_holds p Γ E π g 0 _ hΓ hπ hsu hX
  obtain ⟨hG, hW, hT, ⟨G4, H4, ρ4, ρ', k1, k2, k3, k4⟩, -, hH⟩ :=
    AbsoluteGrothendieck.ClosedSurfaceTowers.Cv.localTheoremConverse_holds₅ p hp G3 H0 π.ker ρ3 ρ g hab.1 hA hC
  refine ⟨H2E_of_isCurveE hp π hπ hab hX, SmoothCurveNoNode.smoothCurve_WE_holds p Γ G3 H0 E π.ker π _ ρ3 ρ hπ hS hA hT hW, ?_, ?_⟩
  · obtain rfl : H4 = ClosedSurfaceGroups.InertiaOfOpenSubgroup p G4 := Subgroup.ext k2.2.2.1
    have hG4 := (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_tw hG hA (hH a b hab) k1 k2 k3).1
    have h5 : InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b := fun σ l l' hl hl' => by
      rw [← hA.2.2.2 σ ⟨_, (hA.2.2.1 σ).1 σ.2⟩ rfl]
      exact hH a b hab _ l l' hl hl'
    have hZ : ∀ f : π.ker, (∀ y, f * y = y * f) → f = 1 :=
      AbsoluteGrothendieck.ClosedSurfaceTowers.Tr.tr_cen (⟨H0, π.ker, ρ, g, a, b, ⟨hG, hab, h5⟩, hW⟩ : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base p)
    obtain ⟨-, -, s, hsc, hs, hρ⟩ := hS
    let j : ClosedSurfaceGroups.InertiaOfOpenSubgroup p G4 →* G3 := ((padicInertiaSubgroup p).subtype.comp (ClosedSurfaceGroups.InertiaOfOpenSubgroup p G4).subtype).codRestrict G3 fun τ => k1 τ.2
    have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    obtain ⟨s', c1, c2, c3⟩ := exists_section_action_eq_conj π hπ hZ (s.comp j) (hsc.comp hj) ρ' hG4.2.2.2.2.1 fun τ => by
      obtain ⟨u, hu⟩ := k3 ⟨_, τ.2⟩ (j τ) rfl
      refine ⟨u, fun y => ?_⟩
      rw [← k2.2.2.2 τ ⟨_, τ.2⟩ rfl, hu, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      exact congrArg (fun z : E => (u : E) * z * (u : E)⁻¹) (hρ (j τ) y)
    refine ⟨G4, ρ', ⟨k2.1, fun σ hσ => ?_, s', c1, fun σ => ?_, c3⟩, hG4.2.2.2.2.2, k4⟩
    · have := (π (s ⟨σ, k1 hσ⟩)).2
      rwa [hs] at this
    · rw [c2]
      exact hs (j σ)
  · have h := (SmoothCurveNoNode.smoothCurve_NS_holds p Γ G3 E π.ker π _ ρ3 0 Fin.elim0 hπ hS).2 (hNSC hp G3 H0 π.ker ρ3 ρ g hab.1 hA hC)
    convert h using 1

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Cv
