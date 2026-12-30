import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.LocalTheorem

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
section
variable {p Q} {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut Q} {T T1 : BranchedGaloisCover (Qb p) Q} {r : G1 →* RingAut T.KK}
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_sc_restrict_subtower (hs : IsContinuousActionFixing p T ρ1 r ∅) (θ : T1.KK →ₐ[Qb p] T.KK) (hθ : T1.Mor T θ)
    (hk : ∀ σ z, z ∈ θ.fieldRange → r σ z ∈ θ.fieldRange) : ∃ r1, IsContinuousActionFixing p T1 ρ1 r1 ∅ := by
  have hi : Function.Injective θ := (θ : T1.KK →+* T.KK).injective
  have h1 : ∀ σ z, ∃ y, θ y = r σ (θ z) := fun σ z => hk σ _ ⟨z, rfl⟩
  choose f hf using h1
  have hm : ∀ σ σ' z, f (σ * σ') z = f σ (f σ' z) := fun σ σ' z => hi (by rw [hf, hf, hf, map_mul]; rfl)
  have h1 : ∀ z, f 1 z = z := fun z => hi (by rw [hf, map_one]; rfl)
  let e : G1 → RingAut T1.KK := fun σ =>
    { toFun := f σ, invFun := f σ⁻¹
      left_inv := fun z => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun z => by rw [← hm, mul_inv_cancel, h1]
      map_mul' := fun x y => hi (by simp only [hf, map_mul])
      map_add' := fun x y => hi (by simp only [hf, map_add]) }
  have he : ∀ σ z, θ (e σ z) = r σ (θ z) := hf
  refine ⟨MonoidHom.mk' e fun σ σ' => RingEquiv.ext (hm σ σ'), fun σ => ⟨fun c => hi ?_, fun d z => hi ?_, by simp⟩, fun z => ?_⟩
  · rw [MonoidHom.mk'_apply, he, θ.commutes, θ.commutes, (hs.1 σ).1]
  · rw [MonoidHom.mk'_apply, he, hθ, hθ, he, (hs.1 σ).2.1]
  · obtain ⟨U, hU, h⟩ := hs.2 (θ z)
    exact ⟨U, hU, fun σ hσ => hi (by rw [MonoidHom.mk'_apply, he, h σ hσ])⟩
end
theorem sol_unique_padicClosure (hT : SurfaceTowerSolutionStable p Q a b) (hS : SurfaceTowerSectionProperty p Q a b) (hF : formFamilyNatural p Q a b) (hG : GaloisSubtowerOfLevelFamily p (Qb p) Q a b) (hR : LowGenusTowerIsFull p (Qb p) Q a b)
    (hU : FullTowerSolutionEqTop (Qb p) Q) (h : IsOddProPSurfaceGroup p a b) (T : BranchedGaloisCover (Qb p) Q) (K1 K2) (s1 : T.Sol g K1) (s2 : T.Sol g K2) : K1 = K2 := by
  classical
  obtain ⟨hSt, B1, hB1⟩ := hT h T K1 s1
  obtain ⟨-, B2, hB2⟩ := hT h T K2 s2
  obtain ⟨G1, H0, ρ1, ρ, r, -, ha, hs, h1, h2, h3⟩ := hS h T (B1 ∪ B2) ⊤ hSt isOpen_univ
  have hs0 := loc_sc hs (Finset.empty_subset _)
  obtain ⟨Y, -, hY⟩ := hF h G1 H0 ρ1 ρ ha h1 h2 h3
    (loc_chi ha (loc_sc hs Finset.subset_union_left) fun σ _ τ κ ho => (hB1 σ τ κ ho).2) T r hs0
  have key : ∀ K, T.Sol g K → (∀ σ z, z ∈ K → r σ z ∈ K) → K = ⨆ V, Y V := by
    rintro _ ⟨T1, θ, f1, hθ, rfl⟩ hk
    obtain ⟨r1, hr1⟩ := exists_sc_restrict_subtower hs0 θ hθ hk
    obtain ⟨Y1, hY1, e⟩ := hY T1 r1 θ hr1 hθ
    have := hU T1 g _ h.2.2.1 f1 (loc_sol p _ Q a b hG hR h hY1)
    rw [AlgHom.fieldRange_eq_map, ← this, IntermediateField.map_iSup]
    exact iSup_congr e
  rw [key K1 s1 fun σ z => ((hB1 _ _ _ (liesOver_of_subset (hs.1 σ) Finset.subset_union_left)).1 z).2,
    key K2 s2 fun σ z => ((hB2 _ _ _ (liesOver_of_subset (hs.1 σ) Finset.subset_union_right)).1 z).2]
theorem towerUniqueness_of_gluing (hT : SurfaceTowerSolutionStable p Q a b) (hS : SurfaceTowerSectionProperty p Q a b) (hF : formFamilyNatural p Q a b) (hG : GaloisSubtowerOfLevelFamily p (Qb p) Q a b) (hR : LowGenusTowerIsFull p (Qb p) Q a b)
    (hU : FullTowerSolutionEqTop (Qb p) Q) (hX : TowerConstantExtensionExists k (Qb p) Q) (hP : SolutionAscendsConstantExtension k (Qb p) Q) (hL : LinearDisjointnessGluing k (Qb p) Q) : SurfaceTowerSolutionUnique p k Q a b := by
  rintro h ⟨ι⟩ T K1 K2 s1 s2
  obtain ⟨U, J, hE⟩ := hX ι T
  have e := sol_unique_padicClosure p Q a b hT hS hF hG hR hU h U _ _ (hP ι T U J g K1 hE s1) (hP ι T U J g K2 hE s2)
  have h3 := (hL ι T T U U J J hE hE).2.2.1
  ext z
  rw [← h3 K1 z, ← h3 K2 z, e]
end ProPGrothendieck
