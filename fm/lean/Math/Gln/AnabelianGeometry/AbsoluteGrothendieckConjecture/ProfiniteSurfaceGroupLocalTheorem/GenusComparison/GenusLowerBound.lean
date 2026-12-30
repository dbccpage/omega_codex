import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Transport.TowerOfCompleteCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.GenusLowerBound

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.GenusComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Fix MapsPlaceTo)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fixedField_genus_lower_bound (hp : p ≠ 2) (hUpC : ProfiniteSurfaceGroupLocal.Up_Cut) (hSur : Sur_Cut p) (hGi : DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hGal : ProfiniteSurfaceGroupLocal.Gal_Cut)
    (hGG : ClosedSurfaceTowers.QuotientBoundByGenus p) {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {α β : Fin g → F}
    (hg : 2 ≤ g) (hPA : PreAll α β (nil F)) {U : Subgroup F} (hU : IsOpen (U : Set F))
    (hUn : U.Normal) {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
    [T2Space F1] [TotallyDisconnectedSpace F1] {q : U →* F1} (hUp : Up p U q) {KK : Type} [Field KK]
    [Algebra (Qb p) KK] {ac : F →* RingAut KK} (hLin : Lin (Qb p) ac) (hN : ∀ f : F, ac f = 1 → f ∈ QuotientKernel q)
    (j : M →ₐ[Qb p] KK) (hFix : Fix ac j)
    (hram : ∀ (P : Place (Qb p) KK) (u : U), MapsPlaceTo ac (u : F) P P → (u : F) ∈ QuotientKernel q) :
    g ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M := by
  classical
  have htopo : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ
  obtain ⟨⟨F0, _, _, _, _, _, _, q0, hq0⟩, hall⟩ := hUpC p F ⊤ htopo
  obtain ⟨hPP0, -, -, -, hNN⟩ := hall F0 q0 hq0
  have hNq : QuotientKernel q ≤ QuotientKernel q0 := hNN U F1 q le_top hU hUp
  let q0' : F →* F0 := q0.comp cm_top
  have hct : Continuous (cm_top : F →* (⊤ : Subgroup F)) := by
    show Continuous fun f : F => (⟨f, Subgroup.mem_top f⟩ : (⊤ : Subgroup F))
    exact continuous_id.subtype_mk _
  have hq0c : Continuous q0' := by rw [MonoidHom.coe_comp]; exact hq0.1.comp hct
  have hq0s : Function.Surjective q0' := fun z => by
    obtain ⟨v, hv⟩ := hq0.2.1 z
    exact ⟨v.1, hv⟩
  have hq0N : ∀ f : F, f ∈ QuotientKernel q0 → q0' f = 1 := by
    rintro f ⟨v, hv, rfl⟩
    exact MonoidHom.mem_ker.1 hv
  obtain ⟨a, b, hS⟩ := hSur F g α β ⊤ F0 q0 hg hPA htopo hq0
  have htf : ∀ z : F0, ∀ m : ℕ, 0 < m → z ^ m = 1 → z = 1 := fun z m hm hz => by
    by_contra hne
    exact (hGi F0 ⟨hPP0, Or.inl ⟨_, a, b, hS⟩⟩ z hne).1 m hm hz
  have hi : U.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen U hU
    exact Subgroup.index_ne_zero_of_finite
  haveI := hUn
  obtain ⟨ι, ρ, hρc, hρs, hιj, hγf, -, hρq, -⟩ := hGal (Qb p) M F F0 KK ac j q0' hLin hFix hq0c hq0s
    (fun f hf => hq0N f (hNq (hN f hf)))
  refine le_trans (by rw [Subgroup.index_top]; omega) (genus_le_and_ker_iff_fixesMaxProPUnramified hp hGG hPP0 hS hρc hρs fun V O δ h0 => ?_).1
  obtain ⟨hO, hδ⟩ := h0
  obtain ⟨f, hf⟩ := hγf δ
  rw [hρq δ f hf]
  have hιm : ∀ m : M, ι (j m) = algebraMap M (AlgebraicClosure M) m := hιj
  let P : Place (Qb p) KK := ⟨O.comap ι, fun c => by
      show ι (algebraMap (Qb p) KK c) ∈ O
      rw [← AlgHom.commutes j c, hιm]
      have h0 : algebraMap (Qb p) M c ∈ V.1 := V.2.1 c
      rw [← hO] at h0; exact h0, fun ht => V.2.2 (by
      rw [← hO, eq_top_iff]; intro m _
      show algebraMap M _ m ∈ O
      rw [← hιm]
      show j m ∈ O.comap ι
      rw [ht]; exact ValuationSubring.mem_top _)⟩
  have hPst : MapsPlaceTo ac f P P := fun z => by
    show ι z ∈ O ↔ ι (ac f z) ∈ O
    rw [hf]; exact hδ (ι z)
  have h2 := hram P ⟨_, Subgroup.pow_index_mem U f⟩ (cm_pow_st hLin.1 hPst U.index)
  have h4 : q0' f ^ U.index = 1 := by rw [← map_pow]; exact hq0N _ (hNq h2)
  exact htf _ U.index (Nat.pos_of_ne_zero hi) h4

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.GenusComparison
