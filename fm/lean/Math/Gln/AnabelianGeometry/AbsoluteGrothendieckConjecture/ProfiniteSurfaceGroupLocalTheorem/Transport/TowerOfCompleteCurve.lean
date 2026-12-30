import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.TowerComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem malnormal_cusps_of_no_cusps {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (N : Subgroup F) :
    ProfiniteSurfaceGroupLocal.Mal N (nil F) := ⟨fun c => c.elim0, fun c => c.elim0⟩

theorem places_eq_empty_of_fin_zero {k M : Type} [Field k] [Field M] [Algebra k M] {b : Fin 0 → Place k M} {S : Finset (Place k M)}
    (hS : ∀ V : Place k M, V ∈ S ↔ ∃ c : Fin 0, b c = V) : S = ∅ :=
  Finset.eq_empty_of_forall_notMem fun V hV => ((hS V).1 hV).elim fun c _ => c.elim0

theorem genus_le_and_ker_iff_fixesMaxProPUnramified (hp : p ≠ 2) (hGen : ClosedSurfaceTowers.QuotientBoundByGenus p) {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
    [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] {g1 : ℕ} {a b : Fin g1 → (⊤ : Subgroup F1)} (hP : ProP p F1)
    (hM : SurfSys p ⊤ g1 a b) {ρ : GaM M →* F1} (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (hA : ∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), CurveSurfaceGroup.Ine V O δ → ρ δ = 1) :
    g1 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M ∧ (FunctionFieldAdelesRiemannRoch.gen (Qb p) M = g1 →
      ∀ γ : GaM M, ρ γ = 1 ↔ FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) M)) γ) := by
  have h1 : ∀ γ : GaM M, FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) M)) γ → ρ γ = 1 := fun γ hγ =>
    tr_one _ fun N hN hn => hγ (N.comap ρ) inferInstance (hN.preimage hc)
      (by rw [Subgroup.index_comap_of_surjective _ hs]; exact hP N hN hn) fun V O _ hO δ hδ => by
        rw [Subgroup.mem_comap, hA V O δ ⟨hO, hδ⟩]
        exact one_mem _
  obtain ⟨k1, k2⟩ := hGen hp M F1 g1 a b ρ hP hM hc hs h1
  exact ⟨k1, fun h γ => ⟨k2 h.le γ, h1 γ⟩⟩

theorem exists_curve_of_tower_with_action (hp : p ≠ 2) (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hGE : CurveSurfaceGroup.CurveGroupExists p) (hSec : CurveSurfaceGroup.Sec_Cut p)
    (hRho : CurveSurfaceGroup.Rho_Cut p) (hPlc : ProPCurveIsomorphisms.Plc_Cut p) (hGen : ClosedSurfaceTowers.QuotientBoundByGenus p)
    {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] {g1 : ℕ} {α1 β1 : Fin g1 → (⊤ : Subgroup F1)}
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {af : F1 →* RingAut KK}
    {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] {pr : D →* padicAbsGaloisGroup p}
    {Φ : D →* RingAut KK} {κ : D →* MulAut F1} (hP : ProP p F1) (hM : SurfSys p ⊤ g1 α1 β1)
    (hGT : IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ (nil F1) g1) (hAr : IsArithmeticSemilinearAction p af pr Φ)
    (hκ : ∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f)) :
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (ρ1 : G1 →* MulAut F1) (M : Type) (_ : Field M)
      (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M) (_ : Algebra (Qb p) M)
      (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (b : Fin 0 → Place (Qb p) M) (S : Finset (Place (Qb p) M))
      (ρ : GaM M →* F1) (a : G1 →* RingAut M) (ε : ℕ → Qb p) (θ0 : KK ≃+* CrossedProductExtension.Fx ρ)
      (ac : F1 →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ ρ)),
      ProPCurveIsomorphisms.IsCurveW p ρ1 (nil F1) g1 M b S ρ a ε ∧ IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧
      (∀ (σ : G1) (d : D), pr d = σ → ∃ u : F1, ∀ v : F1, ρ1 σ v = u * κ d v * u⁻¹) ∧
      ProPCurveIsomorphisms.Acts ρ ac ∧ Function.Injective ac ∧
      (∀ z : ProPCurveIsomorphisms.KernelFixedField₃ ρ, (∀ d : F1, ac d z = z) ↔ ∃ m : M, algebraMap M (ProPCurveIsomorphisms.KernelFixedField₃ ρ) m = z) ∧
      (∀ s : Qb p, θ0 (algebraMap (Qb p) KK s) = algebraMap (Qb p) (CrossedProductExtension.Fx ρ) s) ∧
      (∀ (f : F1) (z : KK), θ0 (af f z) = ac f (θ0 z)) ∧ Function.Surjective ρ ∧
      ∀ σ : G1, ∃ d : D, pr d = σ := by
  classical
  obtain ⟨M, _, _, _, _, _, j, O, b, S, ρ, θ0, -, -, -, hg, hb, hS, hc, hs, -, hA, hθ1, hθ2, -⟩ :=
    hCur (Qb p) F1 g1 0 _ KK af hGT (malnormal_cusps_of_no_cusps _)
  obtain rfl := places_eq_empty_of_fin_zero hS
  have hker := (genus_le_and_ker_iff_fixesMaxProPUnramified hp hGen hP hM hc hs fun V O δ h => hA V O δ (Finset.notMem_empty V) h).2 hg
  have hGrp : CurveSurfaceGroup.Grp p ∅ ρ := ⟨hc, hs, fun γ => (hker γ).trans (curveGroupKernel_iff_fixesMaxProPUnramifiedOutside ∅ γ).symm⟩
  obtain ⟨⟨ε, hε⟩, -, -⟩ := hGE (Qb p) M (AlgebraicClosure M) ∅
  have hCus : CurveSurfaceGroup.IsCuspGeneratorFamily p ε ∅ ρ b (nil F1) := ⟨hb, hS, fun c => c.elim0⟩
  obtain ⟨⟨ac, ha⟩, hPl2⟩ := hPlc M F1 0 _ b ∅ ρ ε hGrp hε hCus
  obtain ⟨hinj, -, hfix, -⟩ := hPl2 ac ha
  obtain ⟨B0, hB0⟩ := tr_gens (p := p) (M := M)
  obtain ⟨G2, hG2o, hG2⟩ := tr_D0 hAr (B0.image j)
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := M)
  obtain ⟨V⟩ : Nonempty (Place (Qb p) M) := inferInstance
  obtain ⟨O', hO'⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := AlgebraicClosure M) V.1
  obtain ⟨G1, s, galoisSubgroup_isOpen, hG12, hSc, hSfx, hSB, -⟩ :=
    hSec M (AlgebraicClosure M) ∅ (B0.image (algebraMap M _)) V O' G2 hO' hG2o
  obtain ⟨-, ρ1, -, -, hCj⟩ := hRho M (AlgebraicClosure M) F1 ρ ∅ G1 s galoisSubgroup_isOpen hGrp hSc hSfx
  obtain ⟨a, hf⟩ := tr_res s hSc.2.1
  have inj := (algebraMap M (AlgebraicClosure M)).injective
  have hi : Function.Injective af :=
    (injective_iff_map_eq_one af).2 fun f h => (Subgroup.mem_bot).1 ((hGT.2.1 f).1 h)
  have hG1d : ∀ σ : G1, ∃ d1 : D, pr d1 = σ ∧ ∀ z ∈ B0, Φ d1 (j z) = j z := fun σ => by
    obtain ⟨d, hd, h⟩ := hG2 σ (hG12 σ.2)
    exact ⟨d, hd, fun z hz => h _ (Finset.mem_image_of_mem j hz)⟩
  have hsB : ∀ (σ : G1), ∀ z ∈ B0, s σ (algebraMap M _ z) = algebraMap M _ z := fun σ z hz =>
    hSB σ _ (Finset.mem_image_of_mem _ hz)
  refine ⟨G1, ρ1, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, ∅, ρ, a, ε, θ0,
    ac, ⟨hg, hb, hS, hc, hs, hker, fun z => ?_, fun σ => ⟨fun c => inj ?_, fun c => c.elim0, s σ, fun z => hf σ z,
      fun γ γ' h => hCj σ γ γ' h⟩, hε, fun c => c.elim0⟩, galoisSubgroup_isOpen,
    section_conj_inner_difference hAr hκ hi hθ1 hθ2 hs ha hinj hf hCj hSc.1 hB0 hsB hG1d, ha, hinj, hfix, tr_lin hθ1,
    fieldEquiv_action_comm hs ha hθ2, hs, fun σ => (hG1d σ).imp fun d h => h.1⟩
  · obtain ⟨U, hU, h⟩ := hSc.2.2 (algebraMap M _ z)
    exact ⟨U, hU, fun σ hσ => inj (by rw [← hf, h σ hσ])⟩
  · rw [← hf, hSc.1]

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
