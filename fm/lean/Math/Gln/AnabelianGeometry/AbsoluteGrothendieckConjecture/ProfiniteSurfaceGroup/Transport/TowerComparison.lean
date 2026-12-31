import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.InnerDifference

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem tr_side (hp : p ≠ 2) (hCur : Cur_Cut) (hGE : CurveSurfaceGroup.CurveGroupExists p) (hSec : CurveSurfaceGroup.Sec_Cut p)
    (hRho : CurveSurfaceGroup.Rho_Cut p) (hPlc : ProPCurveIsomorphisms.Plc_Cut p)
    (hGen : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], ClassGroupPTorsion.QuotientBoundByGenus p (Qb p) M)
    {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] {g1 n1 : ℕ} {α1 β1 : Fin g1 → F1} {y : Fin n1 → F1}
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {af : F1 →* RingAut KK}
    {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] {pr : D →* padicAbsGaloisGroup p}
    {Φ : D →* RingAut KK} {κ : D →* MulAut F1} (hP : ProP p F1) (hM : MarkSys p α1 β1 y)
    (hGT : IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1) (hAr : IsArithmeticSemilinearAction p af pr Φ)
    (hκ : ∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f)) :
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (ρ1 : G1 →* MulAut F1) (M : Type) (_ : Field M)
      (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M) (_ : Algebra (Qb p) M)
      (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (b : Fin n1 → Place (Qb p) M) (S : Finset (Place (Qb p) M))
      (ρ : GaM M →* F1) (a : G1 →* RingAut M) (ε : ℕ → Qb p) (x : Fin n1 → F1) (θ0 : KK ≃+* CrossedProductExtension.Fx ρ)
      (ac : F1 →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ ρ)),
      ProPCurveIsomorphisms.IsCurveW p ρ1 x g1 M b S ρ a ε ∧ IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧
      (∀ c : Fin n1, ∃ t : F1, Cyc (y c) = Cyc (t * x c * t⁻¹)) ∧
      (∀ (σ : G1) (d : D), pr d = σ → ∃ u : F1, ∀ v : F1, ρ1 σ v = u * κ d v * u⁻¹) ∧
      ProPCurveIsomorphisms.Acts ρ ac ∧ Function.Injective ac ∧
      (∀ z : ProPCurveIsomorphisms.KernelFixedField₃ ρ, (∀ d : F1, ac d z = z) ↔ ∃ m : M, algebraMap M (ProPCurveIsomorphisms.KernelFixedField₃ ρ) m = z) ∧
      (∀ s : Qb p, θ0 (algebraMap (Qb p) KK s) = algebraMap (Qb p) (CrossedProductExtension.Fx ρ) s) ∧
      (∀ (f : F1) (z : KK), θ0 (af f z) = ac f (θ0 z)) ∧ Function.Surjective ρ ∧
      ∀ σ : G1, ∃ d : D, pr d = σ := by
  classical
  obtain ⟨M, _, _, _, _, _, j, O, b, S, ρ, θ0, -, hPl, hO, hg, hb, hS, hc, hs, -, hA, hθ1, hθ2, hI⟩ :=
    hCur (Qb p) F1 g1 n1 y KK af hGT (mal_bot_of_markSys hp hP hM)
  have hker := tr_ker (hGen M) hP hM hg hb hS hc hs hA
  have hGrp : CurveSurfaceGroup.Grp p S ρ := ⟨hc, hs, fun γ => (hker γ).trans (curveGroupKernel_iff_fixesMaxProPUnramifiedOutside S γ).symm⟩
  obtain ⟨⟨ε, hε⟩, -, hGE3⟩ := hGE (Qb p) M (AlgebraicClosure M) S
  obtain ⟨-, hν⟩ := hGE3 F1 ρ hGrp
  choose O' hO'1 hO'2 using hI
  choose γc hγc using fun c => hν ε hε (b c) (O' c) (hO'1 c)
  let x : Fin n1 → F1 := fun c => ρ (γc c)
  have hCus : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S ρ b x := ⟨hb, hS, fun c => ⟨γc c, ⟨O' c, hγc c⟩, IsConj.refl _⟩⟩
  obtain ⟨⟨ac, ha⟩, hPl2⟩ := hPlc M F1 n1 x b S ρ ε hGrp hε hCus
  obtain ⟨hinj, -, hfix, -, -, hPC⟩ := hPl2 ac ha
  obtain ⟨B0, hB0⟩ := tr_gens (p := p) (M := M)
  obtain ⟨G2, hG2o, hG2⟩ := tr_D0 hAr (B0.image j)
  let c0 : Fin n1 := ⟨0, hM.1⟩
  obtain ⟨G1, s, galoisSubgroup_isOpen, hG12, hSc, hSfx, hSB, -⟩ :=
    hSec M (AlgebraicClosure M) S (B0.image (algebraMap M _)) (b c0) (O' c0) G2 (hO'1 c0) hG2o
  obtain ⟨-, ρ1, -, -, hCj⟩ := hRho M (AlgebraicClosure M) F1 ρ S G1 s galoisSubgroup_isOpen hGrp hSc hSfx
  obtain ⟨a, hf⟩ := tr_res s hSc.2.1
  have inj := (algebraMap M (AlgebraicClosure M)).injective
  have hi : Function.Injective af :=
    (injective_iff_map_eq_one af).2 fun f h => (Subgroup.mem_bot).1 ((hGT.2.1 f).1 h)
  have hG1d : ∀ σ : G1, ∃ d1 : D, pr d1 = σ ∧ ∀ z ∈ B0, Φ d1 (j z) = j z := fun σ => by
    obtain ⟨d, hd, h⟩ := hG2 σ (hG12 σ.2)
    exact ⟨d, hd, fun z hz => h _ (Finset.mem_image_of_mem j hz)⟩
  have hsB : ∀ (σ : G1), ∀ z ∈ B0, s σ (algebraMap M _ z) = algebraMap M _ z := fun σ z hz =>
    hSB σ _ (Finset.mem_image_of_mem _ hz)
  refine ⟨G1, ρ1, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, ρ, a, ε, x, θ0,
    ac, ⟨hg, hb, hS, hc, hs, hker, fun z => ?_, fun σ => ⟨fun c => inj ?_, fun c z => ?_, s σ, fun z => hf σ z,
      fun γ γ' h => hCj σ γ γ' h⟩, hε, fun c => ⟨O' c, γc c, (hγc c).1.1, (hγc c).1.2, IsConj.refl _, (hγc c).2⟩⟩,
    galoisSubgroup_isOpen, fun c => tr_cyc hθ1 hs ha hθ2 hPl hO hPC c,
    section_conj_inner_difference hAr hκ hi hθ1 hθ2 hs ha hinj hf hCj hSc.1 hB0 hsB hG1d, ha, hinj, hfix, tr_lin hθ1,
    fieldEquiv_action_comm hs ha hθ2, hs, fun σ => (hG1d σ).imp fun d h => h.1⟩
  · obtain ⟨U, hU, h⟩ := hSc.2.2 (algebraMap M _ z)
    exact ⟨U, hU, fun σ hσ => inj (by rw [← hf, h σ hσ])⟩
  · rw [← hf, hSc.1]
  · exact hSfx (b c) ((hS (b c)).2 ⟨c, rfl⟩) σ z (a σ z) (hf σ z)

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
