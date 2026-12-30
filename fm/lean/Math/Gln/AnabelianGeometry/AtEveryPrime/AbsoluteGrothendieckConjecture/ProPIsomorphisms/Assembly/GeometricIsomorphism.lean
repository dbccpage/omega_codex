import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.GeometricIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements


namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {g n : ℕ} {α β : Fin g → F} {y : Fin n → F}

abbrev cuspSectionMarkedGroupAtEveryPrime (hE : GenusZeroDataExistAtEveryPrime p) (hyp : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β y) (hw : OnlyWeightsZeroOne p ρ) {c : Fin n}
    (hc : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (y c)) : CtxAtEveryPrime p :=
  { H0 := H0, F := F, ρ := ρ, g := g, n := n, α := α, β := β, x := y, hyp := hyp, w01 := hw,
    good := hE.2.2.1 H0 F ρ g n α β y hyp hw c hc }

abbrev cuspSectionArithActionAtEveryPrime (hE : GenusZeroDataExistAtEveryPrime p) (hyp : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β y) (hw : OnlyWeightsZeroOne p ρ) {c : Fin n}
    (hc : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (y c)) {G : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G →* MulAut F} (he : Ext p ρ1 ρ y)
    (ht : HasHodgeTateHomology ρ1) : ArithAtEveryPrime (cuspSectionMarkedGroupAtEveryPrime hE hyp hw hc) :=
  { G1 := G, G1_open := he.1, ρ1 := ρ1, cont := he.2.1, mem := he.2.2.1, res := he.2.2.2.1, marked := he.2.2.2.2,
    ht := ht }

end

theorem groupIsoFromFieldIso_of_cuspTowerTransport_atEveryPrime (h : InAtEveryPrime p) (hN : CuspTowerTransportAtEveryPrime p) (hC : CurveStatementAtEveryPrime p) (hP : Plc_Cut p) (hQ : CuspSectionOpenSubgroupAtEveryPrime p) :
    GroupIsoFromFieldIsoAtEveryPrime p := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' n' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ φ hX hX' ho ho' hn h3 h3' hφ hK hG
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : CharZero M' := charZero_of_injective_algebraMap (algebraMap (Qb p) M').injective
  let c0' : Fin n' := ⟨0, by omega⟩
  obtain ⟨c0, -⟩ := hK.2 c0'
  obtain ⟨G3, H0, ρ3, ρ, α, β, y, s, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    hQ hp G1 F ρ1 g n x M b S π a ε c0 hX ho h3
  obtain ⟨G3', H0', ρ3', ρ', α', β', y', s', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ :=
    hQ hp G1' F' ρ1' g' n' x' M' b' S' π' a' ε' c0' hX' ho' h3'
  obtain ⟨⟨ac, hac⟩, pl⟩ := hP M F n y b S π ε a8 a9 a10
  obtain ⟨⟨ac', hac'⟩, pl'⟩ := hP M' F' n' y' b' S' π' ε' b8 b9 b10
  obtain ⟨T, j, hF, hj, -⟩ := hC _ (cuspSectionArithActionAtEveryPrime h.w.w.ex a3 a4 a7 a5 a6) M b S π ε s ac hX.1.le a8 a9 a10 a11 a12 hac
  obtain ⟨T', j', hF', hj', -⟩ := hC _ (cuspSectionArithActionAtEveryPrime h.w.w.ex b3 b4 b7 b5 b6) M' b' S' π' ε' s' ac' hX'.1.le b8 b9 b10 b11
    b12 hac'
  have hG3 : IsOpenOuterEquivariant p σ ρ3 ρ3' φ := by
    obtain ⟨U, hU, hU2⟩ := hG
    refine ⟨U, hU, fun τ τ' k1 k2 => ?_⟩
    obtain ⟨w, hw⟩ := hU2 ⟨τ, a1 τ.2⟩ ⟨τ', b1 τ'.2⟩ k1 k2
    obtain ⟨-, u, hu⟩ := a13 τ ⟨τ, a1 τ.2⟩ rfl
    obtain ⟨-, u', hu'⟩ := b13 τ' ⟨τ', b1 τ'.2⟩ rfl
    refine ⟨φ u * w * u'⁻¹, fun v => ?_⟩
    rw [hu, hu', map_mul, map_mul, hw]
    simp [mul_assoc]
  obtain ⟨gg, ⟨g1, g2⟩, g3, -⟩ := hN _ _ _ _ σ φ T T' c0' hn b7 hF hF' hφ (preservesCuspClasses_of_isConj hK a2 b2) hG3
  constructor
  · obtain ⟨ψ, Ψ, k1, k2⟩ := exists_induces_extending_kernelField_equiv hac hac' (pl' ac' hac').1 (pl ac hac).2.2.1 (pl' ac' hac').2.2.1
      ((j.symm.toRingEquiv.trans gg).trans j'.toRingEquiv) (φ := φ) fun d z => by
        obtain ⟨z, rfl⟩ := j.surjective z
        show j' (gg (j.symm _)) = ac' _ (j' (gg (j.symm _)))
        rw [← hj, j.symm_apply_apply, j.symm_apply_apply, g2, hj']
    exact ⟨ψ, Ψ, (semi_KF k1 k2 σ).1 (semilinear_conj_algEquiv j j' g1), k1⟩
  · have key : ∀ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ → Ind π π' ψ Ψ φ →
        ∀ z : T.KK, Ψ (j z : KernelFixedField₃ π) = (j' (gg z) : KernelFixedField₃ π') := by
      intro ψ Ψ k1 k2 z
      obtain ⟨G, hG⟩ := exists_kernelField_equiv_of_induces k2
      have := g3 _ (semilinear_conj_algEquiv j.symm j'.symm ((semi_KF k2 hG σ).2 k1)) fun d z => by
        show j'.symm (G (j _)) = T'.a _ (j'.symm (G (j _)))
        rw [j'.symm_apply_eq, hj', hj, j'.apply_symm_apply, kernelField_equiv_apply_action k2 a8.2.1 hac hac' hG]
      rw [← this, ← hG]
      show _ = ((j' (j'.symm (G (j z))) : KernelFixedField₃ π') : AlgebraicClosure M')
      rw [j'.apply_symm_apply]
    intro ψ ψ1 Ψ Ψ1 k1 k2 k3 k4 z
    obtain ⟨z, rfl⟩ := j.surjective z
    rw [key ψ Ψ k1 k2, key ψ1 Ψ1 k3 k4]

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
