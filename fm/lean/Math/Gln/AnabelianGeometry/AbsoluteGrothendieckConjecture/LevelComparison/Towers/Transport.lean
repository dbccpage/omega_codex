import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.TransportStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.Main

namespace AbsoluteGrothendieck.LevelTreeComparison.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tw_key {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F']
    [T2Space F'] [TotallyDisconnectedSpace F'] {a a' : F} {b b' : F'} {φ : F ≃* F'} {t1 : F} {t t2 : F'}
    (h1 : Cyc a' = Cyc (t1 * a * t1⁻¹)) (h2 : Cyc b' = Cyc (t2 * b * t2⁻¹))
    (h : ∀ v : F, v ∈ Cyc a' ↔ φ v ∈ Cyc (t * b' * t⁻¹)) :
    ∃ T : F', ∀ v : F, v ∈ Cyc a ↔ φ v ∈ Cyc (T * b * T⁻¹) := by
  refine ⟨(φ t1)⁻¹ * t * t2, fun v => ?_⟩
  have e1 : v ∈ Cyc a ↔ t1 * v * t1⁻¹ ∈ Cyc a' := by
    rw [h1, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, show t1⁻¹ * (t1 * v * t1⁻¹) * t1 = v by group]
  rw [e1, h, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, h2, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, map_mul, map_mul,
    map_inv]
  constructor <;> intro k <;> convert k using 1 <;> group

theorem tw_tr2 (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hGE : CurveSurfaceGroup.CurveGroupExists p) (hSec : CurveSurfaceGroup.Sec_Cut p) (hRho : CurveSurfaceGroup.Rho_Cut p)
    (hPlc : ProPCurveIsomorphisms.Plc_Cut p)
    (hGen : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], ClassGroupPTorsion.QuotientBoundByGenus p (Qb p) M)
    (hIso : ProPCurveIsomorphisms.GroupIsoFromFieldIsoPosCusps p) : towerTransportTwoGroups p := by
  intro hp F1 _ _ _ _ _ _ g1 n1 α1 β1 y KK _ _ af D _ _ _ _ pr Φ κ F2 _ _ _ _ _ _ g2 n2 α2 β2 y' KK' _ _ af' D' _ _ _ _
    pr' Φ' κ' σ φ hP hM hGT hAr hκ hP' hM' hGT' hAr' hκ' hφ hK hW
  obtain ⟨G1, ρ1, M, _, _, _, _, _, b, S, ρ, a, ε, x, θ0, ac, hX, galoisSubgroup_isOpen, hcyc, hlk, ha, hinj, hfix, hlin, haf, hs,
    hG1d⟩ := ProfiniteSurfaceGroupLocal.Tr.tr_side hp hCur hGE hSec hRho hPlc hGen hP hM hGT hAr hκ
  obtain ⟨G1', ρ1', M', _, _, _, _, _, b', S', ρ', a', ε', x', θ0', ac', hX', hG1o', hcyc', hlk', ha', hinj', hfix',
    hlin', haf', hs', -⟩ := ProfiniteSurfaceGroupLocal.Tr.tr_side hp hCur hGE hSec hRho hPlc hGen hP' hM' hGT' hAr' hκ'
  have hKeep : ProPCurveIsomorphisms.PreservesCuspClasses x x' φ := by
    refine ⟨fun c => ?_, fun c' => ?_⟩
    · obtain ⟨c', t, ht⟩ := hK.1 c
      obtain ⟨t1, e1⟩ := hcyc c
      obtain ⟨t2, e2⟩ := hcyc' c'
      exact ⟨c', tw_key e1 e2 ht⟩
    · obtain ⟨c, t, ht⟩ := hK.2 c'
      obtain ⟨t1, e1⟩ := hcyc c
      obtain ⟨t2, e2⟩ := hcyc' c'
      exact ⟨c, tw_key e1 e2 ht⟩
  have hGM : ProPCurveIsomorphisms.IsOpenOuterEquivariant p σ ρ1 ρ1' φ := by
    obtain ⟨W, hWo, hWd⟩ := hW
    refine ⟨W, hWo, fun τ τ' hτ e => ?_⟩
    obtain ⟨d, hd⟩ := hG1d τ
    obtain ⟨d', w, hd', hφd⟩ := hWd d (hd ▸ hτ)
    obtain ⟨u, hu⟩ := hlk τ d hd
    obtain ⟨u', hu'⟩ := hlk' τ' d' (by rw [hd', hd, e])
    refine ⟨φ u * w * u'⁻¹, fun v => ?_⟩
    rw [hu, map_mul, map_mul, map_inv, hφd, show κ' d' (φ v) = u'⁻¹ * ρ1' τ' (φ v) * u' by rw [hu']; group]
    group
  obtain ⟨⟨ψ, Ψ, hψ, hInd⟩, huniq⟩ := hIso hp G1 F1 ρ1 g1 n1 x M b S ρ a ε G1' F2 ρ1' g2 n2 x' M' b' S'
    ρ' a' ε' σ φ hX hX' galoisSubgroup_isOpen hG1o' hM'.1 hM.2.1 hM'.2.1 hφ hKeep hGM
  obtain ⟨G, hG⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_kernelField_equiv_of_induces hInd
  have hGa : ∀ (d : F1) (z : ProPCurveIsomorphisms.KernelFixedField₃ ρ), G (ac d z) = ac' (φ d) (G z) := ProPCurveIsomorphisms.ProPIsomorphismAssembly.kernelField_equiv_apply_action hInd hs ha ha' hG
  have hGs : ProPCurveIsomorphisms.Semi p σ G := (ProPCurveIsomorphisms.ProPIsomorphismAssembly.semi_KF hInd hG σ).2 hψ
  have hsym : ∀ (f : F2) (w : ProPCurveIsomorphisms.KernelFixedField₃ ρ'), θ0'.symm (ac' f w) = af' f (θ0'.symm w) := fun f w => by
    rw [RingEquiv.symm_apply_eq, haf', RingEquiv.apply_symm_apply]
  have hsym0 : ∀ (f : F1) (w : ProPCurveIsomorphisms.KernelFixedField₃ ρ), θ0.symm (ac f w) = af f (θ0.symm w) := fun f w => by
    rw [RingEquiv.symm_apply_eq, haf, RingEquiv.apply_symm_apply]
  have hlins : ∀ s : Qb p, θ0'.symm (algebraMap (Qb p) (CrossedProductExtension.Fx ρ') s) = algebraMap (Qb p) KK' s := fun s => by
    rw [RingEquiv.symm_apply_eq, hlin']
  refine ⟨(θ0.trans G).trans θ0'.symm, ⟨fun s => ?_, fun f z => ?_⟩, ?_⟩
  · show θ0'.symm (G (θ0 (algebraMap (Qb p) KK s))) = _
    rw [hlin, hGs s, hlins]
  · show θ0'.symm (G (θ0 (af f z))) = af' (φ f) (θ0'.symm (G (θ0 z)))
    rw [haf, hGa, hsym]
  · rintro θ1 ⟨h1s, h1a⟩
    let G1e : ProPCurveIsomorphisms.KernelFixedField₃ ρ ≃+* ProPCurveIsomorphisms.KernelFixedField₃ ρ' := (θ0.symm.trans θ1).trans θ0'
    have hG1a : ∀ (d : F1) (w : ProPCurveIsomorphisms.KernelFixedField₃ ρ), G1e (ac d w) = ac' (φ d) (G1e w) := fun d w => by
      show θ0' (θ1 (θ0.symm (ac d w))) = ac' (φ d) (θ0' (θ1 (θ0.symm w)))
      rw [hsym0, h1a, haf']
    have hG1s : ProPCurveIsomorphisms.Semi p σ G1e := fun s => by
      show θ0' (θ1 (θ0.symm (algebraMap (Qb p) (CrossedProductExtension.Fx ρ) s))) = _
      rw [← hlin, RingEquiv.symm_apply_apply, h1s s, hlin']
    have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
    have : CharZero M' := charZero_of_injective_algebraMap (algebraMap (Qb p) M').injective
    obtain ⟨ψ1, Ψ1, hHeckeCharacterInduction, hΨ1⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_induces_extending_kernelField_equiv ha ha' hinj' hfix hfix' G1e hG1a
    have hψ1 : ProPCurveIsomorphisms.Semi p σ ψ1 := (ProPCurveIsomorphisms.ProPIsomorphismAssembly.semi_KF hHeckeCharacterInduction hΨ1 σ).1 hG1s
    have e := huniq ψ ψ1 Ψ Ψ1 hψ hInd hψ1 hHeckeCharacterInduction
    refine RingEquiv.ext fun z => ?_
    have e2 : G1e (θ0 z) = G (θ0 z) := Subtype.ext (by rw [hΨ1, hG, e])
    show θ1 z = θ0'.symm (G (θ0 z))
    rw [← e2, RingEquiv.eq_symm_apply]
    show θ0' (θ1 z) = θ0' (θ1 (θ0.symm (θ0 z)))
    rw [RingEquiv.symm_apply_apply]

end
end AbsoluteGrothendieck.LevelTreeComparison.Tw
