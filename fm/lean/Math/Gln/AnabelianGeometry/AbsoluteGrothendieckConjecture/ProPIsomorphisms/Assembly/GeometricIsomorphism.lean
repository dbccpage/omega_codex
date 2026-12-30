import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.IsomorphismExtension

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F']

theorem mem_cyc_conj_iff_conj_mem₂ (x t y : F) : y ∈ Cyc (t * x * t⁻¹) ↔ t⁻¹ * y * t ∈ Cyc x := by
  constructor
  · intro h
    simpa [mul_assoc] using GM.cyc_conj_mem t⁻¹ h
  · intro h
    simpa [mul_assoc] using GM.cyc_conj_mem t h

theorem preservesCuspClasses_of_isConj {n n' : ℕ} {x y : Fin n → F} {x' y' : Fin n' → F'} {φ : F ≃* F'} (h : PreservesCuspClasses x x' φ)
    (h1 : ∀ c, IsConj (x c) (y c)) (h2 : ∀ c, IsConj (x' c) (y' c)) : PreservesCuspClasses y y' φ := by
  have key : ∀ (c : Fin n) (c' : Fin n') (t : F'), (∀ v : F, v ∈ Cyc (x c) ↔ φ v ∈ Cyc (t * x' c' * t⁻¹)) →
      ∃ t' : F', ∀ v : F, v ∈ Cyc (y c) ↔ φ v ∈ Cyc (t' * y' c' * t'⁻¹) := by
    intro c c' t ht
    obtain ⟨u, hu⟩ := isConj_iff.1 (h1 c)
    obtain ⟨u', hu'⟩ := isConj_iff.1 (h2 c')
    refine ⟨φ u * t * u'⁻¹, fun v => ?_⟩
    rw [← hu, ← hu', mem_cyc_conj_iff_conj_mem₂, ht, mem_cyc_conj_iff_conj_mem₂, mem_cyc_conj_iff_conj_mem₂, mem_cyc_conj_iff_conj_mem₂]
    simp [mul_assoc]
  refine ⟨fun c => ?_, fun c' => ?_⟩
  · obtain ⟨c', t, ht⟩ := h.1 c
    exact ⟨c', key c c' t ht⟩
  · obtain ⟨c, t, ht⟩ := h.2 c'
    exact ⟨c, key c c' t ht⟩
end

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {g n : ℕ} {α β : Fin g → F} {y : Fin n → F}

abbrev cuspSectionMarkedGroup (hE : GenusZeroDataExist p) (hyp : MarkedGaloisHypotheses p H0 F ρ α β y) (hw : OnlyWeightsZeroOne p ρ) {c : Fin n}
    (hc : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (y c)) : Ctx p :=
  { H0 := H0, F := F, ρ := ρ, g := g, n := n, α := α, β := β, x := y, hyp := hyp, w01 := hw,
    good := hE.2.2.1 H0 F ρ g n α β y hyp hw c hc }

abbrev cuspSectionArithAction (hE : GenusZeroDataExist p) (hyp : MarkedGaloisHypotheses p H0 F ρ α β y) (hw : OnlyWeightsZeroOne p ρ) {c : Fin n}
    (hc : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (y c)) {G : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G →* MulAut F} (he : Ext p ρ1 ρ y)
    (ht : HasHodgeTateHomology ρ1) : Arith (cuspSectionMarkedGroup hE hyp hw hc) :=
  { G1 := G, G1_open := he.1, ρ1 := ρ1, cont := he.2.1, mem := he.2.2.1, res := he.2.2.2.1, marked := he.2.2.2.2,
    ht := ht }
end

theorem semilinear_conj_algEquiv {K K' L L' : Type} [Field K] [Algebra (Qb p) K] [Field K'] [Algebra (Qb p) K'] [Field L]
    [Algebra (Qb p) L] [Field L'] [Algebra (Qb p) L'] {σ : padicAbsGaloisGroup p} (j : K ≃ₐ[Qb p] L) (j' : K' ≃ₐ[Qb p] L')
    {g : K ≃+* K'} (h : Semi p σ g) : Semi p σ ((j.symm.toRingEquiv.trans g).trans j'.toRingEquiv) := fun s => by
  show j' (g (j.symm _)) = _
  rw [j.symm.commutes, h s, j'.commutes]

theorem semi_KF {F F' M M' : Type} [Group F] [Group F'] [Field M] [Field M'] [Algebra (Qb p) M]
    [Algebra (Qb p) M'] {π : GaM M →* F} {π' : GaM M' →* F'} {ψ : M ≃+* M'}
    {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'} {φ : F ≃* F'} (h : Ind π π' ψ Ψ φ) {G : KernelFixedField₃ π ≃+* KernelFixedField₃ π'}
    (hG : ∀ z : KernelFixedField₃ π, (G z : AlgebraicClosure M') = Ψ z) (σ : padicAbsGaloisGroup p) : Semi p σ G ↔ Semi p σ ψ := by
  refine forall_congr' fun s => ?_
  have e : ((algebraMap (Qb p) (KernelFixedField₃ π) s : KernelFixedField₃ π) : AlgebraicClosure M) =
    algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M s) := rfl
  have e' : ((algebraMap (Qb p) (KernelFixedField₃ π') (σ s) : KernelFixedField₃ π') : AlgebraicClosure M') =
    algebraMap M' (AlgebraicClosure M') (algebraMap (Qb p) M' (σ s)) := rfl
  rw [← Subtype.val_inj, hG, e, e', h.1, (algebraMap M' (AlgebraicClosure M')).injective.eq_iff]

theorem groupIsoFromFieldIso_of_cuspTowerTransport (h : In p) (hN : CuspTowerTransport p) (hC : CurveStatement p) (hP : Plc_Cut p) (hQ : CuspSectionOpenSubgroup p) :
    GroupIsoFromFieldIso p := by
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
  obtain ⟨T, j, hF, hj, -⟩ := hC _ (cuspSectionArithAction h.w.w.ex a3 a4 a7 a5 a6) M b S π ε s ac hX.1.le a8 a9 a10 a11 a12 hac
  obtain ⟨T', j', hF', hj', -⟩ := hC _ (cuspSectionArithAction h.w.w.ex b3 b4 b7 b5 b6) M' b' S' π' ε' s' ac' hX'.1.le b8 b9 b10 b11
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
