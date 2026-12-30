import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCuspStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Isomorphism

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem groupIsoFromFieldIsoPosCusps_of_transport (h : In p) (hN : CuspSectionTransport p) (hC : CurveStatement p) (hP : Plc_Cut p) (hQ : CuspSectionOpenSubgroup p) :
    GroupIsoFromFieldIsoPosCusps p := by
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
  obtain ⟨gg, ⟨g1, g2⟩, g3, -⟩ := hN _ _ _ _ σ φ T T' c0 c0' a7 b7 hF hF' hφ (preservesCuspClasses_of_isConj hK a2 b2) hG3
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

theorem curveIsoIffGroupIsoPosCusps_of_groupIso (h : In p) (hZ : Zen_Cut p) (hQ : CuspSectionOpenSubgroup p) (hU : Fun_Cut p) (hI : GroupIsoFromFieldIsoPosCusps p) :
    CurveIsoIffGroupIsoPosCusps p := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' n' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ hX hX' ho hσ hn h3 h3'
  have ho' : IsOpen (G1' : Set (padicAbsGaloisGroup p)) := by
    have : (G1' : Set (padicAbsGaloisGroup p)) = (fun τ => σ⁻¹ * τ * σ) ⁻¹' (G1 : Set (padicAbsGaloisGroup p)) := by
      ext τ
      have := hσ (σ⁻¹ * τ * σ)
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
      simpa [mul_assoc] using this.symm
    rw [this]
    exact ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨c1, c2, c3⟩ := grp_eps_cus_of_isCurveW hX
  obtain ⟨d1, d2, d3⟩ := grp_eps_cus_of_isCurveW hX'
  have hT : ∀ τ : G1, ∃ T, Ind π π (a τ) T (ρ1 τ) := fun τ => (hX.2.2.2.2.2.2.2.1 τ).2.2
  have hT' : ∀ τ : G1', ∃ T, Ind π' π' (a' τ) T (ρ1' τ) := fun τ => (hX'.2.2.2.2.2.2.2.1 τ).2.2
  constructor
  · intro φ hφ hK hO
    obtain ⟨⟨ψ, Ψ, k1, k2⟩, k3⟩ := hI hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho
      ho' hn h3 h3' hφ hK ⟨⊤, isOpen_univ, fun τ τ' _ e => hO τ τ' e⟩
    refine ⟨ψ, ⟨⟨k1, fun τ τ' e z => ?_, (hU M F n x b S π ε M' F' n' x' b' S' π' ε' σ ψ c1 c2 c3 d1 d2 d3 k1).2 Ψ φ k2
      (cusp_generator_ne_one h hZ hQ hp hX ho h3) (cusp_generator_ne_one h hZ hQ hp hX' ho' h3')⟩, Ψ, k2⟩, ?_⟩
    · obtain ⟨T, t1⟩ := hT τ
      obtain ⟨T', t2⟩ := hT' τ'
      obtain ⟨u, hu⟩ := hO τ τ' e
      obtain ⟨δ, -, t3⟩ := exists_induces_trans_of_conj (φ1 := φ) d1.2.1
        (induces_trans (induces_trans (ind_symm t1) k2) t2) u fun y => by
          obtain ⟨y, rfl⟩ := (ρ1 τ).surjective y
          rw [hu]
          simp
      have t4 := fieldEquiv_eq_of_induces_of_eq_on_kernelField k2 t3 (k3 _ _ _ _ k1 k2 (fun s => by
        obtain ⟨s, rfl⟩ := (τ : padicAbsGaloisGroup p).surjective s
        rw [← (hX.2.2.2.2.2.2.2.1 τ).1 s]
        show a' τ' (ψ ((a τ : M ≃+* M).symm (a τ _))) = _
        rw [RingEquiv.symm_apply_apply, k1 s, (hX'.2.2.2.2.2.2.2.1 τ').1, e]
        simp) t3)
      conv_lhs => rw [t4]
      show a' τ' (ψ ((a τ : M ≃+* M).symm (a τ _))) = _
      rw [RingEquiv.symm_apply_apply]
    · rintro ψ1 ⟨l1, Ψ1, l2⟩
      exact fieldEquiv_eq_of_induces_of_eq_on_kernelField l2 k2 (k3 _ _ _ _ l1.1 l2 k1 k2)
  · intro ψ hψ
    obtain ⟨Ψ, φ, k1, k2, k3⟩ := (hU M F n x b S π ε M' F' n' x' b' S' π' ε' σ ψ c1 c2 c3 d1 d2 d3 hψ.1).1 hψ.2.2.1
      hψ.2.2.2
    refine ⟨φ, k1, k2, fun τ τ' e => ?_, fun φ1 => ⟨fun ⟨Ψ1, l⟩ => exists_conj_of_ind c1.2.1 k3 l, fun ⟨t, ht⟩ => ?_⟩⟩
    · obtain ⟨T, t1⟩ := hT τ
      obtain ⟨T', t2⟩ := hT' τ'
      have t3 := induces_trans t1 k3
      have t4 : RingEquiv.trans (a τ) ψ = ψ.trans (a' τ') := RingEquiv.ext (hψ.2.1 τ τ' e)
      rw [t4] at t3
      exact exists_conj_of_ind c1.2.1 (induces_trans k3 t2) t3
    · obtain ⟨δ, -, l⟩ := exists_induces_trans_of_conj d1.2.1 k3 t ht
      exact ⟨_, l⟩

theorem curveDescentPosCusps_of_groupIso (h : In p) (hP : Plc_Cut p) (hQ : CuspSectionOpenSubgroup p) (hI : GroupIsoFromFieldIsoPosCusps p) : CurveDescentPosCusps p := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε Γ _ pr κ hX ho hn h3 hκ
  have k := fun e : Γ => hI hp G1 F ρ1 g n x M b S π a ε G1 F ρ1 g n x M b S π a ε (pr e) (κ e) hX hX ho ho hn h3 h3
    (hκ e).1 (hκ e).2.1 (hκ e).2.2
  choose ψ Ψ k1 k2 using fun e => (k e).1
  choose G hG using fun e => exists_kernelField_equiv_of_induces (k2 e)
  let ac : Γ →* RingAut (KernelFixedField₃ π) := MonoidHom.mk' G fun e f => RingEquiv.ext fun z => Subtype.ext (by
    show (G (e * f) z : AlgebraicClosure M) = (G e (G f z) : KernelFixedField₃ π)
    rw [hG, hG, hG]
    have t := induces_trans (k2 f) (k2 e)
    have t2 : (κ f).trans (κ e) = κ (e * f) := by rw [map_mul]; rfl
    rw [t2] at t
    exact (k (e * f)).2 _ _ _ _ (k1 _) (k2 _) (fun s => by
      rw [RingEquiv.trans_apply, k1 f s, k1 e, map_mul]; rfl) t z)
  have u : ∀ (e : Γ) (ψ1 : M ≃+* M) (Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M), Semi p (pr e) ψ1 →
      Ind π π ψ1 Ψ1 (κ e) → ∀ z : KernelFixedField₃ π, ((ac e z : KernelFixedField₃ π) : AlgebraicClosure M) = Ψ1 z := fun e ψ1 Ψ1 l1 l2 z =>
    (hG e z).trans ((k e).2 _ _ _ _ (k1 e) (k2 e) l1 l2 z)
  refine ⟨ac, fun e => ⟨ψ e, Ψ e, k1 e, k2 e⟩, u, fun hc z => ?_⟩
  obtain ⟨G3, H0, ρ3, ρ, α, β, y, s, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    hQ hp G1 F ρ1 g n x M b S π a ε ⟨0, by omega⟩ hX ho h3
  obtain ⟨⟨a0, ha0⟩, pl⟩ := hP M F n y b S π ε a8 a9 a10
  obtain ⟨N, n1, -, n3⟩ := (pl a0 ha0).2.1 z
  obtain ⟨U, u1, u2⟩ := a11.2.2 z
  obtain ⟨H, h1, h2⟩ := h.inn G3 F ρ3 (ρ1.comp (Subgroup.inclusion a1)) N a5.2.1
    (hc.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)) (fun τ => by
      obtain ⟨-, w, hw⟩ := a13 τ (Subgroup.inclusion a1 τ) rfl
      exact ⟨w⁻¹, fun v => by rw [hw]; simp [mul_assoc]⟩) n1
  refine ⟨N, H.map G3.subtype ⊓ U, n1, (a5.1.isOpenMap_subtype_val _ h1).inter u1, fun e τ w hw hU he hk => ?_⟩
  obtain ⟨⟨τ3, t1, t2⟩, t3⟩ := hU
  have t4 : (τ3 : padicAbsGaloisGroup p) = τ := t2.trans he
  obtain ⟨w', hw', t5⟩ := h2 τ3 t1
  have t6 : Subgroup.inclusion a1 τ3 = τ := Subtype.ext t4
  have t7 : Ind π π (a τ) (s τ3) (ρ3 τ3) := ⟨(a13 τ3 τ t4).1, a12 τ3⟩
  obtain ⟨δ, d1, d2⟩ := exists_induces_trans_of_conj (φ1 := κ e) a8.2.1 t7 (w * w') fun v => by
    rw [hk, ← t6]
    have := t5 v
    rw [MonoidHom.comp_apply] at this
    rw [this]
    simp [mul_assoc]
  apply Subtype.ext
  rw [u e _ _ (fun c => by rw [he]; exact (hX.2.2.2.2.2.2.2.1 τ).1 c) d2]
  show δ (s τ3 z) = z
  rw [u2 τ3 (t4 ▸ he ▸ t3), ← ha0, d1, n3 _ (N.mul_mem hw hw')]

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
