import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.OneCuspTowerComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.TowerComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Conjugation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCuspStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.LocalCorrespondence


namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X' Y Y' : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {B : ArithAtEveryPrime Y} {B' : ArithAtEveryPrime Y'} {ι : Y.F →* X.F}
  {ι' : Y'.F →* X'.F} {φ : X.F ≃* X'.F}

theorem exists_continuous_mulEquiv_restrict_atEveryPrime (h : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (h' : IsOpenNormalSubgroupWithCuspsAtEveryPrime A' B' ι') (hφ : Continuous φ)
    (hr : ∀ v : X.F, v ∈ ι.range ↔ φ v ∈ ι'.range) :
    ∃ ψ : Y.F ≃* Y'.F, Continuous ψ ∧ ∀ v : Y.F, ι' (ψ v) = φ (ι v) := by
  choose f hf using fun v : Y.F => (hr (ι v)).1 ⟨v, rfl⟩
  choose f' hf' using fun v : Y'.F => (hr (φ.symm (ι' v))).2 ⟨v, (φ.apply_symm_apply _).symm⟩
  refine ⟨⟨⟨f, f', fun v => h.2.1 (by rw [hf', hf, φ.symm_apply_apply]),
    fun v => h'.2.1 (by rw [hf, hf', φ.apply_symm_apply])⟩, fun a b => h'.2.1 (by simp [hf])⟩, ?_, hf⟩
  refine (h'.1.isClosedEmbedding h'.2.1).isInducing.continuous_iff.2 ?_
  exact (hφ.comp h.1).congr fun v => (hf v).symm
variable {ψ : Y.F ≃* Y'.F}

theorem preservesCuspClasses_restrict_atEveryPrime (h : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (h' : IsOpenNormalSubgroupWithCuspsAtEveryPrime A' B' ι') (hψ : ∀ v : Y.F, ι' (ψ v) = φ (ι v))
    (hK : PreservesCuspClasses X.x X'.x φ) : PreservesCuspClasses Y.x Y'.x ψ := by
  constructor
  · intro e
    obtain ⟨c, t, h1⟩ := h.2.2.2.2.2.2.1 e 1
    obtain ⟨c', t1, h2⟩ := hK.1 c
    obtain ⟨e', s, h3⟩ := h'.2.2.2.2.2.2.2 c' (φ t * t1)
    refine ⟨e', s, fun v => ?_⟩
    have h4 := h1 v
    rw [one_mul, inv_one, mul_one] at h4
    rw [h4, h3, hψ, mem_cyc_conj_iff_conj_mem₂, h2, mem_cyc_conj_iff_conj_mem₂, mem_cyc_conj_iff_conj_mem₂]
    simp [mul_assoc]
  · intro e'
    obtain ⟨c', t', h1⟩ := h'.2.2.2.2.2.2.1 e' 1
    obtain ⟨c, t1, h2⟩ := hK.2 c'
    obtain ⟨e, s, h3⟩ := h.2.2.2.2.2.2.2 c (φ.symm (t' * t1⁻¹))
    have h5 : ∀ v : Y.F, v ∈ Cyc (s * Y.x e * s⁻¹) ↔ ψ v ∈ Cyc (Y'.x e') := fun v => by
      have h4 := h1 (ψ v)
      rw [one_mul, inv_one, mul_one] at h4
      rw [h4, h3, hψ, mem_cyc_conj_iff_conj_mem₂, h2, mem_cyc_conj_iff_conj_mem₂, mem_cyc_conj_iff_conj_mem₂]
      simp [mul_assoc]
    refine ⟨e, (ψ s)⁻¹, fun v => ?_⟩
    have h6 := h5 (s * v * s⁻¹)
    rw [mem_cyc_conj_iff_conj_mem₂] at h6
    rw [mem_cyc_conj_iff_conj_mem₂]
    simpa [mul_assoc] using h6

theorem openOuterEquivariant_restrict_atEveryPrime (hI : CurveSurfaceGroup.Inn_Cut) {σ : padicAbsGaloisGroup p} (h : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (h' : IsOpenNormalSubgroupWithCuspsAtEveryPrime A' B' ι') (hφ : Continuous φ)
    (hψ : ∀ v : Y.F, ι' (ψ v) = φ (ι v)) (hG : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) : IsOpenOuterEquivariant p σ B.ρ1 B'.ρ1 ψ := by
  obtain ⟨U, u1, u2⟩ := Tr.hasLocalPartners_of_openOuterEquivariant_atEveryPrime hI hφ (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) hφ) hG
    ι'.range h'.2.2.1
  refine ⟨U, u1, fun τ τ' k1 k2 => ?_⟩
  obtain ⟨e', ⟨r1, r2⟩, u, hu⟩ := u2 (SemidirectProduct.inr ⟨τ, h.2.2.2.2.1 τ.2⟩) k1
  refine ⟨u, fun v => h'.2.1 ?_⟩
  have r3 := r2 (ι v)
  simp only [SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, inv_one, mul_one, map_one] at r3 hu
  rw [hψ, h.2.2.2.2.2.1 τ ⟨τ, h.2.2.2.2.1 τ.2⟩ v rfl, r3, map_mul, map_mul, map_inv, hu,
    h'.2.2.2.2.2.1 τ' e'.right _ (k2.trans r1.symm), hψ]

end

theorem act_a_eq_a_semidirectConj_act_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (e : T.E) (d : X.F) (z : T.KK) :
    T.act e (T.a d z) = T.a (semidirectConjAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) d) (T.act e z) := by
  have m : ∀ e : ArithSemidirectProduct₂AtEveryPrime A, e ∈ T.E := fun e => hE ▸ Subgroup.mem_top e
  rw [tower_action_eq_act_inl_atEveryPrime T (m _), tower_action_eq_act_inl_atEveryPrime T (m _), ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
  congr 2
  apply Subtype.ext
  apply SemidirectProduct.ext <;> simp [semidirectConj_def_atEveryPrime]

theorem cuspSectionTransport_of_cuspTowerTransport_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hN : CuspTowerTransportAtEveryPrime p) (hS : StableOpenNormalSubgroups₂AtEveryPrime p) (hR : Res_Cut_atEveryPrime p) : CuspSectionTransportAtEveryPrime p := by
  intro X X' A A' σ φ T T' c c0 hc hc0 hF hF' hφ hK hG
  obtain ⟨N, n1, cc, tt, n2⟩ := (hZ X').2.2.2
  obtain ⟨V', v1, v2, v3, v4⟩ := (hS X' A').1 N n1
  obtain ⟨Y', B', ι', c1', s1', s2', s3', s4'⟩ := (hS X' A').2 c0 V' hc0 v2 v3
  obtain ⟨Y, B, ι, -, s1, s2, -, -⟩ := (hS X A).2 c (V'.comap φ.toMonoidHom) hc (v2.preimage hφ) (v3.comap _)
  obtain ⟨ψ, p1, p2⟩ := exists_continuous_mulEquiv_restrict_atEveryPrime s1 s1' hφ fun v => by rw [s2, s2']; rfl
  obtain ⟨T1, j, t1, t2⟩ := hR X Y A B ι T s1 hF
  obtain ⟨T1', j', t1', t2'⟩ := hR X' Y' A' B' ι' T' s1' hF'
  obtain ⟨g1, ⟨g2, g3⟩, g4, -⟩ := hN Y Y' B B' σ ψ T1 T1' c1'
    (s4' ⟨cc, tt, fun i k e ⟨v, hv, r⟩ => n2 i k e ⟨v, v1 hv, r⟩⟩) s3' t1 t1' p1 (preservesCuspClasses_restrict_atEveryPrime s1 s1' p2 hK)
    (openOuterEquivariant_restrict_atEveryPrime h.inn s1 s1' hφ p2 hG)
  let g : T.KK ≃+* T'.KK := (j.symm.toRingEquiv.trans g1).trans j'.toRingEquiv
  have gs : Semi p σ g := semilinear_conj_algEquiv j j' g2
  have gv : ∀ (v : Y.F) (z : T.KK), g (T.a (ι v) z) = T'.a (φ (ι v)) (g z) := fun v z => by
    obtain ⟨z, rfl⟩ := j.surjective z
    show j' (g1 (j.symm _)) = T'.a _ (j' (g1 (j.symm _)))
    rw [← t2, j.symm_apply_apply, j.symm_apply_apply, g3, t2', p2]
  have uq : ∀ g' : T.KK ≃+* T'.KK, Semi p σ g' →
      (∀ (v : Y.F) (z : T.KK), g' (T.a (ι v) z) = T'.a (φ (ι v)) (g' z)) → g' = g := fun g' a1 a2 => by
    have := g4 _ (semilinear_conj_algEquiv j.symm j'.symm a1) fun v z => by
      show j'.symm (g' (j _)) = T1'.a _ (j'.symm (g' (j _)))
      rw [j'.symm_apply_eq, t2', t2, j'.apply_symm_apply, a2, p2]
    ext z
    show _ = j' (g1 (j.symm z))
    rw [← this]
    show _ = j' (j'.symm (g' (j (j.symm z))))
    rw [j'.apply_symm_apply, j.apply_symm_apply]
  have key : ∀ (e : T.E) (e' : T'.E), RelAtEveryPrime σ φ (e : ArithSemidirectProduct₂AtEveryPrime A) (e' : ArithSemidirectProduct₂AtEveryPrime A') → ∀ z : T.KK,
      g (T.act e z) = T'.act e' (g z) := by
    intro e e' hr z
    have := uq ((RingEquiv.trans (T.act e) g).trans (T'.act e').symm) (fun s => by
      show (T'.act e').symm (g (T.act e _)) = _
      rw [RingEquiv.symm_apply_eq, T.semi, gs, T'.semi, hr.1]
      simp) fun v z => by
      show (T'.act e').symm (g (T.act e _)) = T'.a _ ((T'.act e').symm (g (T.act e z)))
      have m : φ (semidirectConjAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (ι v)) = semidirectConjAtEveryPrime (e' : ArithSemidirectProduct₂AtEveryPrime A') (φ (ι v)) := hr.2 _
      have m1 : φ (ι v) ∈ V' := by
        have : ι v ∈ ι.range := ⟨v, rfl⟩
        rwa [s2] at this
      have m2 : semidirectConjAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (ι v) ∈ ι.range := by
        rw [s2]
        show φ _ ∈ V'
        rw [m]
        exact v3.conj_mem _ (v4 _ _ m1) _
      obtain ⟨w, hw⟩ := m2
      rw [RingEquiv.symm_apply_eq, act_a_eq_a_semidirectConj_act_atEveryPrime _ hF.1, act_a_eq_a_semidirectConj_act_atEveryPrime _ hF'.1, RingEquiv.apply_symm_apply, ← m, ← hw, gv]
    have k := congrArg (fun f : T.KK ≃+* T'.KK => T'.act e' (f z)) this
    simpa using k
  have m : ∀ e : ArithSemidirectProduct₂AtEveryPrime A, e ∈ T.E := fun e => hF.1 ▸ Subgroup.mem_top e
  have m' : ∀ e : ArithSemidirectProduct₂AtEveryPrime A', e ∈ T'.E := fun e => hF'.1 ▸ Subgroup.mem_top e
  refine ⟨g, ⟨gs, fun d z => ?_⟩, fun g' a1 a2 => uq g' a1 fun v z => a2 _ z, key⟩
  rw [tower_action_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (m _), tower_action_eq_act_inl_atEveryPrime T'.toPre0AtEveryPrime (m' _)]
  exact key ⟨_, m _⟩ ⟨_, m' _⟩ (rel_semidirectProduct_arith_atEveryPrime A A' σ φ d) z

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
