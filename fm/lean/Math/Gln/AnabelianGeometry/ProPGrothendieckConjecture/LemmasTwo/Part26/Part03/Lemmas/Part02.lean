import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part18

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
open ProPGrothendieck.HyperbolicCurves (IsProPCurveGroup CarriesHomTo exists_geometric_element_eq_ringEquiv geometric_group_ext geometric_group_mul_apply commuting_automorphism_fixes_tower exists_curve_field_of_open_subgroup)
theorem openPartToGaloisGroup_of_tameGenerator (th : HyperbolicCurves.NonabelianMapGeometricIff) (sq : CenterlessWithSurfaceGroupLayers) : OpenPartToGaloisGroup := by
  intro p hp g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji πc πs πk lo F _ _ _ i ϖ O ⟨ic, ii, _, ϖs, ϖk⟩ cr l1 l2 ou e₀ f ef
  classical
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
  have := mc.1.2.2.2.1
  have hs := mc.2.2.1
  obtain ⟨ζ, hζ⟩ := SenTheoryCharts.exists_compatible_primitiveRoots_prime_pow p
  let X : SenTheoryCharts.ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans mc.1.2.1, ζ := ζ, ep := hζ }
  have sq' := fun W => (sq p g Ω P M h p2 gn mc).2 W p hp.out
  let U : OpenSubgroup P := ⟨O, cr.1⟩
  have nO : O.Normal := normal_of_cr cr
  have nN := B.kn_normal₂ (p := p) O
  have nT := B.kn_normal₂ (p := p) (⊤ : Subgroup P)
  obtain ⟨Y, r, rc, rs, rk, rn, ds, z3⟩ := exists_proP_group_of_layer_faithful p2 sq' U cr
  obtain ⟨L, le, -, hL⟩ := exists_curve_field_of_open_subgroup (X := X) mc.1 (O.comap h) (cr.1.preimage mc.2.1)
  obtain ⟨J, t, je, jr, fe, G⟩ := layer_field_carries_proP_group mc U le hL r rc rs rk
  obtain ⟨Y', r', rc', rs', rk', rn', -⟩ := exists_proP_group_of_layer_faithful p2 sq' ⊤ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  obtain ⟨J', t', je', -, fe', G'⟩ := layer_field_carries_proP_group mc ⊤ le_rfl (fun s => ⟨fun _ z m => s.1.commutes ⟨z, m⟩, fun _ => trivial⟩) r' rc' rs' rk'
  have J1 : ∀ u, J' u = u := fun u => geometric_group_ext (X' := X) (je' u)
  obtain ⟨k, hk⟩ := SurfaceActionWeightCriterion.exists_mulAut_conj_of_normal_range j ji (πk ▸ inferInstance)
  obtain ⟨k', hk'⟩ := SurfaceActionWeightCriterion.exists_mulAut_conj_of_normal_range i ii (ϖk ▸ inferInstance)
  have kc : ∀ e, Continuous (k e) := fun e => (jc.isClosedEmbedding ji).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hk]; fun_prop)
  have kc' : ∀ e, Continuous (k' e) := fun e => (ic.isClosedEmbedding ii).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hk']; fun_prop)
  have kj : ∀ q y, k (j q) y = q * y * q⁻¹ := fun q y => ji (by simp [hk])
  have ki : ∀ q y, k' (i q) y = q * y * q⁻¹ := fun q y => ii (by simp [hk'])
  have xr : ∀ {γ : RingAut Ω} {c c' : P → P → Prop}, ActsByRelation h γ c → ActsByRelation h γ c' → ∀ y, ∃ z, c y z ∧ c' y z := fun {γ c c'} a b => hs.forall.2 fun u => by
    obtain ⟨v, v1, v2⟩ := a u
    obtain ⟨w, w1, w2⟩ := b u
    exact ⟨h v, v2, (show w = v from geometric_group_ext (X' := X) (γ.surjective.forall.2 fun z => (w1 z).trans (v1 z).symm)) ▸ w2⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset κ, ∀ e f, π e = ϖ f → (∀ a ∈ C, π e a = a) → ∃ q, ∀ y, (q * k e y * q⁻¹)⁻¹ * k' f y ∈ ProPQuotientKernel p O := by
    obtain ⟨S, a⟩ := l1
    obtain ⟨S', b⟩ := l2
    obtain ⟨C, c⟩ := exists_ringAut_extension_fixing_finset₂ mc.1 ι (S ∪ S')
    refine ⟨C, fun e f ef m => ?_⟩
    obtain ⟨γ, g, c1, c2, c3⟩ := c (π e).toRingEquiv m
    obtain ⟨q, x⟩ := a γ (fun z o => c1 z (Finset.mem_union_left _ o)) f ⟨g, c2, ef ▸ c3⟩
    obtain ⟨q', x'⟩ := b γ (fun z o => c1 z (Finset.mem_union_right _ o)) e ⟨g, c2, c3⟩
    refine ⟨q * q'⁻¹, fun y => ?_⟩
    obtain ⟨z, u, v⟩ := xr x x' y
    rw [← inv_mul_eq_one.1 (Subgroup.mem_bot.1 (u _ (hk' f y)))]
    convert nN.conj_mem _ (inv_mem (v _ (hk e y))) (q * q'⁻¹) using 1
    group
  obtain ⟨q₀, o₀⟩ := ou e₀ f ef
  obtain ⟨e, he⟩ : ∃ e, e = j q₀ * e₀ := ⟨_, rfl⟩
  have ke : ∀ y, k e y = q₀ * k e₀ y * q₀⁻¹ := fun y => by rw [he, map_mul, MulAut.mul_apply, kj]
  replace ef : π e = ϖ f := by rw [he, map_mul, show π (j q₀) = 1 from πk.ge ⟨q₀, rfl⟩, one_mul, ef]
  replace o₀ : ∀ y, (k e y)⁻¹ * k' f y ∈ ProPQuotientKernel p ⊤ := fun y => ke y ▸ o₀ y _ _ (hk e₀ y) (hk' f y)
  have H : ∀ᶠ s in fixingFiniteSetFilter Ω, (∀ x : ℚ_[p], s (algebraMap (PadicAlgCl p) _ (algebraMap _ _ x)) = algebraMap (PadicAlgCl p) _ (algebraMap _ _ x)) →
      ∃ (c : MulAut P) (q : P), Continuous c ∧ ActsByRelation h s (c · = ·) ∧ ∀ y, (q * (k e)⁻¹ (c (k e y)) * q⁻¹)⁻¹ * (k' f)⁻¹ (c (k' f y)) ∈ ProPQuotientKernel p O := by
    have a1 : ∀ᶠ s in fixingFiniteSetFilter Ω, _ := lo
    have a2 : ∀ᶠ s in fixingFiniteSetFilter Ω, _ := l1
    have a3 : ∀ᶠ s in fixingFiniteSetFilter Ω, ∀ a ∈ C, s (algebraMap _ Ω (ι (π e a))) = algebraMap _ Ω (ι (π e a)) :=
      ⟨C.image fun a => algebraMap _ Ω (ι (π e a)), fun s w a m => w _ (Finset.mem_image_of_mem _ m)⟩
    refine ((a1.and a2).and a3).mono fun s ⟨⟨b1, b2⟩, b3⟩ l => ?_
    obtain ⟨d, ⟨g, g1, g2⟩, x⟩ := b1 l
    obtain ⟨d', hd⟩ := ϖs (π d)
    obtain ⟨q, x'⟩ := b2 d' ⟨g, g1, hd ▸ g2⟩
    have e1 : k' (i q⁻¹ * d') = k d := MulEquiv.ext fun y => by
      obtain ⟨z, u, v⟩ := xr x x' y
      rw [map_mul, MulAut.mul_apply, ki, ← inv_mul_eq_one.1 (Subgroup.mem_bot.1 (v _ (hk' d' y))), ji (u.trans (hk d y).symm)]
      group
    obtain ⟨q', o⟩ := hC (e⁻¹ * d * e) (f⁻¹ * (i q⁻¹ * d') * f) (by simp only [map_mul, map_inv, ef, hd, show ϖ (i q) = 1 from ϖk.ge ⟨q, rfl⟩, inv_one, one_mul]) fun a m => by
      rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, show π d (π e a) = π e a from ι.injective ((g2 _).trans ((algebraMap _ Ω).injective ((g1 _).symm.trans (b3 a m)))),
        ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
    refine ⟨k d, q', kc d, fun u => (x u).imp fun v w => ⟨w.1, ji ((hk ..).trans w.2.symm)⟩, fun y => ?_⟩
    have := o y
    rwa [map_mul k, map_mul k, map_mul k', map_mul k', e1, map_inv, map_inv] at this
  obtain ⟨A, cA, dA⟩ := ds _ (kc e)
  obtain ⟨D, cD, dD⟩ := ds _ (kc' f)
  have sy : ∀ {φ : MulAut Y.Q}, Continuous φ → Continuous φ.symm := fun {φ} c => c.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  have H' := additive_map_eq_of_commute_local_maps (X := X) (U := O) rs rn je jr fe G cr rc (Subgroup.map_subtype_le _) z3 ds (kc e) (kc' f) (sy cA) (sy cD) dA dD H
  have cf : Continuous ((k' f)⁻¹ : MulAut P) := map_inv k' f ▸ kc' _
  obtain ⟨θ, hθ⟩ := exists_field_map_of_preserves_filtrations (X := X) (U := O) rn je jr fe G th hs (φ := k e * (k' f)⁻¹) (fun u m => cr.2 _ (kc e) _ (cr.2 _ cf _ m)) (ψ := A * D⁻¹) (cA.comp (sy cD))
    (fun u v o => by
      rw [← dD ⟨_, cr.2 _ cf _ u.2⟩ u (by simp), MulAut.mul_apply, MulAut.inv_apply_self]
      exact dA _ _ o)
    (e2_k (X := X) G cA (sy cD) fun V c _ c2 => H' V c c2) (by
      rw [mul_inv_rev, inv_inv]
      exact e2_k (X := X) G cD (sy cA) fun V c _ c2 => (H' V c c2).mono fun s w r => (w r).imp fun l x => ⟨x.1, fun y z z' a b => (x.2 y z' z b a).symm⟩)
  obtain ⟨d, hd⟩ := exists_geometric_element_eq_ringEquiv (X' := X) (M := M) θ.toRingEquiv fun z m => commuting_automorphism_fixes_tower (X := X) G' θ ⊤ isOpen_univ (fun u _ => (hθ u).imp fun x o => ⟨o.1, by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, MonoidHom.comp_apply, rn', fe', J1, map_mul, map_inv]
    simpa [mul_assoc] using mul_mem (T1.M.proPKernel_mono le_top o.2) (o₀ ((k' f)⁻¹ (h u)))⟩) z fun u _ => u.1.commutes ⟨z, m⟩
  replace hd : ∀ z, d.1 z = θ z := hd
  refine ⟨h d * q₀, fun y z z' a b => ?_⟩
  obtain ⟨w, hw⟩ := hs z'
  obtain ⟨x, x1, x2⟩ := hθ w
  have e1 : x = d⁻¹ * w * d := by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq]
    exact geometric_group_ext (X' := X) fun z => (hd _).trans ((x1 z).symm.trans (congrArg w.1 (hd z).symm))
  rw [e1, map_mul, map_mul, map_inv, hw, ii (b.trans (hk' f y).symm), MulAut.mul_apply, MulAut.inv_apply_self, ke, ← ji (a.trans (hk e₀ y).symm), ← ii (b.trans (hk' f y).symm)] at x2
  convert nN.conj_mem _ (inv_mem x2) (h d) using 1
  simp only [id]
  group
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
