import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.FieldIsomorphism.AllLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.FieldIsomorphism.SemilinearGenus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.FieldIsomorphism.PointsEquivariance

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gl_main {c : Prop} (hR : Ram_Cut p) (hL : IsomTheoremAtOneLevel p c) : IsomOfNoFurtherPExtension p c := by
  intro hp F _ _ _ _ _ _ E _ _ _ _ _ _ J C ι pr g F' _ _ _ _ _ _ E' _ _ _ _ _ _ J' C' ι' pr' g' σ Θ hC hK hC' hK' hc
    hΘ h2
  have : CharZero C.M := charZero_of_injective_algebraMap (algebraMap (Qb p) C.M).injective
  have : CharZero C'.M := charZero_of_injective_algebraMap (algebraMap (Qb p) C'.M).injective
  obtain ⟨φ, h1⟩ := gl_phi hC hC' h2
  have hl := fun N' : Subgroup E' => hL hp F E J C ι pr g F' E' J' C' ι' pr' g' σ Θ φ N' hC hK hC' hK' hc hΘ h2 h1
  have hsu := hC.2.2.2.2.2.1.2.1
  have hsu' := hC'.2.2.2.2.2.1.2.1
  have hi' := hC'.2.2.2.2.1.2.1
  obtain ⟨ψ, Ψ, hs, hΨ⟩ := gl_glue (σ := σ) (φ := φ) hC'.2.2.2.2.2.1.1 hsu' hsu
    (fun N : OpenNormalSubgroup E' => N.toSubgroup.comap ι') (fun N => N.isNormal'.comap _)
    (fun N => N.isOpen'.preimage hC'.2.2.2.2.1.1)
    (fun N N1 => ⟨N ⊓ N1, Subgroup.comap_mono fun _ h => h.1, Subgroup.comap_mono fun _ h => h.2⟩)
    (fun u hu => by_contra fun h => by
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {ι' u}ᶜ)
        isOpen_compl_singleton fun e => h (hi' (by rw [map_one]; exact e.symm))
      exact hN (hu N) rfl)
    ⟨⊤, Subgroup.normal_top⟩ (fun _ => trivial) (fun N => (hl _ N.isOpen').1) fun N => (hl _ N.isOpen').2
  obtain ⟨T, hT⟩ := is_res hΨ
  have hov : C.OverT C' ψ T := is_res_over hΨ hT
  have hΘ' : Continuous Θ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := Θ.toEquiv) hΘ
  have hu : ∀ T1 : Fx C.π ≃+* Fx C'.π, C.SemiT C' σ T1 → (∀ d : F, C.ConjugatesAction C' T1 (ι d) (Θ (ι d))) → T1 = T :=
    fun T1 k1 k2 => by
    have k3 : ∀ d : F, C.ConjugatesAction C' T1 (ι d) (ι' (φ d)) := fun d => h1 d ▸ k2 d
    obtain ⟨ψ1, hψ⟩ := is_desc hsu hsu' (gl_acts hC) (gl_acts hC') T1 k3
    obtain ⟨Ψ1, k4, k5⟩ := is_ext (gl_acts hC) (gl_acts hC') (hC'.2.2.2.2.2.2.2.1.comp hi') T1 hψ k3
    have k6 : ProPCurveIsomorphisms.Semi p σ ψ1 := fun s => (algebraMap C'.M (Fx C'.π)).injective ((hψ _).symm.trans (k1 s))
    refine RingEquiv.ext fun v => Subtype.ext ((k5 v).symm.trans (Eq.trans ?_ (hT v)))
    let N : Subgroup E' := (MulAction.stabilizer (RingAut (Fx C.π)) v).comap (C.Φ.comp (Θ.symm : E' →* E))
    refine (hl N ((hC.2.2.2.2.2.2.2.2.1 v).preimage hΘ')).2 _ _ (gl_ind k6 k4) (gl_ind hs hΨ) v fun γ hγ => ?_
    have k7 : C.Φ (Θ.symm (ι' (φ (C.π γ)))) v = v := hγ.1
    rw [← h1, Θ.symm_apply_apply] at k7
    rw [← hC.2.2.2.2.2.2.2.2.2.1, k7]
  have hst : C.SemiT C' σ T := fun s => (hov _).trans (congrArg _ (hs s))
  have hall := gl_all hC hC' h2 hst
    (fun d => h1 d ▸ restricted_iso_equivariant hsu (gl_acts hC) (gl_acts hC') hΨ hT d) hu
  have p1 := gl_pts (hR hp C.M F C.S C.π hK (hC.1 ▸ hC.2.2.2.1)) hC'.2.2.2.2.2.1.2.2 hs hΨ
  have p2 := gl_pts (hR hp C'.M F' C'.S C'.π hK' (hC'.1 ▸ hC'.2.2.2.1)) hC.2.2.2.2.2.1.2.2 (semilinear_symm hs)
    (ind_symm hΨ)
  refine ⟨?_, le_antisymm (gl_card p1) (gl_card p2), ψ, T, ⟨hs, gl_eqv hC hC' h2 hov hall, fun j => ?_, fun j => ?_⟩,
    hov, hall, hu⟩
  · rw [← hC.1, ← hC'.1]
    exact le_antisymm (gl_gen σ.toRingEquiv ψ hs) (gl_gen (σ⁻¹ : padicAbsGaloisGroup p).toRingEquiv ψ.symm (semilinear_symm hs))
  · obtain ⟨W, k1, k2⟩ := p1 _ ((hC.2.2.1 _).2 ⟨j, rfl⟩)
    obtain ⟨j', rfl⟩ := (hC'.2.2.1 W).1 k1
    exact ⟨j', k2⟩
  · obtain ⟨W, k1, k2⟩ := p2 _ ((hC'.2.2.1 _).2 ⟨j, rfl⟩)
    obtain ⟨j', rfl⟩ := (hC.2.2.1 W).1 k1
    exact ⟨j', fun z => by rw [k2, ψ.symm_apply_apply]⟩

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
