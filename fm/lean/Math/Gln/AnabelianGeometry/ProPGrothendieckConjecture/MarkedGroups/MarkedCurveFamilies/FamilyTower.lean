import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ConstantsTransport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.AutomorphismLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.FreeActionUnramified
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem gt_ext {M L Ω : Type} [Field M] [Field L] [Field Ω] [Algebra M Ω] [Algebra.IsAlgebraic M Ω] [IsAlgClosed Ω] (μ : L →+* Ω) (u : M →+* L)
    (hu : ∀ a, μ (u a) = algebraMap M Ω a) (θ : RingAut L) : ∃ Ψ : RingAut Ω, ∀ z, Ψ (μ z) = μ (θ z) := by
  let _ := μ.toAlgebra
  let _ := u.toAlgebra
  have : IsScalarTower M L Ω := .of_algebraMap_eq fun a => (hu a).symm
  have : IsAlgClosure L Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := M) _⟩
  exact ⟨IsAlgClosure.equivOfEquiv Ω Ω θ, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω θ⟩
section
variable {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] {M : IntermediateField K Ω}
theorem exists_geometric_conj (Ψ : RingAut Ω) (hb : ∀ x, (∀ s : Ge M, s.1 (Ψ x) = Ψ x) → ∀ s : Ge M, s.1 x = x) (s : Ge M) : ∃ t : Ge M, ∀ z, t.1 (Ψ z) = Ψ (s.1 z) := by
  have a : ∀ x, (∀ s : Ge M, s.1 x = x) → Ψ (s.1 (Ψ.symm x)) = x := fun x hx => by
    rw [hb (Ψ.symm x) (by simpa using hx), Ψ.apply_symm_apply]
  exact ⟨⟨AlgEquiv.ofRingEquiv (f := (Ψ.symm.trans s.1.toRingEquiv).trans Ψ) fun z => a _ fun u => u.1.commutes z,
    (mem_Ge_iff_fixes_algebraic M _).2 fun x hx => a x fun u => (mem_Ge_iff_fixes_algebraic M _).1 u.2 x hx⟩, fun z => congrArg (fun y => Ψ (s.1 y)) (Ψ.symm_apply_apply z)⟩
variable [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  {C : Set (ValuationSubring M)} {P : Set ℕ} {h : Ge M →* Q}
theorem gt_norm (hC : Cv M C) (hc : Continuous h) (hs : Function.Surjective h) (hk : h.ker = NuS M C P) (Ψ : RingAut Ω)
    (ha : ∀ x, IsAlgebraic K (Ψ x) → IsAlgebraic K x) (hb : ∀ x, (∀ s : Ge M, s.1 (Ψ x) = Ψ x) ↔ ∀ s : Ge M, s.1 x = x)
    (hv : ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge M, (∀ z, z ∈ V ↔ s.1 z ∈ V) → h s ≠ 1 → ∀ x, (∀ s : Ge M, s.1 x = x) → (Ψ x ∈ V ↔ x ∈ V))
    (w : Ω) (hw : ∀ s ∈ h.ker, s.1 (Ψ w) = Ψ w) : ∀ s ∈ h.ker, s.1 w = w := by
  have := hC.2.2.2.1
  obtain ⟨⟨_, _, hP⟩, -⟩ := ProSigmaSurfaceGroups.res_main K Ω M C hC P Q h hc hs hk.ge
  have hi := (geometricGroup_comparison 2 K Ω M C hC).2.2.2.1
  choose c0 hc0 using exists_geometric_conj Ψ fun x => (hb x).1
  let c : Ge M →* Ge M := MonoidHom.mk' c0 fun γ δ => Subtype.ext (AlgEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := Ψ.surjective z
    show _ = (c0 γ).1 ((c0 δ).1 _)
    rw [hc0, hc0, hc0]
    rfl)
  have cs : Function.Surjective c := fun δ => by
    obtain ⟨δ', e⟩ := exists_geometric_conj Ψ.symm (fun x a => by simpa using (hb _).2 a) δ
    refine ⟨δ', Subtype.ext (AlgEquiv.ext fun z => ?_)⟩
    have := hc0 δ' (Ψ.symm z)
    rw [e] at this
    show (c0 δ').1 z = δ.1 z
    simpa using this
  have ck : Continuous c := continuous_induced_rng.2 (CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun x z => by
    obtain ⟨w, rfl⟩ := Ψ.surjective z
    refine Filter.mem_of_superset (((CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq w (x.1 w)).preimage continuous_subtype_val).mem_nhds rfl) fun y hy => ?_
    show (c0 y).1 (Ψ w) = (c0 x).1 (Ψ w)
    rw [hc0, hc0, show y.1 w = x.1 w from hy])
  refine fun s m => Ψ.injective ((hc0 s w).symm.trans (hw (c s) (by_contra fun m1 => ?_)))
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Q) (U := {h (c s)}ᶜ) isOpen_compl_singleton fun e => m1 e.symm
  refine n (a := h (c s)) (Subgroup.mem_sInf.1 (hk.le m) (N.toSubgroup.comap (h.comp c)) ⟨N.isNormal'.comap _, N.isOpen'.preimage (hc.comp ck), ?_, fun V hV hD t ht => ?_⟩) rfl
  · rw [N.toSubgroup.index_comap_of_surjective (f := h.comp c) (hs.comp cs)]
    exact hP N
  have e : ∀ z, Ψ z ∈ V.comap Ψ.symm.toRingHom ↔ z ∈ V := fun z => by simp
  generalize V.comap Ψ.symm.toRingHom = W at e
  have hW : IsPlaceTrivialOnConstants K W := ⟨fun a => hV.1 (eq_top_iff.2 fun z _ => (e z).1 (a.ge trivial)), Ψ.surjective.forall.2 fun z a => (e z).2 (hV.2 z (ha z a))⟩
  have d : ∀ z, z ∈ W ↔ (c t).1 z ∈ W := Ψ.surjective.forall.2 fun z => by
    show _ ↔ (c0 t).1 _ ∈ W
    rw [hc0, e, e]
    exact (hi V hV t).2 ht z
  have : h (c t) = 1 := by_contra fun a => a (hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 W hW (fun b => hD (by
    convert b using 1
    ext x
    exact (e _).symm.trans (hv W hW _ d a _ fun s => s.1.commutes x))) _ ((hi W hW _).1 d)))
  show h (c t) ∈ N.toSubgroup
  rw [this]
  exact one_mem _
theorem curve_maps_lift_to_tower [CompactSpace Q] (hC : Cv M C) (hc : Continuous h) (hs : Function.Surjective h) (hk : h.ker = NuS M C P)
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Q) (ε : T.KK →+* Ω) (t0 : ∀ x, x ∈ Set.range (ε.comp (algebraMap k T.KK)) ↔ IsAlgebraic K x)
    (t1 : ∀ x, x ∈ Set.range ε ↔ ∀ s ∈ h.ker, s.1 x = x) (t2 : ∀ s z, ε (T.af (h s) z) = s.1 (ε z)) : Kx T := by
  intro σ θ hθ hV
  have := hC.2.2.2.1
  let μ : fx k T.af ⊤ →+* Ω := ε.comp (algebraMap _ T.KK)
  have f1 : ∀ z, (∀ d, T.af d z = z) ↔ ∀ s : Ge M, s.1 (ε z) = ε z := fun z =>
    hs.forall.trans (forall_congr' fun s => by rw [← t2, ε.injective.eq_iff])
  have f2 : ∀ x, x ∈ Set.range μ ↔ ∀ s : Ge M, s.1 x = x := fun x =>
    ⟨fun ⟨z, e⟩ => e ▸ (f1 z.1).1 ((mem_fixedField_top_iff₂ T.af T.lin.1 _).1 z.2), fun a =>
      let ⟨z, e⟩ := (t1 x).2 fun s _ => a s
      ⟨⟨z, (mem_fixedField_top_iff₂ T.af T.lin.1 _).2 ((f1 z).2 (e ▸ a))⟩, e⟩⟩
  obtain ⟨u, hu⟩ := SurfaceActionLimitTower.C.fin_hom (algebraMap M Ω) μ fun a => (f2 _).2 fun s => s.1.commutes a
  obtain ⟨Ψ, hΨ⟩ := gt_ext μ u hu θ
  have c1 : ∀ c, Ψ (ε (algebraMap k _ c)) = ε (algebraMap k _ (σ c)) := fun c => (hΨ (algebraMap k _ c)).trans (congrArg μ (hθ c))
  have ha : ∀ x, IsAlgebraic K (Ψ x) ↔ IsAlgebraic K x := fun x => by rw [← t0, ← t0, mem_range_iff_of_ringAut_lift _ Ψ σ c1]
  have hb : ∀ x, (∀ s : Ge M, s.1 (Ψ x) = Ψ x) ↔ ∀ s : Ge M, s.1 x = x := fun x => by rw [← f2, ← f2, mem_range_iff_of_ringAut_lift μ Ψ θ hΨ]
  have hv : ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge M, (∀ z, z ∈ V ↔ s.1 z ∈ V) → h s ≠ 1 → ∀ x, (∀ s : Ge M, s.1 x = x) → (Ψ x ∈ V ↔ x ∈ V) := fun V a s b d x e => by
    obtain ⟨z, rfl⟩ := (f2 x).2 e
    rw [hΨ]
    refine hV ⟨V.comap ε, fun c => a.2 _ ((t0 _).1 ⟨c, rfl⟩), fun g => a.1 (rep_top (F := M) V fun m => ?_)⟩ _ d (fun y => ?_) z
    · rw [← hu]
      exact g.ge (ValuationSubring.mem_top (u m).1)
    · show ε _ ∈ V ↔ ε _ ∈ V
      rw [t2]
      exact b _
  obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_range ε Ψ fun w => by
    rw [t1, t1]
    refine ⟨gt_norm hC hc hs hk Ψ (fun x => (ha x).1) hb hv w, fun a => gt_norm hC hc hs hk Ψ.symm (fun x b => by simpa using (ha _).2 b)
      (fun x => by rw [← hb, Ψ.apply_symm_apply]) (fun V a s b d x e => ?_) _ (by simpa using a)⟩
    rw [← hv V a s b d (Ψ.symm x) ((hb _).1 (by simpa using e)), Ψ.apply_symm_apply]
  obtain ⟨κ, hκ⟩ := exists_mulAut_of_preserves_fixedField T.inj T.lin.2 τ fun z => by rw [f1, f1, hτ, hb]
  exact ⟨τ, κ, ⟨fun c => ε.injective ((hτ _).trans (c1 c)), hκ, fun _ a => absurd a (Finset.notMem_empty _)⟩, fun z => ε.injective ((hτ _).trans (hΨ z))⟩
end
theorem gt_holds : TowerOfFamily := by
  rintro p _ k Q _ _ _ _ _ _ _ _ _ hp ⟨η⟩ F E _ _ _ _ _ _ _ _ j π κ - ⟨-, j2, -⟩ 𝓘 ⟨Ω, _, _, _, M, C, θ, h, i, H, i1, i2, i3, i4⟩
  have ⟨hC, hc, hs, hk, _⟩ := H
  have : CharZero F := (algebraMap F k).charZero
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosure.isAlgClosed F
  have : CharZero (algebraicClosure F Ω) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have hn := Ge_normal₃ M
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨-, ⟨T0, e, hR⟩, -⟩ := ProSigmaSurfaceGroups.res_main F Ω M C hC {p} Q h hc hs hk.ge
  obtain ⟨y1, y2⟩ := (curveTower_F0 p {p} F Ω Q M C h hp rfl ⟨η.comp ι.symm.toRingEquiv.toRingHom⟩ hC hc hs hk.ge T0 e hR).1 𝓘 H
  obtain ⟨T, J, J1, J2⟩ := exists_branchedGaloisCover_transport_constants ι.symm.toRingEquiv T0
  let ε : T.KK →+* Ω := e.toRingHom.comp J.symm.toRingHom
  have e0 : ∀ z, ε (J z) = e z := fun z => congrArg e (J.symm_apply_apply z)
  have t1 : ∀ x, x ∈ Set.range ε ↔ ∀ s ∈ h.ker, s.1 x = x := fun x => Iff.trans ⟨fun ⟨z, a⟩ => ⟨_, a⟩, fun ⟨z, a⟩ => ⟨_, (e0 z).trans a⟩⟩ (hR.1 x)
  have t2 : ∀ s z, ε (T.af (h s) z) = s.1 (ε z) := fun s => J.surjective.forall.2 fun z => by rw [← J2, e0, e0, hR.2]
  have t3 : ∀ c, ε (algebraMap k _ c) = θ c := fun c => by
    rw [← hι, show algebraMap k T.KK c = J (algebraMap _ _ (ι c)) by simp [J1], e0, e.commutes]
    rfl
  have t0 : ∀ x, x ∈ Set.range (ε.comp (algebraMap k T.KK)) ↔ IsAlgebraic F x := fun x =>
    ⟨fun ⟨c, a⟩ => ((t3 c).symm.trans a) ▸ (Algebra.IsAlgebraic.isAlgebraic c).algHom θ,
      fun a => ⟨ι.symm ⟨x, mem_algebraicClosure_iff.2 a⟩, (t3 _).trans (by rw [← hι, ι.apply_symm_apply])⟩⟩
  clear_value ε
  have k1 : ∀ (s : Ω ≃ₐ[M] Ω) w, s w ∈ Set.range ε → w ∈ Set.range ε := fun s w a => (t1 w).2 fun u m => s.injective (by
    simpa using (t1 _).1 a ⟨s * u.1 * s⁻¹, hn.conj_mem _ u.2 s⟩ (j2 (by simp [i3, ← i3 u, show h u = 1 from m])))
  choose ψ0 h0 using fun s : Ω ≃ₐ[M] Ω => exists_ringAut_restrict_range ε s.toRingEquiv fun w => ⟨k1 s w, fun a => k1 s⁻¹ _ (by simpa using a)⟩
  replace h0 : ∀ s z, ε (ψ0 s z) = s (ε z) := h0
  let ψ : (Ω ≃ₐ[M] Ω) →* RingAut T.KK := MonoidHom.mk' ψ0 fun s t => RingEquiv.ext fun z => ε.injective (by
    show _ = ε (ψ0 s (ψ0 t z))
    rw [h0, h0, h0]
    rfl)
  have k2 : i.ker ≤ ψ.ker := fun s m => RingEquiv.ext fun z => ε.injective ((h0 s z).trans ((t1 _).1 ⟨z, rfl⟩ ⟨s, (mem_Ge_iff_fixes_algebraic M s).2 fun x a => by
    obtain ⟨c, rfl⟩ := (t0 x).2 a
    show s (ε _) = ε _
    rw [t3, ← i4, show i s = 1 from m, map_one]
    rfl⟩ (j2 ((i3 _).trans (m.trans j.map_one.symm)))))
  have q := fun s => i.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv i2) ⟨ψ, k2⟩ s
  generalize i.liftOfRightInverse _ (Function.rightInverse_surjInv i2) ⟨ψ, k2⟩ = Φ at q
  replace q : ∀ s z, ε (Φ (i s) z) = s (ε z) := fun s z => by rw [q]; exact h0 s z
  refine ⟨T, Φ, towerHasGroupType_transport_constants _ J J1 J2 y1, (sb_transport_eq _ J J1 J2).trans y2.symm, curve_maps_lift_to_tower hC hc hs hk T ε t0 t1 t2,
    ⟨i2.forall.2 fun s c => ε.injective (by rw [q, t3, t3, i4]), fun z => (i1.isClosedMap.isQuotientMap i1 i2).isOpen_preimage.1 ?_⟩,
    MonoidHom.ext (hs.forall.2 fun s => RingEquiv.ext fun z => ε.injective (by rw [MonoidHom.comp_apply, i3, q, t2]))⟩
  convert isOpen_stabilizer_algEquiv M (ε z) using 1
  exact Set.ext fun s => ε.injective.eq_iff.symm.trans (by rw [q]; rfl)
end ProPGrothendieck.MarkedSurfaceGroups
