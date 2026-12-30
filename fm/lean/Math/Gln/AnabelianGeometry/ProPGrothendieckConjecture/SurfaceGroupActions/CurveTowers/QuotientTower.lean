import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.DeepLevelGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ConstantsTransport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Cofinality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem genus_fixedField_of_proPLevel {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
    {L : IntermediateField K Ω} {C 𝓘} {h : Ge L →* Q} (hp : p ≠ 2) (hP : p ∈ P) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (m : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 L C h) {T e} (hT : Rep L h T e) :
    (∃ N : OpenNormalSubgroup Q, ∀ O ≤ N, ∃ l : ProPLevel p (⋃₀ PlaceStabilizers (algebraicClosure K Ω) T.af), l.O = O) ∧
      ∀ l : ProPLevel p (⋃₀ PlaceStabilizers (algebraicClosure K Ω) T.af), IsFunctionFieldOfGenus (algebraicClosure K Ω) (fx (algebraicClosure K Ω) T.af l.O.toSubgroup) l.Y.g := by
  obtain ⟨hC, hc, hs, hk, ⟨x, y, nc⟩, -⟩ := m
  obtain ⟨⟨n, hn⟩, ha, -, hi, ψ, S, c1, c2, hψ, -, hS⟩ := geometricGroup_comparison p K Ω L C hC
  have := cof_cl _ Ω ha
  have := hC.2.2.2.1
  rw [klE] at hk nc
  rw [klP] at hS
  have πc : Continuous (h.comp ψ.toMonoidHom) := hc.comp c1
  have πs : Function.Surjective (h.comp ψ.toMonoidHom) := hs.comp ψ.surjective
  have hR : isFieldOfKernel (h.comp ψ.toMonoidHom) T e := by
    refine ⟨fun x => (hT.1 x).trans ⟨fun H s hs => (hψ s x).symm.trans (H _ hs), fun H s hs => ?_⟩, fun s z => (hT.2 (ψ s) z).trans (hψ s _)⟩
    obtain ⟨γ, rfl⟩ := ψ.surjective s
    exact (hψ γ x).trans (H γ hs)
  have πk : (h.comp ψ.toMonoidHom).ker = primeSetResidualKernel P (ψ ⁻¹' klJ L C) := SetLike.ext fun γ => (SetLike.ext_iff.1 hk (ψ γ)).trans
    ⟨fun u => by simpa using klA (J := ψ ⁻¹' klJ L C) ψ.symm.toMonoidHom c2 (fun s w => by simpa using w) u, klA ψ.toMonoidHom c1 le_rfl⟩
  have G := fun (V : Subgroup Q) hV (Y : Type) [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] (q : V →* Y) qc qs qk m =>
    level_quotient_surface_group_presentation πc πs hR hP πk (fun δ u g => klS (ψ g).1 (by simp) u) (fun δ ⟨W, a, _, c⟩ => ⟨⟨W, fun c => a.2 _ (mem_algebraicClosure_iff.1 c.2), a.1⟩,
      fun z => hψ δ z ▸ (hi W a _).2 c z⟩) hV q qc qs qk (e.comp (fx _ T.af V).val) (mem_range_fixedField_iff_fixed_comap πs hR V) hι (m := m)
  refine ⟨?_, fun l => ?_⟩
  · obtain ⟨N, hN⟩ := two_le_genus_of_deep_level πc πs hR hp hι hn S (fun γ u => (hS γ).1 (Subgroup.mem_sInf.2 fun U w => Subgroup.mem_sInf.1 (hk.le u) U
      ⟨w.1, w.2.1, fun q a b => (w.2.2.1 q a b).symm ▸ hP, w.2.2.2⟩)) ⟨ψ.symm x, ψ.symm y, fun u => nc (by simpa using (hS _).2 u)⟩
    refine ⟨N, fun O u => ?_⟩
    obtain ⟨m, g⟩ := ((inF.ga _ Q T).2.1 O.toSubgroup O.isOpen).1
    have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
    obtain ⟨I, hI⟩ : ∃ I : Subgroup O.toSubgroup, I = primeSetResidualKernel {p} (Subtype.val ⁻¹' ⋃₀ PlaceStabilizers (algebraicClosure K Ω) T.af) := ⟨_, rfl⟩
    have : I.Normal := hI ▸ ⟨fun x u g => Subgroup.mem_sInf.2 fun U v => v.1.1 _ (Subgroup.mem_sInf.1 u U v) g⟩
    have Ic : IsClosed (I : Set O.toSubgroup) := by
      rw [hI, primeSetResidualKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1
    have := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ I Ic
    have qk := (QuotientGroup.ker_mk' I).trans hI
    obtain ⟨a, α, β, _, b⟩ := G _ O.isOpen _ _ QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective I) qk m g
    exact ⟨⟨O, ⟨_, m, α, β, hp, exists_index_eq_pow_of_proP a, isProPSurfaceGroup_of_presentation_no_punctures (hN _ u m g) b⟩, _, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective I, qk⟩, rfl⟩
  · obtain ⟨m, g⟩ := ((inF.ga _ Q T).2.1 l.O.toSubgroup l.O.isOpen).1
    obtain ⟨-, α, β, z, b⟩ := G _ l.O.isOpen _ _ l.con l.sur l.ker m g
    have c := presentation_of_isProPSurfaceGroup l.Y.sf
    rw [Subsingleton.elim z (ClosedSurfaceTowers.nil _)] at b
    rwa [le_antisymm (genus_le_of_surjective_surfaceGroup c b (.id _) continuous_id Function.surjective_id) (genus_le_of_surjective_surfaceGroup b c (.id _) continuous_id Function.surjective_id)]
theorem exists_tower_iso_of_curve_quotient {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Q) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (_ : CharZero (algebraicClosure k Ω))
    (_ : IsAlgClosed (algebraicClosure k Ω)) (M : IntermediateField k Ω) (h : Ge M →* Q) (σ : k ≃+* algebraicClosure k Ω) (T' : BranchedGaloisCover (algebraicClosure k Ω) Q) (J : T.KK ≃+* T'.KK) (e : _),
    Cv M ∅ ∧ Continuous h ∧ Function.Surjective h ∧ (h.ker.map (Ge M).subtype).Normal ∧ Rep M h T' e ∧ (∀ c, J (algebraMap k _ c) = algebraMap _ _ (σ c)) ∧ ∀ d z, J (T.af d z) = T'.af d (J z) := by
  obtain ⟨Ω, _, _, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra T.KK Ω) (_ : Algebra k Ω), IsScalarTower k T.KK Ω ∧ IsAlgClosed Ω ∧ Algebra.IsAlgebraic T.KK Ω :=
    ⟨AlgebraicClosure T.KK, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k T.KK).injective
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField k Ω, ∀ y, y ∈ M ↔ ∃ z, algebraMap T.KK Ω z = y ∧ ∀ d, T.af d z = z :=
    ⟨(fx k T.af ⊤).map (IsScalarTower.toAlgHom k T.KK Ω), fun y => exists_congr fun z => and_comm.trans (and_congr_right' (tower_mem_fixedField_top_iff T z))⟩
  obtain ⟨c1, c2, c3⟩ := fixedField_fg_trdeg_one (F := k) (j := .id Q) (π := 1) (fun s => ⟨1, AlgEquiv.ext fun c => (s.commutes c).symm⟩) T T.af T.lin.1 (fun _ => rfl) T.lin.2 (algebraMap T.KK Ω) M
    (fun c => (IsScalarTower.algebraMap_apply k T.KK Ω c).symm) hM
  obtain ⟨u, hu⟩ := fin_hom (algebraMap M Ω) (algebraMap T.KK Ω) fun m => ((hM m.1).1 m.2).imp fun _ h => h.1
  let _ := u.toAlgebra
  have : IsScalarTower M T.KK Ω := IsScalarTower.of_algebraMap_eq fun m => (hu m).symm
  obtain ⟨c4, i, ic, is, ie, hf⟩ := fin_gal (M := M) (Ω := Ω) T.af T.inj T.lin.2
    (fun z hz => ⟨⟨_, (hM _).2 ⟨z, rfl, hz⟩⟩, (algebraMap T.KK Ω).injective (hu _)⟩) fun e m => by
      obtain ⟨z, hz, hz'⟩ := (hM m.1).1 m.2
      have : algebraMap M T.KK m = z := (algebraMap T.KK Ω).injective ((hu m).trans hz.symm)
      rw [this, hz']
  let σ := RingEquiv.ofBijective _ (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := algebraicClosure k Ω))
  have hG : ∀ s, s ∈ Ge M := fun s => (mem_Ge_iff_fixes_algebraic M s).2 fun x hx => by
    obtain ⟨c, hc⟩ := σ.surjective ⟨x, mem_algebraicClosure_iff.2 hx⟩
    obtain rfl : algebraMap k Ω c = x := congrArg Subtype.val hc
    exact (s.restrictScalars k).commutes c
  have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosed.of_ringEquiv k _ σ
  obtain ⟨T', J, a, b⟩ := exists_branchedGaloisCover_transport_constants σ T
  let e : T'.KK →ₐ[algebraicClosure k Ω] Ω := ⟨(algebraMap T.KK Ω).comp J.symm.toRingHom, fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    exact (congrArg (algebraMap T.KK Ω) (J.symm_apply_eq.2 (a c).symm)).trans (IsScalarTower.algebraMap_apply k T.KK Ω c).symm⟩
  have he : ∀ z, e (J z) = algebraMap T.KK Ω z := fun z => congrArg (algebraMap T.KK Ω) (J.symm_apply_apply z)
  have h2 : ∀ s z, e (T'.af (i s) z) = s (e z) := fun s => J.surjective.forall.2 fun z => by rw [← b, he, he, ie]
  refine ⟨Ω, _, _, inferInstance, _, _, M, i.comp (Ge M).subtype, σ, T', J, e, ⟨c1, c2, c3, c4, Set.finite_empty⟩, ic.comp continuous_subtype_val, is.comp fun s => ⟨⟨s, hG s⟩, rfl⟩,
    .map inferInstance _ fun s => ⟨⟨s, hG s⟩, rfl⟩, ⟨fun x => ⟨?_, fun H => ?_⟩, fun s => h2 s.1⟩, a, b⟩
  · rintro ⟨z, rfl⟩ s hs
    rw [← h2, show i s.1 = 1 from hs, map_one]
    rfl
  · obtain ⟨z, rfl⟩ := hf x fun s hs => H ⟨s, hG s⟩ hs
    exact ⟨_, he z⟩
theorem lv_of_f0 : F0 → TowerHasLevels := by
  intro f0 p _ k Q _ _ _ _ _ _ _ _ _ hp hι P T ty
  obtain ⟨Ω, _, _, _, _, _, M, h, σ, T', J, e, c, hc, hs, n, r, a, b⟩ := exists_tower_iso_of_curve_quotient T
  obtain ⟨C, c', hN⟩ := exists_cv_nuS_le_ker p c (mem_and_prime_dvd_index_mem_of_ty ty).2 hc hs r
  have ι := hι.map (·.comp σ.symm.toRingHom)
  obtain ⟨D, m⟩ := (f0 p P k Ω Q M C h hp (mem_and_prime_dvd_index_mem_of_ty ty).1 ι c' hc hs hN T' e r).2 n (towerHasGroupType_transport_constants σ J a b ty)
  have H := genus_fixedField_of_proPLevel hp (mem_and_prime_dvd_index_mem_of_ty ty).1 ι m r
  rw [sb_transport_eq σ J a b] at H
  refine ⟨H.1, fun l => ?_⟩
  obtain ⟨T1, i, he, hr⟩ := allQuotientTowerExists_holds k l.Y.Q Q T _ l.q l.O.isOpen l.con l.sur
  refine ⟨T1, i, ⟨he, hr⟩, genus_fixedField_top_of_genus_fixedField l.sur he hr (genusBasicProperties_holds k) ((gn_fx_transport_iff σ J a b _ _).1 (H.2 l)), fun O d u => ?_⟩
  obtain ⟨v, rfl⟩ := l.sur d
  obtain ⟨W, hW⟩ := (quo_orb hr l.O.isOpen l.con).1 O
  obtain ⟨w, x, y⟩ := quo_up he hr l.O.isOpen l.con hW hW u
  exact x ▸ l.ker.ge (subset_primeSetResidualKernel _ _ ((mem_sUnion_sb_iff _ _).2 ⟨W, y⟩))
end ProPGrothendieck.TowerLevels₃
