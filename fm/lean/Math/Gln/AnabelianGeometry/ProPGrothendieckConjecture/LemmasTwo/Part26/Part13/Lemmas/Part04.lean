import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.UnramifiedQuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Ω P : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] {M : IntermediateField (Qb p) Ω}
  {h : Ge M →* P} {𝓘 : Set (Set P)} (G : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ 𝓘 M ∅ h)
include G
omit [IsTopologicalGroup P] in
theorem exists_branchedGaloisCover_of_genus {g : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) M g) : ∃ (T : BranchedGaloisCover (Qb p) P) (ε : T.KK →ₐ[Qb p] Ω), T.IsFreeOnPlacesWithGenus g ∧ brT h T ε := by
  obtain ⟨cv, hc, hs, hk, -⟩ := G
  obtain ⟨_, _, _, rfl⟩ := gn
  have := cv.2.2.2.1
  obtain ⟨e⟩ := MarkedSurfaceGroups.nonempty_algebraicClosure_algEquiv M Ω
  have sj : ∀ s : Ge M, ∃ γ, (MonoidHom.id _).codRestrict (Ge M) algEquiv_mem_geometricGroup (e.autCongr γ) = s := fun s => ⟨e.autCongr.symm s.1, Subtype.ext (e.autCongr.apply_symm_apply _)⟩
  obtain ⟨T, ι, f, t2, t1⟩ := MetabelianQuotients.exists_full_tower_of_unramified_quotient (k := Qb p) ((h.comp ((MonoidHom.id _).codRestrict _ algEquiv_mem_geometricGroup)).comp e.autCongr.toMonoidHom) ((hc.comp (continuous_id.subtype_mk algEquiv_mem_geometricGroup)).comp (AbsoluteGrothendieck.CurveSurfaceGroup.continuous_autCongr₂ e))
    (hs.comp sj) fun V O δ o => hk.ge (Subgroup.mem_sInf.2 fun U u => by
      obtain ⟨a, l⟩ := ine_autCongr e o
      have v : IsPlaceTrivialOnConstants (Qb p) (O.comap (e.symm : Ω →+* _)) := place_of_algebraMap_mem_of_ne_top (fun c => a.ge (V.2.1 c)) fun t => V.2.2 (by rw [← a, t]; rfl)
      exact u.2.2.2 _ v id _ ((MarkedLine.stabilizes_iff_inertia (trdeg_eq_one_of_isCurve cv) v ⟨_, algEquiv_mem_geometricGroup _⟩).1 fun z => (l z).symm))
  refine ⟨T, (e.restrictScalars (Qb p)).toAlgHom.comp ι, f, fun s z => ?_, fun z => ?_⟩
  · obtain ⟨γ, rfl⟩ := sj s
    exact congrArg e ((t1 γ z).trans (congrArg γ (e.symm_apply_apply _).symm))
  · obtain ⟨z, rfl⟩ := e.surjective z
    refine .trans ⟨fun o γ k => e.injective (.trans ?_ (o _ k)), fun o s k => ?_⟩ ((t2 z).symm.trans (exists_congr fun w => e.injective.eq_iff.symm))
    · exact congrArg (fun y => e (γ y)) (e.symm_apply_apply z).symm
    · obtain ⟨γ, rfl⟩ := sj s
      exact congrArg e ((congrArg γ (e.symm_apply_apply z)).trans (o γ k))
theorem proPKernel_top_eq_map_maxProPUnramifiedKernel : ProPQuotientKernel p ⊤ = (MaxProPUnramifiedKernel M ∅ p).map h := by
  obtain ⟨cv, hc, hs, hk, -⟩ := G
  have := cv.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := M)
  let k : Ge M →* (⊤ : Subgroup P) := h.codRestrict ⊤ fun _ => trivial
  have kc : Continuous k := hc.subtype_mk _
  have ks : Function.Surjective k := fun d => (hs d.1).imp fun _ => Subtype.ext
  refine le_antisymm ?_ ?_
  · rintro _ ⟨d, m, rfl⟩
    obtain ⟨s, rfl⟩ := ks d
    refine ⟨s, Subgroup.mem_sInf.2 fun U ⟨u1, u2, ⟨e, u3⟩, u4⟩ => ?_, rfl⟩
    have l : k.ker ≤ U := fun t o => Subgroup.mem_sInf.1 (hk.le (congrArg Subtype.val o)) U ⟨u1, u2, fun _ _ _ => trivial, u4⟩
    have i := (U.index_map_eq ks l).trans u3
    have : (U.map k).FiniteIndex := ⟨i ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    exact (Subgroup.comap_map_eq_self l).le (Subgroup.mem_sInf.1 m _ ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((U.isClosed_of_isOpen u2).isCompact.image kc).isClosed, u1.map k ks, e, i⟩)
  · rintro _ ⟨s, m, rfl⟩
    refine ⟨k s, Subgroup.mem_sInf.2 fun O ⟨a, b, c⟩ => Subgroup.mem_sInf.1 m (O.comap k) ⟨b.comap k, a.preimage kc, by rwa [Subgroup.index_comap_of_surjective _ ks], fun V v n t l => ?_⟩, rfl⟩
    exact Subgroup.mem_comap.2 ((show k t = 1 from Subtype.ext (hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v n t l))) ▸ O.one_mem)
omit [IsTopologicalGroup P] [T2Space P] in
theorem exists_mem_ker_semiconj (γ : RingAut Ω) (g : RingAut (Qb p)) (c : ∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) (m : ∀ z ∈ M, γ z ∈ M) : ∀ u ∈ h.ker, ∃ w ∈ h.ker, ∀ z, γ (w.1 z) = u.1 (γ z) := by
  have := G.1.2.2.2.1
  obtain ⟨r0, hc, hr⟩ := exists_continuous_restriction_hom (M := M) (M' := M) (((γ : Ω →+* Ω).comp (algebraMap M _)).codRestrict M fun z => m z.1 z.2) (γ : Ω →+* Ω) fun _ => rfl
  let r : Ge M →* Ge M := (r0.comp (Ge M).subtype).codRestrict _ fun u => algEquiv_mem_geometricGroup_of_isAlgClosed M _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h3 : ∀ u z, γ ((r u).1 z) = u.1 (γ z) := fun u z => hr u.1 z
  refine fun u hu => ⟨r u, G.2.2.2.1.ge (Subgroup.mem_sInf.2 fun U ⟨k1, k2, _, k4⟩ => Subgroup.mem_sInf.1 (G.2.2.2.1.le hu) (U.comap r) ⟨k1.comap r, k2.preimage h1, fun _ _ _ => trivial,
    fun V hV _ t ht => k4 (V.comap (γ : Ω →+* Ω)) (place_of_algebraMap_mem_of_ne_top (fun a => show γ _ ∈ V from c a ▸ SurfaceActionLimitTower.A.place_algebraMap_mem hV _) fun e => hV.1 (eq_top_iff.2 fun z _ => ?_)) id (r t) fun z hz => ?_⟩), h3 u⟩
  · simpa using e.ge (ValuationSubring.mem_top (γ.symm z))
  · have := ht (γ z) hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
    rwa [← h3, ← map_sub, map_eq_zero, ← map_inv₀] at this
variable {T : BranchedGaloisCover (Qb p) P} {ε : T.KK →ₐ[Qb p] Ω} (t : brT h T ε)
include t
omit [IsTopologicalGroup P] [T2Space P]
theorem map_fx_top_eq : (fx (Qb p) T.af ⊤).map ε = M := by
  have := G.1.2.2.2.1
  refine le_antisymm ?_ fun z m => ?_
  · rintro _ ⟨w, m, rfl⟩
    obtain ⟨y, e⟩ := (forall_top_fixed_iff_mem_range_val (M := M) (ε w)).1 fun s _ => (t.1 s w).symm.trans (congrArg ε ((tower_mem_fixedField_top_iff T w).1 m _))
    exact (show ε w ∈ M from e ▸ y.2)
  · obtain ⟨w, rfl⟩ := (t.2 z).1 fun s _ => s.1.commutes ⟨z, m⟩
    exact ⟨w, (tower_mem_fixedField_top_iff T w).2 (G.2.2.1.forall.2 fun s => ε.injective ((t.1 s w).trans (s.1.commutes ⟨_, m⟩))), rfl⟩
theorem exists_ringAut_extending_along_embedding (τ : RingAut T.KK) : ∃ γ : RingAut Ω, ∀ a, γ (ε a) = ε (τ a) := by
  have := G.1.2.2.2.1
  let _ : Algebra T.KK Ω := ε.toRingHom.toAlgebra
  have := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) ε.fieldRange fun a => (t.2 _).1 fun s _ => s.1.commutes a
  have : IsAlgClosure T.KK Ω := ⟨inferInstance, ⟨fun z => ((Algebra.IsIntegral.isIntegral (R := ε.fieldRange) z).map_of_comp_eq (AlgEquiv.ofInjectiveField ε).symm.toRingHom (.id Ω)
    (RingHom.ext fun w => congrArg Subtype.val ((AlgEquiv.ofInjectiveField ε).apply_symm_apply w))).isAlgebraic⟩⟩
  exact ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω τ⟩
theorem exists_form_adjoin_eq_fx_top {S : Finset Ω} (hS : adjoin (Qb p) (S : Set Ω) = M) : ∃ N : Subfield T.KK, ((∃ B : Finset T.KK, N = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))) ∧
    adjoin (Qb p) (N : Set T.KK) = fx _ T.af ⊤ ∧ Normal N T.KK) ∧ ↑S ⊆ ε '' N := by
  have := G.1.2.2.2.1
  have e := map_fx_top_eq G t
  let B := S.preimage ε ε.injective.injOn
  obtain ⟨N, hN⟩ : ∃ N, N = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) T.KK (algebraMap _ _ c)) := ⟨_, rfl⟩
  have zm : ∀ z ∈ S, z ∈ M := fun z o => hS.le (subset_adjoin _ _ o)
  have n1 : ∀ z ∈ S, ∃ w ∈ N, ε w = z := fun z m => by
    obtain ⟨w, -, rfl⟩ := e.ge (zm z m)
    exact ⟨w, hN.ge (Subfield.subset_closure (.inl (Finset.mem_preimage.2 m))), rfl⟩
  have n2 : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  refine ⟨N, ⟨⟨B, hN⟩, le_antisymm (adjoin_le_iff.2 (hN.trans_le ((Subfield.closure_le (t := (fx (Qb p) T.af ⊤).toSubfield)).2 ?_))) fun z m => (apply_mem_map_intermediateField_iff₂ (ε := ε)).1 ?_, ?_⟩, n1⟩
  · rintro z (m | ⟨c, rfl⟩)
    · exact apply_mem_map_intermediateField_iff₂.1 (e.ge (zm _ (Finset.mem_preimage.1 m)))
    · exact IntermediateField.algebraMap_mem _ _
  · refine (hS.ge.trans (adjoin_le_iff.2 fun y o => ?_)) (e.le (apply_mem_map_intermediateField_iff₂.2 m))
    obtain ⟨w, a, rfl⟩ := n1 y o
    exact apply_mem_map_intermediateField_iff₂.2 (subset_adjoin _ _ a)
  let _ : Algebra T.KK Ω := ε.toRingHom.toAlgebra
  have le : M ≤ (algebraicClosure N Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).map_of_comp_eq
      (((algebraMap (Qb p) T.KK).comp (algebraMap ℚ_[p] _)).codRestrict N n2) (algebraMap (Qb p) Ω) (RingHom.ext fun c => ε.commutes _)).isAlgebraic := hS.ge.trans (adjoin_le_iff.2 fun y o => by
    obtain ⟨w, a, rfl⟩ := n1 y o
    exact (algebraicClosure N Ω).algebraMap_mem ⟨w, a⟩)
  have := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) (algebraicClosure N Ω) fun a => le a.2
  have : IsAlgClosure N Ω := ⟨inferInstance, .trans N (algebraicClosure N Ω) Ω⟩
  have : Normal N (IsScalarTower.toAlgHom N T.KK Ω).fieldRange := normal_iff_forall_map_le'.2 fun σ => by
    rintro _ ⟨z, m, rfl⟩
    obtain ⟨g, hg⟩ := CurveTowers.M.ci_cst σ.toRingEquiv fun c => ε.commutes _ ▸ σ.commutes ⟨_, n2 c⟩
    refine (t.2 (σ z)).1 fun u o => ?_
    obtain ⟨w, a, b⟩ := exists_mem_ker_semiconj G σ.toRingEquiv g hg (hS.ge.trans ((adjoin_le_iff (T := (M.toSubfield.comap σ.toRingHom).toIntermediateField fun c => show σ.toRingEquiv _ ∈ M from hg c ▸ M.algebraMap_mem _)).2 fun y o => by
      obtain ⟨w, a, rfl⟩ := n1 y o
      exact (congrArg (· ∈ M) (σ.commutes ⟨w, a⟩)).mpr (zm _ o))) u o
    exact (b z).symm.trans (congrArg σ ((t.2 z).2 m w a))
  exact .of_algEquiv (h := this) (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom N T.KK Ω)).symm
omit G t in
theorem aux_statement_of_surface_group_layers (sq : CenterlessWithSurfaceGroupLayers) : FT := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn G v' S ⟨na, vc, D', x, dx, gd⟩ hS
  classical
  have := G.1.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  obtain ⟨T, ε, f, t⟩ := exists_branchedGaloisCover_of_genus G gn
  obtain ⟨D, hD⟩ := exists_derivation_restrict_of_stable ε D' fun a => (t.2 _).1 fun s o => by rw [← derivation_comm_algEquiv D' (fun a m => (gd.1.2.2.2.2 a m).1), (t.2 _).2 ⟨a, rfl⟩ s o]
  have e := map_fx_top_eq G t
  obtain ⟨x, -, rfl⟩ := e.ge gd.1.1.1
  obtain ⟨N, md, n⟩ := exists_form_adjoin_eq_fx_top G t (S := insert (ε x) S) (le_antisymm (adjoin_le_iff.2 fun z m => (Finset.mem_insert.1 m).elim (fun o => o ▸ gd.1.1.1) fun o => hS.le (subset_adjoin _ _ o))
    (hS.ge.trans (adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.subset_insert _ _)))))
  have hv : ∀ a, v' (ε a) = v'.comp ε.toRingHom.injective a := fun _ => rfl
  generalize v'.comp ε.toRingHom.injective = v at hv
  obtain ⟨y, m, o⟩ := n (Finset.mem_insert_self _ _)
  exact ⟨⟨P, g, T, v, D, x, p2, f, sq p g Ω P M h p2 gn G, fun a b => by rw [← hv, ← hv, ← hv, map_add]; exact na _ _, fun c => by rw [← hv, ε.commutes, vc],
    ε.injective ((hD x).trans (dx.trans (map_one ε).symm)), Gd_of_Gd_map hv hD na (e.symm ▸ gd)⟩, .refl P, ε, N, rfl, ⟨ε.injective o ▸ m, md⟩, fun z m => n (Finset.mem_insert_of_mem m),
    fun a => ⟨hv a, fun u => t.1 u a⟩, (proPKernel_top_eq_map_maxProPUnramifiedKernel G).trans (Subgroup.map_id _).symm, exists_ringAut_extending_along_embedding G t⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
