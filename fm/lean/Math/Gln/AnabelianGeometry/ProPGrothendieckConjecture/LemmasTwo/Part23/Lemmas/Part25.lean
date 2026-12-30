import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions.W
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
theorem motivicOverCompactGroup_of_motivicLayers {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {X : CuspidalExtension.Mx (cy p K Ω) g n P E} (h : HasMotivicLayers₂ X) : Mw X := fun O ψ Γ H η a b c d e f => by
  have := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  refine ⟨Γ, _, _, inferInstance, isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_), .id _, continuous_id, surjective_id, h O ψ Γ H η a b c d e f⟩
  rw [show (Γ : Set E) = ⋂ x : O, (fun e => e * X.j x * e⁻¹) ⁻¹' ((fun y : O => X.j y) '' {y | ψ y = ψ x}) from Set.ext fun e => (b e).trans (by rw [Set.mem_iInter]; exact forall_congr' fun _ => exists_congr fun _ => and_comm)]
  exact isClosed_iInter fun x => (((a.isClosed_fiber _).isCompact.image (X.j.continuous.comp continuous_subtype_val)).isClosed).preimage (by fun_prop)
theorem irreducibleMotivesGiveCurve_of_proTwoSections (di : CurveAtEachPlace.CurveOrPreservedClass) (cn : ThirdMarkedMotiveStatement) (g1 : G1) (gc : CurveAtEachPlace.GraphOfClosedGroup) (ne : IrreducibleMotivesCurve.SecondReductionStatement₃) : IrreducibleMotivesCurve.IrreducibleMotivesGiveCurve := by
  rintro p _ g (_ | n) K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hg H nx ι wi
  swap
  · refine (di p g n K Ω P E X p2 (by omega) ι wi).resolve_right fun ⟨z, z1, z2⟩ => ?_
    obtain ⟨Y, _, k, E', _, _, _, X', fd, e1, e2, a, b, c, y, y1, ke⟩ := cn p g n K Ω P E X p2 (by omega) (motivicOverCompactGroup_of_motivicLayers H) nx ι wi z z1 z2
    have : NumberField k := .of_module_finite K k
    have : IsAlgClosure k Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
    obtain ⟨m, G, α, m0, gd, rg, hα, lc⟩ := gc p Y k Ω E' X' ι e1 e2 c y y1 ke
    exact ne p Y m G m0 gd rg k Ω E' X' ι α e1 e2 hα lc a b
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := P, g := g, a := X.S.a, b := X.S.b, odd := p2, pro := X.S.pro, sf := ⟨by omega, by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using X.S.one, fun D _ _ d u v e => by
    simpa [funext_iff] using X.S.univ D d u v 1 (by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using e)⟩ }
  have ik : CuspGroups₄ X.S = {{1}} := by simp [CuspGroups₄]
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := ι.charZero
  have ex : X.π.toMonoidHom.ker = X.j.toMonoidHom.range := Subgroup.ext X.ex
  have : X.j.toMonoidHom.range.Normal := ex ▸ inferInstance
  obtain ⟨κ, k⟩ : ∃ κ : E →* MulAut P, ∀ e q, X.j (κ e q) = e * X.j q * e⁻¹ :=
    ⟨(MulAut.congr (MonoidHom.ofInjective (f := X.j.toMonoidHom) X.inj).symm).toMonoidHom.comp (MulAut.conjNormal (H := X.j.toMonoidHom.range)), fun e q => MonoidHom.apply_ofInjective_symm (f := X.j.toMonoidHom) X.inj _⟩
  let N := pairsOverEmbedding X.π.toMonoidHom ι
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι X.π.continuous).isCompact
  have : Pf N := {}
  let j : P →* N := ((MonoidHom.inl _ _).comp X.j.toMonoidHom).codRestrict _ fun q y => congrArg (fun s : Ω ≃ₐ[K] Ω => ι (s y)) ((X.ex _).2 ⟨q, rfl⟩)
  let κ' : N →* MulAut P := κ.comp ((MonoidHom.fst _ _).comp N.subtype)
  let r : N →* padicAbsGaloisGroup p := (MonoidHom.snd _ _).comp N.subtype
  have kr : ∀ z, r z = 1 → z ∈ j.range := fun z o => ((X.ex z.1.1).1 (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun o _)))).imp fun q e => Subtype.ext (Prod.ext e (Eq.symm o))
  have ax : IsFiniteIndexLocalAction j κ' r := ⟨p2, fun U o _ => X.S.pro ⟨U, o⟩, (X.j.continuous.prodMk continuous_const).subtype_mk _, fun a b e => X.inj (congrArg (·.1.1) e), continuous_snd.comp continuous_subtype_val,
    by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact isOpen_snd_image_pairsOverEmbedding ι X.surj, rfl, fun e q => Subtype.ext (Prod.ext (k e.1.1 q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)), .of_forall kr, fun e o => ⟨0, by simpa using kr e o⟩⟩
  obtain ⟨κ₀, k₀, w₀⟩ := id wi
  obtain rfl : κ₀ = fun e => ⇑(κ e) := funext₂ fun e q => X.inj ((k₀ e q).trans (k e q).symm)
  obtain ⟨-, U, L, fd, F, _, _, _, M, C, θ, h, mc, cm⟩ | ⟨m, G, -, gd, -, nb, -⟩ := g1 p Y N j κ' r ax (fun O l u => Submodule.span_mono (by
    rintro ψ ⟨a, b, m, d, e⟩
    exact ⟨a, b, m, d, (continuous_subtype_val.continuousAt.eventually e).mono fun z w _ => w z.2⟩) (w₀ O l u)) (.of_forall fun e => (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 fun l m a b => by
    rw [← show cy p K Ω (X.π e.1.1) = padicCyclotomicChar (r e) from (CurvesBelowTowersStatements.chi_eq p ι (MulSemiringAction.toRingAut _ Ω (X.π e.1.1)) e.1.2.toRingEquiv fun y => e.2 y).symm]
    exact (X.mark e.1.1 _ (k _)).2 ⟨l, a⟩ ⟨m, b⟩ (·.elim0) (·.elim0))
  · have : j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, ax.2.2.2.2.2.2.2.1 e q⟩⟩
    have o : IsOpen ((j.range ⊔ U.toSubgroup : Subgroup N) : Set N) := Subgroup.isOpen_mono le_sup_right U.isOpen
    have cr : Continuous r.rangeRestrict := ax.2.2.2.2.1.subtype_mk _
    refine ⟨(j.range ⊔ U.toSubgroup).map N.subtype, κ.comp ((MonoidHom.fst _ _).comp (Subgroup.subtype _)), (isClosed_pairsOverEmbedding ι X.π.continuous).isClosedMap_subtype_val _ (Subgroup.isClosed_of_isOpen _ o), Subgroup.map_subtype_le _, ?_,
      fun z => ⟨fun ⟨⟨y, _, a⟩, b⟩ => (kr y (a ▸ b :)).imp fun q e => a ▸ (congrArg Subtype.val e).symm, by rintro ⟨d, rfl⟩; exact ⟨⟨j d, Subgroup.mem_sup_left ⟨d, rfl⟩, rfl⟩, rfl⟩⟩, fun z d => k _ _, L, fd, F, _, _, ‹_›, M, C, θ, h, ik ▸ mc, ?_⟩
    · have := ax.2.2.2.2.2.1.isOpenMap_subtype_val _ ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (cr.isClosedMap.isQuotientMap cr r.rangeRestrict_surjective)).isOpenMap _ o)
      rw [Set.image_image] at this
      rwa [Subgroup.coe_map, Set.image_image]
    rintro s σ _ t ⟨⟨_, z, a, rfl⟩, -, b, rfl⟩
    obtain ⟨_, ⟨d, rfl⟩, e, a', rfl⟩ := Subgroup.mem_sup_of_normal_left.1 a
    obtain ⟨q, w⟩ := cm s σ _ t ⟨e, a', b.trans (congrArg _ (one_mul _)), rfl⟩
    exact ⟨q * d⁻¹, fun u v x => (w u v x).trans (X.inj (show X.j (q * κ e.1.1 (h u) * q⁻¹) = X.j (q * d⁻¹ * κ (X.j d * e.1.1) (h u) * (q * d⁻¹)⁻¹) by rw [map_mul X.j, map_mul X.j, map_mul X.j, map_mul X.j, k, k]; simp [mul_assoc]))⟩
  have mx := (gd.2.1.1 0).1
  have cκ := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding ax.2.2.1 ax.2.2.2.1 ax.2.2.2.2.2.2.2.1
  have ev : ∀ b, ∀ᶠ e in 𝓝 (1 : N), (∃ q, q⁻¹ * κ' e (G.c 0) * q ∈ Cyc (G.y b)) → ∃ q, κ' e (G.c 0) ∈ Cyc (q * G.c 0 * q⁻¹) := fun b => by
    by_cases h : ∃ q, q⁻¹ * G.c 0 * q ∈ Cyc (G.y b)
    · obtain ⟨t, h⟩ := h
      have := mx.2 _ (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (SO.M.mem_cyc_conj_iff₅.2 h)) (Subgroup.isClosed_topologicalClosure _))
      exact .of_forall fun e ⟨q, w⟩ => ⟨q * t⁻¹, SO.M.mem_cyc_conj_iff₅.2 (this (SO.M.mem_cyc_conj_iff₅.2 (by simpa [mul_assoc] using w)))⟩
    · exact mem_of_superset (((SO.M.mk_cl (G.y b) (O := ⊤) isClosed_univ 1).preimage (cκ.comp (.prodMk_left (G.c 0)))).isOpen_compl.mem_nhds fun ⟨q, _, a⟩ => h ⟨q, by simpa using a⟩) fun e o ⟨q, w⟩ => (o ⟨q, trivial, by simpa using w⟩).elim
  have ke := (eventually_all.2 ev).mono fun e w => let ⟨_, _, _, _, b⟩ := nb e; let ⟨_, _, o⟩ := b (.inl (0, true)); w _ ⟨_, AbsoluteGrothendieck.MarkedGraphOfGroups.power_mem_aux o⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at ke
  obtain ⟨m', G', α, m0, gd', rg, hα, lc⟩ := gc p Y K Ω E X ι rfl rfl wi _ mx.1 (ke.mono fun z w o => (w ⟨z, o⟩ rfl).imp fun q a => ⟨_, a, k _ _⟩)
  exact (ne p Y m' G' m0 gd' rg K Ω E X ι α rfl rfl hα lc (motivicOverCompactGroup_of_motivicLayers H) nx).elim
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
