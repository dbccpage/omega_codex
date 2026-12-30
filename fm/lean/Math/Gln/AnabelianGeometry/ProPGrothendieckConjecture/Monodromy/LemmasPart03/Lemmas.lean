import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part33

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E.B
open Filter Topology Function Module Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
attribute [local instance] normal_sInf_pcS
variable {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)}
omit [Pf P] in
theorem proPQuotient_tr {K' Q E' : Type} [Field K'] [Algebra K' κ] [Group Q] [TopologicalSpace Q] [Group E'] [TopologicalSpace E'] [Pf E'] {j' : Q →* E'} {π' : E' →* (κ ≃ₐ[K'] κ)} (R : OpenSubgroup E) (m : R →* E') (mc : Continuous m) (ms : Surjective m)
    (hπ : ∀ e y, π' (m e) y = π e y) (s : ∀ O' : OpenSubgroup Q, ∃ (O : OpenSubgroup P) (s : O → O') (Φ : additiveMapsSubmodule p (∅ : Set O') ≃ₗ[ℂ_[p]] additiveMapsSubmodule p (∅ : Set O)), Surjective s ∧ (∀ l x, (Φ l).1 x = l.1 (s x)) ∧
      ∀ (e : R) (x y : O), j y = e * j x * e.1⁻¹ → j' (s y) = m e * j' (s x) * (m e)⁻¹) (h : LayerTraceIsCurveCoefficient p j π) : LayerTraceIsCurveCoefficient p j' π' := fun O' => by
  obtain ⟨O, s, Φ, ss, hΦ, k⟩ := s O'
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, a, ρ, B, cf, of, m1, m2⟩ := h O
  have : Pf R := CuspidalExtension.profinite_openSubgroup R
  refine ⟨R.toSubgroup.comap f, F, _, _, SO.V.profinite_of_isClosed₃ (R.isClosed.preimage cf), _, _, ‹_›, m.comp (f.subgroupComap _), r, C, σ.comp (Subgroup.subtype _), (a ·), (ρ ·), B, mc.comp ((cf.comp continuous_subtype_val).subtype_mk _), ?_,
    fun i => ⟨(m1 i).1, fun z m => ⟨((m1 i).2 z m).1.preimage continuous_subtype_val, fun e e' => ((m1 i).2 z m).2 e e'⟩⟩, fun e => ⟨(funext (hπ _)).symm ▸ (m2 e).1, ss.forall.2 fun x => ((m2 e).2.1 x).elim fun y w => ⟨_, k ⟨_, e.2⟩ x y w⟩, fun H η ⟨u, v⟩ => ?_⟩⟩
  · convert isOpenMap_of_isOpen_range₄ mc (by simp [ms.range_eq]) _ (of.preimage (continuous_subtype_val (p := (· ∈ R)))) using 1
    exact Set.ext fun e => ⟨fun ⟨d, w⟩ => ⟨⟨_, d.2⟩, ⟨d, rfl⟩, w⟩, fun ⟨e, ⟨d, w⟩, q⟩ => ⟨⟨d, show f d ∈ R from w ▸ e.2⟩, (congrArg m (Subtype.ext w)).trans q⟩⟩
  obtain rfl : H = additiveMapsSubmodule p ∅ := SetLike.coe_injective u
  exact (LinearMap.trace_conj' η Φ).symm.trans ((m2 e).2.2 _ _ ⟨rfl, Φ.surjective.forall.2 fun l x y w => by simpa [LinearEquiv.conj_apply, hΦ] using v l _ _ (k ⟨_, e.2⟩ x y w)⟩)
variable [NumberField K] [IsAlgClosure K κ] (x : IsGaloisExtensionByGroup j π)
include x
theorem exists_layer_over_open_part {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (i : Q →* P) (ic : Continuous i) (ii : Injective i) (R : OpenSubgroup E) (hR : ∀ q, j q ∈ R ↔ q ∈ i.range) :
    ∃ (k : IntermediateField K κ) (_ : NumberField k) (_ : IsAlgClosure k κ) (_ : Pf R) (j' : Q →* R) (φ : R →* κ ≃ₐ[k] κ), IsGaloisExtensionByGroup j' φ ∧ (∀ y, (j' y).1 = j (i y)) ∧ (∀ e y, φ e y = π e y) ∧ (LayerTraceIsCurveCoefficient p j π → LayerTraceIsCurveCoefficient p j' φ) := by
  have : Pf R := CuspidalExtension.profinite_openSubgroup R
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  obtain ⟨k, φ, fd, cφ, sφ, aφ⟩ := sq_gal (π.comp (SubgroupClass.subtype R)) (x.2.2.1.comp continuous_subtype_val) (m_op x (by convert R.isOpen using 1; exact Subtype.range_val))
  let j' : Q →* R := (j.comp i).codRestrict R fun q => (hR _).2 ⟨q, rfl⟩
  have o := isOpenMap_of_isOpen_range₄ ic (by convert R.isOpen.preimage x.1 using 1; exact Set.ext fun q => (hR q).symm)
  refine ⟨k, .of_module_finite K k, ⟨IsAlgClosure.isAlgClosed K, this.tower_top k⟩, ‹_›, j', φ, ⟨(x.1.comp ic).subtype_mk _, fun u v o => ii (x.2.1 (congrArg Subtype.val o)), cφ, sφ, Subgroup.ext fun e => (show φ e = 1 ↔ π e = 1 by simp only [AlgEquiv.ext_iff, aφ]; rfl).trans
    ((Subgroup.ext_iff.1 x.2.2.2.2 e.1).trans ⟨fun ⟨q, w⟩ => ((hR q).1 (w ▸ e.2)).imp fun _ v => Subtype.ext ((congrArg j v).trans w), fun ⟨q, w⟩ => ⟨_, congrArg Subtype.val w⟩⟩)⟩, fun _ => rfl, aφ, proPQuotient_tr R (.id _) continuous_id surjective_id aφ fun O' => ?_⟩
  let O : OpenSubgroup P := ⟨O'.toSubgroup.map i, o _ O'.isOpen⟩
  let s : O ≃* O' := (O'.toSubgroup.equivMapOfInjective i ii).symm
  have e (y : O) : i (s y) = y := congrArg Subtype.val (s.symm_apply_apply y)
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨Φ, h⟩ : ∃ Φ : additiveMapsSubmodule p (∅ : Set O') ≃ₗ[ℂ_[p]] additiveMapsSubmodule p (∅ : Set O), ∀ l x, (Φ l).1 x = l.1 (s x) := lq_bij (G := O) (G' := O') s.toMonoidHom (((ic.isClosedEmbedding ii).isInducing.comp .subtypeVal).continuous_iff.2 (continuous_subtype_val.congr fun y => (e y).symm)) s.surjective (S := ∅) (S' := ∅) nofun nofun
    (fun _ a y w => by rw [s.map_eq_one_iff.1 w]; exact lq_one a) rfl rfl
  exact ⟨O, s, Φ, s.surjective, h, fun r u v w => Subtype.ext (show j (i (s v)) = r * j (i (s u)) * r.1⁻¹ by rwa [e, e])⟩
theorem exists_open_part_cyclotomic (te : LayerRootLemma1) (ep : LayerRootLemma2) (wh : LayerRootLemma3) (ch : SecondHomologyCyclotomicVariant) (p2 : p ≠ 2) {g} {a b : Fin g → P} (g2 : 2 ≤ g) (pre : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P)) (tq : LayerTraceIsCurveCoefficient p j π) : ∃ (R : OpenSubgroup E) (k : IntermediateField K κ) (_ : NumberField k) (_ : IsAlgClosure k κ) (_ : Pf R)
    (j' : P →* R) (φ : R →* κ ≃ₐ[k] κ), IsGaloisExtensionByGroup j' φ ∧ (∀ y, (j' y).1 = j y) ∧ (∀ e y, φ e y = π e y) ∧ LayerTraceIsCurveCoefficient p j' φ ∧ ActsOnSecondHomologyBy₃ (cy p k κ) j' φ a b := by
  have as {R} (h : ForAllLayerActionSettingsVariant R) := h p K κ P E j π p2 x (.inl ⟨g, g2, a, b, pre⟩)
  obtain ⟨μ, hb, ev⟩ := ch p K κ P E j π p2 x (as ep (as te tq)).1 (wh p K κ P E j π p2 x g ⟨g2, a, b, pre⟩ tq) g a b g2 pre
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 ev)
  obtain ⟨k, _, _, _, j', φ, x', hj, aφ, t⟩ := exists_layer_over_open_part (p := p) x (.id P) continuous_id injective_id (U.toOpenSubgroup.comap π x.2.2.1) fun q => iff_of_true (show π (j q) ∈ U from (x.2.2.2.2.ge ⟨q, rfl⟩ : π (j q) = 1) ▸ one_mem _) ⟨q, rfl⟩
  exact ⟨_, k, ‹_›, ‹_›, ‹_›, j', φ, x', hj, aφ, t tq, cyclotomicCharacter.continuous p k κ, fun e c hc l m cl cm => by
    rw [hb.2 e.1 c (fun q => by simpa [hj] using congrArg Subtype.val (hc q)) l m cl cm, show μ (π e) = cy p K κ (π e) from (interior_subset (hU e.2) :), ← cyclotomic_eq_of_algEquiv_apply_eq p k (φ e) (π e) (aφ e)]⟩
theorem exists_secondHomology_character (p2 : p ≠ 2) {g} {a b : Fin g → P} (g2 : 2 ≤ g) (pre : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P)) : ∃ μ, ActsOnSecondHomologyBy₃ μ j π a b ∧ (HasWeightsZeroOne₃ p j π → X.IsTrivialOrChiOnInertia (p := p) μ) := by
  obtain ⟨Q, E', _, _, _, _, _, _, r, φ, jq, πq, up, φc, φs, fj, fp, xq, pro, sf, fac⟩ := exists_proP_quotient_extension₂ (p := p) x g2 pre
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := Q, g := g, a := r ∘ a, b := r ∘ b, odd := p2, pro := pro, sf := sf }
  obtain ⟨k', hk, -⟩ := k_act xq
  obtain ⟨μ, cμ, h2⟩ := exists_multiplier_actsOnSecondHomologyBy Y (jq := jq) (πq := πq) (k' := k') xq hk
  refine ⟨μ, ⟨cμ, fun e c hc l m cl cm => ?_⟩, fun w => placeWeight_hi Y x xq hk up φc φs fj fp w h2⟩
  obtain ⟨l', cl', el⟩ := fac l cl
  obtain ⟨m', cm', em⟩ := fac m cm
  have rc : ∀ x, k' (φ e) (r x) = r (c x) := fun x => xq.2.1 (by rw [← fj, hc, map_mul, map_mul, map_inv, fj, hk])
  have := (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul (r ∘ a) (r ∘ b) (k' (φ e)) _).1 (h2 (φ e)) l' m' cl' cm'
  rw [fp] at this
  simpa only [om, comp_apply, rc, el, em] using this
omit [NumberField K] [IsAlgClosure K κ] in
theorem proP_quotient_surface_extension {g} {a b : Fin g → P} (g2 : 2 ≤ g) (pre : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P)) {μ} (o : ActsOnSecondHomologyBy₃ (p := p) μ j π a b) (tq : LayerTraceIsCurveCoefficient p j π) : ∃ (Q E' : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E')
    (X : CuspidalExtension.Mx μ g 0 Q E') (r : P →* Q) (φ : E →* E'), AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Up p ⊤ (r.comp (Subgroup.subtype ⊤)) ∧ Continuous r ∧ Continuous φ ∧ Surjective φ ∧ (∀ y, φ (j y) = X.j (r y)) ∧ (∀ e, X.π (φ e) = π e) ∧ IsProPSurfaceGroup₃ p Q ∧
      LayerTraceIsCurveCoefficient p X.j.toMonoidHom X.π.toMonoidHom ∧ (IsMotivicExtension p j π → MotivesOverCompactGroup p X.j.toMonoidHom X.π.toMonoidHom) ∧ ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅, ∃ m ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set (⊤ : OpenSubgroup Q)), ∀ y, l y = m ⟨r y, trivial⟩ := by
  obtain ⟨Q, E', _, _, _, _, _, _, r, φ, jq, πq, up, φc, φs, fj, fp, x', pr, sf, -⟩ := exists_proP_quotient_extension₂ (p := p) x g2 pre
  have rc : Continuous r := up.1.comp (continuous_id.subtype_mk fun _ => trivial)
  have rs : Surjective r := fun y => (up.2.1 y).elim fun u w => ⟨u, w⟩
  have rk : ∀ y, r y = 1 ↔ y ∈ sInf (pcS p P) := fun y => (up.2.2 ⟨y, trivial⟩).trans ((proP_quotient_universal.2.2 ⟨y, trivial⟩).symm.trans (QuotientGroup.eq_one_iff y))
  obtain ⟨κa, k1, -⟩ := k_act x
  let S : CuspidalExtension.ProPSurfaceGroup p g 0 Q :=
    { a := r ∘ a
      b := r ∘ b
      c := fun i => i.elim0
      pro := pr
      one := by
        rw [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, mul_one]
        exact sf.2.1
      univ := fun D _ _ hD u v w hr => by
        rw [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, mul_one] at hr
        obtain ⟨t, ⟨t1, t2, t3⟩, tu⟩ := sf.2.2 D hD u v hr
        exact ⟨t, ⟨t1, congrFun t2, congrFun t3, fun i => i.elim0⟩, fun t' h => tu t' ⟨h.1, funext h.2.1, funext h.2.2.1⟩⟩ }
  let X : CuspidalExtension.Mx μ g 0 Q E' :=
    { S := S
      j := ⟨jq, x'.1⟩
      π := ⟨πq, x'.2.2.1⟩
      inj := x'.2.1
      surj := x'.2.2.2.1
      ex := Subgroup.ext_iff.1 x'.2.2.2.2
      mark := fun e' σ hσ => ⟨fun i => i.elim0, fun l m _ _ => by
        obtain ⟨e, rfl⟩ := φs e'
        have hs : ∀ x, σ (r x) = r (κa e x) := fun x => x'.2.1 ((hσ (r x)).trans (by rw [← fj, k1, map_mul, map_mul, map_inv, fj]; rfl))
        have h := o.2 e (κa e) (k1 e) (l.toMonoidHom.comp r) (m.toMonoidHom.comp r) (l.continuous_toFun.comp rc) (m.continuous_toFun.comp rc)
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (fp e ▸ h :)
        show toAdd (l (σ (r (a i)))) * toAdd (m (σ (r (b i)))) - toAdd (l (σ (r (b i)))) * toAdd (m (σ (r (a i)))) = _
        rw [hs, hs]
        rfl⟩ }
  refine ⟨Q, E', _, _, ‹_›, _, _, ‹_›, X, r, φ, up, rc, φc, φs, fj, fp, ⟨pr, g, _, _, sf⟩, proPQuotient_tr ⊤ (φ.comp (SubgroupClass.subtype _)) (φc.comp continuous_subtype_val) (φs.forall.2 fun e => ⟨⟨e, trivial⟩, rfl⟩) (fun e => DFunLike.congr_fun (fp e))
    (fun O => (m_bij rc rs rk O).elim fun Φ h => ⟨_, fun y => ⟨r y, y.2⟩, Φ, fun y => (rs y).elim fun u w => ⟨⟨u, show r u ∈ O from w ▸ y.2⟩, Subtype.ext w⟩, h, fun e u v w => show jq (r v) = φ e * jq (r u) * (φ e)⁻¹ by simpa [fj] using congrArg φ w⟩) tq, motivic_proP_quotient_of_isMotivicExtension rc rs rk φc φs fj fp x x' pr, fun l u => ?_⟩
  obtain ⟨Φ, h⟩ := m_bij rc rs rk ⊤
  obtain ⟨m, e⟩ := Φ.surjective ⟨fun y => l y, u.1.comp continuous_subtype_val, fun _ _ => u.2.1 .., nofun⟩
  exact ⟨m, m.2, fun y => (congrArg (·.1 ⟨y, trivial⟩) e).symm.trans (h m _)⟩
end ProPGrothendieck.MonodromyTensorLemmas.E.B
