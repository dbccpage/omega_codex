import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Induction.InducedRepresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.FreeActionUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N Module IntermediateField Filter Topology Function
open MulAut (conjNormal)
variable {p : ℕ} [hp : Fact p.Prime]
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
theorem apply_eq_of_quotient_mk_eq {G R : Type} [Group G] {N : Subgroup G} [n : N.Normal] {F : G → R} (h : ∀ m ∈ N, ∀ x, F (m * x) = F x) {x y : G} (e : (x : G ⧸ N) = y) : F x = F y := by
  rw [← h _ (n.mem_comm (QuotientGroup.eq.1 e)) x, inv_mul_cancel_right]
theorem finsum_quotient_out_eq_finsum_finsum {G B R : Type} [Group G] [Group B] [AddCommMonoid R] (j : B →* G) {A N : Subgroup G} [A.Normal] [n : N.Normal] (hA : ∀ x, x ∈ A ↔ ∃ b, j b = x) (le : N ≤ A) [Finite (G ⧸ N)] [Finite (G ⧸ A)]
    [Finite (B ⧸ N.comap j)] {F : G → R} (h : ∀ m ∈ N, ∀ x, F (m * x) = F x) : ∑ᶠ x : G ⧸ N, F x.out = ∑ᶠ g : G ⧸ A, ∑ᶠ y : B ⧸ N.comap j, F (j y.out * g.out) := by
  have := Fintype.ofFinite (G ⧸ N)
  have := Fintype.ofFinite (G ⧸ A)
  have := Fintype.ofFinite (B ⧸ N.comap j)
  have a : ∀ b (g : G ⧸ A), ((j b * g.out : G) : G ⧸ A) = g := fun b g => by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 ((hA _).2 ⟨b, rfl⟩), one_mul, QuotientGroup.out_eq']
  simp only [finsum_eq_sum_of_fintype, ← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun z : (G ⧸ A) × (B ⧸ N.comap j) => ((j z.2.out * z.1.out : G) : G ⧸ N)) ⟨?_, QuotientGroup.mk_surjective.forall.2 fun x => ?_⟩ _ _ fun z => apply_eq_of_quotient_mk_eq h (QuotientGroup.out_eq' _).symm).symm
  · rintro ⟨g, y⟩ ⟨g', y'⟩ e
    obtain rfl : g = g' := (a _ g).symm.trans ((QuotientGroup.eq.2 (le (QuotientGroup.eq.1 e))).trans (a _ g'))
    exact Prod.ext rfl ((QuotientGroup.out_eq' y).symm.trans ((QuotientGroup.eq.2 (show j _ ∈ N by rw [map_mul, map_inv]; exact QuotientGroup.eq.1 (mul_right_cancel (b := (g.out : G ⧸ N)) e))).trans (QuotientGroup.out_eq' y')))
  obtain ⟨b, e⟩ := (hA _).1 (Subgroup.Normal.mem_comm ‹_› (QuotientGroup.eq.1 (x : G ⧸ A).out_eq'))
  refine ⟨(x, b), (congrArg (· * ((x : G ⧸ A).out : G ⧸ N)) (QuotientGroup.eq.2 (show (j _)⁻¹ * j b ∈ N by rw [← map_inv, ← map_mul]; exact QuotientGroup.eq.1 (b : B ⧸ N.comap j).out_eq'))).trans ?_⟩
  rw [← QuotientGroup.mk_mul, e, inv_mul_cancel_right]
theorem exists_extension_of_conj_invariant_padic_hom {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group B] [TopologicalSpace B] {j : B →* G} (o : IsOpenEmbedding j) [j.range.FiniteIndex] (l : B →* Multiplicative ℂ_[p]) (c : Continuous l)
    (h : ∀ g u v, j v = g⁻¹ * j u * g → l v = l u) : ∃ m ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set G), ∀ u, m (j u) = (l u).toAdd := by
  classical
  let φ := l.comp (MonoidHom.ofInjective o.injective).symm.toMonoidHom
  have e : ∀ u, φ.transfer (j u) = l u ^ j.range.index := fun u => by
    have := Fintype.ofFinite (Quotient (MulAction.orbitRel (Subgroup.zpowers (j u)) (G ⧸ j.range)))
    rw [φ.transfer_eq_prod_quotient_orbitRel_zpowers_quot, j.range.index_eq_sum_minimalPeriod (j u), ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun q _ => (h q.out.out _ _ ((MonoidHom.apply_ofInjective_symm o.injective _).trans (by rw [map_pow]))).trans (map_pow l u _)
  have k : Continuous φ.transfer := continuous_of_continuousAt_one _ (map_one j ▸ o.continuousAt_iff.1 ((c.pow _).congr fun u => (e u).symm).continuousAt)
  exact ⟨fun g => (j.range.index : ℂ_[p])⁻¹ * (φ.transfer g).toAdd, ⟨(continuous_toAdd.comp k).const_mul _, fun x y => by simp only [map_mul, toAdd_mul, mul_add], fun _ o => o.elim⟩, fun u => by
    simp only [e, toAdd_pow, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℂ_[p]).2 Subgroup.FiniteIndex.index_ne_zero)]⟩
variable {Ω F : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] {C D C' : IntermediateField Ω F}
omit [CharZero Ω] [IsAlgClosed F] in
theorem transport_forms_mul {R : Type} {a b : RingAut F} (h : ∀ z ∈ C, b z ∈ C') {l : Ge D → R} {l' : Ge C → R} {l'' : Ge C' → R} (i : CarriesFunctionTo a l l') (k : CarriesFunctionTo b l' l'') : CarriesFunctionTo ⇑(b * a) l l'' := fun u v e => by
  obtain ⟨w, x⟩ := exists_geometric_conj_ringAut (C := C') (C' := C) b⁻¹ (fun z m => b.apply_symm_apply z ▸ h _ m) v
  have y : ∀ z, v.1 (b z) = b (w.1 z) := fun z => b.symm_apply_eq.1 ((x _).symm.trans (congrArg w.1 (b.symm_apply_apply z)))
  exact (k w v y).trans (i u w fun z => b.injective ((y _).symm.trans (e z)))
omit [IsAlgClosed F] in
theorem curve_fixedField_and_galois_action (cv : Cv C ∅) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (a : E → RingAut F) (a1 : ∀ e z, a e z ∈ C ↔ z ∈ C) (a2 : ∀ z ∈ C, IsOpen {e | a e z = z} ∧ ∀ e e', a (e' * e) z = a e' (a e z))
    (hD : ∀ z, z ∈ D ↔ z ∈ C ∧ ∀ e, a e z = z) : Cv D ∅ ∧ ∀ g : Ge D, ∃ e, ∀ z ∈ C, g.1 z = a e z := by
  have le : D ≤ C := fun z m => ((hD z).1 m).1
  let Φ : E →* RingAut C := .mk' (fun e => .ofBijective (((a e).toRingHom.comp (algebraMap C F)).codRestrict C fun z => (a1 e _).2 z.2) ⟨RingHom.injective _, fun z =>
    ⟨⟨(a e).symm z, (a1 e _).1 (((a e).apply_symm_apply z).symm ▸ z.2)⟩, Subtype.ext ((a e).apply_symm_apply z)⟩⟩) fun e e' => RingEquiv.ext fun z => Subtype.ext ((a2 _ z.2).2 e' e)
  let _ : Algebra D C := (inclusion le).toRingHom.toAlgebra
  have : IsScalarTower D C F := .of_algebraMap_eq fun _ => rfl
  have := charZero_of_injective_algebraMap (algebraMap Ω C).injective
  have hO : ∀ z, IsOpen {e | Φ e z = z} := fun z => by simp only [Subtype.ext_iff]; exact (a2 _ z.2).1
  have hF : ∀ z, (∀ e, Φ e z = z) → z ∈ Set.range (algebraMap D C) := fun z o => ⟨⟨z, (hD _).2 ⟨z.2, fun e => congrArg Subtype.val (o e)⟩⟩, rfl⟩
  have := isGalois_of_isOpen_stabiliser hO hF
  have := cv.2.2.2.1
  have al := Algebra.IsAlgebraic.trans D C F
  have t := (hs_tr C).symm.trans cv.2.1
  refine ⟨⟨?_, (hs_tr D).trans t, eq_bot_of_isAlgClosed_of_isAlgebraic _, al, Set.finite_empty⟩, fun g => (exists_group_element_eq_algEquiv hO hF (fun e m => Subtype.ext (((hD _).1 m.2).2 e)) (g.1.restrictNormal C)).imp fun e o z m =>
    (g.1.restrictNormal_commutes C ⟨z, m⟩).symm.trans (congrArg Subtype.val (o ⟨z, m⟩)).symm⟩
  classical
  obtain ⟨x, n⟩ := (trdeg_ne_zero_iff.1 (((hs_tr D).trans t).trans_ne one_ne_zero)).transcendental
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem t Ω⟮x.1⟯ (mem_adjoin_simple_self _ _) (mt isAlgebraic_iff.2 n)).2
  obtain ⟨s, rfl⟩ := cv.1
  have : FiniteDimensional Ω⟮x.1⟯ (adjoin Ω⟮x.1⟯ (s : Set F)) := finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional Ω⟮x.1⟯ (extendScalars (adjoin_simple_le_iff.2 x.2)) := .of_injective (inclusion (F := adjoin Ω⟮x.1⟯ (s : Set F)) fun y m =>
    (adjoin_le_iff.2 (subset_adjoin Ω⟮x.1⟯ _) : _ ≤ (adjoin Ω⟮x.1⟯ (s : Set F)).restrictScalars Ω) (le m)).toLinearMap (RingHom.injective _)
  obtain ⟨u, e⟩ := essFiniteType_iff.1 (inferInstance : Algebra.EssFiniteType Ω⟮x.1⟯ (extendScalars (adjoin_simple_le_iff.2 x.2)))
  exact ⟨{x.1} ∪ u, by rw [Finset.coe_union, Finset.coe_singleton, ← adjoin_adjoin_left, e]; rfl⟩
set_option maxHeartbeats 600000 in
theorem mul_eq_finsum_conjNormal_of_subgroup (cv : Cv C ∅) (cd : Cv D ∅) (le : D ≤ C) (st : ∀ (g : Ge D), ∀ z ∈ C, g.1 z ∈ C) : ∃ t : CompleteCurveHomSpan p C →ₗ[ℂ_[p]] CompleteCurveHomSpan p D, (∀ l l', CarriesFunctionTo id l.1 l'.1 → t l' = l) ∧ (∀ l, (∀ g : Ge D, CarriesFunctionTo g.1 l.1 l.1) → CarriesFunctionTo id (t l).1 l.1) ∧
    ∀ N : OpenNormalSubgroup (Ge C), ∃ (N' : OpenNormalSubgroup (Ge D)) (ι : N'.toSubgroup → N.toSubgroup) (m : ℕ), m ≠ 0 ∧ (∀ u z, (ι u).1.1 z = u.1.1 z) ∧ ∀ (l : CompleteCurveHomSpan p C) (φ : N.toSubgroup → ℂ_[p]), (∀ n u, φ (n * u * n⁻¹) = φ u) →
      (∀ u : N.toSubgroup, l.1 u = ∑ᶠ s : Ge C ⧸ N.toSubgroup, φ (conjNormal s.out u)) → ∀ u : N'.toSubgroup, m * (t l).1 u = ∑ᶠ x : Ge D ⧸ N'.toSubgroup, φ (ι (conjNormal x.out u)) := by
  have := cv.2.2.2.1
  have := cd.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := C)
  have := compactSpace_geometricGroup₂ (M := D)
  obtain ⟨j, jc, je, jr⟩ := exists_continuous_inclusion_geometricGroup le
  have ji : Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have jo : IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, cv.1.elim fun s e => j.range.isOpen_of_mem_nhds (g := 1) (mem_of_superset (continuous_subtype_val.continuousAt ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨s, fun _ => id⟩))
    fun g o => jr g (e ▸ ringEquiv_fixes_adjoin_of_fixes_generators g.1.toRingEquiv _ (fun c => g.1.commutes (algebraMap Ω D c)) o))⟩
  have : j.range.Normal := ⟨by rintro _ ⟨u, rfl⟩ g; exact jr _ fun x m => (congrArg g.1 ((je u _).trans (u.1.commutes ⟨_, st g⁻¹ x m⟩))).trans (g.1.apply_symm_apply x)⟩
  have := j.range.quotient_finite_of_isOpen jo.isOpen_range
  have := j.range.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (Ge D ⧸ j.range)
  have n0 : (j.range.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  choose c hc using fun g u => Subgroup.Normal.conj_mem ‹j.range.Normal› _ ⟨u, rfl⟩ g
  have mv : ∀ (g : Ge D) u z, (c g u).1 (g.1 z) = g.1 (u.1 z) := fun g u z => by rw [← je, hc, ← je u]; simp
  choose _ τ _ _ _ hτ using fun g : Ge D => in_mv (p := p) cv cv ⟨(g.1.toRingEquiv⁻¹, 1), fun x => g.1.symm.commutes (algebraMap Ω D x)⟩ (st g⁻¹)
  replace hτ : ∀ g l u, (τ g l).1 u = l.1 (c g u) := fun g l u => (in_inv (hτ g l) u _ (mv g u)).symm
  obtain ⟨-, R, -, -, -, hR⟩ := in_mv (p := p) cd cv 1 le
  replace hR : ∀ l u, (R l).1 u = l.1 (j u) := fun l u => hR l _ u fun z => (je u z).symm
  have pw : ∀ {S} {l : Ge D → ℂ_[p]}, l ∈ AbsoluteGenusZero.PadicComplexHoms p S → ∀ g, ∃ u, j u = g ^ j.range.index ∧ (l (j u) = 0 → l g = 0) := fun {S l} o g => (j.range.pow_index_mem g).imp fun u e => ⟨e, fun w => (mul_eq_zero.1 ((nsmul_eq_mul _ _).symm.trans
    ((map_pow (MonoidHom.mk' (fun x => Multiplicative.ofAdd (l x)) o.2.1) g _).symm.trans (e ▸ w)))).resolve_left n0⟩
  have Ri : Injective R := (injective_iff_map_eq_zero R).2 fun l o => Subtype.ext (funext fun g => (pw (mem_hc_of_mem_span l) g).elim fun u w => w.2 ((hR l u).symm.trans (by rw [o]; rfl)))
  let A := ∑ g : Ge D ⧸ j.range, τ g.out
  have hA : ∀ l u, (A l).1 u = ∑ g : Ge D ⧸ j.range, l.1 (c g.out u) := fun l u => by simp only [A, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, hτ]
  have rg : ∀ l, A l ∈ R.range := fun l => by
    obtain ⟨a, b, d⟩ := mem_hc_of_mem_span (A l)
    obtain ⟨m, m1, m2⟩ := exists_extension_of_conj_invariant_padic_hom jo (.mk' (fun x => .ofAdd ((A l).1 x)) b) a fun g u v e => (hA l v).trans (Eq.trans (Fintype.sum_equiv (.mulRight ((g⁻¹ : Ge D) : Ge D ⧸ j.range)) _ _ fun x =>
      (congrArg l.1 (ji (by rw [hc, hc, e]; group))).trans (apply_eq_of_quotient_mk_eq (N := j.range) (F := fun x => l.1 (c x u)) (x := x.out * g⁻¹) (by
        rintro _ ⟨n, rfl⟩ x; exact (congrArg l.1 (ji (by rw [map_mul, map_mul, map_inv, hc, hc]; group))).trans (hc_apply_conj (mem_hc_of_mem_span l) n _)) (by simp))) (hA l u).symm)
    refine ⟨⟨m, Submodule.subset_span ⟨m1.1, m1.2.1, fun x o => eq_zero_of_forall_norm_lt fun ε e => ?_⟩⟩, Subtype.ext (funext fun u => (hR _ u).trans (m2 u))⟩
    obtain ⟨U, u1, u2, u3, u⟩ := exists_open_normal_subgroup_norm_lt m1.1 m1.2.1 e
    refine (u x).1 (Subgroup.mem_sInf.1 o U ⟨u1, u2, u3, fun V v _ s w => (u s).2 ?_⟩)
    obtain ⟨y, y1, y2⟩ := pw m1 s
    have : ∀ k : ℕ, ∀ x ∈ V, V.valuation ((s ^ k).1 x - x) < 1 := fun k => k.rec (by simp) fun k q x o => by
      rw [pow_succ', ← sub_add_sub_cancel _ ((s ^ k).1 x)]
      exact V.valuation.map_add_lt (w _ (sub_add_cancel ((s ^ k).1 x) x ▸ add_mem ((V.valuation_le_one_iff _).1 (q x o).le) o)) (q x o)
    rwa [y2 ((m2 y).trans (d y (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v id y fun x o => by rw [← je, y1]; exact this _ x o))), norm_zero]
  let t := (j.range.index : ℂ_[p])⁻¹ • (LinearEquiv.ofInjective R Ri).symm.toLinearMap ∘ₗ A.codRestrict _ rg
  have ht : ∀ l u, j.range.index * (t l).1 (j u) = ∑ g : Ge D ⧸ j.range, l.1 (c g.out u) := fun l u => (mul_inv_cancel_left₀ n0 _).trans ((hR _ u).symm.trans
    ((congrArg (fun x : CompleteCurveHomSpan p C => x.1 u) (LinearEquiv.ofInjective_symm_apply R (h := Ri) _)).trans (hA l u)))
  clear_value t
  have t2 : ∀ l : CompleteCurveHomSpan p C, (∀ g u, l.1 (c g u) = l.1 u) → ∀ u, (t l).1 (j u) = l.1 u := fun l o u => mul_left_cancel₀ n0 ((ht l u).trans (by simp [o, Subgroup.index_eq_card]))
  refine ⟨t, fun l l' o => ?_, fun l o u v e => ?_, fun N => ?_⟩
  · replace o : ∀ u, l'.1 u = l.1 (j u) := fun u => o _ u fun z => (je u z).symm
    exact Ri (Subtype.ext (funext fun u => by rw [hR, hR, t2 l' (fun g u => by rw [o, o, hc, hc_apply_conj (mem_hc_of_mem_span l)]), o]))
  · rw [show u = j v from Subtype.ext (AlgEquiv.ext fun z => (e z).symm.trans (je v z).symm), t2 l fun g u => o g u _ (mv g u)]
  obtain ⟨N', n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (jo.isOpenMap _ N.isOpen) ⟨1, N.one_mem, map_one j⟩
  choose ι hι using fun u : N'.toSubgroup => show ∃ v : N.toSubgroup, j v = u from (n u.2).elim fun v o => ⟨⟨v, o.1⟩, o.2⟩
  have := N'.toSubgroup.quotient_finite_of_isOpen N'.isOpen
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := (N'.toSubgroup.comap j).quotient_finite_of_isOpen (N'.isOpen.preimage jc)
  have := (N'.toSubgroup.comap j).finiteIndex_of_finite_quotient
  have : Finite (N.toSubgroup ⧸ (N'.toSubgroup.comap j).comap N.toSubgroup.subtype) := Subgroup.finite_quotient_of_finiteIndex (H := (N'.toSubgroup.comap j).subgroupOf _)
  have := Fintype.ofFinite (N.toSubgroup ⧸ (N'.toSubgroup.comap j).comap N.toSubgroup.subtype)
  have := Fintype.ofFinite (Ge C ⧸ N.toSubgroup)
  refine ⟨N', ι, Fintype.card (N.toSubgroup ⧸ (N'.toSubgroup.comap j).comap N.toSubgroup.subtype) * j.range.index, mul_ne_zero Fintype.card_ne_zero (Nat.cast_ne_zero.1 n0), fun u z => by rw [← je, hι], fun l φ a b u => ?_⟩
  have f1 : ∀ s x, ι (conjNormal (j s * x) u) = conjNormal s (ι (conjNormal x u)) := fun s x => Subtype.ext (ji (by simp [hι, mul_assoc]))
  have f2 : ∀ s ∈ N.toSubgroup, ∀ x, φ (ι (conjNormal (j s * x) u)) = φ (ι (conjNormal x u)) := fun s o x => (congrArg φ (f1 s x)).trans (a ⟨s, o⟩ _)
  have f3 : N'.toSubgroup.comap j ≤ N.toSubgroup := fun s o => ji (hι ⟨_, o⟩) ▸ (ι ⟨_, o⟩).2
  rw [finsum_quotient_out_eq_finsum_finsum j (A := j.range) (fun _ => .rfl) (fun x o => ⟨_, hι ⟨x, o⟩⟩) (F := fun x => φ (ι (conjNormal x u))) (fun m o x => hι ⟨m, o⟩ ▸ f2 _ (ι ⟨m, o⟩).2 x :), Nat.cast_mul, mul_assoc, ← hι u, ht, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [finsum_quotient_out_eq_finsum_finsum N.toSubgroup.subtype (A := N.toSubgroup) (by simp) f3 (F := fun s => φ (ι (conjNormal (j s * g.out) u))) fun m o x => by rw [map_mul j, mul_assoc, f2 m (f3 o)],
    show c g.out (ι u) = ι (conjNormal g.out u) from ji (by simp [hc, hι]), b, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun y _ => show _ = φ (conjNormal s.out (ι (conjNormal g.out u))) by rw [map_mul j, mul_assoc, ← f1]; exact f2 _ y.out.2 _, Finset.sum_const, nsmul_eq_mul]; rfl
end ProPGrothendieck.MotivicMarkedExtensions
