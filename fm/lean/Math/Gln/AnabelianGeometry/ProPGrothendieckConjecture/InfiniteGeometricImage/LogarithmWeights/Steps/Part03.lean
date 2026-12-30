import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InnerModuloSubgroup

noncomputable section
namespace ProPGrothendieck.SO.P
open ProPGrothendieck.SO.C ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem cg_nz {G : Type} [Group G] {X : Subgroup G} {s : G} (R : G → Prop) (a : R s) (b : R s⁻¹) (h : ∀ σ, R σ → X ≤ X.comap (conj σ).toMonoidHom) : s ∈ Subgroup.normalizer (X : Set G) :=
  fun n => ⟨fun m => h s a m, fun m => by simpa [mul_assoc] using h _ b m⟩
theorem conj_mem_closure_of_forall_conj_mem {G : Type} [Group G] {T : Set G} {σ k : G} (m : k ∈ Subgroup.closure T) (h : ∀ k ∈ T, σ * k * σ⁻¹ ∈ T) : σ * k * σ⁻¹ ∈ Subgroup.closure T :=
  (Subgroup.closure_le ((Subgroup.closure T).comap (conj σ).toMonoidHom)).2 (fun k o => Subgroup.subset_closure (h k o)) m
theorem automorphism_condition_top_iff {k : MulAut Y.Q} : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k ↔ IsFrattiniTrivial p k := by
  classical
  obtain ⟨h, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y (U := ⊤) isOpen_univ
  have zc : ∀ m : Y.Q → ℂ_[p], ProPGrothendieck.PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m ↔ IsZeroExtendedHom ⊤ m := fun m => ⟨fun o => ⟨continuousOn_univ.1 o.2.1, by simp, fun a u b v => by simpa using (o.2.2.2 a u b v).2⟩,
    fun o => ⟨continuousOn_const, o.1.continuousOn, rfl, fun a u b v => by simpa using o.2.2 a u b v⟩⟩
  have ad : ∀ i a b, l i (a * b) = l i a + l i b := fun i a b => (B.1 i).1.2.2 a trivial b trivial
  have dg : ∀ i j, l i (x j) = _ := fun i => (B.1 i).2.2
  refine and_congr_right fun c => ⟨fun o f u => funext fun y => ?_, fun o => ⟨by simp, fun u _ => ?_⟩⟩
  · have e : ∀ y, f y = ∑ i, PadicInt.toZMod (l i y) * f (x i) := fun y => mem_closed_subgroup_of_generators_mem₃ isOpen_univ sf ((MonoidHom.mk' (fun y : (⊤ : Subgroup Y.Q) => Multiplicative.ofAdd (f y.1)) fun a b => u.2.2 _ a.2 _ b.2).eqLocus (.mk' (fun y => .ofAdd (∑ i, PadicInt.toZMod (l i y) * f (x i))) fun a b =>
      congrArg Multiplicative.ofAdd (by simp only [Subgroup.coe_mul, ad, map_add, add_mul, Finset.sum_add_distrib]; rfl))) (isClosed_eq (f := fun y : (⊤ : Subgroup Y.Q) => f y) (g := fun y => ∑ i, PadicInt.toZMod (l i y.1) * f (x i))
      (u.1.comp continuous_subtype_val) (continuous_finsetSum _ fun i _ => (continuous_padicInt_toZMod₄.comp ((B.1 i).1.1.comp continuous_subtype_val)).mul continuous_const)) (fun j => congrArg Multiplicative.ofAdd (by simp [dg, apply_ite])) ⟨y, trivial⟩
    obtain ⟨v, -, w⟩ := o.2 y trivial
    rw [Function.comp, e, e y]
    exact Finset.sum_congr rfl fun i _ => by rw [show l i (k y) = l i y + p * l i v from zC_injective (by simpa using w _ ((zc _).2 (isForm_padicComplex_comp (B.1 i).1)))]; simp
  choose d hd using fun i => Ideal.mem_span_singleton.1 ((PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p).le ((map_sub _ (l i (k u)) (l i u)).trans (sub_eq_zero.2
    (congrFun (o (PadicInt.toZMod ∘ l i) ⟨continuous_padicInt_toZMod₄.comp (B.1 i).1.1, by simp, by simp [ad]⟩) u))))
  let φ : Y.Q →* Multiplicative (_ → ℤ_[p]) := .mk' (fun y => .ofAdd fun i => l i y) fun a b => funext fun i => ad i a b
  obtain ⟨v, w⟩ : d ∈ φ.range.toAddSubgroup' := (isCompact_range (f := fun y i => l i y) (continuous_pi fun i => (B.1 i).1.1)).isClosed.closure_subset_iff.2 (by
    rintro _ ⟨n, rfl⟩
    rw [← Finset.univ_sum_single (Pi.map _ n)]
    exact φ.range.toAddSubgroup'.sum_mem fun i _ => ⟨x i ^ n i, (map_pow φ _ _).trans (funext fun j => show n i • l j (x i) = Pi.single (M := fun _ => ℤ_[p]) i (n i : ℤ_[p]) j by rw [dg]; split_ifs with e <;> simp [e])⟩) (DenseRange.piMap (fun _ => PadicInt.denseRange_natCast) d)
  refine ⟨v, trivial, fun m o => ?_⟩
  rw [B.2 m ((zc m).1 o), B.2 m ((zc m).1 o) u, B.2 m ((zc m).1 o) v, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_iff_eq_add'.1 (hd i), show l i v = d i from congrFun w i]; simp; ring
theorem cg_cl {k : MulAut Y.Q} : k ∈ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k} ↔ IsFrattiniTrivial p k := ⟨fun m => Subgroup.closure_induction (fun _ => automorphism_condition_top_iff.1) ⟨continuous_id, fun _ _ => rfl⟩
  (fun a b _ _ u v => ⟨u.1.comp v.1, fun f o => (congrArg (· ∘ b) (u.2 f o)).trans (v.2 f o)⟩) (fun a _ u => ⟨continuous_inv_mulAut_of_t2 u.1, fun f o => funext fun y => by simpa using (congrFun (u.2 f o) (a⁻¹ y)).symm⟩) m, fun m => Subgroup.subset_closure (automorphism_condition_top_iff.2 m)⟩
theorem cg_holds : CompactAutomorphismGroups := by
  intro p hp Y
  have he := endomorphismsEquicontinuous_of_proP (proP_surfaceGroup Y) Y.sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have jt : Continuous fun z : (meM Y.Q)ˣ × Y.Q => meK z.1 z.2 := (continuous_meF_uncurry_of_equicontinuous he).comp ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd)
  have up : ∀ c : MulAut Y.Q, Continuous c → ∃ u, meK u = c := fun c h => ⟨unitOfContinuousMulAut c h (continuous_inv_mulAut_of_t2 h), rfl⟩
  have c1 : ∀ G : Subgroup (meM Y.Q)ˣ, IsClosed (G : Set (meM Y.Q)ˣ) → In Y ≤ G.map meK → IsCompactOverInner (G.map meK) := fun G c i => ⟨i, G, inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 c.isCompact, meK.comp G.subtype,
    jt.comp (continuous_subtype_val.prodMap continuous_id), by rw [MonoidHom.range_comp, G.range_subtype]⟩
  have cs : IsClosed (((Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}).comap meK : Subgroup (meM Y.Q)ˣ) : Set (meM Y.Q)ˣ) := by
    convert isClosed_iInter fun f : {f : Y.Q → ZMod p // IsZeroExtendedHom ⊤ f} => isClosed_iInter fun y => isClosed_eq (f.2.1.comp (jt.comp (Continuous.prodMk_left y))) (continuous_const (y := f.1 y))
    exact Set.ext fun u => cg_cl.trans ((and_iff_right (continuous_endomorphism_apply u.1)).trans (by simp [funext_iff]))
  have is : In Y ≤ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k} := by rintro _ ⟨y, rfl⟩; exact cg_cl.2 (by simpa using Pp_conj_mul y (cg_cl.1 (one_mem _)))
  refine ⟨⟨le_rfl, Y.Q, inferInstance, inferInstance, inferInstance, inferInstance, conj, show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop, rfl⟩, fun k => ⟨automorphism_condition_top_iff.2, fun c => ?_⟩, ?_⟩
  · obtain ⟨N, -, cr, h⟩ := exists_lefschetz_ne_zero_near_one (Y := Y) (U := ⊤) isOpen_univ
    have := normal_of_Cr cr
    exact (exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr c)).imp fun n => And.imp_right fun o => automorphism_condition_top_iff.2 (h _ (continuous_coe_pow c n) o.1).1
  rintro D ⟨iD, E, _, _, _, _, κ, c, hD⟩
  obtain ⟨D', cD, rfl⟩ : ∃ D' : Subgroup (meM Y.Q)ˣ, IsClosed (D' : Set (meM Y.Q)ˣ) ∧ D = D'.map meK := by
    choose k hk using fun e => up _ (c.comp (Continuous.prodMk_right e))
    let k' : E →* _ := .mk' k fun a b => injective_units_to_mulAut (by simp [hk])
    have c0 : Continuous fun e => (k e).1 := continuous_of_continuous_meF_apply fun x => (c.comp (Continuous.prodMk_left x)).congr fun e => (DFunLike.congr_fun (hk e) x).symm
    exact ⟨k'.range, (isCompact_range (Units.continuous_iff.2 ⟨c0, (c0.comp continuous_inv).congr fun e => congrArg Units.val (map_inv k' e)⟩)).isClosed, by rw [hD, MonoidHom.map_range]; exact congrArg _ (MonoidHom.ext hk).symm⟩
  have mk : ∀ (G : Subgroup (meM Y.Q)ˣ) u, meK u ∈ Subgroup.normalizer (G.map meK : Set (MulAut Y.Q)) ↔ ∀ d ∈ G, u * d * u⁻¹ ∈ G ∧ u⁻¹ * d * u⁻¹⁻¹ ∈ G := fun G u => by
    have a : ∀ u, meK u ∈ Subgroup.normalizer (G.map meK : Set (MulAut Y.Q)) → ∀ d ∈ G, u * d * u⁻¹ ∈ G := fun u o d m => (Subgroup.mem_map_iff_mem injective_units_to_mulAut).1 (by rw [map_mul, map_mul, map_inv]; exact (o _).1 ⟨d, m, rfl⟩)
    exact ⟨fun o d m => ⟨a u o d m, a _ (map_inv meK u ▸ inv_mem o) d m⟩, fun o => G.le_normalizer_map meK ⟨u, cg_nz (fun σ => ∀ d ∈ G, σ * d * σ⁻¹ ∈ G) (fun d m => (o d m).1) (fun d m => (o d m).2) fun _ => id, rfl⟩⟩
  refine ⟨?_, fun le => ⟨fun T h => hD ▸ h p Y.Q Y.g Y.a Y.b _ Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨y, rfl⟩; simpa [HasMultiplier₂] using hasMultiplier_conj_one y) E κ c fun g => automorphism_condition_top_iff.2 (cg_cl.1 (le (hD.ge ⟨g, rfl⟩))), fun s n o => ?_⟩, fun s => ⟨fun m m0 h O cO => ?_, fun c n => ⟨?_, fun U cU => ?_⟩⟩⟩
  · have e : (D' ⊓ (Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}).comap meK).map meK = D'.map meK ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k} := le_antisymm (by rintro _ ⟨u, m, rfl⟩; exact ⟨⟨u, m.1, rfl⟩, m.2⟩) (by rintro _ ⟨⟨u, m, rfl⟩, o⟩; exact ⟨u, ⟨m, o⟩, rfl⟩)
    exact e ▸ c1 _ (cD.inter cs) (e ▸ le_inf iD is)
  · obtain ⟨s, rfl⟩ := up s o.1
    have l := (D' ⊔ Subgroup.zpowers s).le_topologicalClosure
    have cl := (D' ⊔ Subgroup.zpowers s).isClosed_topologicalClosure
    have sG := l (Subgroup.mem_sup_right (Subgroup.mem_zpowers s))
    refine ⟨_, c1 _ cl (iD.trans (Subgroup.map_mono (le_sup_left.trans l))), Subgroup.map_mono (le_sup_left.trans l), ⟨s, sG, rfl⟩, Subgroup.map_le_iff_le_comap.2 (Subgroup.topologicalClosure_minimal _
      (sup_le (Subgroup.map_le_iff_le_comap.1 (le_inf le Subgroup.le_normalizer)) (Subgroup.zpowers_le.2 ⟨Subgroup.subset_closure o, n⟩)) (cs.inter ?_)), fun t a b c => ?_⟩
    · convert isClosed_biInter fun d (_ : d ∈ D') => (cD.preimage (f := fun u => u * d * u⁻¹) (by fun_prop)).inter (cD.preimage (f := fun u => u⁻¹ * d * u⁻¹⁻¹) (by fun_prop)) using 1
      exact iff_of_eq (congrArg _ (Set.ext fun u => (mk D' u).trans ⟨fun h => Set.mem_iInter₂.2 h, fun h => Set.mem_iInter₂.1 h⟩))
    obtain ⟨t, rfl⟩ := up t b
    have c' : Commute t s := injective_units_to_mulAut (by rw [map_mul, map_mul, c.eq])
    exact Subgroup.le_normalizer_map meK ⟨t, cg_nz (fun σ => Commute σ s ∧ ∀ d ∈ D', σ * d * σ⁻¹ ∈ D') ⟨c', fun d m => ((mk D' t).1 a d m).1⟩ ⟨c'.inv_left, fun d m => ((mk D' t).1 a d m).2⟩ fun σ w =>
      Subgroup.topologicalClosure_minimal _ (sup_le (fun d m => l (Subgroup.mem_sup_left (w.2 d m))) (Subgroup.zpowers_le.2 (show σ * s * σ⁻¹ ∈ _ by rwa [w.1.mul_inv_cancel]))) (cl.preimage (f := fun d => σ * d * σ⁻¹) (by fun_prop)), rfl⟩
  · obtain ⟨n, n0, r, W, a, b, d⟩ := h O cO
    have k : ∀ i, ∀ l ∈ W i, pb (s ^ n) l ∈ W i := fun i => i.rec (by simp [a]) fun i _ l o => ((d i).2 l o).1
    have k' : ∀ i (m : ℕ), ∀ l ∈ W i, (pb (s ^ n) ^ m) l ∈ W i := fun i m => m.rec (fun _ => id) fun m q l o => by rw [pow_succ]; exact q _ (k i l o)
    refine ⟨n, n0, r, W, a, b, fun i => ⟨(d i).1, fun l o => ⟨by rw [pow_right_comm, ← pb_pow₂]; exact k' _ m l o, ((d i).2 l o).2.1, fun g u => ?_⟩⟩⟩
    rw [pow_right_comm, ← conj_pow, ← pb_pow₂ m, ← pb_pow₂ m]
    refine m.rec (by simp) fun m q => ?_
    convert add_mem (((d i).2 _ (sub_add_cancel (_ : Y.Q → ℂ_[p]) _ ▸ add_mem ((d i).1 q) (k' _ m l o) :)).2.2 g u) (k i _ q) using 1
    simp [pow_succ']
  · exact cg_nz (fun σ => Continuous σ ∧ σ ∈ Subgroup.normalizer _) ⟨c, n⟩ ⟨continuous_inv_mulAut_of_t2 c, inv_mem n⟩ fun σ w k m => ⟨(w.2 k).1 m.1, cg_cl.2 ⟨w.1.comp ((cg_cl.1 m.2).1.comp (continuous_inv_mulAut_of_t2 w.1)), fun f o => funext fun y =>
      (congrFun ((cg_cl.1 m.2).2 _ (isForm_comp_of_isOpenInvariant o w.1 ⟨isOpen_univ, by simp⟩)) _).trans (congrArg f (σ.apply_symm_apply y))⟩⟩
  refine cg_nz (fun σ => Continuous σ ∧ σ ∈ Subgroup.normalizer _) ⟨c, n⟩ ⟨continuous_inv_mulAut_of_t2 c, inv_mem n⟩ fun σ w k m => ?_
  have e := Ke_of_Cr cU w.1
  refine ⟨⟨(w.2 k).1 m.1.1, conj_mem_closure_of_forall_conj_mem m.1.2 (fun k o => ⟨((e.mul ⟨cU.1, o.1⟩).mul e.inv).2, fun f u => funext fun y =>
    (congrFun (o.2 _ (isForm_comp_of_isOpenInvariant u w.1 e)) _).trans (congrArg f (σ.apply_symm_apply y))⟩)⟩, conj_mem_closure_of_forall_conj_mem m.2 (fun k o φ a b y u =>
      (o (φ ∘ σ) (a.comp w.1) (fun l i j => ?_) _ ((e.inv.2 y).2 u)).trans (congrArg φ (σ.apply_symm_apply y)))⟩
  rw [show SurfaceGroupOuterActions.IteratedDifference₂ l (φ ∘ σ) = SurfaceGroupOuterActions.IteratedDifference₂ (l.map σ) φ ∘ σ from l.rec rfl fun z l q => funext fun y => by simp only [SurfaceGroupOuterActions.IteratedDifference₂, List.foldr_cons, List.map_cons] at q ⊢; simp [q], b _ (by simpa) (by simpa only [List.forall_mem_map, e.2] using j)]; rfl
end ProPGrothendieck.SO.P
