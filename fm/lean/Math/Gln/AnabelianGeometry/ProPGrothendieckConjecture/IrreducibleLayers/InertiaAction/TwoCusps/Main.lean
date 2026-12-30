import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.TwoCusps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.TwoCusps.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.TwoCusps.CuspOverImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.IR.J2 (MovingCuspNormalizer nb mem_movingCuspNormalizer_iff movingCuspNormalizer_profinite movingCuspNormalizer_surjective last_cusp_mem_movingCuspNormalizer eq_last_cusp_of_mem_movingCuspNormalizer_ker)
set_option maxHeartbeats 600000 in
theorem openImageReduction_of (ij : TwoCuspsFree) (mk : ThirdCuspExists) (fa : FixesConjugateOfLastCusp) (fb : LastCuspFixedPoints) : IR.J2.TwoStepPuncturingDataExists := by
  intro p _ g X D _ fr U V
  obtain ⟨_, z2, z3⟩ := surfaceGroupBasicProperties_holds.2.2.1 p
  have := movingCuspNormalizer_profinite cc_holds U
  obtain ⟨W⟩ := (frameExtendsToAllLevels_holds p g 0 X D fr).1 2 _ (.up (.up .base U) V)
  obtain ⟨r, a, a1, r1, r2⟩ := exists_swap_projections_last_cusp V (towerProjection_up fr.1 U) W
  obtain ⟨Λ, j1, j2, -⟩ := leadingTerms_FJ_holds p g _ V.P U.P (FilledGroupOfAddedCusp V.A U.fo.hy)
  let C : Multiplicative ℤ_[p] →ₜ* MovingCuspNormalizer U := ⟨(U.A.N.j.comp (U.A.N.S.c (Fin.last 0))).toMonoidHom.codRestrict _ (last_cusp_mem_movingCuspNormalizer cc_holds U), (U.A.N.j.comp _).continuous.subtype_mk _⟩
  have cs : ∀ s, (C s).1 = U.A.N.j (U.A.N.S.c (Fin.last 0) s) := fun _ => rfl
  have o : ∃ e : MovingCuspNormalizer U, ¬ IsOfFinOrder (U.fo.χ (U.A.N.π e)) := (towerProjection_up fr.1 U).elim fun e b => (movingCuspNormalizer_surjective cc_holds U e).elim fun d c => ⟨d, c ▸ b⟩
  have m := fun e => mem_movingCuspNormalizer_iff cc_holds U (x := e)
  have ci := ((unitriangular_CU_holds p g _ U.P U.A.N.S U.fo.hy).2.2 (Fin.last 0)).1
  have ab : ∀ {T x}, ForallCuspSetting T → IsCuspOverImage V (Fin.last 0) x → T p g _ V.P U.P (FilledGroupOfAddedCusp V.A U.fo.hy) Λ x := fun t h => t p g _ _ _ _ Λ _ j1 j2 (fun a b e => ci ((h.1 a).symm.trans (e.trans (h.1 b))))
    fun q s u v => ((cc_holds p g _ U.P U.A.N.S U.fo.hy).2.1 _ s q u (h.1 s ▸ v)).imp fun t e => e.trans (h.1 t).symm
  let y := V.A.N.S.c (Fin.last _)
  obtain ⟨x, l, h, b, z⟩ : ∃ (x : _) (l : MovingCuspNormalizer U →ₜ* V.E), IsCuspOverImage V (Fin.last 0) x ∧ (∀ e, l e ∈ CuspCharacterStabilizer V x ∧ V.A.N.π (l e) = e ∧ V.A.f (l e) = e) ∧ KernelConj V.A.N (l (C (ofAdd 1))) (y (ofAdd 1)) = y (ofAdd 1) := by
    obtain ⟨x, h⟩ := exists_isCuspOverImage V (Fin.last 0)
    obtain ⟨l, b⟩ := h.l m
    obtain ⟨k, c : V.A.φ k = 1, d : KernelConj V.A.N (l _) (k * y (ofAdd 1) * k⁻¹) = k * y (ofAdd 1) * k⁻¹⟩ := ab fa h _ _ _ _ C (h.st m b (fun _ => rfl) o)
    have u : ∀ e, (lb_in (V.A.N.j k⁻¹)).comp l e = V.A.N.j k⁻¹ * l e * (V.A.N.j k⁻¹)⁻¹ := fun _ => rfl
    have v : ∀ s, (lb_in k⁻¹).comp x s = k⁻¹ * x s * k⁻¹⁻¹ := fun _ => rfl
    have w : ∀ e q, KernelConj V.A.N (V.A.N.j k⁻¹ * e * (V.A.N.j k⁻¹)⁻¹) q = k⁻¹ * KernelConj V.A.N e (k * q * k⁻¹) * k := fun e q => V.A.N.inj (by simp only [j_kernelConj, map_mul V.A.N.j, map_inv V.A.N.j]; group)
    refine ⟨(lb_in k⁻¹).comp x, (lb_in (V.A.N.j k⁻¹)).comp l, ⟨fun s => by rw [v]; simp [c, h.1], h.2.elim fun w e => ⟨k⁻¹ * w, fun s => by rw [v, e]; group⟩⟩, fun e => ⟨fun t => ?_, by rw [u]; simp [Mx_proj_comp_j, V.A.fj, c, (b e).2]⟩, ?_⟩
    · rw [u, v, v, w]; simpa [Mx_proj_comp_j, mul_assoc] using (b e).1 t
    · rw [u, w, d]; group
  have st := h.st m b (C := C) (fun _ => rfl) o
  obtain ⟨f1, f2, f3, f4⟩ := ab fb h _ _ _ _ C st z
  obtain ⟨T, _, _, _, ⟨S⟩⟩ := everyTypeOccurs_holds p 0 3
  obtain ⟨B, e1, e2⟩ := free_pair_existence p T _ _ (tripod_free_on_two_cusps S)
  obtain ⟨t, ⟨-, -, t0⟩, -⟩ := surfaceGroupBasicProperties_holds.2.1 p 0 3 T S V.P V.A.N.S.pro nofun nofun ![x (ofAdd 1), y (ofAdd 1), (x (ofAdd 1) * y (ofAdd 1))⁻¹] (by simp [CuspidalExtension.rel])
  have t1 : ∀ s, t (B.x s) = x s ∧ t (B.y s) = y s := fun s => ⟨by simpa using map_ofAdd_eq_ofAdd_mul_of_map_one t.toMonoidHom t.continuous B.x x 1 (e1 ▸ t0 0) s.toAdd, by simpa using map_ofAdd_eq_ofAdd_mul_of_map_one t.toMonoidHom t.continuous B.y y 1 (e2 ▸ t0 1) s.toAdd⟩
  have ti := ab ij h T B t t1
  have tr : ∀ q ∈ TwoCuspSubgroup (FilledGroupOfAddedCusp V.A U.fo.hy) x, ∃ s, t s = q := Subgroup.topologicalClosure_minimal _ (t := t.toMonoidHom.range) ((Subgroup.closure_le _).2 (Set.pair_subset ⟨_, (t1 _).1⟩ ⟨_, (t1 _).2⟩)) (isCompact_range t.continuous).isClosed
  choose κ k1 using fun e => (f2 e).elim fun κ o => (tr κ o.1).imp fun s u => show KernelConj V.A.N (l e) (y (ofAdd 1)) = t (s * B.y (ofAdd (X.χ (nb U e) : ℤ_[p])) * s⁻¹) by rw [map_mul, map_mul, map_inv, u, (t1 _).2]; exact o.2
  have kx : ∀ e, KernelConj V.A.N (l e) (x (ofAdd 1)) = t (B.x (ofAdd (X.χ (nb U e) : ℤ_[p]))) := fun e => (st.sx e 1).trans (by rw [mul_one, (t1 _).1]; rfl)
  choose τ ht using fun e q => show ∃ s, t s = KernelConj V.A.N (l e) (t q) from closure_minimal ((Subgroup.closure_le (t.toMonoidHom.range.comap ((KernelConj V.A.N (l e)).toMonoidHom.comp t.toMonoidHom))).2
    (Set.pair_subset ⟨_, (kx e).symm.trans (congrArg _ (t1 _).1.symm)⟩ ⟨_, (k1 e).symm.trans (congrArg _ (t1 _).2.symm)⟩)) ((isCompact_range t.continuous).isClosed.preimage ((st.c1 e).comp t.continuous)) (B.gen q)
  let τ' : MovingCuspNormalizer U →* MulAut T := .mk' (fun e => ⟨⟨τ e, τ e⁻¹, fun q => ti (by simp [ht]), fun q => ti (by simp [ht])⟩, fun a b => ti (by simp [ht])⟩) fun a b => MulEquiv.ext fun q => ti (show t (τ _ q) = t (τ a (τ b q)) by simp [ht])
  have cm : ∀ e q, KernelConj V.A.N e q = q ↔ Commute e (V.A.N.j q) := fun e q => ⟨fun o => mul_inv_eq_iff_eq_mul.1 ((j_kernelConj _ e q).symm.trans (congrArg _ o)), kernelConj_eq_of_commute V⟩
  have cx : ∀ s s', Commute (l (C s)) (V.A.N.j (x s')) := fun s s' => (cm _ _).1 ((st.sx (C s) s'.toAdd).trans (by rw [(st.ac1 s).1]; simp))
  have df : ∀ e, ∃ k, V.A.φ k = 1 ∧ r (l e) = V.A.N.j k * l e := fun e => ((V.A.N.ex (r (l e) * (l e)⁻¹)).1 (by simp [r1, (b e).2])).imp fun k u =>
    ⟨U.A.N.inj ((V.A.fj k).symm.trans (by simp [u, r1, (b e).2])), (eq_mul_inv_iff_mul_eq.1 u).symm⟩
  obtain ⟨w, w1⟩ := (V.A.N.ex (r ((V.A.N.j (x (ofAdd 1)))⁻¹ * l (C (ofAdd 1))))).1 (by rw [(r1 _).1, map_mul, map_inv, V.A.fj, h.1, (b _).2.2]; exact inv_mul_cancel _)
  have w2 : V.A.φ (w * (x (ofAdd 1))⁻¹) = 1 := U.A.N.inj (by rw [map_mul, map_mul, ← V.A.fj, w1, (r1 _).2, map_mul, map_inv, Mx_proj_comp_j, (b _).2.1, map_inv, h.1, cs]; simp)
  have w3 : Commute (r (l (C (ofAdd 1)))) (V.A.N.j w) := w1 ▸ ((cx _ _).inv_right.mul_right (.refl _)).map r
  have rz : r (l (C (ofAdd 1))) = l (C (ofAdd 1)) := by
    obtain ⟨k, -, u⟩ := df (C (ofAdd 1))
    have v := ((cm _ _).1 z).map r
    rw [r2, u] at v
    obtain ⟨s, rfl⟩ := (cc_holds p g _ V.P V.A.N.S V.fo.hy).2.1 (Fin.last _) a k a1 (.of_map V.A.N.inj (by
      simpa only [mul_inv_cancel_right] using v.mul_left ((cm (l (C (ofAdd 1))) (y a)).1 ((map_ofAdd_eq_ofAdd_mul_of_map_one (KernelConj V.A.N _).toMonoidHom (st.c1 _) y y 1 z a.toAdd).trans (congrArg y (one_mul a.toAdd)))).inv_left))
    have := (cm _ _).2 w3
    rw [u, map_mul, kernelConj_j_eq_conj, MulAut.mul_apply, ← MulEquiv.eq_symm_apply] at this
    rw [u, inv_eq_one.1 (show s⁻¹ = 1 from f3 _ w2 s⁻¹.toAdd (by rw [inv_mul_cancel_right]; exact this.trans (by simp [FilledCuspSurfaceGroup.c, FilledGroupOfAddedCusp])))]; simp
  replace rz : ∀ s, r (l (C s)) = l (C s) := fun s => by simpa using map_ofAdd_eq_ofAdd_mul_of_map_one r.toMonoidHom r.continuous (l.comp C) (l.comp C) 1 rz s.toAdd
  obtain ⟨v, rfl⟩ := tr w (by simpa using mul_mem (f1 (ofAdd 1) (by simp) _ w2 ((cm _ _).2 (by rw [map_mul, map_inv]; exact (rz _ ▸ w3).mul_right (cx _ _).inv_right))) (twoCuspsPower_x _ x (ofAdd 1)).1)
  obtain ⟨ζ, v1, -⟩ := z3 T S.pro v⁻¹
  have v2 : ∀ s, V.A.N.j (t (ζ s)) = r (V.A.N.j (x s) * (l (C s))⁻¹) := DFunLike.congr_fun (continuous_hom_padicInt_ext_one (V.A.N.j.comp (t.comp ζ)).toMonoidHom (.mk' (fun s => r (V.A.N.j (x s) * (l (C s))⁻¹)) fun s s' => by
    rw [← map_mul r, (cx s s').inv_left.mul_mul_mul_comm, mul_comm s s', map_mul C, map_mul l, mul_comm s', map_mul x, map_mul V.A.N.j, mul_inv_rev]) (V.A.N.j.comp _).continuous (show Continuous fun s => r _ by fun_prop)
    (show V.A.N.j (t (ζ _)) = r _ by rw [v1, map_inv, map_inv, w1, ← map_inv, mul_inv_rev, inv_inv, (cx _ _).inv_left.eq]))
  obtain ⟨μ, ⟨-, -, μ1⟩, -⟩ := surfaceGroupBasicProperties_holds.2.1 p g _ V.P V.A.N.S _ z2 1 1 ![ofAdd (-1), ofAdd 1] (by simp [cuspidal_relation_eq_prod_of_comm])
  have μ2 : μ (t v) = 1 := by
    choose α a1 a2 a3 using fun q => h.ex (a := U.A.N.j q) (b := 1) (by simp [Mx_proj_comp_j]) (by simp [Mx_proj_comp_j])
    choose β b1 using fun q => (V.A.N.ex (r (α q))).1 ((r1 _).1.trans (a3 q))
    have := congrArg (μ.toMonoidHom.comp (.mk' β fun q q' => V.A.N.inj (by rw [map_mul, b1, b1, b1, ← map_mul, h.uq (a1 _) (mul_mem (a1 q) (a1 q')) (by simp [a2]) (by simp [a3])]))) U.A.N.S.one
    rw [CuspidalExtension.map_rel, cuspidal_relation_eq_prod_of_comm, Fin.prod_univ_one] at this
    exact (congrArg μ (V.A.N.inj (w1.trans ((congrArg r (h.uq (mul_mem (inv_mem (mem_cuspCharacterStabilizer V x _)) (b _).1) (a1 (U.A.N.S.c 0 (ofAdd 1))) (by simp [Mx_proj_comp_j, a2, (b _).2, cs]) (by simp [V.A.fj, h.1, a3, (b _).2, cs]))).trans (b1 _).symm)))).trans (this.trans (map_one _))
  have x1 : B.ex v = ofAdd 1 := ci ((DFunLike.congr_fun (continuous_hom_ext_of_topological_generators B.gen ((U.A.N.S.c (Fin.last 0)).comp B.ex).toMonoidHom (V.A.φ.comp t).toMonoidHom (map_continuous (ContinuousMonoidHom.comp _ _)) (V.A.φ.comp t).continuous (by
    rintro _ (rfl | rfl)
    exacts [(congrArg _ (B.xx _)).trans ((h.1 _).symm.trans (congrArg _ (t1 _).1.symm)), ((congrArg (U.A.N.S.c (Fin.last 0)) (B.xy _)).trans (map_one _)).trans ((phi_last_cusp_generator_eq_one V.A 1).symm.trans (congrArg _ (t1 _).2.symm))])) v).trans
    ((mul_inv_eq_one.1 (by rwa [map_mul, map_inv] at w2)).trans (h.1 _)))
  have x2 : B.ey v = μ (t v) * B.ex v := DFunLike.congr_fun (continuous_hom_ext_of_topological_generators B.gen B.ey.toMonoidHom ((μ.comp t).toMonoidHom * B.ex.toMonoidHom) B.ey.continuous ((μ.comp t).continuous.mul B.ex.continuous) (by
    rintro _ (rfl | rfl)
    · exact h.2.elim fun w e => show B.ey _ = μ (t _) * B.ex _ by rw [B.yx, B.xx, (t1 _).1, e, map_mul, map_mul, map_inv, mul_inv_cancel_comm, μ1]; simp
    · exact show B.ey _ = μ (t _) * B.ex _ by rw [B.yy, B.xy, (t1 _).2, μ1]; simp)) v
  obtain ⟨S', α, β, c⟩ := mk p T B S ζ (by rw [v1, map_inv, x1]; rfl) (by rw [v1, map_inv, x2, μ2, x1, one_mul]; rfl)
  have cj : ∀ (e) (a b c d : T), τ' e b = d * c * d⁻¹ → IsConj (a * c * a⁻¹) (τ' e (a * b * a⁻¹)) := fun e a b c d u => isConj_iff.2 ⟨τ' e a * d * a⁻¹, by rw [map_mul, map_mul, map_inv, u]; group⟩
  refine ⟨{ T := T, S := S', t := t, l := l, τ := τ', inj := ti, sec := fun e => (b e).2.1, act := ht, ex := fun e i => ?_, one := fun e u => MulEquiv.ext fun q => ti ((ht e q).trans (DFunLike.congr_fun
    (continuous_hom_ext_of_topological_generators B.gen ((KernelConj V.A.N (l e)).toMonoidHom.comp t.toMonoidHom) t.toMonoidHom ((st.c1 e).comp t.continuous) t.continuous ?_) q)) }⟩
  · fin_cases i
    · erw [(c _).1, (c _).1]; exact cj e _ _ _ 1 (ti ((ht e _).trans (by rw [(t1 _).1, kx]; simp)))
    · erw [(c _).2.1, (c _).2.1]; exact cj e _ _ _ _ (ti ((ht e _).trans (by rw [(t1 _).2, k1])))
    obtain ⟨k, u1, u2⟩ := df e
    have u3 := congrArg l (st.cc e 1)
    rw [map_mul, map_mul, map_inv, mul_one] at u3
    obtain ⟨k, rfl⟩ := tr k (f1 (ofAdd (X.χ (nb U e) : ℤ_[p])) (X.χ _).ne_zero k u1 ((cm _ _).2 (Commute.symm (mul_inv_eq_iff_eq_mul.1 (by
      have := congrArg r u3
      rw [map_mul, map_mul, map_inv, rz, rz, u2] at this
      exact (congrArg (_ * · * _) u3.symm).trans (.trans (by group) this))))))
    erw [(c _).2.2, (c _).2.2]
    refine (isConj_iff.2 ⟨k, ti (V.A.N.inj ?_)⟩).symm
    erw [v2, ← u3, ← (t1 _).1, ← kx, j_kernelConj, map_mul t, map_mul t, ht, map_mul V.A.N.j, map_mul V.A.N.j, j_kernelConj, v2]
    simp only [map_mul, map_inv, u2]; group
  replace u : nb U e = 1 := u
  rintro _ (rfl | rfl)
  · exact (congrArg _ (t1 _).1).trans ((kx e).trans (by rw [u, map_one]; rfl))
  refine (congrArg _ (t1 _).2).trans ((f4 _ inferInstance (Tg_ker_comp (U.A.N.π.comp ⟨(MovingCuspNormalizer U).subtype, continuous_subtype_val⟩) X.M.π (movingCuspNormalizer_surjective cc_holds U) ⟨{C (ofAdd 1)}, subset_antisymm (fun d o => ?_)
    (closure_minimal ((Subgroup.closure_le _).2 (Finset.coe_singleton _ ▸ Set.singleton_subset_iff.2 (Mx_proj_comp_j U.A.N _))) (isClosed_singleton.preimage (U.A.N.π.continuous.comp continuous_subtype_val)))⟩ (Tg_ker_projection X)) (fun d o => (congrArg X.χ o).trans (map_one _)) e u).trans (t1 _).2.symm)
  obtain ⟨s, o⟩ := eq_last_cusp_of_mem_movingCuspNormalizer_ker cc_holds U d.2 o
  obtain rfl : C s = d := Subtype.ext o
  exact k2_Z (fun t => C (ofAdd t) ∈ closure _) (isClosed_closure.preimage C.continuous) (fun a => subset_closure (k2_nat C a ▸ pow_mem (Subgroup.subset_closure (by simp)) a)) s.toAdd
theorem openImageReduction_holds : IR.J2.TwoStepPuncturingDataExists := openImageReduction_of (twoCuspsFree_of auxiliary_claim_holds) mk_holds (fixesConjugateOfLastCusp_of invariantMeasuresOnCusp_holds (twoCuspStatement_of_retraction auxiliary_claim_holds) (co_of auxiliary_claim_holds invariantMeasuresOnCusp_holds)) (lastCuspFixedPoints_of invariantMeasuresOnCusp_holds (twoCuspStatement_of_retraction auxiliary_claim_holds))
end ProPGrothendieck.MarkedExtensions₂.T
