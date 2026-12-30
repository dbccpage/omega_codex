import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.TwoCusps.MassZero

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {Y : HyperbolicMarkedExtension p g n} (V : Up Y)
theorem exists_swap_projections_last_cusp (h : Y.HasInfiniteOrderExponent) (W : Up V.fo) : ∃ (r : V.E →ₜ* V.E) (a : _), a ≠ 1 ∧ (∀ e, V.A.N.π (r e) = V.A.f e ∧ V.A.f (r e) = V.A.N.π e) ∧ r (V.A.N.j (V.A.N.S.c (Fin.last n) (ofAdd 1))) = V.A.N.j (V.A.N.S.c (Fin.last n) a) := by
  obtain ⟨s, -, h1, ⟨v, h2⟩, -⟩ := l1_holds p g n Y V W h
  obtain ⟨y, rfl⟩ := V.A.onto v
  let r := (lb_in (V.A.N.j y)⁻¹).comp (s : V.E →ₜ* V.E)
  have hr : ∀ x, r x = (V.A.N.j y)⁻¹ * s x * (V.A.N.j y)⁻¹⁻¹ := fun _ => rfl
  have r1 : ∀ x, V.A.N.π (r x) = V.A.f x := fun x => by simp [hr, Mx_proj_comp_j, h1]
  have r2 : ∀ x, V.A.f (r x) = V.A.N.π x := fun x => by simp only [hr, map_mul, map_inv, V.A.fj, show V.A.f (s x) = _ from h2 x]; group
  obtain ⟨x, hx⟩ := (V.A.N.ex (r (V.A.N.j (V.A.N.S.c (Fin.last n) (ofAdd 1))))).1 (by rw [r1, V.A.fj, phi_last_cusp_generator_eq_one, map_one])
  obtain ⟨w, a, w1, rfl⟩ := exists_eq_conj_last_cusp V movingCuspBasicProperties_holds n2_holds n3_holds x (fun y => (exists_lift_commute_last_cusp V y).elim fun e d => ⟨r e, (r1 e).trans d.2.2.1, (r2 e).trans d.2.1, hx ▸ (d.2.2.2 _).map r⟩) (Y.M.inj (by rw [← V.A.fj, hx, r2, Mx_proj_comp_j, map_one]))
  have q : ∀ x, (lb_in (V.A.N.j w)⁻¹).comp r x = (V.A.N.j w)⁻¹ * r x * (V.A.N.j w)⁻¹⁻¹ := fun _ => rfl
  refine ⟨(lb_in (V.A.N.j w)⁻¹).comp r, a, ?_, fun e => by simp only [q]; simp [Mx_proj_comp_j, V.A.fj, w1, r1, r2], by rw [q, ← hx]; simp [mul_assoc]⟩
  rintro rfl
  simpa using ((unitriangular_CU_holds p g _ V.P V.A.N.S V.fo.hy).2.2 _).1 (V.A.N.inj (s.injective (show s (V.A.N.j (V.A.N.S.c (Fin.last n) (ofAdd 1))) = s (V.A.N.j (V.A.N.S.c (Fin.last n) 1)) by
    simpa using conj_eq_one_iff.1 ((hr _).symm.trans (hx.symm.trans (by simp))))))
variable (i : Fin n) (x : Multiplicative ℤ_[p] →ₜ* V.P)
def IsCuspOverImage : Prop := (∀ s, V.A.φ (x s) = Y.M.S.c i s) ∧ ∃ w, ∀ s, x s = w * V.A.N.S.c i.castSucc s * w⁻¹
def CuspCharacterStabilizer : Subgroup V.E where
  carrier := {e | ∀ t, KernelConj V.A.N e (x (ofAdd t)) = x (ofAdd (Y.χ (Y.M.π (V.A.N.π e)) * t))}
  one_mem' := by simp
  mul_mem' a b t := by rw [map_mul, MulAut.mul_apply, b, a]; simp [mul_assoc]
  inv_mem' a t := by rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, a]; simp
theorem exists_isCuspOverImage : ∃ x, IsCuspOverImage V i x := (exists_conj_cusp_castSucc V i).elim fun y h => (V.A.onto y⁻¹).elim fun w e => ⟨(lb_in w).comp _, fun s => show V.A.φ (w * _ * w⁻¹) = _ by simp [e, h, mul_assoc], w, fun _ => rfl⟩
theorem mem_cuspCharacterStabilizer (s) : V.A.N.j (x s) ∈ CuspCharacterStabilizer V x := fun t => by rw [kernelConj_j_eq_conj, Mx_proj_comp_j, MulAut.conj_apply, ((Commute.all _ _).map x).mul_inv_cancel]; simp
variable {V i x} (h : IsCuspOverImage V i x)
include h
theorem IsCuspOverImage.uq {e e'} (a : e ∈ CuspCharacterStabilizer V x) (a' : e' ∈ CuspCharacterStabilizer V x) (b : V.A.N.π e = V.A.N.π e') (c : V.A.f e = V.A.f e') : e = e' := by
  obtain ⟨q, d⟩ := (V.A.N.ex (e * e'⁻¹)).1 (by rw [map_mul, map_inv, b, mul_inv_cancel])
  obtain ⟨u, w, v⟩ := h
  have := mul_mem a (inv_mem a') 1
  rw [← d, kernelConj_j_eq_conj, Mx_proj_comp_j, map_one Y.M.π, map_one Y.χ, Units.val_one, one_mul, v] at this
  obtain ⟨t, o⟩ := (cc_holds p g _ V.P V.A.N.S V.fo.hy).2.1 i.castSucc (ofAdd 1) (w⁻¹ * q * w⁻¹⁻¹) (by simp) (by simpa [mul_assoc] using Commute.conj (mul_inv_eq_iff_eq_mul.1 this) w⁻¹)
  obtain rfl : q = x t := by rw [v, ← o]; group
  obtain rfl : t = 1 := ((unitriangular_CU_holds p g _ Y.F Y.M.S Y.hy).2.2 i).1 (Y.M.inj (by rw [← u, ← V.A.fj, d]; simp [c]))
  exact mul_inv_eq_one.1 (by simpa using d.symm)
theorem IsCuspOverImage.ex {a b : Y.E} (c : Y.M.π a = Y.M.π b) (d : KernelConj Y.M b (Y.M.S.c i (ofAdd 1)) = Y.M.S.c i (ofAdd (Y.χ (Y.M.π a) : ℤ_[p]))) : ∃ e ∈ CuspCharacterStabilizer V x, V.A.N.π e = a ∧ V.A.f e = b := by
  obtain ⟨e, rfl, rfl⟩ := (movingCuspBasicProperties_holds p g n Y V).1 a b c
  obtain ⟨u, w, v⟩ := h
  have c3 := (cc_holds p g _ Y.F Y.M.S Y.hy).2.2.1
  have u0 : ofAdd (Y.χ (Y.M.π (V.A.N.π e)) : ℤ_[p]) ≠ 1 := (Y.χ _).ne_zero
  obtain ⟨k, m⟩ := (V.A.N.mark e _ (j_kernelConj _ e)).1 i.castSucc
  replace m := m.trans ((KernelConj V.A.N e).toMonoidHom.map_isConj (isConj_iff.2 ⟨w, (v _).symm⟩))
  obtain ⟨z, o⟩ := isConj_iff.1 (V.A.φ.toMonoidHom.map_isConj m)
  replace o := o.trans ((phi_kernelConj_eq_kernelConj_phi V.A e _).trans ((congrArg _ (u _)).trans d))
  obtain rfl : k = i.castSucc := by
    induction k using Fin.lastCases with
    | last => erw [phi_last_cusp_generator_eq_one V.A] at o; exact (u0 (((unitriangular_CU_holds p g _ Y.F Y.M.S Y.hy).2.2 i).1 (by simpa using o.symm))).elim
    | cast k => exact (exists_conj_cusp_castSucc V k).elim fun y s => congrArg _ (c3 k i _ _ (z * y) u0 (by erw [s] at o; simpa [mul_assoc] using o)).1
  obtain ⟨q, m⟩ := isConj_iff.1 ((isConj_iff.2 ⟨w, (v _).symm⟩).symm.trans m)
  obtain ⟨-, -, s, o⟩ := c3 i i _ _ (V.A.φ q) u0 (by rw [← u, ← map_inv, ← map_mul, ← map_mul]; exact (congrArg _ m).trans ((phi_kernelConj_eq_kernelConj_phi V.A e _).trans ((congrArg _ (u _)).trans (d.trans (u _).symm))))
  refine ⟨V.A.N.j (x s) * ((V.A.N.j q)⁻¹ * e), mul_mem (mem_cuspCharacterStabilizer V x s) (map_ofAdd_eq_ofAdd_mul_of_map_one (KernelConj V.A.N _).toMonoidHom (continuous_kernelConj_apply _ continuous_const continuous_id) x x _ ?_), by simp [Mx_proj_comp_j], by simp [V.A.fj, u, o]⟩
  rw [map_mul, map_inv, kernelConj_j_eq_conj]
  exact (MulAut.conj q).symm_apply_eq.2 (m.symm.trans (by simp [Mx_proj_comp_j]))
variable {G : Subgroup Y.E} (m : ∀ e, e ∈ G ↔ ∀ t, KernelConj Y.M e (Y.M.S.c i (ofAdd t)) = Y.M.S.c i (ofAdd (Y.χ (Y.M.π e) * t)))
include m
theorem IsCuspOverImage.l : ∃ l : G →ₜ* V.E, ∀ e, l e ∈ CuspCharacterStabilizer V x ∧ V.A.N.π (l e) = e ∧ V.A.f (l e) = e := by
  choose l a b c using fun e : G => h.ex (a := e) rfl (by simpa using (m e).1 e.2 1)
  refine ⟨⟨.mk' l fun e f => h.uq (a _) (mul_mem (a e) (a f)) (by simp [b]) (by simp [c]), continuous_of_isClosed_graph₂ (S := {z | z.2 ∈ CuspCharacterStabilizer V x ∧ V.A.N.π z.2 = z.1 ∧ V.A.f z.2 = z.1}) (.inter (.preimage continuous_snd ?_)
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))) fun z => ⟨fun o => h.uq (a _) o.1 ((b _).trans o.2.1.symm) ((c _).trans o.2.2.symm), fun (o : l z.1 = z.2) => show _ ∧ _ from o ▸ ⟨a _, b _, c _⟩⟩⟩, fun e => ⟨a e, b e, c e⟩⟩
  exact (congrArg IsClosed (Set.ofPred_forall _)).mpr (isClosed_iInter fun t => isClosed_eq (continuous_kernelConj_apply _ continuous_id continuous_const) (x.continuous.comp ((Units.continuous_val.comp (V.fo.ct.comp V.A.N.π.continuous)).mul continuous_const)))
theorem IsCuspOverImage.st {l : G →ₜ* V.E} (a : ∀ e, l e ∈ CuspCharacterStabilizer V x ∧ V.A.N.π (l e) = e ∧ V.A.f (l e) = e) {C : Multiplicative ℤ_[p] →ₜ* G} (c : ∀ s, (C s).1 = Y.M.j (Y.M.S.c i s)) (o : ∃ e : G, ¬ IsOfFinOrder (Y.χ (Y.M.π e))) :
    IsTwoCuspAction (FilledGroupOfAddedCusp V.A Y.hy) x ((KernelConj V.A.N).comp l.toMonoidHom) ((KernelConj Y.M).comp G.subtype) (V.fo.χ.comp G.subtype) C := by
  refine ⟨continuous_kernelConj_apply _ (l.continuous.comp continuous_fst) continuous_snd, fun e q => (phi_kernelConj_eq_kernelConj_phi V.A _ q).trans (congrArg (KernelConj Y.M · _) (a e).2.2), fun e t => ((a e).1 t).trans (by rw [(a e).2.1]; rfl), fun e => ?_,
    fun e t => Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, c, c, Subgroup.coe_inv, ← j_kernelConj, (m e).1 e.2]; rfl), fun s => ⟨show Y.χ (Y.M.π (C s)) = 1 by rw [c, Mx_proj_comp_j, map_one], show KernelConj Y.M (C s) = _ by rw [c, kernelConj_j_eq_conj, ← h.1]; rfl⟩, o,
    fun e q t t1 w => exponent_isOfFinOrder_of_fixed_element p g n Y.F Y.M.S ⟨KernelConj Y.M ((Y.M.j q)⁻¹ * e), continuous_kernelConj_apply _ continuous_const continuous_id, (continuous_kernelConj_apply Y.M (continuous_const (y := ((Y.M.j q)⁻¹ * e)⁻¹)) continuous_id).congr fun _ => by rw [map_inv]; rfl⟩ _ t Y.hy
      (by have := Y.M.mark ((Y.M.j q)⁻¹ * e) _ (j_kernelConj _ _); rwa [map_mul Y.M.π, map_inv Y.M.π, Mx_proj_comp_j, inv_one, one_mul] at this) t1 (show KernelConj Y.M _ t = t by rw [map_mul, map_inv, kernelConj_j_eq_conj]; exact (MulAut.conj q).symm_apply_eq.2 w)⟩
  obtain ⟨e', ⟨u, v⟩, w⟩ := exists_mem_subgroupD_proj_eq V.A e.1
  obtain ⟨q, d⟩ := (V.A.N.ex (l e * e'⁻¹)).1 (by rw [map_mul, map_inv, w, (a e).2.1, mul_inv_cancel])
  refine ⟨q, Y.M.inj ((V.A.fj q).symm.trans (by rw [d, map_mul, map_inv, u, w, (a e).2.2]; simp)), fun t => show KernelConj V.A.N (l e) _ = _ from ?_⟩
  rw [← eq_mul_inv_iff_mul_eq.1 d, map_mul, kernelConj_j_eq_conj, MulAut.mul_apply]
  exact congrArg _ ((v t).trans (by rw [w]; rfl))
omit h m in
theorem tripod_free_on_two_cusps {T : Type} [Group T] [TopologicalSpace T] (S : CuspidalExtension.ProPSurfaceGroup p 0 3 T) : Fr p (S.c 0 (ofAdd 1)) (S.c 1 (ofAdd 1)) := ⟨S.pro, fun D _ _ d u v => by
  obtain ⟨t, ⟨a, -, -, b⟩, c⟩ := S.univ D d nofun nofun ![u, v, (u * v)⁻¹] (by simp [CuspidalExtension.rel])
  refine ⟨t, ⟨a, b 0, b 1⟩, fun s ⟨a', e, f⟩ => c s ⟨a', nofun, nofun, fun i => ?_⟩⟩
  fin_cases i
  exacts [e, f, eq_inv_of_mul_eq_one_right (by simpa [CuspidalExtension.rel, e, f, mul_assoc] using congrArg s S.one)]⟩
omit h m in
theorem cuspidal_relation_eq_prod_of_comm {D : Type} [CommGroup D] {g n : ℕ} (a b : Fin g → D) (c : Fin n → D) : CuspidalExtension.rel a b c = ∏ i, c i := by simp [CuspidalExtension.rel, List.prod_ofFn]
end ProPGrothendieck.MarkedExtensions₂.T
