import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.GeometricPartLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FibreCuspStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}
theorem exponent_eq_one_of_map_cusp_eq_conj {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (α : P →* P) (h : ∀ q, A.φ (α q) = A.φ q)
    (o : ∀ i : Fin n, ∃ w, A.φ w = 1 ∧ α (A.T.c i.castSucc (ofAdd 1)) = w * A.T.c i.castSucc (ofAdd 1) * w⁻¹) (w : P) (a : ℤ_[p]) (e : α (A.c 1) = w * A.c a * w⁻¹) : a = 1 := by
  obtain ⟨Λ⟩ := degreeFiltration_FI_holds p g n P F A
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have cj : ∀ y, ∀ x ∈ Λ.H 1, Λ.pr 1 (y * x * y⁻¹) k (.const _ 1) = Λ.pr 1 x k (.const _ 1) := fun y x m => filtration_pr_conj₂ Λ _ k _ _ _ _ m fun _ => by simp
  let M : Subgroup P := ⟨⟨⟨{x | x ∈ Λ.H 1 ∧ Λ.pr 1 x k (.const _ 1) = 0}, fun u v => ⟨mul_mem u.1 v.1, by rw [Λ.mul _ _ _ _ u.1 _ v.1, u.2, v.2, add_zero]⟩⟩,
    one_mem _, (Λ.ker _ 1 (one_mem _)).1 (one_mem _) _ _⟩, fun u => ⟨inv_mem u.1, by rw [filtration_pr_inv₂ Λ _ _ _ _ u.1, u.2, neg_zero]⟩⟩
  have : M.Normal := ⟨fun x u y => ⟨(Λ.no 1).conj_mem _ u.1 y, (cj y x u.1).trans u.2⟩⟩
  let u := QuotientGroup.mk' M
  have ce : ∀ x, A.φ x = 1 → ∀ y, y * u x = u x * y := fun x m y => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M y
    have m : x ∈ Λ.H 1 := Λ.one.ge m
    have m' := (Λ.no 1).conj_mem _ m y
    rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_one]
    exact (QuotientGroup.eq_one_iff (y * x * y⁻¹ * x⁻¹)).2 ⟨mul_mem m' (inv_mem m), by rw [Λ.mul _ _ _ _ m' _ (inv_mem m), cj y x m, filtration_pr_inv₂ Λ _ _ _ _ m, add_neg_cancel]⟩
  have z : ∀ q, ∃ z, (∀ y, y * z = z * y) ∧ u (α q) = z * u q := fun q => ⟨_, ce (α q * q⁻¹) (by simp [h]), by simp⟩
  have r := (map_cuspidalExtension_rel (u.comp α) _ _ _).symm.trans ((congrArg _ A.T.one).trans (((map_one _).trans (map_one u).symm).trans ((congrArg _ A.T.one).symm.trans (map_cuspidalExtension_rel u _ _ _))))
  simp only [CuspidalExtension.rel, List.ofFn_succ_last, List.prod_append, List.prod_singleton, Function.comp, MonoidHom.comp_apply] at r
  rw [show (fun i => u (α (A.T.a i)) * u (α (A.T.b i)) * (u (α (A.T.a i)))⁻¹ * (u (α (A.T.b i)))⁻¹) = fun i => u (A.T.a i) * u (A.T.b i) * (u (A.T.a i))⁻¹ * (u (A.T.b i))⁻¹ from funext fun i => by
      obtain ⟨x, x1, x2⟩ := z (A.T.a i)
      obtain ⟨y, y1, y2⟩ := z (A.T.b i)
      rw [x2, y2, show ∀ a b, x * a * (y * b) * (x * a)⁻¹ * (y * b)⁻¹ = x * (a * y * b * a⁻¹) * x⁻¹ * b⁻¹ * y⁻¹ from fun _ _ => by group, ← x1, y1, mul_inv_cancel_right,
        show ∀ a b c d, y * a * b * c * d * y⁻¹ = y * (a * b * c * d) * y⁻¹ from fun _ _ _ _ => by group, ← y1, mul_inv_cancel_right],
    show (fun i : Fin n => u (α (A.T.c i.castSucc (ofAdd 1)))) = fun i => u (A.T.c i.castSucc (ofAdd 1)) from funext fun i => by
      obtain ⟨w, w1, w2⟩ := o i
      rw [w2, map_mul, map_mul, ← ce w w1, map_inv, mul_inv_cancel_right], mul_right_inj, mul_right_inj] at r
  have r : u (w * A.c a * w⁻¹) = u (A.c 1) := e ▸ r
  rw [map_mul, map_mul, ce _ (map_lastCusp_eq_one A a), map_inv, mul_inv_cancel_right] at r
  have := (QuotientGroup.eq.1 r).2
  rw [Λ.mul _ _ _ _ (inv_mem (k2_c1 Λ a)) _ (k2_c1 Λ 1), filtration_pr_inv₂ Λ _ _ _ _ (k2_c1 Λ a), Λ.pt, Λ.pt] at this
  simpa [neg_add_eq_zero] using this
variable {X : HyperbolicMarkedExtension p g n} (U : Up X)
theorem exists_eq_conj_last_cusp (uf : MovingCuspBasicProperties) (n2 : N2) (n3 : N3) (x : U.P) (h : ∀ y, ∃ e, U.A.N.π e = X.M.j y ∧ U.A.f e = X.M.j y ∧ Commute e (U.A.N.j x)) (o : U.A.φ x = 1) :
    ∃ w s, U.A.φ w = 1 ∧ x = w * U.A.N.S.c (Fin.last n) s * w⁻¹ := by
  have bg : U.CentralizerMovesPointFiniteIndex x := ⟨⊤, by simp, fun y _ => (h y).imp fun _ a => ⟨a.1, a.2.2⟩⟩
  obtain ⟨Λ, hΛ⟩ := n3 p g n X U
  rcases n2 p g n X U Λ x bg o with rfl | ⟨y, s, a, b⟩
  · exact ⟨1, 1, by simp⟩
  obtain ⟨w, -, c⟩ := hΛ _ s (geometricPart_condition_conj U bg y) a b
  have e : x = y⁻¹ * w * U.A.N.S.c (Fin.last n) s * (y⁻¹ * w)⁻¹ := by rw [show x = y⁻¹ * (y * x * y⁻¹) * y by group, c]; group
  generalize y⁻¹ * w = w at e
  refine ⟨w, s, (unitriangular_CU_holds p g n X.F X.M.S X.hy).1.le (Subgroup.mem_center_iff.2 fun y => X.M.inj ?_), e⟩
  obtain ⟨d, d1, d2, d3⟩ := h y
  have := (uf p g n X U).2.2.2.1 ((U.A.N.j w)⁻¹ * d * (U.A.N.j w)⁻¹⁻¹) s s a (kernelConj_eq_of_commute U (by simpa [e, mul_assoc] using d3.conj (U.A.N.j w)⁻¹))
  simpa [d1, d2, Mx_proj_comp_j, U.A.fj, mul_assoc, inv_mul_eq_iff_eq_mul] using this
theorem exists_lift_commute_last_cusp (y : X.F) : ∃ e ∈ LastCuspNormalisingLifts U.A, U.A.N.π e = X.M.j y ∧ U.A.f e = X.M.j y ∧ ∀ s, Commute e (U.A.N.j (U.A.N.S.c (Fin.last n) s)) := by
  obtain ⟨e, a, b⟩ := exists_mem_subgroupD_proj_eq U.A (X.M.j y)
  refine ⟨e, a, b, a.1.trans b, fun s => mul_inv_eq_iff_eq_mul.1 ?_⟩
  have := a.2 s.toAdd
  rw [b, MonoidHom.id_apply, Mx_proj_comp_j, map_one X.χ, Units.val_one, one_mul] at this
  rw [← j_kernelConj]; exact congrArg _ this
theorem mapsOverIdentityAreInner_of (uf : MovingCuspBasicProperties) (n1 : N1) (n2 : N2) (n3 : N3) : MapsOverIdentityAreInner := by
  intro p _ g n X U τ h1 h2 _
  have cu := unitriangular_CU_holds p g _ U.P U.A.N.S U.fo.hy
  let c := U.A.N.S.c (Fin.last n)
  have ex : ∀ τ : U.E →ₜ* U.E, (∀ e, U.A.N.π (τ e) = U.A.N.π e) → (∀ e, U.A.f (τ e) = U.A.f e) → ∃ α : U.P →ₜ* U.P, (∀ q, U.A.N.j (α q) = τ (U.A.N.j q)) ∧ (∀ q, U.A.φ (α q) = U.A.φ q) ∧
      ∀ i : Fin n, ∃ w, U.A.φ w = 1 ∧ α (U.A.N.S.c i.castSucc (ofAdd 1)) = w * U.A.N.S.c i.castSucc (ofAdd 1) * w⁻¹ := fun τ h1 h2 => by
    choose α a using fun q => (U.A.N.ex (τ (U.A.N.j q))).1 (by rw [h1, Mx_proj_comp_j])
    have b : ∀ q, U.A.φ (α q) = U.A.φ q := fun q => X.M.inj (by rw [← U.A.fj, a, h2, U.A.fj])
    exact ⟨⟨MonoidHom.mk' α fun x y => U.A.N.inj (by simp [a]), (U.A.N.j.continuous.isClosedEmbedding U.A.N.inj).isInducing.continuous_iff.2
      ((τ.continuous.comp U.A.N.j.continuous).congr fun q => (a q).symm)⟩, a, b, fun i => n1 p g n X U _ i _ ⟨⊤, by simp, fun y _ =>
        ((uf p g n X U).2.1 i.castSucc y).elim fun e d => ⟨τ e, (h1 e).trans d.1, (a _).symm ▸ (d.2 _).map τ⟩⟩ (by simp) (b _)⟩
  wlog hc : τ (U.A.N.j (c (ofAdd 1))) = U.A.N.j (c (ofAdd 1)) generalizing τ
  · obtain ⟨α, a, b, o⟩ := ex τ h1 h2
    obtain ⟨w, s, w1, w2⟩ := exists_eq_conj_last_cusp U uf n2 n3 (α (c (ofAdd 1))) (fun y => (exists_lift_commute_last_cusp U y).elim fun e d => ⟨τ e, (h1 e).trans d.2.1, (h2 e).trans d.2.2.1, (a _).symm ▸ (d.2.2.2 _).map τ⟩)
      ((b _).trans (phi_last_cusp_generator_eq_one U.A 1))
    obtain rfl : s = ofAdd 1 := exponent_eq_one_of_map_cusp_eq_conj (FilledGroupOfAddedCusp U.A X.hy) α.toMonoidHom b o w s.toAdd w2
    obtain ⟨q, q1, q2⟩ := this ((lb_in (U.A.N.j w)⁻¹).comp τ) (fun e => by simp [lb_in_eq_conj, Mx_proj_comp_j, h1]) (fun e => by simp [lb_in_eq_conj, U.A.fj, w1, h2]) (by simp [lb_in_eq_conj, ← a, w2, mul_assoc, c])
    refine ⟨w * q, by simp [w1, q1], fun e => ?_⟩
    have : (U.A.N.j w)⁻¹ * τ e * (U.A.N.j w)⁻¹⁻¹ = _ := q2 e
    rw [show τ e = U.A.N.j w * ((U.A.N.j w)⁻¹ * τ e * (U.A.N.j w)⁻¹⁻¹) * (U.A.N.j w)⁻¹ by group, this, map_mul]; group
  obtain ⟨α, a, b, o⟩ := ex τ h1 h2
  have ac : α (c (ofAdd 1)) = c (ofAdd 1) := U.A.N.inj ((a _).trans hc)
  obtain ⟨β, hβ⟩ := surfaceGroupBasicProperties_holds.2.2.2.2.1 p g _ U.P U.A.N.S α fun x => (isCompact_range α.continuous).isClosed.closure_subset
    ((surfaceGroupBasicProperties_holds.2.2.2.1 p U.P U.A.N.S.pro α.toMonoidHom.range).1 (fun l l1 l2 => MonoidHom.ext fun q => by
      have : l ((α q)⁻¹ * q) = 1 := lb_le U.A l.ker (l1.isClosed_fiber 1) (l2 _ ⟨_, ac⟩) _ (by simp [b])
      rwa [map_mul, map_inv, l2 (α q) ⟨q, rfl⟩, inv_one, one_mul] at this) x)
  obtain ⟨B, Γ, hB, hH, -⟩ := addedCuspUniqueness_GS_holds p g n U.P X.F (FilledGroupOfAddedCusp U.A X.hy)
  have k : ∀ e q, KernelConj U.A.N (τ e) (β q) = β (KernelConj U.A.N e q) := fun e q => U.A.N.inj (by rw [hβ, hβ, j_kernelConj, a, a, j_kernelConj, map_mul, map_mul, map_inv])
  obtain ⟨t, ht⟩ := (hH ⟨(β.toMulEquiv, 1, 1), (hB _).2 ⟨β.continuous_toFun, fun q => (congrArg U.A.φ (hβ q)).trans (b q),
      fun t => (hβ _).trans (map_ofAdd_eq_ofAdd_mul_of_map_one α.toMonoidHom α.continuous _ _ 1 ac t), 1, fun i => (hβ _).symm ▸ by
        induction i using Fin.lastCases with
        | last => exact isConj_iff.2 ⟨1, by rw [one_mul, inv_one, mul_one]; exact ac.symm⟩
        | cast i => exact isConj_iff.2 ((o i).imp fun _ h => h.2.symm)⟩⟩).1 (mem_filtration_of_commutator_mem₂ CI_holds X.M.S X.hy Γ _ (mem_filtration_one_iff.2 ⟨rfl, rfl⟩) fun y => by
    obtain ⟨e, d, d1, -, d2⟩ := exists_lift_commute_last_cusp U y
    refine ⟨⟨_, (hB _).2 (Bl_congr_kernelConj U.A U.A unitriangular_CU_holds X.hy _ (filledGroup_N_refl U.A) e d)⟩, (congrArg X.χ ((congrArg X.M.π d1).trans (Mx_proj_comp_j _ y))).trans (map_one _), (congrArg (KernelConj X.M) d1).trans (kernelConj_j_eq_conj _ y), (hH _).2 ?_⟩
    obtain ⟨z, hz⟩ := (U.A.N.ex (τ e * e⁻¹)).1 (by simp [h1])
    obtain ⟨t, rfl⟩ := (cu.2.2 (Fin.last n)).2.1 z (Commute.of_map U.A.N.inj (hz ▸ (hc ▸ (d2 _).map τ).mul_left (d2 _).inv_left))
    refine ⟨t.toAdd, Prod.ext (MulEquiv.ext fun q => ?_) (by simp)⟩
    change β (KernelConj U.A.N e (β.symm ((KernelConj U.A.N e)⁻¹ q))) = MulAut.conj (c t) q
    rw [← k, β.apply_symm_apply, ← kernelConj_j_eq_conj U.A.N, hz, map_mul, map_inv]; rfl)
  have ht : ∀ q, β q = KernelConj U.A.N (U.A.N.j (c (ofAdd t))) q := fun q => by rw [kernelConj_j_eq_conj]; exact DFunLike.congr_fun (congrArg Prod.fst ht) q
  refine ⟨c (ofAdd t), phi_last_cusp_generator_eq_one U.A t, fun e => (inv_mul_eq_one.1 (Mx_eq_one_of_centralizes_j U.A.N cu.1 _ (by simp [Mx_proj_comp_j, h1]) (β.surjective.forall.2 fun q => ?_))).symm⟩
  rw [← j_kernelConj, map_mul, MulAut.mul_apply, k, ht, ht]; simp
theorem flipPreservesDiagonalCuspGroup_of_movingCusp (cc : SurfaceGroupCuspidalElements) (uf : MovingCuspBasicProperties) (n2 : N2) (n3 : N3) (en : MapsOverIdentityAreInner) : FlipPreservesDiagonalCuspGroup := by
  intro p _ g n X U s hi ⟨u, h1⟩ ⟨v, h2⟩
  let c := U.A.N.S.c (Fin.last n)
  obtain ⟨e, -, e1, e2, e3⟩ := exists_lift_commute_last_cusp U u
  obtain ⟨y, hy⟩ := U.A.onto (v * u⁻¹)
  let r := (lb_in (U.A.N.j y * e)⁻¹).comp (s : U.E →ₜ* U.E)
  have hr : ∀ x, r x = (U.A.N.j y * e)⁻¹ * s x * (U.A.N.j y * e)⁻¹⁻¹ := fun _ => rfl
  have r1 : ∀ x, U.A.N.π (r x) = U.A.f x := fun x => by simp only [hr, map_mul, map_inv, Mx_proj_comp_j, e1, show U.A.N.π (s x) = _ from h1 x]; group
  have r2 : ∀ x, U.A.f (r x) = U.A.N.π x := fun x => by simp only [hr, map_mul, map_inv, U.A.fj, hy, e2, show U.A.f (s x) = _ from h2 x]; group
  have nn : ∀ q, U.A.φ q = 1 → ∃ x, U.A.N.j x = r (U.A.N.j q) := fun q h => (U.A.N.ex _).1 (by rw [r1, U.A.fj, h, map_one])
  obtain ⟨x, hx⟩ := nn (c (ofAdd 1)) (phi_last_cusp_generator_eq_one U.A 1)
  obtain ⟨w, a, w1, rfl⟩ := exists_eq_conj_last_cusp U uf n2 n3 x (fun y => (exists_lift_commute_last_cusp U y).elim fun e d => ⟨r e, (r1 e).trans d.2.2.1, (r2 e).trans d.2.1, hx ▸ (d.2.2.2 _).map r⟩)
    (X.M.inj (by rw [← U.A.fj, hx, r2, Mx_proj_comp_j, map_one]))
  have sc := map_apply_ofAdd_eq_conj_of_one (U.A.N.j.comp c) (U.A.N.j.comp c) r.toMonoidHom r.continuous a.toAdd (U.A.N.j w) (by simpa using hx.symm)
  have sc : ∀ t, r (U.A.N.j (c (ofAdd t))) = U.A.N.j w * U.A.N.j (c (ofAdd (a.toAdd * t))) * (U.A.N.j w)⁻¹ := sc
  obtain ⟨q, -, hq⟩ := en p g n X U (r.comp r) (fun e => (r1 _).trans (r2 e)) (fun e => (r2 _).trans (r1 e)) hi
  obtain ⟨z, hz⟩ := nn w w1
  have : r (r (U.A.N.j (c (ofAdd 1)))) = _ := hq _
  rw [sc, map_mul, map_mul, map_inv, sc, ← hz, mul_one] at this
  have a2 : 1 = a.toAdd * a.toAdd := ((cc p g _ U.P U.A.N.S U.fo.hy).2.2.1 (Fin.last n) (Fin.last n) (ofAdd 1) (ofAdd _) ((z * w)⁻¹ * q) (by simp) (U.A.N.inj (by
    simp only [map_mul, map_inv]
    rw [show ∀ a b c : U.E, a⁻¹ * b * c * (a⁻¹ * b)⁻¹ = a⁻¹ * (b * c * b⁻¹) * a from fun _ _ _ => by group, ← this]; simp only [mul_assoc, mul_inv_rev, inv_mul_cancel_left, inv_mul_cancel, mul_one]; rfl))).2.1
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, a.toAdd = (ε : ℤ) := (mul_self_eq_one_iff.1 a2.symm).elim (fun h => ⟨1, by simp [h]⟩) fun h => ⟨-1, by simp [h]⟩
  refine ⟨ε, y * KernelConj U.A.N e w, fun t => ?_⟩
  have := sc t.toAdd
  rw [hr, hε, show ofAdd (((ε : ℤ) : ℤ_[p]) * t.toAdd) = t ^ (ε : ℤ) from by rw [← zsmul_eq_mul]; rfl] at this
  change s (U.A.N.j (c t)) = U.A.N.j _ * U.A.N.j (c _) * (U.A.N.j _)⁻¹
  rw [map_mul, j_kernelConj, ← mul_inv_eq_iff_eq_mul.2 (e3 (t ^ (ε : ℤ))).eq, show s (U.A.N.j (c t)) = U.A.N.j y * e * ((U.A.N.j y * e)⁻¹ * s (U.A.N.j (c t)) * (U.A.N.j y * e)⁻¹⁻¹) * (U.A.N.j y * e)⁻¹ by group]
  erw [this]; group; rfl
end ProPGrothendieck.MarkedExtensions₂
