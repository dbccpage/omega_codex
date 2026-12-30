import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {p : ℕ} [hp : Fact p.Prime]
theorem finrank_le_two_mul_of_isotropic {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (B : V →ₗ[k] V →ₗ[k] k) (S : Set V) {g : ℕ} (z : Fin g → V)
    (i : ∀ s ∈ S, ∀ s' ∈ S, B s s' = 0) (n : ∀ w, (∀ s ∈ S, B s w = 0) → (∀ j, B (z j) w = 0) → w = 0) : finrank k V ≤ 2 * g := by
  have a := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.pi fun j => B (z j)) ∘ₗ (Submodule.span k S).subtype) ((injective_iff_map_eq_zero _).2 fun w e =>
    Subtype.ext (n w (fun s m => (Submodule.span_le (p := (B s).ker)).2 (i s m) w.2) (congrFun e)))
  have b := LinearMap.finrank_le_finrank_of_injective (f := (B ∘ₗ (Submodule.span k S).subtype).flip.prod (LinearMap.pi fun j => B (z j))) ((injective_iff_map_eq_zero _).2 fun w e =>
    n w (fun s m => LinearMap.congr_fun (congrArg Prod.fst e) ⟨s, Submodule.subset_span m⟩) (congrFun (congrArg Prod.snd e)))
  rw [finrank_prod, Subspace.dual_finrank_eq] at b
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at a b
  omega
open Classical in
theorem r1_inv {G : Type} [Group G] [Fintype G] (h : IsPGroup p G) (φ : G → ZMod p) (o : ∑ g, φ g ≠ 0) : ∃ c : G → ZMod p, ∀ g, ∑ a, c a * φ (a * g) = if g = 1 then 1 else 0 := by
  let L : (G → ZMod p) →ₗ[ZMod p] (G → ZMod p) := Matrix.vecMulLinear (.of fun a g => φ (a * g))
  refine (LinearMap.injective_iff_surjective (f := L).1 (LinearMap.ker_eq_bot.1 (by_contra fun n => ?_)) _).imp fun c => congrFun
  let _ : MulAction G L.ker :=
    { smul := fun b c => ⟨fun a => c.1 (a * b), funext fun g => (Fintype.sum_equiv (.mulRight b) _ _ fun a => by simp).trans (congrFun c.2 (b⁻¹ * g))⟩
      one_smul := fun c => Subtype.ext (funext fun a => congrArg c.1 (mul_one a))
      mul_smul := fun b b' c => Subtype.ext (funext fun a => congrArg c.1 (mul_assoc a b b').symm) }
  obtain ⟨c, m, c0⟩ := (Submodule.ne_bot_iff _).1 n
  obtain ⟨d, d1, d2⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point L.ker ((addOrderOf_eq_prime (x := (⟨c, m⟩ : L.ker)) (p := p)
    (by rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]) fun e => c0 (congrArg Subtype.val e)).symm.dvd.trans (addOrderOf_dvd_natCard (G := L.ker) _)) (a := 0) fun _ => rfl
  have e : ∀ a, d.1 a = d.1 1 := fun a => (congrArg d.1 (one_mul a)).symm.trans (congrFun (congrArg Subtype.val (d1 a)) 1)
  have : ∑ a, d.1 a * φ (a * 1) = 0 := congrFun d.2 1
  rw [Finset.sum_congr rfl fun a _ => by rw [e a, mul_one], ← Finset.mul_sum] at this
  exact d2 (Subtype.ext (funext fun a => ((e a).trans ((mul_eq_zero.1 this).resolve_right o)).symm))
theorem r1_z (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {V : Subgroup Q} {h : ℕ} {π : Fin h ⊕ Fin h → Q → ℤ_[p]}
omit [IsTopologicalGroup Q] in
theorem r1_hom (H : ∀ j, IsHom p V (π j)) (w) : IsHom p V fun v => mu (π · v) w :=
  ⟨continuousOn_finsetSum _ fun _ _ => ((H _).1.mul continuousOn_const).sub ((H _).1.mul continuousOn_const), fun a m b n => by
    simp only [mu, (H _).2 a m b n, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring⟩
open Classical in
theorem dual_condition_indicator (o : IsOpen (V : Set Q)) {x : Fin h ⊕ Fin h → V} (H : ∀ j, IsHom p V (π j)) (e : ∀ j k, π j (x k) = if k = j then 1 else 0) (d : ∀ f, isContinuousAdditiveOn₂ V f → ∀ u ∈ V, f u = ∑ j, zC p (π j u) * f (x j))
    {y} (m : y ∈ V) : IsIntersectionNumberWith p x y ((V : Set Q).indicator fun v => zC p (mu (π · v) (π · y))) := by
  refine ⟨additive_indicator_of_continuousAdditiveOn o (additive_zC_comp_of_IsHom (r1_hom H _)), fun f n => ?_⟩
  rw [d f ⟨n.1.continuousOn, n.2.2⟩ y m]
  simp [mu, e, Finset.sum_add_distrib, add_comm]
theorem r1_holds : R1 := by
  classical
  intro p hp Y t O ⟨tc, tt, z, tz⟩ tO nk
  have hP : ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  let U := O.toSubgroup ⊔ t.range
  have oU : IsOpen (U : Set Y.Q) := Subgroup.isOpen_mono le_sup_left O.isOpen
  have sp : ∀ u ∈ U, u * (t u)⁻¹ ∈ O.toSubgroup := fun u m => by
    obtain ⟨a, n, _, ⟨b, rfl⟩, rfl⟩ := (Subgroup.normal_mul O.toSubgroup t.range).le m
    simpa [tt] using mul_mem n (inv_mem (tO a n))
  have gc : ∀ k ∈ (MulAut.conj (G := Y.Q)).range, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨q, rfl⟩
    exact ⟨(continuous_id.const_mul q).mul_const q⁻¹, fun l m _ _ => by simp [om]⟩
  obtain ⟨h, x, χ, v⟩ := universalStatement_holds p Y.Q Y.g Y.a Y.b _ Y.odd hP Y.sf le_rfl gc O.toSubgroup O.isOpen
  obtain ⟨h', x', χ', v'⟩ := universalStatement_holds p Y.Q Y.g Y.a Y.b _ Y.odd hP Y.sf le_rfl gc U oU
  obtain ⟨u, u1, u2⟩ := layerProjectionFormula_holds p Y.Q Y.g Y.a Y.b _ Y.odd hP Y.sf le_rfl gc _ U h h' x x' χ χ' v v' le_sup_left inferInstance
  obtain ⟨π, a1, a2, a3⟩ := exists_dual_basis_continuousAdditiveOn O.isOpen v.2.1
  obtain ⟨π', b1, b2, b3⟩ := exists_dual_basis_continuousAdditiveOn oU v'.2.1
  have gh : Y.g < h' := by
    have e := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).2 h' _ ⟨oU, x', fun _ => rfl, v'.2.1⟩).1
    obtain ⟨n, i⟩ := Y.pro ⟨U, oU⟩
    have i0 : U.index ≠ 0 := i ▸ pow_ne_zero _ hp.out.ne_zero
    have i1 : U.index ≠ 1 := fun r => nk fun k (m : t k = 1) => by simpa [m] using sp k ((Subgroup.index_eq_one.1 r).ge trivial)
    have := Y.sf.1
    have := Nat.mul_le_mul_right (Y.g - 1) (show 2 ≤ U.index by omega)
    omega
  have mz : ∀ a b : Fin h' ⊕ Fin h' → ℤ_[p], PadicInt.toZMod (mu a b) = mu (PadicInt.toZMod ∘ a) (PadicInt.toZMod ∘ b) := fun a b => by simp [mu]
  obtain ⟨s, ⟨s1, s2⟩, y, ⟨y1, -⟩, n⟩ : ∃ s, (s ∈ O ∧ t s = 1) ∧ ∃ y, (y ∈ O ∧ t y = 1) ∧ PadicInt.toZMod (mu (π' · s) (π' · y)) ≠ 0 := by
    by_contra! n
    have := finrank_le_two_mul_of_isotropic (LinearMap.mk₂ (ZMod p) (mu (g := h')) (by simp [mu, add_mul, Finset.sum_add_distrib, add_sub_add_comm]) (by simp [mu, Finset.mul_sum, mul_sub, mul_assoc])
      (by simp [mu, mul_add, Finset.sum_add_distrib, add_sub_add_comm]) (by simp [mu, Finset.mul_sum, mul_sub, mul_left_comm])) ((fun s => PadicInt.toZMod ∘ (π' · s)) '' {s | s ∈ O ∧ t s = 1})
      (fun j => PadicInt.toZMod ∘ (π' · (z j))) (by rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩; exact (mz _ _).symm.trans (n a i b j)) fun w w1 w2 => by
        obtain ⟨w, rfl⟩ := (ZMod.ringHom_surjective (PadicInt.toZMod (p := p))).comp_left w
        have H := r1_hom b1 w
        let f : U →* Multiplicative (ZMod p) := .mk' (fun a => .ofAdd (PadicInt.toZMod (mu (π' · a) w))) fun a b => (congrArg PadicInt.toZMod (H.2 _ a.2 _ b.2)).trans (map_add _ _ _)
        have c : IsClosed (f.ker.map U.subtype : Set Y.Q) := (U.isClosed_of_isOpen oU).isClosedMap_subtype_val _ (by
          convert (IsUltrametricDist.isClosed_ball (0 : ℤ_[p]) 1).preimage H.1.domRestrict using 1
          exact Set.ext fun a => (r1_z _).trans mem_ball_zero_iff.symm)
        have r : (t.range : Set Y.Q) ⊆ f.ker.map U.subtype := tz.le.trans (closure_minimal ((Subgroup.closure_le _).2 (by
          rintro _ ⟨j, rfl⟩
          exact ⟨⟨z j, Subgroup.mem_sup_right (tz.ge (subset_closure (Subgroup.subset_closure ⟨j, rfl⟩)))⟩, (mz _ _).trans (w2 j), rfl⟩)) c)
        have k : ∀ a : U, PadicInt.toZMod (mu (π' · a) w) = 0 := fun a => (Subgroup.mem_map_iff_mem (K := f.ker) U.subtype_injective).1 (by
          have := mul_mem (show _ ∈ f.ker.map U.subtype from ⟨⟨_, Subgroup.mem_sup_left (sp a a.2)⟩, (mz _ _).trans (w1 _ ⟨_, ⟨sp a a.2, by simp [tt]⟩, rfl⟩), rfl⟩) (r ⟨a, rfl⟩)
          simpa using this)
        funext j
        have := k (x' j.swap)
        cases j <;> simpa [mu, b2] using this
    simp at this
    omega
  have oO : IsOpen (O.toSubgroup.subgroupOf U : Set U) := O.isOpen.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen' U _ oU oO
  have := Fintype.ofFinite (U ⧸ O.toSubgroup.subgroupOf U)
  have cj : ∀ a : U, ∀ b ∈ O.toSubgroup, a * b * (a⁻¹ : U) ∈ O.toSubgroup := fun a b m => Subgroup.Normal.conj_mem inferInstance b m a
  have H := r1_hom a1 (π · y)
  have e := (u2 y y1).2 _ _ (dual_condition_indicator O.isOpen a1 (by convert a2) a3 y1) (dual_condition_indicator oU b1 (by convert b2) b3 (Subgroup.mem_sup_left y1)) s s1
  rw [finsum_eq_sum_of_fintype, Set.indicator_of_mem (show s ∈ U from Subgroup.mem_sup_left s1), Finset.sum_congr rfl fun g _ => Set.indicator_of_mem (cj g.out s s1) _, ← map_sum] at e
  have nz : ∀ c : ℤ_[p], ‖zC p c‖ = ‖c‖ := fun c => by simpa using SurfaceActionWeightCriterion.isometry_zC.dist_eq c 0
  have e := congrArg norm e
  rw [norm_mul, u1, one_mul, nz, nz] at e
  obtain ⟨l, hl⟩ : ∃ l, l = fun v => mu (π · v) (π · y) := ⟨_, rfl⟩
  rw [← hl] at H
  obtain ⟨i, q⟩ := SurfaceActionWeightCriterion.exists_index_eq_prime_pow_of_isOpen Y U oU ⟨_, oO⟩
  obtain ⟨c, hc⟩ := r1_inv (G := U ⧸ O.toSubgroup.subgroupOf U) (.of_card q) (fun g => PadicInt.toZMod (l (g.out * s * g.out⁻¹))) (by
    rw [← map_sum, Ne, r1_z, hl, e, ← r1_z]; exact n)
  obtain ⟨c, rfl⟩ := (ZMod.ringHom_surjective (PadicInt.toZMod (p := p))).comp_left c
  refine ⟨.mk' (fun a => .ofAdd (∑ g : U ⧸ O.toSubgroup.subgroupOf U, c g * l (g.out * a * g.out⁻¹))) fun a b => ?_, ⟨⟨s, s1⟩, s2, fun f m => ?_⟩,
    continuous_ofAdd.comp (continuous_finsetSum _ fun g _ => (H.1.comp_continuous (by fun_prop) fun a => cj _ _ a.2).const_mul _)⟩
  · rw [← ofAdd_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [← mul_add, ← H.2 _ (cj _ _ a.2) _ (cj _ _ b.2)]
    simp [mul_assoc]
  let F : U := ⟨f, Subgroup.mem_sup_right m⟩
  rw [← PadicInt.norm_lt_one_iff_dvd, ← r1_z, show f ∈ O.toSubgroup ↔ (F : U ⧸ O.toSubgroup.subgroupOf U) = 1 from (QuotientGroup.eq_one_iff (N := O.toSubgroup.subgroupOf U) F).symm]
  refine (Eq.congr_left (Eq.trans ?_ (hc F))).trans (by simp)
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun g _ => (map_mul _ _ _).trans (congrArg _ (congrArg _ ?_)))
  have : (g * F).out * (g.out * F)⁻¹ ∈ O.toSubgroup.subgroupOf U := (QuotientGroup.eq_one_iff _).1 (by simp)
  refine (additive_on_subgroup_conj_eq H.2 this (cj g.out _ (cj F s s1))).symm.trans (congrArg l ?_)
  simp [F, mul_assoc]
end ProPGrothendieck.CurveTowers
