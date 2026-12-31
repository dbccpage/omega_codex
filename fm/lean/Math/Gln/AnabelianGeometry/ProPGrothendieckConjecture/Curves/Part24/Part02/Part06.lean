import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.E
open ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative Subgroup
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem one_mem_of_translation_stable_of_isPGroup {G : Type} [Group G] [Finite G] (h : IsPGroup p G) (M : Submodule (ZMod p) (G → ZMod p)) (s : ∀ g, ∀ x ∈ M, (fun q => x (q * g)) ∈ M) {x} (m : x ∈ M) (x0 : x ≠ 0) : 1 ∈ M := by
  let _ : MulAction G M := { smul := fun g x => ⟨_, s g x x.2⟩, one_smul := fun x => Subtype.ext (funext fun q => congrArg x.1 (mul_one q)), mul_smul := fun a b x => Subtype.ext (funext fun q => congrArg x.1 (mul_assoc q a b).symm) }
  have : Nontrivial M := ⟨⟨x, m⟩, 0, fun o => x0 (congrArg Subtype.val o)⟩
  obtain ⟨b, f, n⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point M (by rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]; exact dvd_pow_self _ Module.finrank_pos.ne') (a := 0) fun _ => rfl
  have e : ∀ g, b.1 g = b.1 1 := fun g => (congrArg b.1 (one_mul g)).symm.trans (congrFun (congrArg Subtype.val (f g)) 1)
  convert M.smul_mem (b.1 1)⁻¹ b.2
  exact funext fun g => by rw [Pi.smul_apply, e g, smul_eq_mul, inv_mul_cancel₀ fun o => n (Subtype.ext (funext fun g => ((e g).trans o).symm))]; rfl
theorem r1_z (a : ℤ_[p]) : PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
theorem map_conjNormal_eq_of_inv_mul_mem {Q A : Type} [Group Q] [CommGroup A] {O : Subgroup Q} [n : O.Normal] (l : O →* A) {f g : Q} (h : f⁻¹ * g ∈ O) (y : O) : l (MulAut.conjNormal f y) = l (MulAut.conjNormal g y) := by
  rw [show MulAut.conjNormal g y = ⟨_, n.conj_mem _ h f⟩ * MulAut.conjNormal f y * ⟨_, n.conj_mem _ h f⟩⁻¹ from Subtype.ext (by simp [mul_assoc]), map_mul, map_mul, map_inv, mul_inv_cancel_comm]
theorem r1_cc {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q} [O.Normal] (g : Q) : Continuous (MulAut.conjNormal g : O → O) := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
omit hp in
set_option maxHeartbeats 400000 in
theorem r1_of (nb : NormOfFewConditions) : R1 := by
  intro p hp Y P O le J n e hn ce ind
  obtain ⟨s, s1, nb⟩ := nb p Y P O le
  let G := P.toSubgroup ⧸ O.toSubgroup.subgroupOf P.toSubgroup
  have : O.toSubgroup.FiniteIndex := finiteIndex_of_finite_quotient
  have := Fintype.ofFinite G
  have cG : O.toSubgroup.relIndex P.toSubgroup = Fintype.card G := Nat.card_eq_fintype_card
  have pG : IsPGroup p G := by
    obtain ⟨a, b⟩ := Y.pro O.toOpenSubgroup
    obtain ⟨c, -, d⟩ := (Nat.dvd_prime_pow hp.out).1 (b ▸ relIndex_dvd_index_of_le le)
    exact .of_card d
  let V : Submodule (ZMod p) (O.toSubgroup → ZMod p) := AddSubgroup.toZModSubmodule p ⟨⟨⟨{v | ∃ l : _ →* Multiplicative ℤ_[p], Continuous l ∧ v = fun y => (l y).toAdd.toZMod}, by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩; exact ⟨a * a', b.mul b', funext fun y => (map_add _ _ _).symm⟩⟩, 1, continuous_const, funext fun y => (map_zero _).symm⟩, by rintro _ ⟨a, b, rfl⟩; exact ⟨a⁻¹, b.inv, funext fun y => (map_neg _ _).symm⟩⟩
  obtain ⟨L, hL⟩ : ∃ L : (G → ZMod p) →ₗ[ZMod p] V →ₗ[ZMod p] J.subgroupOf O.toSubgroup → ZMod p, ∀ x v y, L x v y = ∑ q, x q * v.1 (MulAut.conjNormal q.out.1 y) := ⟨.mk₂ _ (fun x v y => ∑ q, x q * v.1 (MulAut.conjNormal q.out.1 y)) (by intros; ext; simp [add_mul, Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum, mul_assoc]) (by intros; ext; simp [mul_add, Finset.sum_add_distrib]) (by intros; ext; simp [Finset.mul_sum, mul_left_comm]), fun _ _ _ => rfl⟩
  obtain ⟨⟨_, l, cl, rfl⟩, hl⟩ : ∃ v : V, ∀ x ≠ 0, L x v ≠ 0 := by
    by_contra! h
    obtain ⟨x, x0, fi, ix⟩ := AddSubgroup.exists_index_le_card_of_leftCoset_cover (s := Finset.univ.erase 0) (H := fun x => (L x).toAddMonoidHom.ker) (g := 0) (Set.eq_univ_of_forall fun v => let ⟨x, a, b⟩ := h v; Set.mem_biUnion (by simpa using a) (by simpa using b))
    have fn : Finite (LinearMap.range (L x)) := Nat.finite_of_card_ne_zero ((AddSubgroup.index_ker _).symm.trans_ne fi.1)
    have r1 : Module.finrank (ZMod p) (LinearMap.range (L x)) ≤ Fintype.card G := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 (by
      have := (AddSubgroup.index_ker _).ge.trans (ix.trans (Finset.card_le_univ _))
      rwa [show Nat.card (L x).toAddMonoidHom.range = _ from Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.range (L x)), Nat.card_zmod, Fintype.card_fun, ZMod.card] at this)
    have r2 : ∀ v, L 1 v ∈ LinearMap.range (L x) := one_mem_of_translation_stable_of_isPGroup pG ⟨⟨⟨{z | ∀ v, L (z ∘ Inv.inv) v ∈ LinearMap.range (L x)}, fun a b v => by rw [Pi.add_comp, map_add]; exact add_mem (a v) (b v)⟩, fun v => by simp⟩, fun c _ a v => by
      rw [Pi.smul_comp, map_smul]; exact Submodule.smul_mem _ c (a v)⟩ (fun g z a ⟨_, l, c, rfl⟩ => by
        refine (congrArg (· ∈ LinearMap.range (L x)) (funext fun y => ?_)).mpr (a ⟨_, l.comp (MulAut.conjNormal g.out.1).toMonoidHom, c.comp (r1_cc _), rfl⟩)
        rw [hL, hL]
        show ∑ q : G, z (q⁻¹ * g) * (l (MulAut.conjNormal q.out.1 y.1)).toAdd.toZMod = ∑ q : G, z q⁻¹ * (l (MulAut.conjNormal g.out.1 (MulAut.conjNormal q.out.1 y.1))).toAdd.toZMod
        refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun q => ?_).symm
        rw [Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_right, ← MulAut.mul_apply, ← map_mul, map_conjNormal_eq_of_inv_mul_mem l (f := g.out.1 * q.out.1) (g := (g * q).out.1) ((QuotientGroup.eq (s := O.toSubgroup.subgroupOf P.toSubgroup)).1 (show ((g.out * q.out : P.toSubgroup) : G) = (g * q).out by simp))])
      (x := x ∘ Inv.inv) (fun v => ⟨v, congrArg (L · v) (funext fun q => congrArg x (inv_inv q).symm)⟩) fun o => Finset.ne_of_mem_erase x0 (funext fun q => (congrArg x (inv_inv q)).symm.trans (congrFun o q⁻¹))
    let E : (Fin n → ZMod p) →ₗ[ZMod p] P.toSubgroup → ZMod p := Fintype.linearCombination _ fun i d => (e i d).toAdd.toZMod
    have hE : ∀ a d, E a d = PadicInt.toZMod (∑ i, ((a i).val : ℤ_[p]) * (e i d).toAdd) := fun a d => by simp [E, Fintype.linearCombination_apply]
    have ad : ∀ a d d', E a (d * d') = E a d + E a d' := fun a d d' => by simp [hE, mul_add, Finset.sum_add_distrib]
    choose! σ σ1 σ2 using fun (q : G) (h : ∃ d : P.toSubgroup, d.1 ∈ J ∧ d = q) => h
    let A := LinearMap.ker (LinearMap.funLeft _ _ (Sum.elim (Subtype.val : s → _) σ) ∘ₗ E)
    have r3 := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict (LinearMap.range (L x)) (LinearMap.funLeft _ _ (fun y => ⟨y, le y.1.2⟩) ∘ₗ E ∘ₗ A.subtype) fun a => by
      have t : ∀ d, ((∏ i, e i ^ (a.1 i).val) d).toAdd.toZMod = E a d := fun d => by simp [hE, toAdd_prod]
      obtain ⟨l, c, k⟩ := nb (∏ i, e i ^ (a.1 i).val) ((continuous_finsetProd _ fun i _ => (ce i).pow (a.1 i).val).congr fun d => (MonoidHom.finsetProd_apply (fun i => e i ^ (a.1 i).val) _ d).symm) fun d m => (r1_z _).1 ((t d).trans (congrFun a.2 (.inl ⟨d, m⟩)))
      refine (congrArg (· ∈ LinearMap.range (L x)) (funext fun y => ?_)).mpr (r2 ⟨_, l, c, rfl⟩)
      refine ((t _).symm.trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((r1_z _).2 (k y _ rfl)))).symm).trans ?_
      simp only [hL, finprod_eq_prod_of_fintype, toAdd_prod, map_sum, Pi.one_apply, one_mul]
      rfl) ((injective_iff_map_eq_zero _).2 fun a o => Subtype.ext (funext fun i => by
        simpa using (r1_z _).2 (ind (fun i => (a.1 i).val) (fun d m => (r1_z _).1 (by
          rw [← hE, ← mul_inv_cancel_left (σ d) d, ad]
          exact (congrArg₂ _ (congrFun a.2 (.inr d)) (congrFun (congrArg Subtype.val o) ⟨⟨_, (QuotientGroup.eq (s := O.toSubgroup.subgroupOf P.toSubgroup)).1 (σ2 d ⟨d, m, rfl⟩)⟩, mul_mem (inv_mem (σ1 d ⟨d, m, rfl⟩)) m⟩)).trans (add_zero 0))) i)))
    have r4 := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft _ _ (Sum.elim (Subtype.val : s → _) σ) ∘ₗ E)
    have r5 := (LinearMap.range (LinearMap.funLeft _ _ (Sum.elim (Subtype.val : s → _) σ) ∘ₗ E)).finrank_le
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_sum, Fintype.card_coe, A] at r3 r4 r5
    omega
  let B : Submodule (ZMod p) (G → ZMod p) := AddSubgroup.toZModSubmodule p ⟨⟨⟨{a | ∃ d : O.toSubgroup, d.1 ∈ J ∧ a = fun q => (l (MulAut.conjNormal q.out.1 d)).toAdd.toZMod}, by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩; exact ⟨a * a', mul_mem b b', funext fun q => by simp⟩⟩, 1, one_mem J, funext fun q => by simp⟩, by rintro _ ⟨a, b, rfl⟩; exact ⟨a⁻¹, inv_mem b, funext fun q => by simp⟩⟩
  have t : B = ⊤ := by
    by_contra n
    obtain ⟨f, f0, k⟩ := B.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 n)
    exact hl (fun q => f fun j => if q = j then 1 else 0) (fun o => f0 (LinearMap.ext fun z => by simp [f.pi_apply_eq_sum_univ z, show ∀ q, f _ = 0 from congrFun o])) (funext fun y => by
      simpa [hL, mul_comm] using (f.pi_apply_eq_sum_univ _).symm.trans (k ⟨y, y.2, rfl⟩))
  refine ⟨l, cl, fun g m => ?_⟩
  obtain ⟨x, a, b⟩ := t.ge (Submodule.mem_top (x := Pi.single ((⟨g, m⟩ : P.toSubgroup) : G) 1))
  refine ⟨x, a, fun f k => ?_⟩
  rw [← r1_z, ← map_conjNormal_eq_of_inv_mul_mem l (g := f) ((QuotientGroup.eq (s := O.toSubgroup.subgroupOf P.toSubgroup)).1 ((⟨f, k⟩ : P.toSubgroup) : G).out_eq), ← congrFun b, Pi.single_apply, ite_eq_right_iff, imp_iff_not one_ne_zero, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  rfl
end ProPGrothendieck.CurveTowers.X.E
