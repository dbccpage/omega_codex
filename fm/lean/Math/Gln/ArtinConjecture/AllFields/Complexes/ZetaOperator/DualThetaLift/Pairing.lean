import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.TrivialModuleCorrespondence
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable {G E T : Type} [Group G] [TopologicalSpace T] [T2Space T] {D : Dat n K R G E T} {H : Hyp n R X S} {a : GA K n × GA K 1} {f : GA K n → H.W}

theorem not_bd (lev : IsLev p S) {r : List (FibreVertex₂ K n × SubspaceFlagVertex K n)} {y} (h : y ∈ invOn n S) (s : y ∈ (X.site n n R).supp (r.map pairUp)) :
    ¬ (fib K n n).bd (r.map Prod.fst) := by
  have k (F F' : CoordSubspace K n) (e : F' = ⊥ ∨ F' = ⊤) (sh : Shares (r.map Prod.fst) (F, Module.finrank K F')) : Module.finrank K F = Module.finrank K F' := by
    obtain ⟨v, m, -⟩ := EndAndLeviPositions.sides X lev
    have st := s (F, F') (List.forall_mem_map.2 fun x m => ⟨sh _ (List.mem_map_of_mem m), e.imp_right .inl⟩)
    have c : Carries S n y 1 (onS S y) := fun v m i j _ => by
      have : ((onS S y)⁻¹.val * y * (1 : GA K n).val).map (ev v) = 1 := by
        simp only [Matrix.map_mul, map_ev_eq_evG_onS lev h m, ← val_evalGL]; simp [-coe_units_inv]
      exact (congrFun₂ this i j).trans (by simp [one_apply, Fin.ext_iff])
    simpa only [X.card_pos] using congrArg Finset.card (X.pos_stable c (fun v _ => st v trivial) lev m)
  rintro ⟨F, ⟨ne, sh⟩ | ⟨ne, sh⟩⟩
  · exact ne (by simpa using k F ⊥ (.inl rfl) (by simpa))
  · exact ne (Submodule.eq_of_le_of_finrank_eq le_top (k F ⊤ (.inr rfl) (by simpa)))

theorem lattice_zker_eq_zsec_mul_ori_smul (lev : IsLev p S) {la : (Af K)ˣ → R} (hl : IsClassFn S la) (hf : f ∈ H.atLat a) (a₁ y) :
    X.zetaKernel S (cong p K n) stdTest la f (a₁, y) = (zetaCorrespondence₃ X S a.1 la (a₁, y) * X.orientationGenerator R a₁ (onS S y * a₁)) • f (mix S (onS S y * a₁, a.1)) := by
  rw [zsec_mk_eq_ite hl]
  by_cases h : y ∈ invOn n S
  swap
  · refine (finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun e => h ?_).trans (by simp [h])
    exact (invOn_mul 1 a₁).1 (by simpa using (mem_invOn_and_onS_eq_part e.symm).1)
  have k : idem S • (y * a₁.val) = idem S • (onS S y * a₁).val := on_iff.2 fun v m => by simp [map_ev_eq_evG_onS lev h m, val_evalGL]
  simp only [Side.zetaKernel, k, ← part_eq_iff]
  rw [finsum_eq_single _ (mix S (onS S y * a₁, a.1) : GA K n ⧸ (cong p K n).map (part Sᶜ))]
  · obtain ⟨⟨_, u, m, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul ((cong p K n).map (part Sᶜ)) (mix S (onS S y * a₁, a.1))
    rw [e, if_pos (by simp [mix_eq, part_part]), hf.1.2.1 u m, mul_right_comm]
    congr 2
    · rw [stdTest_off, mul_ite, mul_one, mul_zero]
      refine if_congr ?_ ((classFn_mul_cls_of_mem_lat (X := X) hl (Lat.of_cong m) _).symm.trans (congrArg la ?_)) rfl
      · rw [← intOff_left (p := p) (u := a.1⁻¹ * (mix S (onS S y * a₁, a.1) * part Sᶜ u)) (Lat.mem.2 (by simpa [mix_eq, part_part] using part_mem_cong _ m))]
        simp [h, mul_assoc, -coe_units_inv]
      · refine idele_ext fun v => Additive.ofMul.injective ?_
        by_cases m : v ∈ S <;> by_cases l : v ∈ X.P <;> simp [m, l, evG_onS_of_notMem lev h] <;> abel
    · refine congrArg Units.val (congrArg (Units.map _) (congrArg (⇑(Classical.epsilon (IsEps (K := K) p))) (idele_ext fun v => ?_)))
      by_cases l : v ∈ X.P
      · simp [l, lev.wild (X.nonempty.2.1 l), mul_comm]
      · simp [l]
  · refine fun x ne => ite_eq_right_iff.2 fun e => smul_eq_zero_of_right _ (hf.2 _ fun m => ne ?_)
    refine (QuotientGroup.out_eq' x).symm.trans (Eq.symm (QuotientGroup.eq.2 (Subgroup.mem_map.2 ⟨_, Lat.mem.1 m, ga_ext fun v => ?_⟩)))
    replace e := congrArg (evG v) e
    by_cases m : v ∈ S <;> simp [m] at e ⊢
    simp [e, mul_assoc]

variable (H f) in
abbrev zone : Pt n n K → H.W := X.zetaKernel (R := R) S (cong p K n) stdTest 1 f

theorem zker_eq_zsec_smul_zone (lev : IsLev p S) {la : (Af K)ˣ → R} (hl : IsClassFn S la) (hf : f ∈ H.atLat a) (a₁ y) :
    X.zetaKernel S (cong p K n) stdTest la f (a₁, y) = zetaCorrespondence₃ X S a.1 la (a₁, y) • zone H f (a₁, y) := by
  rw [zone, lattice_zker_eq_zsec_mul_ori_smul lev hl hf, lattice_zker_eq_zsec_mul_ori_smul lev isClassFn_one hf, zsec_mk_eq_ite hl, zsec_mk_eq_ite isClassFn_one]
  split_ifs <;> simp [mul_smul]

theorem isTransfer_one (h : H.Ok 1) : X.IsTransfer (X.allow S H.𝓘) (coef S (cong p K n) H.π) H.low (.id _) id (zone H) (X.zetaLattice S (cong p K n)) :=
  have : NeZero n := ⟨h.pos⟩
  (Side.isStdZ (c := 0) h.lev h.nil ⟨⟨rfl, fun _ _ => .zero, by simp, by simp⟩, by simp, by simp⟩ isClassFn_one).isTransfer le_rfl (X.isSupp_allow h.lev)

namespace Dat.Ok
variable (o : D.Ok X) (h : H.Ok 1) (g : ℕ) {c : List (FlagBorelPoint n K E) → Set T → R} (hc : (D.site X).IsCochain c) (hf : f ∈ coef S (cong p K n) H.π)
  {x : AdelicLatticeSpace p n S × T → R} {r t : List (FlagBorelPoint n K E)}
include o h hf

theorem smul_zone_mem_tests (m : IsSch (D.dom p S) x) : (fun z : GA K n × T => x (z.1, z.2) • zone H f (z.1, D.pr z.2)) ∈ schwartzTensor T (coef S (cong p K n) H.π) := by
  have fin := bdd_finite (schwartzOn_le_bddOn (R := R) m) (ℓ := fun z => (z.1, zl X S default (z.1, D.pr z.2))) fun z k => by
    filter_upwards [((continuous_id.prodMap o.continuous_auxiliary).tendsto z).eventually (eventually_zl_eq (X := X) (z := (z.1, D.pr z.2)) h.lev k default),
      ((isOpen_discrete {z.1}).preimage continuous_fst).mem_nhds rfl] with x a b using Prod.ext b a
  let k (A) := {z : Pt n n K | [default].map (X.zetaLattice S (cong p K n) · z) = [A]}.indicator (zone H f)
  have e : (fun z : GA K n × T => x (z.1, z.2) • zone H f (z.1, D.pr z.2)) =
      ∑ i ∈ fin.toFinset, fun z : GA K n × T => x (i.1, z.2) • if i.1.out⁻¹ * z.1 ∈ lat p n S then k i.2 (z.1, D.pr z.2) else 0 := by
    ext z
    simp only [Finset.sum_apply, ← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [Finset.sum_eq_single ((z.1 : AdelicLatticeSpace p n S), zl X S default (z.1, D.pr z.2))]
    · simp [k, zl_mk_eq_zlat]
    · exact fun i _ ne => smul_eq_zero_of_right _ (ite_eq_right_iff.2 fun e => Set.indicator_of_notMem (fun l => ne (Prod.ext e (by simpa [zl_mk_eq_zlat, eq_comm] using l))) _)
    · exact fun ne => smul_eq_zero_of_left (by_contra fun l => ne (fin.mem_toFinset.2 ⟨_, l, rfl⟩)) _
  rw [e]
  refine sum_mem fun i _ => ?_
  obtain ⟨a, b⟩ := mem_schwartzTensor.1 ((isTransfer_one h).sub [default] (by simp) f hf [i.2])
  have s := (m.precomp (Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (g := Prod.mk i.1) (fun _ => rfl) continuous_snd (by fun_prop))).mono (Set.subset_univ _)
  exact mem_schwartzTensor.2 ⟨s.of_le (s.smooth.comp₂ (a.smooth.comp_continuous o.continuous_auxiliary) fun r F z => r • if i.1.out⁻¹ * z ∈ lat p n S then F z else 0) fun y e => by ext; simp [e],
    fun y => Submodule.smul_mem _ (x (i.1, y)) (Lat.cut_mem (b (D.pr y)) _)⟩

theorem isSchwartz_smul_zone (m : IsSch (D.dom p S) x) (a₁ : GA K n) : IsSch .univ fun y => x (a₁, y) • zone H f (a₁, D.pr y) := isSch_section_of_mem_tests (o.smul_zone_mem_tests h hf m) a₁

include hc

theorem push_mem (m : IsSch (D.dom p S) x) (t) : D.push X S c f t x ∈ coef S (cong p K n) H.π := by
  unfold Dat.push
  split_ifs with k
  exacts [integ_section_mem_of_mem_tests (hc.dist t k) (o.smul_zone_mem_tests h hf m) fun _ _ => trivial, zero_mem _]

theorem push_zero (m : IsSch (D.dom p S) x) {a₁ : GA K n} (z : ∀ y ∈ (D.site X).supp t, x (a₁, y) • zone H f (a₁, D.pr y) = 0) : D.push X S c f t x a₁ = 0 :=
  ite_eq_right_iff.2 fun k => integ_eq_zero (o.isSchwartz_smul_zone h hf m a₁) fun U u l => hc.supp t U k u (Set.disjoint_left.2 fun y a b => l a (z y b))

theorem push_null (m : IsSch (D.dom p S) x) (z : x ∈ (D.sys X S).null t) : D.push X S c f t x = 0 := funext fun a₁ =>
  o.push_zero h hc hf m fun y k => smul_eq_zero_of_left (by_contra fun ne => ne (z _ ⟨by
    have := not_bd (R := R) (X := X) h.lev (r := t.map Prod.fst) (m.sub ne) (by rw [List.map_map]; exact k.2)
    rwa [List.map_map] at this, k.1⟩)) _

theorem push_move (m : IsSch (D.dom p S) x) (γ : G) :
    D.push X S c (H.low.ρ (D.q γ).2 f) (t.map (D.move γ)) ((D.sys X S).ρ γ x) = H.low.ρ (D.q γ).1 (D.push X S c f t x) := by
  refine funext fun a₁ => if_ctx_congr ?_ (fun k => ?_) fun _ => rfl
  · rw [map_snd]
    exact ⟨fun k => by simpa [Function.comp_def, ← o.act_mul, o.act_one] using o.allowed_act γ⁻¹ _ k, o.allowed_act γ _⟩
  have s := o.isSchwartz_smul_zone h hf m ((X.emb (D.q γ).1)⁻¹ * a₁)
  have di := (hc.dist (t.map (D.move γ)) (show D.allowed _ from map_snd (D := D) γ t ▸ o.allowed_act γ _ k)).image (O := .univ) (o.homeo γ) (Set.mapsTo_univ _ _)
  refine .trans ?_ (integ_congr s fun U u _ => hc.sym _ ⟨γ, rfl⟩ t U k u)
  refine .trans ?_ ((integ_smul di s _).trans (integ_mul_left di.empty s _).symm)
  rw [← integ_image (o.homeo γ).surjective]
  refine congrArg _ (funext fun y => ?_)
  have e := congrFun ((isTransfer_one h).eqv (D.q γ).1 (D.q γ).2 default f hf) (a₁, D.pr (D.mv γ y))
  refine (congrArg _ e.symm).trans ?_
  simp [homeo, Dat.sys, mvPt, Side.mv, o.map_action_compat, ← o.mv_mul, o.mv_one, ← mvMat_mul, mvMat_one, smul_smul]
  ring_nf

theorem isCap' : (D.cov X S).IsCap H.low (fun γ => (D.q γ).1) (forget ·.1) g (D.push X S c f) where
  act γ i := show Vx.map _ _ (Vx.map _ _ _) = Vx.map _ _ (Vx.map _ _ _) by ext1 <;> simp [Set.image_image]
  lin t _ := .of_comb fun r x a y b => funext fun a₁ => by
    simp only [Dat.push, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]
    split_ifs with k
    · have s := o.isSchwartz_smul_zone h hf (D.isSch (X := X) a) a₁
      rw [integ_add (hc.dist t k) (s.const_smul r) (o.isSchwartz_smul_zone h hf (D.isSch (X := X) b) a₁), integ_smul (hc.dist t k) s]
    · simp
  eqv γ t _ x m := by
    have := o.push_move h hc hf (D.isSch (X := X) m) γ (t := t)
    rwa [show (D.q γ).2 = 1 from γ.2, X.valid_sys.ρ_one] at this
  sub s t _ _ x m := o.push_mem h hc hf (D.isSch (X := X) m) t
  null s t l e x m z := by rw [o.push_null h hc hf (D.isSch (X := X) m) (o.valid.null_anti (List.ne_nil_of_length_eq_add_one e) l z)]; exact zero_mem _

omit hf in
theorem isCap (hf : f ∈ H.atLat a) : (D.cov X S).IsCap H.low (fun γ => (D.q γ).1) (forget ·.1) g (D.push X S c f) := o.isCap' h g hc hf.1

theorem pair_of (m : x ∈ (D.cov X S).sub r) :
    D.pair H g c f (Sys.of _ r x) = H.low.of ((r.take (r.length - g)).map (forget ·.1)) (D.push X S c f (r.drop (r.length - (g + 1))) x) :=
  (o.isCap' h g hc hf).cap_of o.valid_cov X.valid_sys m

omit h hc hf in
theorem cob_push (k : D.allowed (t.map Prod.snd)) (a₁ : GA K n) :
    cob (D.push X S c f · x) t a₁ = cob (fun t => integ (c t) fun y => x (a₁, y) • zone H f (a₁, D.pr y)) t :=
  (ArtinSoluble.Z.K.cob_apply ..).trans (ArtinSoluble.Z.K.cob_congr fun _ l _ => if_pos (o.anti (List.map_subset _ l) k))

omit hc in
theorem isHom_pair (hc : (D.site X).IsCocycle g c) : IsHom (-g) (D.pair H g c f) := by
  refine Sys.IsCocycle.isHom ⟨o.isCap' h g hc.1 hf, fun s t l e x m => ?_⟩ o.valid_cov X.valid_sys
  by_cases z : x ∈ (D.cov X S).null s
  · exact ArtinSoluble.Z.K.cob_mem fun u k _ => (o.isCap' h g hc.1 hf).null s u (List.Subset.trans k l) (by omega) x m z
  obtain rfl | ⟨⟨-, b | k⟩, m⟩ := (mem_sub (X := X)).1 m
  · exact (z (zero_mem _)).elim
  · exact (z fun _ k => (k.1 b).elim).elim
  replace k := o.anti (List.map_subset _ l) k
  refine fun a₁ _ => (o.cob_push k a₁).trans ?_
  rw [← integ_cob (fun u l => hc.dist u (o.anti (List.map_subset _ l) k)) (o.isSchwartz_smul_zone h hf m a₁)]
  exact integ_eq_zero (o.isSchwartz_smul_zone h hf m a₁) fun U u _ => hc.closed t U k u

theorem pair_comb (e : R) {f'} (hf' : f' ∈ coef S (cong p K n) H.π) : D.pair H g c (e • f + f') = e • D.pair H g c f + D.pair H g c f' := by
  refine Sys.hom_ext fun r _ x m => ?_
  have s := D.isSch (X := X) m
  rw [LinearMap.add_apply, LinearMap.smul_apply, o.pair_of h g hc hf m, o.pair_of h g hc hf' m, o.pair_of h g hc (add_mem (Submodule.smul_mem _ e hf) hf') m,
    ← (H.low.isCo_of.lin _).comb e (o.push_mem h hc hf s _) (o.push_mem h hc hf' s _)]
  refine congrArg _ (funext fun a₁ => ?_)
  have l := ((isTransfer_one h).lin [default] (by simp)).comb e hf hf'
  simp only [Dat.push, l, Pi.add_apply, Pi.smul_apply, smul_add, ← smul_comm e]
  split_ifs with k
  · have a := o.isSchwartz_smul_zone h hf s a₁
    rw [integ_add (hc.dist _ k) (a.const_smul e) (o.isSchwartz_smul_zone h hf' s a₁), integ_smul (hc.dist _ k) a]
  · simp

theorem pair_move (γ : G) (m : x ∈ (D.cov X S).sub r) :
    D.pair H g c (H.low.ρ (D.q γ).2 f) (Sys.of _ (r.map (D.move γ)) ((D.sys X S).ρ γ x)) = D.pair H g c f (Sys.of _ r x) := by
  have v : H.low.Valid := X.valid_sys
  rw [o.pair_of h g hc hf m, o.pair_of (r := r.map (D.move γ)) h g hc (v.sub_act _ [] f hf) (o.valid.sub_act γ r x m), ← List.map_drop, ← List.map_take,
    o.push_move h hc hf (D.isSch (X := X) m), ← v.of_act (D.q γ).1 (o.push_mem h hc hf (D.isSch (X := X) m) _), List.length_map, List.map_map, List.map_map]
  congr 2
  exact funext fun _ => show Vx.map _ _ (Vx.map _ _ _) = Vx.map _ _ (Vx.map _ _ _) by ext1 <;> simp [Set.image_image]

theorem pair_null {s : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1)} (z : f ∈ H.low.null (s.map Prod.fst)) : D.above X S {v | v.fl ∈ s.map (·.1.fl)} ≤ LinearMap.ker (D.pair H g c f) := by
  have : NeZero n := ⟨h.pos⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, x, l, rfl⟩
  by_cases e : r = [] ∨ x ∉ (D.cov X S).sub r ∨ x ∈ (D.cov X S).null r
  · rw [Sys.of_eq_zero e]; exact zero_mem _
  push Not at e
  obtain ⟨⟨ok, -⟩, m⟩ := ((mem_sub (X := X)).1 e.2.1).resolve_left fun k => e.2.2 (k ▸ zero_mem _)
  refine (o.pair_of h g hc hf e.2.1).trans (X.valid_sys.of_null_le (fun a₁ al => ?_) (List.map_subset _ (List.take_subset ..)))
  refine o.push_zero h hc hf m fun y k => smul_eq_zero_of_right _ ?_
  have z' : f ∈ H.low.null ((r.map Prod.fst).map Prod.snd) := fun a k => z a fun F sh => k F (by
    simp only [Shares, List.forall_mem_map] at sh ⊢
    intro i m
    obtain ⟨j, m, e⟩ := List.mem_map.1 (l i m)
    exact e ▸ sh j m)
  refine Set.indicator_apply_eq_zero.1 ((isTransfer_one h).isPull.null _ f hf _ (r.map Prod.fst) (by simpa using e.1) (by rwa [List.map_map]) (List.Subset.refl _) (.inr z')
    (a₁, D.pr y) ⟨by simp only [List.map_map]; exact al, fun F sh => k.2 F ?_⟩) rfl
  simp only [List.map_map] at sh
  exact Cut.shares_anti (List.map_subset _ (List.drop_subset ..)) sh

end ArtinAllFields.Zeta.DualThetaLift.Dat.Ok
