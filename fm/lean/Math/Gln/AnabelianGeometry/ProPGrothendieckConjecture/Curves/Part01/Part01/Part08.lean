import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.CurveTowers.G Multiplicative
theorem exists_normalized_hom_of_ne_one {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (e : G →* Multiplicative ℤ_[p]) (c : Continuous e) {o : G} (n : e o ≠ 1) :
    ∃ (u : G) (e' : G →* Multiplicative ℤ_[p]), Continuous e' ∧ e' u = ofAdd 1 ∧ ∀ d, e d = 1 → e' d = 1 := by
  obtain ⟨u, -, m⟩ := isCompact_univ.exists_isMaxOn ⟨o, trivial⟩ (f := fun d => ‖(e d).toAdd‖) (continuous_norm.comp (continuous_toAdd.comp c)).continuousOn
  have u0 : 0 < ‖((e u).toAdd : ℚ_[p])‖ := (norm_pos_iff.2 (show (e o).toAdd ≠ 0 from n)).trans_le (m trivial)
  let f : G → ℤ_[p] := fun d => ⟨((e d).toAdd : ℚ_[p]) / (e u).toAdd, by rw [norm_div]; exact (div_le_one u0).2 (m trivial)⟩
  refine ⟨u, MonoidHom.mk' (fun d => ofAdd (f d)) fun a b => Subtype.ext ?_, ?_, Subtype.ext (div_self (norm_pos_iff.1 u0)), fun d h => Subtype.ext ?_⟩
  · change ((e (a * b)).toAdd : ℚ_[p]) / _ = _ / _ + _ / _
    rw [map_mul, toAdd_mul, PadicInt.coe_add, add_div]
  · exact Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_toAdd.comp c)).div_const _) _
  · change ((e d).toAdd : ℚ_[p]) / _ = 0
    simp [h]
theorem exists_map_eq_ofAdd_one_and_forall_eq_one {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (l : G →* Multiplicative (ZMod p)) {d : G} (h : l d ≠ 1) : ∃ o, l o = ofAdd 1 ∧ ∀ g : G →* Multiplicative (ZMod p), g d = 1 → g o = 1 :=
  ⟨d ^ ((l d).toAdd⁻¹).val, toAdd.injective (by simp [inv_mul_cancel₀ (show (l d).toAdd ≠ 0 from h)]), fun g e => by simp [e]⟩
theorem card_character_subgroup_eq_prime {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (X : Subgroup (G →* Multiplicative (ZMod p))) (h : ∀ f ∈ X, ∀ g ∈ X, ∀ a b, f a = ofAdd 1 → g a = 1 → g b ≠ ofAdd 1) (n : X ≠ ⊥) : Nat.card X = p := by
  obtain ⟨⟨l, m⟩, n⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 n
  obtain ⟨d, hd⟩ := not_forall.1 fun o => n (Subtype.ext (MonoidHom.ext o))
  obtain ⟨a, ha, -⟩ := exists_map_eq_ofAdd_one_and_forall_eq_one l hd
  refine (Nat.card_eq_of_bijective (fun f : X => (f.1 a).toAdd) ⟨fun f g e => Subtype.ext (MonoidHom.ext fun b => by_contra fun o => ?_), fun c => ⟨⟨l, m⟩ ^ c.val, by simp [ha]⟩⟩).trans (Nat.card_zmod p)
  obtain ⟨b, hb, -⟩ := exists_map_eq_ofAdd_one_and_forall_eq_one (f / g).1 (d := b) (mt div_eq_one.1 o)
  exact h l m _ (f / g).2 a b ha (div_eq_one.2 e) hb
variable {p : ℕ} [hp : Fact p.Prime] (Y : Su p)
theorem exists_continuous_character_le_ker_ne_top {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (f : K →* Y.Q) (cf : Continuous f) (V : OpenNormalSubgroup Y.Q) (M : Subgroup K)
    (h : V.toSubgroup.comap f ≤ M) (n : M ≠ ⊤) : ∃ l : K →* Multiplicative (ZMod p), Continuous l ∧ M ≤ l.ker ∧ l.ker ≠ ⊤ := by
  obtain ⟨e, he⟩ := Y.pro V.toOpenSubgroup
  let φ := ((QuotientGroup.mk' V.toSubgroup).comp f).rangeRestrict
  have k : φ.ker ≤ M := by
    rwa [MonoidHom.ker_rangeRestrict, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  obtain ⟨ψ, a, b⟩ := HyperbolicCurves.gr_char (((IsPGroup.of_card (G := Y.Q ⧸ V.toSubgroup) he)).to_subgroup _) (K := M.map φ) fun o => n (by
    rw [← Subgroup.comap_map_eq_self k, o, Subgroup.comap_top])
  have c : M ≤ (ψ.comp φ).ker := Subgroup.map_le_iff_le_comap.1 a
  refine ⟨ψ.comp φ, continuous_of_continuousAt_one _ (continuousAt_const (y := 1) |>.congr ?_), c, fun o => b (top_unique fun x _ => ?_)⟩
  · filter_upwards [(V.isOpen.preimage cf).mem_nhds (x := 1) (by simp [one_mem])] with x hx using (c (h hx)).symm
  · obtain ⟨y, rfl⟩ := MonoidHom.rangeRestrict_surjective _ x
    exact o.ge (Subgroup.mem_top y)
def bfL (I O : Subgroup Y.Q) : Subgroup (O →* Multiplicative (ZMod p)) where
  carrier := {l | Continuous l ∧ ∀ d : O, d.1 ∈ I → l d = 1}
  one_mem' := ⟨continuous_const, fun _ _ => rfl⟩
  mul_mem' a b := ⟨a.1.mul b.1, fun d m => by simp [a.2 d m, b.2 d m]⟩
  inv_mem' a := ⟨a.1.inv, fun d m => by simp [a.2 d m]⟩
theorem exists_retraction_rank_one_ker_eq (I : Subgroup Y.Q) (nI : I.Normal) (cI : IsClosed (I : Set Y.Q)) (hc : ∀ O : OpenSubgroup Y.Q, I ≤ O →
    Nat.card {l : O.toSubgroup →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : O.toSubgroup, d.1 ∈ I → l d = 1} = p) (S : OpenSubgroup Y.Q) (hS : S.toSubgroup ⊔ I = ⊤) :
    ∃ t, IsRetractionOfRank 1 t ∧ t.ker = I ∧ t.range ≤ S := by
  obtain ⟨z, hz⟩ := a6_sep hp.out (fun s : S.toSubgroup => (MonoidHom.eval (⟨s.1, trivial⟩ : (⊤ : Subgroup Y.Q))).ker) 1 (bfL Y I ⊤)
    (((hc ⊤ le_top).trans (pow_one p).symm).dvd) fun l m a => MonoidHom.ext fun x => by
      have : S.toSubgroup ⊔ I ≤ l.ker.map (Subgroup.subtype ⊤) := sup_le (fun s h => ⟨_, a ⟨s, h⟩, rfl⟩) fun s h => ⟨⟨s, trivial⟩, m.2 _ h, rfl⟩
      obtain ⟨y, b, c⟩ := this (hS.ge x.2)
      exact Subtype.ext c ▸ b
  let H := (Subgroup.closure (Set.range fun i => (z i : Y.Q))).topologicalClosure
  have mn : ∀ K : Subgroup Y.Q, IsClosed (K : Set Y.Q) → (∀ i, (z i).1 ∈ K) → H ≤ K := fun K c a =>
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 a)) c
  have zH : ∀ i, (z i).1 ∈ H := fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  have cH : IsClosed (H : Set Y.Q) := Subgroup.isClosed_topologicalClosure _
  have : CompactSpace H := isCompact_iff_compactSpace.1 cH.isCompact
  let π := (QuotientGroup.mk' I).comp H.subtype
  have cπ : Continuous π := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have cl : ∀ U : Subgroup H, IsClosed (U : Set H) → IsClosed ((U.map π).comap (QuotientGroup.mk' I) : Set Y.Q) := fun U c =>
    (c.isCompact.image cπ).isClosed.preimage QuotientGroup.continuous_mk
  have le : ∀ U : Subgroup H, I ≤ (U.map π).comap (QuotientGroup.mk' I) := fun U => (QuotientGroup.ker_mk' I).ge.trans (MonoidHom.ker_le_comap _ _)
  have sj : Function.Surjective π := by
    have e := ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, cl ⊤ isClosed_univ⟩
    have t : ((⊤ : Subgroup H).map π).comap (QuotientGroup.mk' I) = ⊤ := e.trans (sInf_eq_top.2 fun N ⟨o, hN⟩ => by
      by_contra n
      obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o N.one_mem
      obtain ⟨l, c, a, b⟩ := exists_continuous_character_le_ker_ne_top Y (.id _) continuous_id V N hV n
      have := hz (l.comp (Subgroup.subtype ⊤)) ⟨c.comp continuous_subtype_val, fun d m => a (hN (le ⊤ m))⟩ fun i => a (hN ⟨⟨_, zH i⟩, trivial, rfl⟩)
      exact b (top_unique fun x _ => (DFunLike.congr_fun this ⟨x, trivial⟩ :)))
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, -, h⟩ := t.ge (Subgroup.mem_top x)
    exact ⟨y, h⟩
  have ij : Function.Injective π := (injective_iff_map_eq_one π).2 fun n hn => by
    by_contra n1
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := n.1)) fun o => n1 (Subtype.ext (Eq.symm o))
    let U := π.ker ⊔ V.toSubgroup.comap H.subtype
    have oU : IsOpen (U : Set H) := Subgroup.isOpen_mono le_sup_right (V.isOpen.preimage continuous_subtype_val)
    have := U.quotient_finite_of_isOpen oU
    have := U.finiteIndex_of_finite_quotient
    let O := (U.map π).comap (QuotientGroup.mk' I)
    have ix : O.index = U.index := by
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective I), ← Subgroup.index_comap_of_surjective _ sj, Subgroup.comap_map_eq_self le_sup_left]
    have : O.FiniteIndex := ⟨ix ▸ Subgroup.FiniteIndex.index_ne_zero⟩
    have c := hc ⟨O, O.isOpen_of_isClosed_of_finiteIndex (cl U (U.isClosed_of_isOpen oU))⟩ (le U)
    obtain ⟨f, b⟩ := card_continuous_characters_mul_pow_index_le (A := Multiplicative (ZMod p)) (fun i => (⟨_, zH i⟩ : H)) (fun K k a => top_unique fun x _ => by
      obtain ⟨y, s, t⟩ := mn (K.map H.subtype) (k.isCompact.image continuous_subtype_val).isClosed (fun i => ⟨_, a i, rfl⟩) x.2
      exact Subtype.ext t ▸ s) U oU
    rw [Nat.card_congr toAdd, Nat.card_zmod, mul_one, pow_succ'] at b
    let j : U →* O := (H.subtype.comp U.subtype).codRestrict O fun u => ⟨u.1, u.2, rfl⟩
    have cj : Continuous j := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    let ρ : bfL Y I O → {l : U →* Multiplicative (ZMod p) // Continuous l} := fun l => ⟨l.1.comp j, l.2.1.comp cj⟩
    have iρ : Function.Injective ρ := fun l m e => Subtype.ext (MonoidHom.ext fun o => by
      obtain ⟨u, s, t⟩ := o.2
      have r : ((j ⟨u, s⟩)⁻¹ * o).1 ∈ I := QuotientGroup.eq.1 t
      have r' : l.1 (j ⟨u, s⟩) = m.1 (j ⟨u, s⟩) := DFunLike.congr_fun (congrArg Subtype.val e) ⟨u, s⟩
      rw [← mul_inv_cancel_left (j ⟨u, s⟩) o, map_mul, map_mul m.1, l.2.2 _ r, m.2.2 _ r, r'])
    have bρ := iρ.bijective_of_nat_card_le ((Nat.le_of_mul_le_mul_right b (pow_pos hp.out.pos _)).trans c.ge)
    obtain ⟨l, c, a, b⟩ := exists_continuous_character_le_ker_ne_top Y (H.subtype.comp U.subtype) (continuous_subtype_val.comp continuous_subtype_val) V _ le_rfl fun o =>
      hV (o.ge (Subgroup.mem_top ⟨n, Subgroup.mem_sup_left hn⟩)) rfl
    obtain ⟨m, hm⟩ := bρ.2 ⟨l, c⟩
    obtain rfl : m.1.comp j = l := congrArg Subtype.val hm
    have : U ≤ (m.1.comp j).ker.map U.subtype := sup_le (fun s h => ⟨⟨s, Subgroup.mem_sup_left h⟩, m.2.2 _ ((QuotientGroup.eq_one_iff _).1 h), rfl⟩)
      fun s h => ⟨⟨s, Subgroup.mem_sup_right h⟩, a h, rfl⟩
    refine b (top_unique fun x _ => ?_)
    obtain ⟨y, s, t⟩ := this x.2
    exact Subtype.ext t ▸ s
  let E := MulEquiv.ofBijective π ⟨ij, sj⟩
  have cE : Continuous E.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) cπ
  let t := (H.subtype.comp E.symm.toMonoidHom).comp (QuotientGroup.mk' I)
  have fx : ∀ h : H, t h = h := fun h => congrArg Subtype.val (E.symm_apply_apply h)
  have r : t.range = H := le_antisymm (by rintro _ ⟨x, rfl⟩; exact Subtype.prop _) fun h m => ⟨h, fx ⟨h, m⟩⟩
  refine ⟨t, ⟨continuous_subtype_val.comp (cE.comp QuotientGroup.continuous_mk), fun y => fx _, _, congrArg _ r⟩, ?_, r.le.trans (mn _ S.isClosed fun i => (z i).2)⟩
  ext x
  simp [t]
theorem mem_of_forall_openSubgroup_mem_of_isClosed (I : Subgroup Y.Q) (c : IsClosed (I : Set Y.Q)) {d : Y.Q} (h : ∀ U : OpenSubgroup Y.Q, I ≤ U → d ∈ U) : d ∈ I :=
  (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨I, c⟩).ge (Subgroup.mem_sInf.2 fun N ⟨o, hN⟩ => h ⟨N, o⟩ hN)
variable {Y} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
theorem normal_of_isClosed_of_cu_mem (U : Subgroup Y.Q) (c : IsClosed (U : Set Y.Q)) (h : ∀ i q, cu S i q ∈ U) : U.Normal := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := U.normalCore_isClosed c
  let π := QuotientGroup.mk' U.normalCore
  have cπ : Continuous π := QuotientGroup.continuous_mk
  have a : ∀ i, π (S.c i (ofAdd 1)) = 1 := fun i => (QuotientGroup.eq_one_iff _).2 (h i)
  have b : Commute (π (S.a 0)) (π (S.b 0)) := by
    have := CuspidalExtension.map_rel S.a S.b (fun i => S.c i (ofAdd 1)) π
    rw [S.one, map_one] at this
    simp only [a, CuspidalExtension.rel] at this
    exact commutatorElement_eq_one_iff_commute.1 (by simpa [commutatorElement_def] using this.symm)
  have k : ∀ x, Commute (π x) (π (S.a 0)) → Commute (π x) (π (S.b 0)) → ∀ y, Commute (π x) (π y) := fun x s t y =>
    mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_ext_of_topological_generators S.dense ((MulAut.conj (π x)).toMonoidHom.comp π) π ((continuous_const.mul cπ).mul continuous_const) cπ (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · rw [Subsingleton.elim i 0]; exact s.mul_inv_cancel
      · rw [Subsingleton.elim i 0]; exact t.mul_inv_cancel
      · simp [a])) y)
  refine ⟨fun n m g => ?_⟩
  have : π (g * n * g⁻¹ * n⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, (k g (k _ rfl b g).symm (k _ b.symm rfl g).symm n).mul_inv_cancel, mul_inv_cancel]
  simpa using mul_mem (U.normalCore_le ((QuotientGroup.eq_one_iff _).1 this)) m
theorem exists_two_independent_classes_trivial_on_cusps (U : OpenSubgroup Y.Q) : ∃ (e : Fin 2 → U.toSubgroup →* Multiplicative ℤ_[p]) (a b : U.toSubgroup), (∀ j, Continuous (e j) ∧ ∀ i q t (d : U.toSubgroup), d = q * S.c i t * q⁻¹ → e j d = 1) ∧
    e 0 a = ofAdd 1 ∧ e 1 a = 1 ∧ e 1 b = ofAdd 1 := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have z := CuspidalExtension.surfaceGroupBasicProperties_holds.2.2.1 p
  have := z.1
  have ex : ∀ u w, ∃ l : Y.Q →ₜ* Multiplicative ℤ_[p], l (S.a 0) = u ∧ l (S.b 0) = w ∧ ∀ i q t, l (q * S.c i t * q⁻¹) = 1 := fun u w => by
    obtain ⟨l, ⟨a, b, c⟩, -⟩ := CuspidalExtension.surfaceGroupBasicProperties_holds.2.1 p _ _ _ S (Multiplicative ℤ_[p]) z.2.1 (fun _ => u) (fun _ => w) (fun _ => 1) (by simp [CuspidalExtension.rel])
    refine ⟨l, a 0, b 0, fun i q t => ?_⟩
    have : l (S.c i t) = 1 := DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (l.comp (S.c i)).toMonoidHom 1 (l.comp (S.c i)).continuous continuous_const (c i)) t
    simp [this]
  obtain ⟨α, a1, a2, a3⟩ := ex (ofAdd 1) 1
  obtain ⟨β, -, b2, b3⟩ := ex 1 (ofAdd 1)
  have ix : U.toSubgroup.index ≠ 0 := (Y.pro U).elim fun _ e => e ▸ pow_ne_zero _ hp.out.ne_zero
  have n1 : ∀ n : ℕ, 0 < n → ofAdd (1 : ℤ_[p]) ^ n ≠ 1 := fun n o h => o.ne' (by simpa using congrArg toAdd h)
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ix (S.a 0)
  obtain ⟨k, k0, -, hk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ix (S.b 0)
  obtain ⟨a, e, e1, e2, e3⟩ := exists_normalized_hom_of_ne_one (α.toMonoidHom.comp U.toSubgroup.subtype) (α.continuous.comp continuous_subtype_val) (o := ⟨_, hn⟩) (by
    change α (_ ^ n) ≠ 1
    rw [map_pow, a1]; exact n1 n n0)
  let g : U.toSubgroup →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => β d / ofAdd ((β a).toAdd * (e d).toAdd)) fun s t => by
    rw [Subgroup.coe_mul, map_mul β, map_mul e, toAdd_mul, mul_add, ofAdd_add, mul_div_mul_comm]
  have g1 : ∀ d, α d.1 = 1 → g d = β d := fun d h => by simp [g, e3 d h]
  obtain ⟨b, f, f1, f2, f3⟩ := exists_normalized_hom_of_ne_one g (by dsimp only [g, MonoidHom.mk'_apply]; change Continuous fun d : U.toSubgroup => β d / ofAdd ((β a).toAdd * (e d).toAdd); fun_prop) (o := ⟨_, hk⟩) (by
    rw [g1 _ (by rw [map_pow, a2, one_pow]), map_pow, b2]; exact n1 k k0)
  exact ⟨![e, f], a, b, Fin.forall_fin_two.2 ⟨⟨e1, fun i q t d h => e3 d ((congrArg α h).trans (a3 i q t))⟩, f1,
    fun i q t d h => f3 d (by rw [g1 d (by rw [h, a3]), h, b3])⟩, e2, f3 a (by simp [g, e2]), f2⟩
end ProPGrothendieck.CurveTowers.A.P
