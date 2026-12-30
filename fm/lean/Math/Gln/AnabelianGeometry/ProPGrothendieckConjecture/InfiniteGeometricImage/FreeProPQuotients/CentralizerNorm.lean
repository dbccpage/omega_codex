import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.TransferSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.NormVanishing

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Filter AbsoluteGrothendieck.SecondMomentDistributions PadicInt
open ProPGrothendieck.SO.U (IsUniversalNormHom IsFreeProPQuotient)
theorem c1_of (fc : FreeProPCentralizers) (d1 : D1) : C1 := by
  intro p hp B _ _ _ t pr de F o nF fr i b nb
  have tf : ∀ z ∈ F, z ^ p = 1 → z = 1 := fun z m e => by_contra fun n => (property_of_open_subgroup fc pr de o fr ⟨z, m⟩ fun q => n (congrArg Subtype.val q)).1 (Subtype.ext e)
  obtain ⟨dt, m, s, sC, cj, H⟩ := d1 p B t pr de F o nF fr i b nb
  have nf : ∀ c : B, b⁻¹ * c ∈ F → (c : B ⧸ F) ≠ 1 := fun c k q => nb (by simpa using mul_mem ((QuotientGroup.eq_one_iff c).1 q) (inv_mem k))
  have := QuotientGroup.discreteTopology o
  have := profinite_of_isClosed₃ (isClosed_of_isOpen F o)
  have sh : IsSmoothPrimaryTorsion p (1 : Representation ℤ B (ZMod p)) := sh_one fun m => ⟨1, by simp⟩
  refine fr_core pr de fun c z c1 c2 => ?_
  obtain ⟨v, lv, cv⟩ := (fz_z2 (pro_sub pr F) fr (sh.comp F.subtype continuous_subtype_val) (z.res _ continuous_subtype_val)).elim fun _ => exists_isCoboundaryOn_of_subtype
  obtain ⟨u, hu⟩ := dt _ 1 c sh z fun x k => by
    choose j hj using fun q : B ⧸ F => (d1_bi i (nf x k.2)).2 q⁻¹
    have r : ∀ g : B, g * x ^ (j g).1 ∈ F := fun g => (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, show (x : B ⧸ F) ^ (j g).1 = _ from hj g, mul_inv_cancel])
    refine ⟨fun g => v (g * x ^ (j g).1), lv.comp_continuous (f := fun g : centralizer {x} => (⟨_, r g⟩ : F)) ((continuous_subtype_val.mul ((continuous_of_discreteTopology (f := fun q => x ^ (j q).1)).comp
      (QuotientGroup.continuous_mk.comp continuous_subtype_val))).subtype_mk _), fun g _ h a => ?_⟩
    have e : g * x ^ (j g).1 * (h * x ^ (j h).1) = g * h * x ^ ((j g).1 + (j h).1) := by rw [pow_add, mul_assoc, ← mul_assoc _ h, ← (Commute.pow_right (mem_centralizer_singleton_iff.1 a) _).eq]; group
    have e' := tf _ (mul_mem (inv_mem (r (g * h))) (e ▸ mul_mem (r g) (r h))) (by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ((Commute.pow_pow_self x _ _).inv_left).mul_pow, inv_pow, pow_right_comm, pow_right_comm x (_ + _), k.1]; simp)
    have kx := fun n : ℕ => pow_mem (Subgroup.subset_closure k) n
    rw [← c1 g _ (kx _), ← c2 _ h _ (kx _), cv _ (r g) _ (r h), e, ← inv_mul_eq_one.1 e']; rfl
  obtain ⟨lu, cu⟩ := isCoboundaryOn_top_iff.1 hu
  replace cu : ∀ g h, u (g * h) = u g + u h - c g h := fun g h => by rw [cu]; simp
  have a1 : ∀ g, c g 1 = u 1 := fun g => by simpa [eq_sub_iff_add_eq] using cu g 1
  have a2 : ∀ g, c 1 g = u 1 := fun g => by simpa [eq_sub_iff_add_eq, add_comm] using cu 1 g
  let ε := (mulEquivOfPrimeCardEq (G := B ⧸ F) (G' := Multiplicative (ZMod p)) i (by simp)).toMonoidHom.comp (QuotientGroup.mk' F)
  have cε : Continuous ε := continuous_of_isOpen_ker (isOpen_mono (fun x k => by simp [ε, k]) o)
  obtain ⟨χ, cχ, eχ⟩ := H (fun j => (ε ^ ((u (s j) - u 1) / (ε (s j)).toAdd).val).comp (Subgroup.subtype _)) fun j => (cε.comp continuous_subtype_val).pow _
  refine ⟨fun g => u g - (χ g).toAdd, fun g w k => ?_, isCoboundaryOn_top_iff.2 ⟨lu.sub ((IsLocallyConstant.iff_continuous _).2 cχ), fun g h => by simp [cu]; ring⟩⟩
  induction k using closure_induction generalizing g with
  | one => rw [mul_one]
  | mul x y _ _ a b => rw [← mul_assoc]; exact (b _).trans (a _)
  | inv x _ a => simpa using (a (g * x⁻¹)).symm
  | mem x k =>
    obtain ⟨j, q, -⟩ := cj x k
    have n : (ε (s j)).toAdd ≠ 0 := fun q => nf _ (sC j).2 (by simpa [ε] using q)
    have e1 : (χ x).toAdd = u (s j) - u 1 := by rw [← isConj_iff_eq.1 (χ.map_isConj q), eχ j ⟨_, mem_centralizer_singleton_iff.2 rfl⟩]; simp [div_mul_cancel₀ _ n]
    obtain ⟨a, q⟩ := isConj_iff.1 q
    have e2 := (cu a (s j)).symm.trans ((congrArg u (mul_inv_eq_iff_eq_mul.1 q)).trans (cu x a))
    have := c2 a 1 _ (Subgroup.subset_closure (sC j))
    have := congrFun (c1 1 _ (Subgroup.subset_closure k)) a
    have := c2 g 1 _ (Subgroup.subset_closure k)
    simp only [one_mul, a1, a2, cu, map_mul, toAdd_mul] at *
    grind
variable {p : ℕ} {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
theorem freeQuotient_bot_of_dense_in_ker [CompactSpace G] [T2Space H] (π : G →* H) (c : Continuous π) (s : Function.Surjective π) {K : Subgroup G} (l : K ≤ π.ker) (l' : (π.ker : Set G) ⊆ _root_.closure K) (f : IsFreeProPQuotient p K) : IsFreeProPQuotient p (⊥ : Subgroup H) := f.imp fun n ⟨x, h⟩ => ⟨π ∘ x, fun P _ _ g α => by
  obtain ⟨t, ⟨a, b, e⟩, u⟩ := h P g α
  obtain ⟨σ, hσ⟩ := s.hasRightInverse
  have k := MonoidHom.liftOfRightInverse_comp π σ hσ ⟨t, l'.trans (closure_minimal b (a.isClosed_fiber 1))⟩
  obtain ⟨T, rfl⟩ : ∃ T : H →* P, T.comp π = t := ⟨_, k⟩
  exact ⟨T, ⟨fun W => (c.isClosedMap.isQuotientMap c s).isOpen_preimage.1 (a W), bot_le, e⟩, fun t' o => (MonoidHom.cancel_right s).1 (u _ ⟨o.1.comp_continuous c, fun y m => by simp [show π y = 1 from l m], o.2.2⟩)⟩⟩
theorem exists_cocycle_lift₂ [IsTopologicalGroup G] {M N : Type} [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ G M} {τ : Representation ℤ G N} (s : IsSmoothPrimaryTorsion p ρ) (π : M →+ N) (su : Function.Surjective π) (e : ∀ g m, π (ρ g m) = τ g (π m))
    {d : G → N} (z : Z1 ⊤ τ d) (h : ∀ c, Z2 (kr ρ π e) c → (∀ g k, d g = 0 → d k = 0 → c g k = 0) → ∃ u, IsCoboundaryOn ⊤ (kr ρ π e) c u) : ∃ y, Z1 ⊤ ρ y ∧ ∀ g, π (y g) = d g := by
  obtain ⟨ld, cd⟩ := z1_top.1 z
  obtain ⟨σ, hσ⟩ := su.hasRightInverse
  have l := ld.comp (σ · - σ 0)
  obtain ⟨c, hc, ec⟩ := exists_obstruction_twoCocycle (ρ := kr ρ π e) s π.ker.subtype Subtype.val_injective (fun _ _ => rfl) l fun g k => by simp [e, hσ _, cd]
  obtain ⟨v, hv⟩ := h c hc fun g l a b => Subtype.ext ((ec g l).trans (by simp [a, b, cd]))
  obtain ⟨lv, cv⟩ := isCoboundaryOn_top_iff.1 hv
  refine ⟨_, z1_top.2 ⟨l.sub (lv.comp Subtype.val), fun g k => ?_⟩, fun g => by simp [hσ _, show π (v g) = 0 from (v g).2]⟩
  have : _ = (v g : M) + ρ g (v k) - v (g * k) := (ec g k).symm.trans (congrArg Subtype.val (cv g k))
  simp only [Pi.sub_apply, Function.comp, map_sub] at this ⊢
  linear_combination (norm := abel) -this
theorem isSumOverFiniteGSet_of_centralizer [MeasureValuedCocycles.Pf G] {F : Subgroup G} (o : IsOpen (F : Set G)) {C : Set G} (dt : ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ G M) c, IsSmoothPrimaryTorsion p ρ → Z2 ρ c → (∀ s ∈ C, ∃ u, IsCoboundaryOn (centralizer {s}) ρ c u) → ∃ u, IsCoboundaryOn ⊤ ρ c u)
    {A : Type} [AddCommGroup A] [TopologicalSpace A] (tA : ∀ m : A, ∃ n, p ^ n • m = 0) {d : G → A} (z : Z1 ⊤ 1 d) (k : ∀ s ∈ C, ∀ g ∈ centralizer {s}, d g = 0) : IsSumOverFiniteGSet (G ⧸ F) d := by
  classical
  have := F.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (G ⧸ F)
  have := QuotientGroup.discreteTopology o
  obtain ⟨y, a, b⟩ := exists_cocycle_lift₂ (τ := 1) ((sh_one tA).fn (S := G ⧸ F)) (.mk' (∑ q, · q) fun _ _ => Finset.sum_add_distrib) (fun m => ⟨⟨Pi.single (1 : G) m, .of_discrete _⟩, by simp⟩) (fun g m => Equiv.sum_comp (toPerm g⁻¹) m) z
    fun c hc e => dt _ _ c ((sh_one tA).fn.kr _) hc fun s m => ⟨0, .const 0, fun g a l b => (e g l (k s m g a) (k s m l b)).trans (by simp)⟩
  exact ⟨fun g => y g, ⟨fun q => ((z1_top.1 a).1.comp (· q)).continuous, fun g k => DFunLike.congr_fun ((z1_top.1 a).2 g k)⟩, fun g => by rw [finsum_eq_sum_of_fintype]; exact (b g).symm⟩
theorem normal_of_index_eq_prime [hp : Fact p.Prime] [MeasureValuedCocycles.Pf G] (pr : ProP p G) {O : Subgroup G} (o : IsOpen (O : Set G)) (i : O.index = p) : O.Normal := by
  obtain ⟨χ, -, u, l⟩ := exists_character_of_not_dense pr (H := O) fun d => hp.1.ne_one (by rw [← i, (coe_eq_univ (H := O)).1 ((isClosed_of_isOpen O o).closure_eq.symm.trans d.closure_eq), index_top])
  have := relIndex_mul_index l
  rw [i, show χ.ker.index = p by simp [index_ker, MonoidHom.range_eq_top.2 u], mul_eq_right₀ hp.1.ne_zero, relIndex_eq_one] at this
  exact le_antisymm this l ▸ inferInstance
theorem c3_of (d1 : D1) : C3 := by
  intro p hp G _ _ _ s pr de O _ t o i ct kt
  have := normal_of_index_eq_prime pr o i
  have := profinite_of_isClosed₃ (isClosed_of_isOpen O o)
  obtain ⟨r, dr⟩ := fg_sub de o
  have nK := canonicalSubgroup_map_subtype_normal (p := p) (U := O)
  have cK : IsClosed ((DetectingSubgroupsIntersection p O).map O.subtype : Set G) := (isClosed_of_isOpen O o).isClosedMap_subtype_val _ isClosed_canonicalSubgroup
  have lK : (DetectingSubgroupsIntersection p O).map O.subtype ≤ t.ker := (map_le_iff_le_comap.2 (canonicalSubgroup_le_subgroupOf o)).trans kt
  have mK : ∀ y : O, y.1 ∈ (DetectingSubgroupsIntersection p O).map O.subtype ↔ y ∈ DetectingSubgroupsIntersection p O := fun y => mem_map_iff_mem O.subtype_injective
  have lO := map_subtype_le (DetectingSubgroupsIntersection p O)
  generalize (DetectingSubgroupsIntersection p O).map O.subtype = K at nK cK lK mK lO
  have die : ∀ (N : Subgroup G), ∀ c ∈ N, c ∉ O → c ^ p ∈ K → (∀ z ∈ N, (c * z)⁻¹ * (z * c) ∈ K) → N ≤ t.ker := fun N c mc n e cm g m => by
    refine ext_of_toZModPow.1 fun j => ((RingHom.mem_ker (f := toZModPow j) (r := (t g).toAdd)).1 ?_).trans (map_zero _).symm
    rw [ker_toZModPow]
    induction j generalizing g with
    | zero => simp
    | succ j ih =>
      let U := (Ideal.span {(p : ℤ_[p]) ^ j}).toAddSubgroup.toSubgroup.comap t
      have oU : IsOpen (U : Set G) := by convert ((isLocallyConstant_toZModPow₇ j).comp_continuous ct).isOpen_fiber 0 using 1; ext; simp only [U, ← ker_toZModPow]; rfl
      have KU : K ≤ U := fun x k => mem_comap.2 ((lK k).symm ▸ one_mem _)
      have := profinite_of_isClosed₃ (isClosed_of_isOpen U oU)
      obtain ⟨w, dw⟩ := fg_sub de oU
      obtain ⟨u, cu, eu⟩ := exists_padicInt_character_eq_mul_of_dvd (pow_ne_zero j (Nat.cast_ne_zero.2 hp.1.ne_zero)) (t := t.comp U.subtype) (ct.comp continuous_subtype_val) fun g => Ideal.mem_span_singleton.1 g.2
      have oV : IsOpen (O.subgroupOf U : Set U) := o.preimage continuous_subtype_val
      obtain ⟨v, cv, ev, kv⟩ := exists_transfer_killing_canonicalSubgroup (pro_sub pr U) dw oV ((canonicalSubgroup_le_ker_iff_universalNorm (pro_sub pr U) dw (f := (AddMonoidHom.toMultiplicative toZMod.toAddMonoidHom).comp u) (continuous_toZMod₃.comp cu)).1 fun x k =>
        (congrArg toZMod ((mul_eq_zero.1 ((eu x).symm.trans (congrArg toAdd (kt (canonicalSubgroup_le_subgroupOf oU k))))).resolve_left (pow_ne_zero j (Nat.cast_ne_zero.2 hp.1.ne_zero)))).trans (map_zero _)) (.id _) continuous_id
      have kv' : ∀ x : O.subgroupOf U, x.1.1 ∈ K → v x = 1 := fun x k => by
        obtain ⟨y, a, b⟩ := canonicalSubgroup_le_map (O := U.subgroupOf O) (oU.preimage continuous_subtype_val) (fun y k => KU ((mK y).2 k)) ((mK ⟨_, x.2⟩).1 k)
        have := kv _ (map_mem_canonicalSubgroup (H := U.subgroupOf O) ⟨⟨⟨fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩, fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩,
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _, ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩ y a)
        exact (congrArg v (Subtype.ext (Subtype.ext (congrArg Subtype.val b).symm))).trans this
      obtain ⟨y, hy, ey, ky⟩ : ∃ y : U → U ⧸ O.subgroupOf U → ZMod p, IsCoinducedCocycle y ∧ (∀ g, toZMod (u g).toAdd = ∑ᶠ q, y g q) ∧ ∀ g k : U, k.1 ∈ K → y (g * k) = y g := ⟨_, (gc_of oV cv _).1, fun g => (congrArg toAdd (DFunLike.congr_fun ev g)).trans (tr_sum oV cv g),
        fun g k a => funext fun q => by
          rw [sectionCocycle_mul₃, map_mul, kv' (ka _ k _), mul_one]
          obtain ⟨x, e⟩ := QuotientGroup.mk_surjective (g⁻¹ • q)
          have : k⁻¹ • g⁻¹ • q = g⁻¹ • q := e ▸ QuotientGroup.eq.2 (by simpa [mem_subgroupOf] using lO (nK.conj_mem' _ a x))
          simp only [ka, this]; exact nK.conj_mem' _ a (g⁻¹ • q).out⟩
      have := norm_sum_eq_zero_of_central_order_p (F := O.subgroupOf U) (N := N.subgroupOf U) (((Nat.dvd_prime hp.1).1 (i ▸ relIndex_dvd_index_of_normal O U)).resolve_left fun q => n (relIndex_eq_one.1 q (ih _ mc))) (c := ⟨c, ih _ mc⟩) (fun g _ k _ => hy.2 g k) mc n
        ((congrArg y (one_mul _).symm).trans (ky 1 _ e)) (fun z a => by rw [← ky (⟨c, ih _ mc⟩ * z) ((⟨c, ih _ mc⟩ * z)⁻¹ * (z * ⟨c, ih _ mc⟩)) (cm z a), mul_inv_cancel_left]) (g := ⟨g, ih _ m⟩) m
      rw [← ey, ← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
      exact Ideal.mem_span_singleton.2 ((pow_succ _ _).dvd.trans ((mul_dvd_mul_left _ this).trans (eu ⟨g, ih _ m⟩).symm.dvd))
  have := profinite_quo K cK
  obtain ⟨pB, w, dw⟩ := proP_finitelyGenerated_of_surjective pr de (QuotientGroup.mk' K) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective K)
  have oF : IsOpen (O.map (QuotientGroup.mk' K) : Set (G ⧸ K)) := QuotientGroup.isOpenMap_coe _ o
  have mF : ∀ g : G, (g : G ⧸ K) ∈ O.map (QuotientGroup.mk' K) ↔ g ∈ O := fun g => SetLike.ext_iff.1 (comap_map_eq_self (f := QuotientGroup.mk' K) (by rwa [QuotientGroup.ker_mk'])) g
  obtain ⟨b, nb⟩ : ∃ b, b ∉ O := not_forall.1 fun q => hp.1.ne_one (by rw [← i, (eq_top_iff' O).2 q, index_top])
  have dt := (d1 p _ w pB dw _ oF (.map ‹_› _ (QuotientGroup.mk'_surjective K)) (freeQuotient_bot_of_dense_in_ker ((QuotientGroup.mk' K).subgroupMap O) ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _) (MonoidHom.subgroupMap_surjective _ O)
    (fun y k => Subtype.ext ((QuotientGroup.eq_one_iff _).2 ((mK y).2 k))) (fun y k => _root_.subset_closure ((mK y).1 ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val k)))) (freeQuotient_canonicalSubgroup (pro_sub pr O) dr))
    ((index_map_eq O (QuotientGroup.mk'_surjective K) (by rwa [QuotientGroup.ker_mk'])).trans i) b (mt (mF b).1 nb)).1
  have := (O.map (QuotientGroup.mk' K)).quotient_finite_of_isOpen oF
  have := Fintype.ofFinite ((G ⧸ K) ⧸ O.map (QuotientGroup.mk' K))
  have cT : Continuous (QuotientGroup.lift K t lK) := (QuotientGroup.isQuotientMap_mk K).continuous_iff.2 ct
  choose Y hY eY using fun k => isSumOverFiniteGSet_of_centralizer oF dt (A := ZMod (p ^ k)) (fun m => ⟨k, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩) (d := fun g => toZModPow k (QuotientGroup.lift K t lK g).toAdd)
    (z1_top.2 ⟨(isLocallyConstant_toZModPow₇ k).comp_continuous cT, fun g l => by simp⟩) (QuotientGroup.mk_surjective.forall.2 fun c q => QuotientGroup.mk_surjective.forall.2 fun g m => (congrArg (toZModPow k ·.toAdd)
      (die ((centralizer {(c : G ⧸ K)}).comap (QuotientGroup.mk' K)) c (mem_centralizer_singleton_iff.2 rfl) (fun a => nb (by simpa using mul_mem a (inv_mem ((mF (b⁻¹ * c)).1 q.2)))) ((QuotientGroup.eq_one_iff _).1 q.1)
        (fun z a => QuotientGroup.eq.1 (mem_centralizer_singleton_iff.1 a).symm) m)).trans (map_zero _))
  obtain ⟨y, hy, ey⟩ := gc_lim' dw Y hY
  let e : G ⧸ O → (G ⧸ K) ⧸ O.map (QuotientGroup.mk' K) := Quotient.map' (QuotientGroup.mk' K) fun a b m => QuotientGroup.leftRel_apply.2 ((mF (a⁻¹ * b)).2 (QuotientGroup.leftRel_apply.1 m))
  have bi : Function.Bijective e := ⟨QuotientGroup.mk_surjective.forall₂.2 fun a b m => QuotientGroup.eq.2 ((mF (a⁻¹ * b)).1 (QuotientGroup.eq.1 m)), QuotientGroup.mk_surjective.forall.2 (QuotientGroup.mk_surjective.forall.2 fun g => ⟨g, rfl⟩)⟩
  have hz : IsCoinducedCocycle fun (g : G) q => y g (e q) := ⟨fun q => (hy.1 _).comp QuotientGroup.continuous_mk, fun g l => QuotientGroup.mk_surjective.forall.2 fun x => hy.2 g l _⟩
  obtain ⟨m, cm, em⟩ := hz.hom (O := O) (s := (1 : G)) fun a m => QuotientGroup.eq.2 (by simpa using m)
  refine ⟨m, cm, fun x k => (em x).trans ?_, MonoidHom.ext fun g => toAdd.injective (ext_of_toZModPow.1 fun j => ?_)⟩
  · rw [(QuotientGroup.eq_one_iff _).2 ((mK x).2 k)]; simpa using hy.2 1 1 _
  · obtain ⟨k, l, q⟩ := ey j
    rw [hz.tr em, finsum_comp (g := y g) e bi, ← cast_toZModPow j k l, show toZModPow k (t g).toAdd = _ from eY k g, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    simp only [q, ← map_sum]; rfl
end ProPGrothendieck.SO.V
