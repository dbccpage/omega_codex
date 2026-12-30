import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Multiplicative
variable {p : ℕ} [Fact p.Prime]
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {O : Subgroup G} {E : G → ℤ_[p]}
def isContinuousAdditiveOn (O : Subgroup G) (E : G → ℤ_[p]) : Prop := ContinuousOn E O ∧ ∀ a ∈ O, ∀ b ∈ O, E (a * b) = E a + E b
omit [IsTopologicalGroup G] in
theorem isContinuousAdditiveOn_map_pow (h : isContinuousAdditiveOn O E) {a : G} (m : a ∈ O) : ∀ n : ℕ, E (a ^ n) = n * E a
  | 0 => by simpa using h.2 1 O.one_mem 1 O.one_mem
  | n + 1 => by rw [pow_succ, h.2 _ (O.pow_mem m n) _ m, isContinuousAdditiveOn_map_pow h m n]; push_cast; ring
omit [IsTopologicalGroup G] in
theorem isContinuousAdditiveOn_map_inv (h : isContinuousAdditiveOn O E) {a : G} (m : a ∈ O) : E a⁻¹ = -E a := by
  have := h.2 _ (O.inv_mem m) _ m
  rw [inv_mul_cancel, ← pow_zero a, isContinuousAdditiveOn_map_pow h m] at this
  simp only [Nat.cast_zero, zero_mul] at this
  linear_combination -this
omit [IsTopologicalGroup G] in
theorem isContinuousAdditiveOn_sum {I : Type} [Fintype I] {e : I → G → ℤ_[p]} (h : ∀ i, isContinuousAdditiveOn O (e i)) (w : I → ℤ_[p]) : isContinuousAdditiveOn O fun a => ∑ i, w i * e i a :=
  ⟨continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h i).1, fun a m b n => by
    simp only [(h _).2 a m b n, mul_add, Finset.sum_add_distrib]⟩
omit [IsTopologicalGroup G] in
theorem isContinuousAdditiveOn_exists_closed_ker (h : isContinuousAdditiveOn O E) (c : IsClosed (O : Set G)) : ∃ K : Subgroup G, IsClosed (K : Set G) ∧ ∀ a, a ∈ K ↔ a ∈ O ∧ E a = 0 :=
  ⟨{ carrier := O ∩ E ⁻¹' {0}
     one_mem' := ⟨O.one_mem, by simpa using isContinuousAdditiveOn_map_pow h O.one_mem 0⟩
     mul_mem' := fun {a b} m n => ⟨O.mul_mem m.1 n.1, by
       show E _ = 0
       rw [h.2 a m.1 b n.1, show E a = 0 from m.2, show E b = 0 from n.2, add_zero]⟩
     inv_mem' := fun {a} m => ⟨O.inv_mem m.1, by
       show E _ = 0
       rw [isContinuousAdditiveOn_map_inv h m.1, show E a = 0 from m.2, neg_zero]⟩ }, h.1.preimage_isClosed_of_isClosed c isClosed_singleton, fun _ => Iff.rfl⟩
theorem isContinuousAdditiveOn_transfer [O.FiniteIndex] (o : IsOpen (O : Set G)) (h : isContinuousAdditiveOn O E) : ∃ F : G → ℤ_[p], isContinuousAdditiveOn ⊤ F ∧
    ∀ a, (∀ g, g⁻¹ * a * g ∈ O ∧ E (g⁻¹ * a * g) = E a) → F a = O.index * E a := by
  have : DiscreteTopology (G ⧸ O) := QuotientGroup.discreteTopology o
  have := Fintype.ofFinite (G ⧸ O)
  have m : ∀ (g : G) (q : G ⧸ O), (g • q).out⁻¹ * g * q.out ∈ O := fun g q => by
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  refine ⟨fun g => ∑ q : G ⧸ O, E ((g • q).out⁻¹ * g * q.out), ⟨(continuous_finsetSum _ fun q _ => h.1.comp_continuous ?_ fun g => m g q).continuousOn, fun a _ b _ => ?_⟩, fun a ha => ?_⟩
  · exact (((continuous_of_discreteTopology (f := fun q : G ⧸ O => q.out⁻¹)).comp (continuous_id.smul continuous_const)).mul continuous_id).mul continuous_const
  · show _ = ∑ q, _ + ∑ q, _
    rw [← Equiv.sum_comp (MulAction.toPerm b) fun q : G ⧸ O => E ((a • q).out⁻¹ * a * q.out), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MulAction.toPerm_apply, ← h.2 _ (m a _) _ (m b q), mul_smul]
    congr 1; group
  · have e : ∀ q : G ⧸ O, a • q = q := fun q => by
      rw [← MulAction.Quotient.mk_smul_out, eq_comm, ← QuotientGroup.out_eq' q, QuotientGroup.eq, QuotientGroup.out_eq', smul_eq_mul, ← mul_assoc]
      exact (ha _).1
    simp only [e, (ha _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.index, Nat.card_eq_fintype_card]
omit [IsTopologicalGroup G] in
theorem exists_finite_topological_generators_open [O.FiniteIndex] (o : IsOpen (O : Set G)) {n : ℕ} (z : Fin n → G) : ∃ S : Finset G, (∀ s ∈ S, s ∈ O ∧ s ∈ Subgroup.closure (Set.range z)) ∧
    ∀ K : Subgroup G, IsClosed (K : Set G) → (∀ s ∈ S, s ∈ K) → ∀ a ∈ O, a ∈ closure (Subgroup.closure (Set.range z) : Set G) → a ∈ K := by
  let Γ := Subgroup.closure (Set.range z)
  have f : Group.FG (O.subgroupOf Γ) := inferInstance
  obtain ⟨S, hS⟩ := (Group.fg_iff_subgroup_fg _).1 (Group.fg_range (Γ.subtype.comp (O.subgroupOf Γ).subtype))
  rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.subgroupOf_map_subtype] at hS
  refine ⟨S, fun s m => hS.le (Subgroup.subset_closure m), fun K c k a m u => ?_⟩
  exact c.closure_subset_iff.2 (show (O ⊓ Γ : Subgroup G) ≤ K from hS.ge.trans ((Subgroup.closure_le _).2 k)) (o.inter_closure ⟨m, u⟩)
omit [IsTopologicalGroup G] in
theorem exists_pow_mem_of_rank_le_one_mod_ker [CompactSpace G] (τ : G →* Multiplicative ℤ_[p]) (c : Continuous τ) (o : IsClosed (O : Set G)) : ∃ y₀ ∈ O, ∀ K : Subgroup G, IsClosed (K : Set G) → y₀ ∈ K →
    (∀ a ∈ O, τ a = 1 → a ∈ K) → ∀ y ∈ O, ∃ n ≠ 0, y ^ n ∈ K := by
  by_cases e : ∀ a ∈ O, τ a = 1
  · exact ⟨1, O.one_mem, fun K _ _ k y m => ⟨1, one_ne_zero, by simpa using k y m (e y m)⟩⟩
  push Not at e
  obtain ⟨y₀, m₀, n₀⟩ := e
  refine ⟨y₀, m₀, fun K cK k₀ k y m => ?_⟩
  have cl : IsClosed (((K ⊓ O).map τ : Subgroup _) : Set (Multiplicative ℤ_[p])) := ((cK.inter o).isCompact.image c).isClosed
  have al : ∀ r : ℤ_[p], ofAdd (r * (τ y₀).toAdd) ∈ (K ⊓ O).map τ := fun r =>
    PadicInt.denseRange_natCast.induction_on r (cl.preimage (continuous_ofAdd.comp (continuous_mul_const _))) fun n =>
      ⟨y₀ ^ n, (K ⊓ O).pow_mem ⟨k₀, m₀⟩ n, by rw [map_pow, ← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd]⟩
  have n₁ : (τ y₀).toAdd ≠ 0 := n₀
  obtain ⟨y', ⟨a, b⟩, e⟩ := al ((τ y).toAdd * (PadicInt.unitCoeff n₁)⁻¹.1)
  refine ⟨p ^ (τ y₀).toAdd.valuation, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, (K.mul_mem_cancel_left (K.inv_mem a)).1 (k _ (O.mul_mem (O.inv_mem b) (O.pow_mem m _)) ?_)⟩
  rw [map_mul, map_inv, inv_mul_eq_one, e, map_pow]
  apply toAdd.injective
  rw [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul, mul_assoc, mul_comm]
  congr 1
  rw [Units.inv_mul_eq_iff_eq_mul, Nat.cast_pow]
  exact PadicInt.unitCoeff_spec n₁
end
variable (Y : ClosedProPSurfaceGroup p)
theorem exists_generators_dual_isContinuousAdditiveOn (O : Subgroup Y.Q) (o : IsOpen (O : Set Y.Q)) : ∃ z : Ix (O.index * (Y.g - 1) + 1) → O, (∀ K : Subgroup O, IsClosed (K : Set O) → (∀ i, z i ∈ K) → ∀ a, a ∈ K) ∧
    ∀ i, ∃ e : Y.Q → ℤ_[p], isContinuousAdditiveOn O e ∧ ∀ j, e (z j) = if j = i then 1 else 0 := by
  classical
  obtain ⟨h, x, hx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 o
  obtain rfl := ((systemsCocyclesSecondHomology_holds p Y O).2 h x hx).1
  obtain ⟨-, z, -, hz⟩ := hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have hp := exists_index_eq_prime_pow_of_isOpen Y O o
  refine ⟨z, fun K c k a => c.closure_subset_iff.2 ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 k)) (dense_closure_of_isProPSurfaceGroup z hp hz a), fun i => ?_⟩
  obtain ⟨ψ, c, -, h2, -, h4, h5⟩ := (cocyclesWithGivenValues_holds p _ O ℤ_[p] z 0 (fun j => if j = i then 1 else 0) hp hz (by simp) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl) (by simp) (by simp [sy])).2
  have h6 : ∀ a, ψ a = 1 := fun a => by simpa [sub_eq_zero] using (h5 a).1
  refine ⟨fun a => if m : a ∈ O then c ⟨a, m⟩ else 0, ⟨continuousOn_iff_continuous_domRestrict.2 (h2.congr fun a => (dif_pos (t := fun m => c ⟨a, m⟩) (e := fun _ => 0) a.2).symm), fun a m b n => ?_⟩, fun j => (dif_pos (z j).2).trans (congrFun h4 j)⟩
  have := ((h5 ⟨a, m⟩).2.2 ⟨b, n⟩).2
  rw [h6, one_mul] at this
  simp only [dif_pos m, dif_pos n, dif_pos (O.mul_mem m n)]
  exact this
variable {Y}
theorem isOpen_levelSubgroup₃ {τ : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous τ) (k : ℕ) : IsOpen (CyclicTowerLevel τ k : Set Y.Q) := by
  convert (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-k : ℤ)) (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne').preimage (continuous_toAdd.comp c) using 1
  ext a
  rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow]
  rfl
theorem finiteIndex_of_isOpen_subgroup₅ {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) : O.FiniteIndex :=
  have := O.quotient_finite_of_isOpen o
  O.finiteIndex_of_finite_quotient
theorem exists_level_lt_index {τ : Y.Q →* Multiplicative ℤ_[p]} (n : τ ≠ 1) (B : ℕ) : ∃ k, ∀ U ≤ CyclicTowerLevel τ k, U.FiniteIndex → B < U.index := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 n
  have n₁ : (τ (x ^ B.factorial)).toAdd ≠ 0 := by
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 B.factorial_ne_zero) hx
  refine ⟨(τ (x ^ B.factorial)).toAdd.valuation + 1, fun U u f => not_le.1 fun l => ?_⟩
  have := (PadicInt.mem_span_pow_iff_le_valuation _ n₁ _).1 (u (U.pow_mem_of_index_ne_zero_of_dvd f.1 x fun m a b => Nat.dvd_factorial a (b.trans l)))
  omega
theorem g9_holds : G9 := by
  classical
  intro p _ Y t τ H γ ⟨ct, tt, z₀, hz₀⟩ cτ nτ rτ _ hγ
  by_contra no
  push Not at no
  have g2 := Y.sf.1
  have := finiteIndex_of_isOpen_subgroup₅ H.isOpen
  let C := H.toSubgroup.normalCore
  have cC : IsClosed (C : Set Y.Q) := Subgroup.normalCore_isClosed _ H.isClosed
  have oC : IsOpen (C : Set Y.Q) := C.isOpen_of_isClosed_of_finiteIndex cC
  obtain ⟨S, hS, kS⟩ := exists_finite_topological_generators_open oC z₀
  obtain ⟨k, hk⟩ := exists_level_lt_index nτ (S.card + 1)
  let U := H.toSubgroup ⊓ CyclicTowerLevel τ k
  have oU : IsOpen (U : Set Y.Q) := H.isOpen.inter (isOpen_levelSubgroup₃ cτ k)
  have fU := finiteIndex_of_isOpen_subgroup₅ oU
  have ko : ∀ a ∈ C, τ a = 1 → a ∈ U := fun a m e => ⟨Subgroup.normalCore_le _ m, by
    show (τ a).toAdd ∈ Ideal.span _
    rw [e]; exact Ideal.zero_mem _⟩
  let M := t.ker ⊓ τ.ker ⊓ C
  have nM : M.Normal := inferInstance
  let J : Subgroup Y.Q :=
    { carrier := {g | ∀ E : Y.Q → ℤ_[p], isContinuousAdditiveOn U E → ∀ a ∈ M, E (g * a * g⁻¹) = E a}
      one_mem' := fun E _ a _ => by simp
      mul_mem' := fun {g f} u v E h a m => by
        rw [← v E h a m, ← u E h _ (nM.conj_mem a m f)]; congr 1; group
      inv_mem' := fun {g} u E h a m => by
        rw [← u E h _ (nM.conj_mem a m g⁻¹)]; congr 1; group }
  have UJ : U ≤ J := fun g u E h a m => by
    have := ko a m.2 m.1.2
    rw [h.2 _ (U.mul_mem u this) _ (U.inv_mem u), h.2 _ u _ this, isContinuousAdditiveOn_map_inv h u]; ring
  have γJ : γ ∈ J := fun E h a m => no k E a h m.1.1 m.1.2 m.2
  have oJ : IsOpen (J : Set Y.Q) := Subgroup.isOpen_mono UJ oU
  have ix := Subgroup.relIndex_mul_index UJ
  have r0 : U.relIndex J ≠ 0 := fun o => fU.1 (by rw [← ix, o, zero_mul])
  have r1 : U.relIndex J ≠ 1 := fun o => hγ (Subgroup.relIndex_eq_one.1 o γJ).1
  obtain ⟨y₀, m₀, k₀⟩ := exists_pow_mem_of_rank_le_one_mod_ker (O := t.ker ⊓ C ⊓ U) τ cτ (((isClosed_singleton.preimage ct).inter cC).inter (U.isClosed_of_isOpen oU))
  obtain ⟨x, -, hx⟩ := exists_generators_dual_isContinuousAdditiveOn Y U oU
  choose e he ex using hx
  obtain ⟨y, hy, -⟩ := exists_generators_dual_isContinuousAdditiveOn Y J oJ
  choose F hF tF using fun i => isContinuousAdditiveOn_transfer (O := U.subgroupOf J) (E := fun a => e i a) (oU.preimage continuous_subtype_val)
    ⟨(he i).1.comp continuous_subtype_val.continuousOn fun _ m => m, fun a m b n => (he i).2 a m b n⟩
  have li : LinearIndependent ℤ_[p] fun i => Sum.elim (fun j => F i (y j)) fun s : ↥(insert y₀ S) => e i s := Fintype.linearIndependent_iff.2 fun w hw i => by
    have hE := isContinuousAdditiveOn_sum he w
    obtain ⟨K, cK, mK⟩ := isContinuousAdditiveOn_exists_closed_ker hE (U.isClosed_of_isOpen oU)
    obtain ⟨L, cL, mL⟩ := isContinuousAdditiveOn_exists_closed_ker (isContinuousAdditiveOn_sum hF w) isClosed_univ
    have l := hy L cL fun j => (mL _).2 ⟨trivial, (Finset.sum_apply _ _ _).symm.trans (congrFun hw (.inl j))⟩
    have s : ∀ s ∈ insert y₀ S, ∑ i, w i * e i s = 0 := fun s m => (Finset.sum_apply _ _ _).symm.trans (congrFun hw (.inr ⟨s, m⟩))
    have MK : ∀ a ∈ M, a ∈ K := fun a m => by
      have u := ko a m.2 m.1.2
      have v := ((mL _).1 (l ⟨a, UJ u⟩)).2
      have f : ∀ i, F i ⟨a, UJ u⟩ = U.relIndex J * e i a := fun i => tF i _ fun g => by
        have m' := nM.conj_mem a m g.1⁻¹
        have j := J.inv_mem g.2 _ (he i) a m
        rw [inv_inv] at m' j
        exact ⟨ko _ m'.2 m'.1.2, j⟩
      simp only [f, mul_left_comm (w _), ← Finset.mul_sum] at v
      exact (mK _).2 ⟨u, (mul_eq_zero.1 v).resolve_left (Nat.cast_ne_zero.2 r0)⟩
    have rt : ∀ a ∈ U, ∀ n ≠ 0, a ^ n ∈ K → a ∈ K := fun a m n o b => by
      have := ((mK _).1 b).2
      rw [isContinuousAdditiveOn_map_pow hE m] at this
      exact (mK _).2 ⟨m, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 o)⟩
    have RK := kS K cK fun a m => (mK _).2 ⟨ko a (hS a m).1 (rτ (hz₀.ge (subset_closure (hS a m).2))), s a (Finset.mem_insert_of_mem m)⟩
    have NK := k₀ K cK ((mK _).2 ⟨m₀.2, s _ (Finset.mem_insert_self _ _)⟩) fun a m o => MK a ⟨⟨m.1.1, o⟩, m.1.2⟩
    have xK : (x i).1 ∈ K := by
      refine rt _ (x i).2 C.index (finiteIndex_of_isOpen_subgroup₅ oC).1 ?_
      have a := C.pow_index_mem (x i).1
      have u := U.pow_mem (x i).2 C.index
      have b : t ((x i).1 ^ C.index) ∈ C := map_pow t _ _ ▸ C.pow_index_mem _
      generalize (x i).1 ^ C.index = q at a u b
      have r := RK _ b (hz₀.le ⟨q, rfl⟩)
      have u' := U.mul_mem (U.inv_mem ((mK _).1 r).1) u
      obtain ⟨n, o, c⟩ := NK _ ⟨⟨by simp [tt], C.mul_mem (C.inv_mem b) a⟩, u'⟩
      exact (K.mul_mem_cancel_left (K.inv_mem r)).1 (rt _ u' n o c)
    simpa [ex, -Fintype.sum_sum_type] using ((mK _).1 xK).2
  have c := li.fintype_card_le_finrank
  have c' := Finset.card_insert_le y₀ S
  have b := hk U inf_le_right fU
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at c
  obtain ⟨r, hr⟩ : ∃ r, U.relIndex J = r + 2 := ⟨U.relIndex J - 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, Y.g - 1 = d + 1 := ⟨Y.g - 2, by omega⟩
  rw [← ix, hr] at b c
  rw [hd] at c
  nlinarith [Nat.zero_le (r * J.index * d), Nat.zero_le (J.index * d), Nat.zero_le (r * J.index)]
end ProPGrothendieck.CurveTowers.C
