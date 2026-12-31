import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.HyperellipticGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.DeepLevelGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.Places

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise Matrix
theorem f3_tr {G A : Type} [Group G] [Field A] (J H : Subgroup G) (fi : (H.subgroupOf J).FiniteIndex) : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (q : ι → G) (T : (G → A) →ₗ[A] G → A),
    (∀ i, q i ∈ J) ∧ (∀ s ∈ J, ∃ m ≠ 0, ∀ i, (q i)⁻¹ * s ^ m * q i ∈ H) ∧ ∀ e, (∀ e', (∀ s ∈ H, e s = e' s) → ∀ s, T e s = T e' s) ∧
      ((∀ s ∈ H, ∀ s' ∈ H, e (s * s') = e s + e s') → ∀ s ∈ J, ∀ s' ∈ J, T e (s * s') = T e s + T e s') ∧
      ((∀ s ∈ J, ∀ s' ∈ J, e (s * s') = e s + e s') → ∀ s ∈ J, T e s = Fintype.card ι * e s) ∧
      ∀ s ∈ J, (∀ i, (q i)⁻¹ * s * q i ∈ H) → T e s = ∑ i, e ((q i)⁻¹ * s * q i) := by
  classical
  let ι := J ⧸ H.subgroupOf J
  have : Fintype ι := Fintype.ofFinite _
  let q : ι → G := fun i => (i.out : J)
  have qJ : ∀ i, q i ∈ J := fun i => (i.out : J).2
  have key : ∀ (s : J) (i j : ι), s • i = j ↔ (q j)⁻¹ * s * q i ∈ H := fun s i j => by
    conv_lhs => rw [← i.out_eq, ← j.out_eq, eq_comm]
    exact QuotientGroup.eq.trans (by rw [Subgroup.mem_subgroupOf, mul_assoc]; rfl)
  let T : (G → A) →ₗ[A] G → A :=
    { toFun e s := if h : s ∈ J then ∑ i, e ((q ((⟨s, h⟩ : J) • i))⁻¹ * s * q i) else 0
      map_add' e e' := funext fun s => by by_cases h : s ∈ J <;> simp [h, Finset.sum_add_distrib]
      map_smul' a e := funext fun s => by by_cases h : s ∈ J <;> simp [h, Finset.mul_sum] }
  have hT : ∀ e (s : J), T e s = ∑ i, e ((q (s • i))⁻¹ * s * q i) := fun e s => dif_pos s.2
  refine ⟨ι, this, inferInstance, q, T, qJ, fun s hs => ?_, fun e => ⟨fun e' h s => ?_, fun h s hs s' hs' => ?_, fun h s hs => ?_, fun s hs h => ?_⟩⟩
  · refine ⟨Fintype.card (Equiv.Perm ι), Fintype.card_ne_zero, fun i => (key (⟨s, hs⟩ ^ _) i i).1 ?_⟩
    change MulAction.toPermHom J ι _ i = i
    rw [map_pow, pow_card_eq_one]; rfl
  · by_cases hs : s ∈ J
    · rw [hT e ⟨s, hs⟩, hT e' ⟨s, hs⟩]
      exact Finset.sum_congr rfl fun i _ => h _ ((key _ _ _).1 rfl)
    · simp [T, hs]
  · lift s to J using hs
    lift s' to J using hs'
    rw [← J.coe_mul, hT, hT, hT, ← Equiv.sum_comp (MulAction.toPerm s') (fun i : ι => e ((q (s • i))⁻¹ * s * q i)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h _ ((key _ _ _).1 rfl) _ ((key _ _ _).1 rfl), mul_smul]
    congr 1
    simp [mul_assoc]
  · lift s to J using hs
    have h1 : ∀ i : ι, e ((q (s • i))⁻¹ * s * q i) + e (q (s • i)) = e s + e (q i) := fun i => by
      rw [add_comm, ← h _ (qJ _) _ (mul_mem (mul_mem (inv_mem (qJ _)) s.2) (qJ _)), ← h _ s.2 _ (qJ _)]
      congr 1
      group
    have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => h1 i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, show ∑ i : ι, e (q (s • i)) = _ from Equiv.sum_comp (MulAction.toPerm s) (fun i : ι => e (q i)), add_left_inj] at h2
    rw [hT, h2]
    simp
  · rw [hT e ⟨s, hs⟩]
    exact Finset.sum_congr rfl fun i _ => by rw [(key ⟨s, hs⟩ i i).2 (h i)]
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au}
theorem f3_unr (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {S : Set X.Ω} (fs : S.Finite) :
    ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup S := by
  have E := ((ev_holds₂ p X hp).2 t ht).2.2
  have E' : ∀ f, ∀ᶠ z in cofinite, f ≠ 0 → ∀ V ∈ X.PP t {z}, V.valuation f = 1 := fun f => by
    by_cases h : f = 0
    · simp [h]
    · exact (E f h).mono fun z a _ => a
  have := (eventually_all_finite fs).2 fun x _ => (E' x).and ((eventually_all_finite (finite_orbit_Fx_singleton ev_holds₂ hp ht x)).2 fun y _ => E' (y - x))
  refine this.mono fun z h V v s hs e => mem_Fx_iff_forall_apply_eq.2 fun x hx => ?_
  by_contra n
  obtain ⟨a, b⟩ := h x hx
  have m : x ∈ V := ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (a (by rintro rfl; simp at n) V v)).1
  have k := ev_smul_apply_of_fixes_c v.1 (mem_Fx_insert_Cs_iff.1 hs).2 m
  have m' : s x ∈ V := e ▸ apply_mem_smul_valuationSubring_iff.2 m
  rw [e] at k
  exact ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (b _ ⟨s, Fx_le_Fx_of_subset (by simp) hs, rfl⟩ (sub_ne_zero.2 n) V v)).2 (by rw [place_ev_sub v.1 m' m, k, sub_self])
theorem f3_cov (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) : ∃ (B' : Set (Qb p)) (M : IntermediateField (Qb p) X.Ω) (g : ℕ) (S : Set X.Ω), B ⊆ B' ∧ t ∈ M ∧ IsFunctionFieldOfGenus (Qb p) M g ∧ 2 ≤ g ∧ X.PointwiseFixingSubgroup M ≤ J ∧
    S.Finite ∧ X.PointwiseFixingSubgroup M = X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ∧ IsUnramifiedContinuousRep X t B' (X.PointwiseFixingSubgroup M) (n := 0) 1 := by
  obtain ⟨S, fs, hS⟩ := homomorphismSpace_gm_of_rc h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ (2 * 2 + 1) - 1) two_pos
  have f : (insert y {t} ∪ S).Finite := (by simp : (insert y {t} : Set X.Ω).Finite).union fs
  have m : t ∈ adjoin (Qb p) (insert y {t} ∪ S) := subset_adjoin _ _ (by simp)
  obtain ⟨g, hg⟩ := exists_gn_of_fg_of_ne_bot (fg_adjoin_of_finite f) fun e => h.1 (isAlgebraic_Qb_iff_mem_Cs.2 (mem_bot.1 (e ▸ m)))
  have e := Fx_adjoin_Qb_eq_Fx_union_Cs (X := X) (insert y {t} ∪ S)
  have u := f3_unr hp h.1 f
  refine ⟨B ∪ _, _, g, _, Set.subset_union_left, m, hg, TowerLevels₃.genus_le_of_algHom₂ (inclusion (adjoin.mono _ _ _ Set.subset_union_left)) hg (notMem_adjoin_and_gn_of_sq_eq_pow_sub_one h.1 hy).2,
    fun s hs => hS s (Fx_le_Fx_of_subset (by grind) (e ▸ hs)), f, e, h.1, h.2.1.union u, e ▸ Fx_le_Fx_of_subset Set.subset_union_right, rfl, by simp,
    fun ε _ => ⟨_, f, fun s hs => ⟨e ▸ hs, nofun⟩⟩, fun V v s hs k => ⟨?_, rfl⟩⟩
  rw [e, Fx_union_eq_inf]
  exact ⟨not_not.1 (fun n => v.2.2 (.inr n)) V ⟨v.1, v.2.1, rfl⟩ s hs k, Fx_le_Fx_of_subset (Set.subset_insert _ _) hs⟩
theorem f3_rc0 {n : ℕ} {ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) : IsUnramifiedContinuousRep X t B J (n := 0) 1 :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, by simp, fun ε e => (h.2.2.2.2.2.1 ε e).imp fun _ a => ⟨a.1, fun s m => ⟨(a.2 s m).1, nofun⟩⟩, fun V v s a b => ⟨(h.2.2.2.2.2.2 V v s a b).1, rfl⟩⟩
theorem f3_res (hp : p ≠ 2) {l : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (Jt : J ≤ X.PointwiseFixingSubgroup {t}) (nB : B.Nonempty) (z : ∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = 0)
    (V : X.ValuationRings) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (s : X.Au) (hs : s ∈ J) (e : s • V = V) : l s = 0 := by
  have st : s t = t := mem_Fx_singleton_iff.1 (Jt hs)
  have sc := mem_Fx_Cs_iff.1 (h.2.2.1 hs)
  by_cases c : V ∈ X.PP t Bᶜ
  · exact unipotent_eq_one_iff.1 (h.2.2.2.2.2.2 V c s (mem_Fx_insert_Cs_iff.2 ⟨st, sc⟩) e).2
  obtain ⟨w, w', pm, w0, ws⟩ : ∃ w w', IsParameterWithDlog t B V w w' ∧ w ≠ 0 ∧ s w = w := by
    by_cases m : t ∈ V
    · exact ⟨_, _, .inl ⟨⟨v, m, not_not.1 fun n => c ⟨v, m, n⟩⟩, rfl, rfl⟩, sub_ne_zero.2 fun e => h.1 (e ▸ isAlgebraic_algebraMap _), by rw [map_sub, st, sc]⟩
    · exact ⟨_, _, .inr ⟨v, m, rfl, rfl⟩, inv_ne_zero fun e => h.1 (e ▸ isAlgebraic_zero), by rw [map_inv₀, st]⟩
  obtain ⟨k, a, H, h1, h2, h3⟩ := hv_holds₂ p X hp t B J l h Jt nB
  obtain ⟨r, rfl, rr⟩ := exists_rootTower w
  obtain ⟨y, hy, -⟩ := existsUnique_km_of_fixed rr w0 ws
  rw [h3 V r w' pm rr s hs y e hy, residues_eq_of_values_eq (F := 0) ev_holds₂ hp h.1 h.2.1 h1 ⟨by simp, by simp, by simp⟩ (fun W u => by rw [← h2 W u, z W u, place_ev_zero u.1]; simp) pm]
  simp [place_ev_zero v]
theorem f3_conj {q : X.Au} {S : Set X.Ω} {s : X.Au} (h : s ∈ X.PointwiseFixingSubgroup (q '' S)) : q⁻¹ * s * q ∈ X.PointwiseFixingSubgroup S := mem_Fx_iff_forall_apply_eq.2 fun x hx => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 h _ ⟨x, hx, rfl⟩]; exact q.symm_apply_apply x
theorem f3_gm {P : X.Au → Prop} (h : AutomorphismCondition X P) (q : X.Au) : AutomorphismCondition X fun s => P (q⁻¹ * s * q) := by
  obtain ⟨S, fs, h⟩ := h
  refine ⟨q '' S, fs.image _, fun s hs => h _ ?_⟩
  rw [Fx_union_eq_inf] at hs ⊢
  exact ⟨f3_conj hs.1, by simpa using Fx_Cs_normal.conj_mem _ hs.2 q⁻¹⟩
theorem f3_all {ι : Type} [Finite ι] {P : ι → X.Au → Prop} (h : ∀ i, AutomorphismCondition X (P i)) : AutomorphismCondition X fun s => ∀ i, P i s := by
  choose S fs h using h
  exact ⟨⋃ i, S i, Set.finite_iUnion fs, fun s hs i => h i s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ (Set.subset_iUnion S i)) hs)⟩
end
theorem f3_span {C U : Type} [Field C] [AddCommGroup U] [Module C U] {g : ℕ} {e b : Fin g → U} (li : LinearIndependent C e) (h : ∀ i, ∃ a : Fin g → C, e i = ∑ j, a j • b j)
    (a : Fin g → C) : ∃ c : Fin g → C, ∑ j, a j • b j = ∑ j, c j • e j := by
  have m : ∀ a : Fin g → C, ∑ j, a j • b j ∈ Submodule.span C (Set.range b) := fun a => (Submodule.mem_span_range_iff_exists_fun C).2 ⟨a, rfl⟩
  have := FiniteDimensional.span_of_finite C (Set.finite_range b)
  have E : Submodule.span C (Set.range e) = Submodule.span C (Set.range b) := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; obtain ⟨a, k⟩ := h i; exact k ▸ m a)) (by rw [finrank_span_eq_card li]; exact finrank_range_le_card b)
  exact ((Submodule.mem_span_range_iff_exists_fun C).1 (E ▸ m a)).imp fun _ => Eq.symm
theorem f3_of (f1 : F1) (f2 : F2) : F3 := by
  intro p _ X hp t B J l h Jt nB z
  have h0 := f3_rc0 h
  obtain ⟨B', M, g, S, le, tM, gn, g2, MJ, fs, eM, hM⟩ := f3_cov hp h0
  have nB' := nB.mono le
  have pp : X.PP t B'ᶜ ⊆ X.PP t Bᶜ := PP_mono (Set.compl_subset_compl.2 le)
  obtain ⟨l1, l2, l3⟩ := (homomorphismSpace_rc h0).1 h
  obtain ⟨e, li, he⟩ := f2 p X hp t B' M g tM nB' gn hM g2
  obtain ⟨b, -, hb⟩ := (fv_holds p X hp t B' M g tM nB' gn hM).2
  have ez := fun i => f1 p X hp t B' _ _ (he i).1 (he i).2
  obtain ⟨a, ha⟩ := (hb l).1 ⟨(homomorphismSpace_rc hM).2 ⟨fun s m s' m' => l1 s (MJ m) s' (MJ m'), l2, fun V v => l3 V (pp v)⟩, fun V v => z V (pp v)⟩
  obtain ⟨c, hc⟩ := f3_span (b := fun i (s : X.PointwiseFixingSubgroup M) => b i s) li (fun i => ((hb _).1 ⟨(he i).1, ez i⟩).imp fun a k => funext fun s => by simpa using k s s.2) a
  have JC := h.2.2.1
  obtain ⟨ι, _, _, q, T, qJ, pw, hT⟩ := f3_tr (A := ℂ_[p]) J (X.PointwiseFixingSubgroup M) (by
    have := finiteIndex_Fx_subgroupOf ev_holds₂ hp h.1 Jt fs
    exact Subgroup.finiteIndex_of_le (H := (X.PointwiseFixingSubgroup S).subgroupOf J) fun s m => by rw [eM, Fx_union_eq_inf]; exact ⟨m, JC s.2⟩)
  have dp : AutomorphismCondition X fun s => s ∈ J ∧ ∀ i, (q i)⁻¹ * s * q i ∈ X.PointwiseFixingSubgroup M := gm_and_homomorphismSpace (homomorphismSpace_gm_of_rc h0) (f3_all fun i => f3_gm (homomorphismSpace_gm_of_rc hM) (q i))
  have n0 : (Fintype.card ι : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨g, fun i => c i / Fintype.card ι, fun i => T (e i), fun i => ?_, fun s hs => ?_⟩
  · obtain ⟨e1, e2, -⟩ := (homomorphismSpace_rc hM).1 (he i).1
    beta_reduce
    have t1 := (hT (e i)).2.1 e1
    have t2 := (hT (e i)).2.2.2
    have ur : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ J, s • V = V → T (e i) s = 0 := fun V v s hs k => by
      obtain ⟨m, m0, hm⟩ := pw s hs
      have k1 : ∀ n : ℕ, T (e i) (s ^ n) = n * T (e i) s := fun n => by
        induction n with
        | zero => simpa using t1 1 J.one_mem 1 J.one_mem
        | succ n ih => rw [pow_succ, t1 _ (pow_mem hs n) _ hs, ih]; push_cast; ring
      refine (mul_eq_zero.1 ?_).resolve_left (Nat.cast_ne_zero.2 m0)
      rw [← k1, t2 _ (pow_mem hs m) hm]
      refine Finset.sum_eq_zero fun j _ => f3_res hp (he i).1 (MJ.trans Jt) nB' (ez i) _ (Pl_smul_valuationSubring v (q j)⁻¹) _ (hm j) ?_
      rw [mul_smul, mul_smul, smul_inv_smul, show s ^ m • V = V from pow_mem (MulAction.mem_stabilizer_iff.2 k) m]
    refine ⟨(homomorphismSpace_rc h0).2 ⟨t1, fun ε e0 => gm_imp (gm_and_homomorphismSpace dp (f3_all fun j => f3_gm (e2 ε e0) (q j))) fun s k => ?_,
      fun V v s hs k => ur V v.1 s (h0.2.2.2.2.2.2 V v s hs k).1 k⟩, ?_, ur⟩
    · rw [t2 s k.1.1 k.1.2]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0.le fun j _ => k.2 j
    · obtain ⟨U, fu, hU⟩ := (he i).2
      refine ⟨⋃ j, q j '' U, Set.finite_iUnion fun j => fu.image _, fun s hs => gm_imp (gm_and_homomorphismSpace (gm_and_homomorphismSpace dp (f3_gm dp s⁻¹))
        (f3_all fun j => f3_gm (hU _ (f3_conj (Fx_le_Fx_of_subset (Set.subset_iUnion (fun j => q j '' U) j) hs))) (q j))) fun u k => ?_⟩
      rw [inv_inv] at k
      rw [t2 _ k.1.1.1 k.1.1.2, t2 _ k.1.2.1 k.1.2.2]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans (Finset.smul_sum (r := X.res s)).symm
      have := k.2 j
      rw [map_mul, map_mul, map_inv, res_eq_one_iff_fixes_Cs.2 (JC (qJ j)), inv_one, one_mul, mul_one] at this
      refine Eq.trans ?_ this
      congr 1
      group
  · have := ((hT l).2.2.1 l1 s hs).symm.trans ((hT l).1 (∑ i, c i • e i) (fun u m => by simpa [ha u m] using congrFun hc ⟨u, m⟩) s)
    rw [map_sum, Finset.sum_apply] at this
    refine mul_left_cancel₀ n0 ?_
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]; field_simp
end ProPGrothendieck.HyperbolicCurves
