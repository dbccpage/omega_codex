import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.Eigenvectors

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt
open scoped Topology Pointwise
section
variable {G G' : Type} [Group G] [Group G'] {N H : Subgroup G}
def finiteIndexSubgroupFilter (N : Subgroup G) : Filter G where
  sets := {S | ∃ H ≤ N, H.relIndex N ≠ 0 ∧ ∀ g ∈ H, g ∈ S}
  univ_sets := ⟨N, le_rfl, by simp, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨H, a, b, c⟩ l => ⟨H, a, b, fun g m => l (c g m)⟩
  inter_sets := fun ⟨H, a, b, c⟩ ⟨K, _, b', c'⟩ => ⟨H ⊓ K, inf_le_left.trans a, Subgroup.relIndex_inf_ne_zero b b', fun g m => ⟨c g m.1, c' g m.2⟩⟩
theorem eventually_mem_finiteIndexSubgroupFilter : ∀ᶠ g in finiteIndexSubgroupFilter N, g ∈ N := ⟨N, le_rfl, by simp, fun _ m => m⟩
theorem eventually_map_mem_of_relIndex_ne_zero (φ : G →* G') {K : Subgroup G'} (h : K.relIndex (N.map φ) ≠ 0) : ∀ᶠ g in finiteIndexSubgroupFilter N, φ g ∈ K :=
  ⟨K.comap φ ⊓ N, inf_le_right, by rwa [Subgroup.inf_relIndex_right, Subgroup.relIndex_comap], fun _ m => m.1⟩
theorem eventually_finiteIndexSubgroupFilter_of_le (l : H ≤ N) (i : H.relIndex N ≠ 0) {P : G → Prop} (h : ∀ᶠ g in finiteIndexSubgroupFilter H, P g) : ∀ᶠ g in finiteIndexSubgroupFilter N, P g :=
  let ⟨K, a, b, c⟩ := h; ⟨K, a.trans l, Subgroup.relIndex_ne_zero_trans b i, c⟩
theorem exists_eventually_mem_of_finite_cover {k : ℕ} (E : Fin k → Subgroup N) (h : ∀ g, ∃ j, g ∈ E j) : ∃ j, ∀ᶠ g in finiteIndexSubgroupFilter N, ∃ m : g ∈ N, ⟨g, m⟩ ∈ E j := by
  obtain ⟨j, -, o⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := E) (g := fun _ => 1) (s := Finset.univ) (Set.eq_univ_of_forall fun g => by simpa using h g)
  refine ⟨j, (E j).map N.subtype, Subgroup.map_subtype_le _, ?_, by rintro _ ⟨g, m, rfl⟩; exact ⟨g.2, m⟩⟩
  rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective N.subtype_injective]
  exact o.index_ne_zero
end
theorem aeval_and_list_prod_sub_mem_submodule {M M' : Type} [AddCommGroup M] [AddCommGroup M'] (T : Submodule ℤ (M × M')) {k : ℕ} (o g : Module.End ℤ M × Module.End ℤ M') (u : Fin k → Module.End ℤ M × Module.End ℤ M')
    (h : ∀ a ∈ insert o (insert g (Set.range u)), ∀ x ∈ T, (a.1 x.1, a.2 x.2) ∈ T) (P : ℤ[X]) (x) (m : x ∈ T) :
    (aeval o.1 P x.1, aeval o.2 P x.2) ∈ T ∧ ((List.ofFn fun j => g.1 - (u j).1).prod x.1, (List.ofFn fun j => g.2 - (u j).2).prod x.2) ∈ T := by
  let B : Subalgebra ℤ (Module.End ℤ M × Module.End ℤ M') :=
    { carrier := {a | ∀ x ∈ T, (a.1 x.1, a.2 x.2) ∈ T}
      mul_mem' := fun a b x m => a _ (b x m)
      add_mem' := fun a b x m => T.add_mem (a x m) (b x m)
      algebraMap_mem' := fun r x m => T.smul_mem r m }
  have a : aeval o P ∈ B := Algebra.adjoin_le (S := B) (Set.singleton_subset_iff.2 (h o (.inl rfl))) (aeval_mem_adjoin_singleton ℤ o)
  have b : (List.ofFn fun j => g - u j).prod ∈ B := list_prod_mem fun y n => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 n
    exact B.sub_mem (h g (.inr (.inl rfl))) (h _ (.inr (.inr ⟨j, rfl⟩)))
  refine ⟨?_, ?_⟩
  · have := a x m
    rwa [show (aeval o P).1 = aeval o.1 P from (aeval_algHom_apply (AlgHom.fst ℤ _ _) o P).symm, show (aeval o P).2 = aeval o.2 P from (aeval_algHom_apply (AlgHom.snd ℤ _ _) o P).symm] at this
  · have := b x m
    rwa [show (List.ofFn fun j => g - u j).prod.1 = _ from map_list_prod (RingHom.fst _ _) _, show (List.ofFn fun j => g - u j).prod.2 = _ from map_list_prod (RingHom.snd _ _) _, List.map_ofFn, List.map_ofFn] at this
section
variable {p l : ℕ} [hp : Fact p.Prime] [hl : Fact l.Prime]
theorem exists_ringHom_prod_zmod_chineseRemainder (h : l ≠ p) (k m M : ℕ) (e : M = l ^ k * p ^ m) : ∃ c : ℤ_[p] × ℤ_[l] →+* ZMod M, ∀ x y x' y', c (x, y) = c (x', y') ↔ (p : ℤ_[p]) ^ m ∣ x - x' ∧ (l : ℤ_[l]) ^ k ∣ y - y' := by
  subst e
  refine ⟨(ZMod.chineseRemainder (Nat.coprime_pow_primes k m hl.out hp.out h)).symm.toRingHom.comp (((toZModPow k).comp (RingHom.snd _ _)).prod ((toZModPow m).comp (RingHom.fst _ _))), fun x y x' y' => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← ker_toZModPow, ← ker_toZModPow, RingHom.sub_mem_ker_iff, RingHom.sub_mem_ker_iff, and_comm]
  simp
theorem eventually_not_pow_dvd_of_ne_zero₄ {x : ℤ_[p]} (h : x ≠ 0) : ∀ᶠ k in atTop, ¬ (p : ℤ_[p]) ^ k ∣ x := (eventually_gt_atTop x.valuation).mono fun k a b =>
  a.not_ge ((mem_span_pow_iff_le_valuation x h k).1 (Ideal.mem_span_singleton.2 b))
variable {X X' : ClosedCurveField p} {A U : CurveWithCusps X} {A' U' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {n : ℕ} {G : Type} [Group G] {N : Subgroup G} (φ : G →* X.Au)
theorem eventually_res_mem_openSubgroup (V : OpenSubgroup (padicAbsGaloisGroup p)) : ∀ᶠ g in finiteIndexSubgroupFilter N, X.res (φ g) ∈ V := by
  have := Subgroup.quotient_finite_of_isOpen _ V.isOpen
  have := V.toSubgroup.finiteIndex_of_finite_quotient
  exact eventually_map_mem_of_relIndex_ne_zero (X.res.comp φ) (K := V.toSubgroup) Subgroup.FiniteIndex.index_ne_zero
theorem eventually_finiteIndexSubgroupFilter_of_near (p2 : p ≠ 2) (h : A.IsHalfIsomorphismGraph A' n R) (r : ∀ g ∈ N, ∃ s', (φ g, s') ∈ R) (P : X.Au → Prop) (a : HyperbolicCurves.HoldsNearIdentity₃ X P) : ∀ᶠ g in finiteIndexSubgroupFilter N, P (φ g) := by
  obtain ⟨S, -, j, t, t1, t2⟩ := A.lv
  obtain ⟨T, f, b⟩ := h.nr
  obtain ⟨V, c⟩ := HyperbolicCurves.p3_op' p2 t2 (f.insert t)
  obtain ⟨H, l, i, d⟩ : ∀ᶠ g in finiteIndexSubgroupFilter N, φ g ∈ X.PointwiseFixingSubgroup {t} := ((eventually_res_mem_openSubgroup φ V).and eventually_mem_finiteIndexSubgroupFilter).mono fun g m => by
    obtain ⟨s, x, y⟩ := (c _).1 m.1
    obtain ⟨g', z⟩ := r g m.2
    obtain ⟨s', w⟩ := b s (mem_Fx_insert_iff.1 x).2 ⟨_, z, y.symm⟩
    have := Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 (.inl t1)) (j.le ((h.nm _ (mul_mem (inv_mem w) z)).2 (by simp [y])).1)
    simpa using mul_mem (mem_Fx_singleton_iff.2 (mem_Fx_insert_iff.1 x).1) this
  obtain ⟨Z, z, a⟩ := a
  exact eventually_finiteIndexSubgroupFilter_of_le l i ((eventually_map_mem_of_relIndex_ne_zero φ (finiteIndex_Fx_subgroupOf ev_holds₂ p2 t2 (Subgroup.map_le_iff_le_comap.2 d) z).index_ne_zero).mono fun g => a _)
theorem hom_apply_pow_eq_nsmul {M : Type} [AddCommGroup M] {F} {χ : X.Au → M} (h : A.IsHomExtendedByZero F χ) {s} (m : s ∈ A.J) (k : ℕ) : χ (s ^ k) = k • χ s := by
  induction k with
  | zero => simpa using h.1 1 (one_mem _) 1 (one_mem _)
  | succ k i => rw [pow_succ, h.1 _ (pow_mem m k) _ m, i, succ_nsmul]
theorem Hm_pair_congruence_class {e f} (he : A.IsPadicClass p e) (hf : A.IsPadicClass l f) {M k m : ℕ} (c : ℤ_[p] × ℤ_[l] →+* ZMod M) (hc : ∀ x y x' y', c (x, y) = c (x', y') ↔ (p : ℤ_[p]) ^ m ∣ x - x' ∧ (l : ℤ_[l]) ^ k ∣ y - y') :
    A.IsHomExtendedByZero (pure 0) fun s => c (e s, f s) := by
  refine ⟨fun s a u b => by beta_reduce; rw [← map_add, he.1 s a u b, hf.1 s a u b]; rfl, fun s a => by beta_reduce; rw [he.2.1 s a, hf.2.1 s a]; exact map_zero c, fun W w => ?_⟩
  obtain ⟨H, ⟨a, ⟨S, a1, a2⟩, a3⟩, b⟩ := l1_op he m
  obtain ⟨H', ⟨-, ⟨S', c1, c2⟩, c3⟩, b'⟩ := l1_op hf k
  refine ⟨H ⊓ H', ⟨inf_le_left.trans a, ⟨S ∪ S', a1.union c1, fun s o => ⟨a2 s (Fx_le_Fx_of_subset (by grind) o), c2 s (Fx_le_Fx_of_subset (by grind) o)⟩⟩, fun V x y s z v => ⟨a3 V x y s z v, c3 V x y s z v⟩⟩, fun s o => ?_⟩
  have : c (e s, f s) = 0 := ((hc _ _ 0 0).2 (by
    rw [sub_zero, sub_zero, ← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← ker_toZModPow, ← ker_toZModPow]
    exact ⟨b s o.1, b' s o.2⟩)).trans (map_zero c)
  exact Set.mem_of_eq_of_mem this (mem_pure.1 w)
theorem exists_mem_J_pair_class_eq {e f} (he : A.IsPadicClass p e) (hf : A.IsPadicClass l f) (se : e.Surjective) (sf : f.Surjective) {M : ℕ} [NeZero M] (c : ℤ_[p] × ℤ_[l] →+* ZMod M) (h : A.IsHomExtendedByZero (pure 0) fun s => c (e s, f s)) (z) : ∃ s ∈ A.J, c (e s, f s) = z := by
  obtain ⟨s, a⟩ := se 1
  obtain ⟨u, b⟩ := sf 1
  have m : s ∈ A.J := by_contra fun o => one_ne_zero (a.symm.trans (he.2.1 s o))
  have m' : u ∈ A.J := by_contra fun o => one_ne_zero (b.symm.trans (hf.2.1 u o))
  obtain ⟨i, x⟩ := ZMod.natCast_zmod_surjective (z * c (1, 0))
  obtain ⟨j, y⟩ := ZMod.natCast_zmod_surjective (z * c (0, 1))
  refine ⟨_, mul_mem (pow_mem m i) (pow_mem m' j), (h.1 _ (pow_mem m i) _ (pow_mem m' j)).trans ?_⟩
  beta_reduce
  rw [hom_apply_pow_eq_nsmul h m, hom_apply_pow_eq_nsmul h m', nsmul_eq_mul, nsmul_eq_mul, x, y, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_add, ← map_add, a, b]
  simp only [Prod.mk_mul_mk, Prod.mk_add_mk, mul_one, zero_mul, add_zero, zero_add]
  exact (congrArg _ (map_one c)).trans (mul_one z)
theorem Kil_transport (sb : TransportAlongGraphCoverings) (p2 : p ≠ 2) {R₁} (w : U.IsClosedIsomorphismGraph₂ U' n R₁) (b : ∀ g ∈ R, g.1 ∈ U.J ∨ g.2 ∈ U'.J → g ∈ R₁) (le : R₁ ≤ R) {q M k : ℕ} {o g : X.Au × X'.Au} {u : Fin k → X.Au × X'.Au} (o1 : o ∈ R) (g1 : g ∈ R) (u1 : ∀ j, u j ∈ R)
    (K : KillsFaithfulPart U' q M o.2 g.2 fun j => (u j).2) : KillsFaithfulPart U q M o.1 g.1 fun j => (u j).1 := fun h ⟨⟨a, i, c⟩, d⟩ => by
  classical
  let T : Submodule ℤ ((X.Au → RatModInt₂) × (X'.Au → RatModInt₂)) :=
    { carrier := {x | (∀ g ∈ R, x.1 g.1 = x.2 g.2) ∧ (∀ s, (∀ s', (s, s') ∉ R) → x.1 s = 0) ∧ ∀ s', (∀ s, (s, s') ∉ R) → x.2 s' = 0}
      add_mem' := fun x y => ⟨fun g m => by simp [x.1 g m, y.1 g m], fun s m => by simp [x.2.1 s m, y.2.1 s m], fun s m => by simp [x.2.2 s m, y.2.2 s m]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      smul_mem' := fun r _ x => ⟨fun g m => by simp [x.1 g m], fun s m => by simp [x.2.1 s m], fun s m => by simp [x.2.2 s m]⟩ }
  have z : ∀ x ∈ T, x.1 = 0 ↔ x.2 = 0 := fun x m => ⟨fun e => funext fun s' => by_contra fun v => v (m.2.2 s' fun s r => v ((m.1 _ r).symm.trans (congrFun e s))),
    fun e => funext fun s => by_contra fun v => v (m.2.1 s fun s' r => v ((m.1 _ r).trans (congrFun e s')))⟩
  have st : ∀ g ∈ R, ∀ x ∈ T, (cj RatModInt₂ g.1 x.1, cj RatModInt₂ g.2 x.2) ∈ T := fun g r x m => ⟨fun s v => m.1 _ (mul_mem (mul_mem (inv_mem r) v) r),
    fun s v => m.2.1 _ fun s' y => v (g.2 * s' * g.2⁻¹) (by convert mul_mem (mul_mem r y) (inv_mem r) using 1; ext1 <;> simp [mul_assoc]),
    fun s' v => m.2.2 _ fun s y => v (g.1 * s * g.1⁻¹) (by convert mul_mem (mul_mem r y) (inv_mem r) using 1; ext1 <;> simp [mul_assoc])⟩
  obtain ⟨h', ⟨a', m⟩, -⟩ := (sb p X p2 U X' U' n R₁ w).2.1 RatModInt₂ _ h pure_neBot.ne a fun s v => (a.2.2 {0} rfl).elim fun H y => y.2 s (Subgroup.mem_sInf.1 v H y.1)
  have t : (h, h') ∈ T := ⟨fun s v => if y : s.1 ∈ U.J then m s (b s v (.inl y)) y else (a.2.1 _ y).trans (a'.2.1 _ fun x => y ((mem_geometric_iff_of_mem_graph w (b s v (.inr x))).2 x)).symm,
    fun s v => a.2.1 _ fun y => (w.1.su s y).elim fun s' x => v s' (le x), fun s' v => a'.2.1 _ fun y => (w.2.1.su s' y).elim fun s x => v s (le (mem_map_prodComm_iff.1 x))⟩
  obtain ⟨x, y⟩ := aeval_and_list_prod_sub_mem_submodule T (cj RatModInt₂ o.1, cj RatModInt₂ o.2) (cj RatModInt₂ g.1, cj RatModInt₂ g.2) (fun j => (cj RatModInt₂ (u j).1, cj RatModInt₂ (u j).2)) (by
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    exacts [st _ o1, st _ g1, st _ (u1 j)]) (cyclotomic M ℤ) _ t
  exact (z _ y).2 (K h' ⟨⟨a', i, (z _ (T.nsmul_mem t (q ^ i))).1 c⟩, (z _ x).1 d⟩)
variable {η : ℕ → Qb p} {e : X.Au → ℤ_[p]} {f : X.Au → ℤ_[l]}
theorem exists_monoidHom_hasValuesAtZero (vh : VH) (p2 : p ≠ 2) (lp : l ≠ p) (z : IsCompatibleRootsOfUnity₃ l η) {d : SheetWithZero l X} (ok : IsZeroSheetForClasses A η e f d) (iw : ∀ g ∈ N, IsInertiaFixingClasses A e f (φ g)) (h : ∀ g ∈ N, ∃ x y, HasValuesAtZero A η e f d (φ g) x y) :
    ∃ α : N →* Multiplicative (ℤ_[p] × ℤ_[l]), ∀ g : N, HasValuesAtZero A η e f d (φ g) (α g).toAdd.1 (α g).toAdd.2 := by
  choose x y h using h
  have v := (vh p X p2 A l η e f d lp z ok).2
  refine ⟨.mk' (fun g => .ofAdd (x g g.2, y g g.2)) fun a b => ?_, fun g => h g g.2⟩
  have := (v _ _ _ _ _ _ (iw _ (a * b).2) (iw _ (a * b).2) (h _ (a * b).2) (by
    rw [Subgroup.coe_mul, map_mul]; exact (v _ _ _ _ _ _ (iw _ a.2) (iw _ b.2) (h _ a.2) (h _ b.2)).1)).2 rfl
  exact congrArg Multiplicative.ofAdd (Prod.ext this.1 this.2)
variable (A η e f) in
def paV {k : ℕ} (d : Fin k → SheetWithZero l X) (g : X.Au) : Prop := ∀ κ, ∀ᶠ m in atTop, ∀ χ : X.Au → ZMod (l ^ κ * p ^ m * p), (∀ s ∈ A.J, ∀ a : ℤ, χ s = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ e s - a ∧ (l : ℤ_[l]) ^ κ ∣ f s - a) →
  ∃ v : Fin k → SheetVertexData X, (∀ i, IsArtinSchreierVertex A (v i) χ ∧ ∀ j, ∀ s ∈ A.J, ∀ W ∈ (v i).P, s • W ∈ (v j).P → i = j) ∧ ∀ i x y, HasValuesAtZero A η e f (d i) g x y →
    ∀ u ∈ A.J, (p : ℤ_[p]) ^ (m + 1) ∣ e u - x → (l : ℤ_[l]) ^ κ ∣ f u - y → (v i).ShiftsReductionBy (u⁻¹ * g) 0
theorem eventually_exists_hasValuesAtZero (hn : HenselSimpleZeros) (vh : VH) (vx : VertexAtZero) (p2 : p ≠ 2) (lp : l ≠ p) {k : ℕ} {d : Fin k → SheetWithZero l X} (z : IsNonconjugateZeroFamily A η e f d) (iw : ∀ g ∈ N, IsInertiaFixingClasses A e f (φ g)) (nr : ∀ P, HyperbolicCurves.HoldsNearIdentity₃ X P → ∀ᶠ g in finiteIndexSubgroupFilter N, P (φ g)) :
    ∀ᶠ g in finiteIndexSubgroupFilter N, (∀ i, ∃ x y, HasValuesAtZero A η e f (d i) (φ g) x y) ∧ paV A η e f d (φ g) := by
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (ser (th (th (d i).φ)) (d i).z) two_pos
  choose V hV using fun i => vx p X p2 A l η e f (d i) lp z.1 (z.2 i).1 (w i) (hw i)
  have a : ∀ i, ∀ᶠ g in finiteIndexSubgroupFilter N, (∃ x y, HasValuesAtZero A η e f (d i) (φ g) x y) ∧ X.res (φ g) • w i = w i := fun i => by
    obtain ⟨-, -, ⟨b, ⟨-, -, -, c, -⟩, -⟩, -, o1, o2⟩ := (z.2 i).1
    obtain ⟨H, le, ix, h⟩ := nr _ (vh p X p2 A l η e f (d i) lp z.1 (z.2 i).1).1
    refine eventually_finiteIndexSubgroupFilter_of_le le ix (((eventually_map_mem_of_relIndex_ne_zero (X.res.comp φ) ((hn p p2 _ _ _ (norm_pos_iff.2 c.1) b b).2.2 _ _ _ o1 o2 (hw i) _ ?_)).and eventually_mem_finiteIndexSubgroupFilter).mono fun g m => ?_)
    · rintro _ ⟨g, m, rfl⟩
      exact (h g m (iw g (le m))).1
    exact ⟨(h g m.2 (iw g (le m.2))).2 (congrArg Prod.fst m.1), congrArg Prod.snd m.1⟩
  filter_upwards [eventually_all.2 a, eventually_all.2 fun i => eventually_res_mem_openSubgroup (N := N) φ (V i), eventually_mem_finiteIndexSubgroupFilter] with g a b c
  refine ⟨fun i => (a i).1, fun κ => (eventually_all.2 fun i => hV i κ).mono fun m h χ o => ?_⟩
  choose v h1 h2 h3 using fun i => h i χ o
  exact ⟨v, fun i => ⟨h1 i, fun j s x W y u => (z.2 i).2 j s x W (h2 i y) (h2 j u)⟩, fun i x y u => h3 i _ x y (iw g c) (b i) (a i).2 u⟩
end
end ProPGrothendieck.CurvesOverTowers
