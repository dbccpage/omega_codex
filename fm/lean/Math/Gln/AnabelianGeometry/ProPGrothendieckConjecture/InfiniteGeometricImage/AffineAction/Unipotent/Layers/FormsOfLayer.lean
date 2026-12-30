import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.BracketOfLogarithms

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.P ProPGrothendieck.SO.F Matrix Submodule
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂ bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem exists_invariant_submodule_bracket_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V] {T N : End K V} {u : Submodule K (End K V)} {v : V} {β κ : K} (ad : ∀ N ∈ u, kaA T N ∈ u) (m : N ∈ u) (v3 : killedByPow u 2 v) (v4 : killedByPow u 1 (T v - β • v)) (v5 : T (N v) = (β - κ) • N v) :
    ∃ S : Submodule K V, v ∈ S ∧ ∀ x ∈ S, T x ∈ S ∧ N x ∈ S ∧ T (N x) + κ • N x = N (T x) := by
  have z : ∀ A ∈ u, A (N v) = 0 := fun A a => killedByPow_apply_of_succ m v3 A ((pow_one u).ge a)
  replace v4 : ∀ A ∈ u, A (T v - β • v) = 0 := fun A a => v4 A ((pow_one u).ge a)
  let S : Submodule K V := ⟨⟨⟨{x | ∃ c : K, ∀ A ∈ u, A x = c • A v}, fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun A m => by rw [map_add, a A m, b A m, add_smul]⟩⟩, 0, by simp⟩, fun c _ ⟨d, b⟩ => ⟨c * d, fun A m => by rw [map_smul, b A m, mul_smul]⟩⟩
  refine ⟨S, ⟨1, by simp⟩, fun x ⟨c, j⟩ => ?_⟩
  have t : ∀ A ∈ u, A (T x) = (c * β) • A v := fun A a => by
    have e : A (T x) - T (A x) = c • (A (T v) - T (A v)) := j _ (ad A a)
    have := v4 A a
    rw [map_sub, map_smul, sub_eq_zero] at this
    rw [j A a, map_smul, this, smul_sub, sub_left_inj] at e
    rw [e, mul_smul]
  exact ⟨⟨_, t⟩, ⟨0, fun A a => by rw [j N m, map_smul, z A a, smul_zero, zero_smul]⟩, by rw [t N m, j N m, map_smul, v5]; module⟩
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (G : Subgroup (MulAut Y.Q)) (s : MulAut Y.Q) (U : Subgroup Y.Q) (e : ℂ_[p]) {h : ℕ} (Φ : (Fin h ⊕ Fin h → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]) (L : MulAut Y.Q → End ℂ_[p] (Fin h ⊕ Fin h → ℂ_[p]))
abbrev kU := span ℂ_[p] (L '' G)
abbrev kB := span ℂ_[p] (Set.range fun z : G × G => L z.1 * L z.2 - L z.2 * L z.1)
structure IsLayerForms : Prop where
  ho : ∀ l, IsZeroExtendedHom U l ↔ ∃ v, Φ v = l
  inj : Function.Injective Φ
  ls : ∀ v, lg s (Φ v) = Φ (L s v)
  lk : ∀ k ∈ G, ∀ v, lg k (Φ v) = Φ (L k v)
  t : ∀ x y, muBilinForm _ h (L s x) y + muBilinForm _ h x (L s y) = e * muBilinForm _ h x y
  sk : ∀ N ∈ kU G L, ∀ x y, muBilinForm _ h (N x) y + muBilinForm _ h x (N y) = 0
  ad : ∀ N ∈ kU G L, kaA (L s) N ∈ kU G L
  nl : ∃ r, kU G L ^ r = ⊥
variable {G s U e Φ L}
theorem existsUnique_muBilinForm_eq_dual (f : Dual ℂ_[p] (Fin h ⊕ Fin h → ℂ_[p])) : ∃! y, ∀ x, muBilinForm _ h x y = f x := existsUnique_of_exists_of_unique (exists_muBilinForm_eq_dual f) fun _ _ a b => sub_eq_zero.1 (eq_zero_of_forall_muBilinForm_eq_zero fun u => by simp [a, b])
theorem bracket_span_le_span_sq : kB G L ≤ kU G L ^ 2 := span_le.2 (by
  rintro _ ⟨z, rfl⟩; rw [sq]; exact sub_mem (mul_mem_mul (subset_span ⟨_, z.1.2, rfl⟩) (subset_span ⟨_, z.2.2, rfl⟩)) (mul_mem_mul (subset_span ⟨_, z.2.2, rfl⟩) (subset_span ⟨_, z.1.2, rfl⟩)))
theorem bracket_mem_kB_of_mem_kU {M N} (m : M ∈ kU G L) (n : N ∈ kU G L) : M * N - N * M ∈ kB G L := (map₂_span_span ℂ_[p] (LinearMap.mul ℂ_[p] _ - (LinearMap.mul ℂ_[p] _).flip) _ _).trans_le (span_mono (by rintro _ ⟨_, ⟨a, i, rfl⟩, _, ⟨b, j, rfl⟩, rfl⟩; exact ⟨(⟨a, i⟩, ⟨b, j⟩), rfl⟩)) (apply_mem_map₂ _ m n)
theorem killedByPow_iff_forall_word {n v} : killedByPow (kU G L) n v ↔ ∀ w : List G, w.length = n → (w.map fun k : G => L k).prod v = 0 := by
  induction n generalizing v with
  | zero => exact ⟨fun h w o => by simpa [List.length_eq_zero_iff.1 o] using h 1 (one_le.1 (pow_zero _).ge), fun h A _ => by rw [show v = 0 from h [] rfl, map_zero]⟩
  | succ n i => exact ⟨fun h w o => by obtain ⟨w, k, rfl⟩ := (w.eq_nil_or_concat').resolve_left (by rintro rfl; simp at o); simpa using i.1 (killedByPow_apply_of_succ (subset_span ⟨k, k.2, rfl⟩) h) w (by simpa using o), fun h A a =>
      Submodule.mul_induction_on (pow_succ (kU G L) n ▸ a :) (fun x a y b => (span_le (p := LinearMap.ker (x ∘ₗ LinearMap.applyₗ v))).2 (by rintro _ ⟨k, m, rfl⟩; exact i.2 (fun w o => by have := h (w ++ [(⟨k, m⟩ : G)]) (by simpa); rw [List.map_append, List.prod_append] at this; simpa using this) x a) b) fun x y i j => by simp [i, j]⟩
theorem word_prod_mem_pow_length (w : List G) : (w.map fun k : G => L k).prod ∈ kU G L ^ w.length := w.rec (one_le.1 (pow_zero _).ge) fun k w i => by rw [List.length_cons, pow_succ']; exact mul_mem_mul (subset_span ⟨_, k.2, rfl⟩) i
theorem foldr_lg_eq_map_prod (lk : ∀ k ∈ G, ∀ v, lg k (Φ v) = Φ (L k v)) (w : List G) (v) : w.foldr (lg ·.1) (Φ v) = Φ ((w.map fun k : G => L k).prod v) := w.rec rfl fun k w i => by rw [List.foldr_cons, i, lk _ k.2]; rfl
theorem lw_eq_linearCombination₂ (lk : ∀ k ∈ G, ∀ v, lg k (Φ v) = Φ (L k v)) {d : _ →₀ ℂ_[p]} (m : ∀ k ∈ d.support, k ∈ G) (v) : lw d (Φ v) = Φ (Finsupp.linearCombination _ L d v) := by
  simp only [lw, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]; exact Finset.sum_congr rfl fun k o => by rw [lk k (m k o)]
namespace IsLayerForms
variable (H : IsLayerForms G s U e Φ L)
include H
theorem z {v} : Φ v = 0 ↔ v = 0 := map_eq_zero_iff _ H.inj
theorem gw {β v} : HasGeneralizedWeight s β (Φ v) ↔ v ∈ (L s).maxGenEigenspace β := (exists_congr fun m => by
  rw [show (fun f => lg s f - β • f)^[m] (Φ v) = Φ (((L s - β • 1) ^ m) v) from m.rec rfl fun m i => by simp [Function.iterate_succ_apply', i, H.ls, pow_succ'], H.z]).trans (End.mem_maxGenEigenspace ..).symm
theorem z1 {v} : killedByPow (kU G L) 1 v ↔ ∀ t ∈ G, lg t (Φ v) = 0 := killedByPow_iff_forall_word.trans ⟨fun h t m => by simpa [H.lk t m, H.z] using h [⟨t, m⟩] rfl, fun h w o => by obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 o; simpa [H.lk _ t.2, H.z] using h t t.2⟩
theorem bt {β} : IsLastStepWeight G s U β ↔ hasLengthTwoVector (L s) (kU G L) β := by
  have : ∀ v, killedByPow (kU G L) 2 v ↔ ∀ t ∈ G, ∀ t' ∈ G, lg t' (lg t (Φ v)) = 0 := fun v => killedByPow_iff_forall_word.trans ⟨fun h t m t' m' => by simpa [H.lk t m, H.lk t' m', H.z] using h [⟨t', m'⟩, ⟨t, m⟩] rfl, fun h w o => by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 o; simpa [H.lk _ a.2, H.lk _ b.2, H.z] using h b b.2 a a.2⟩
  simp [IsLastStepWeight, hasLengthTwoVector, H.ho, H.gw, H.z1, this, -End.mem_maxGenEigenspace]
theorem mx {n} : (∃ (w : List G) (l : Y.Q → ℂ_[p]), w.length = n ∧ IsZeroExtendedHom U l ∧ w.foldr (lg ·.1) l ≠ 0) ↔ kU G L ^ n ≠ ⊥ := by
  rw [Ne, show kU G L ^ n = ⊥ ↔ ∀ v, killedByPow (kU G L) n v from ⟨fun o v A a => by simp [show A = 0 from o.le a], fun o => eq_bot_iff.2 fun A a => LinearMap.ext fun v => o v A a⟩]
  simp only [killedByPow_iff_forall_word, H.ho, not_forall]
  exact ⟨fun ⟨w, _, a, ⟨v, rfl⟩, b⟩ => ⟨v, w, a, fun o => b (by rw [foldr_lg_eq_map_prod H.lk, o, map_zero])⟩, fun ⟨v, w, a, b⟩ => ⟨w, _, a, ⟨v, rfl⟩, by rwa [foldr_lg_eq_map_prod H.lk, Ne, H.z]⟩⟩
theorem fo (C : List ℂ_[p]) {k} (m : k ∈ G) : ∀ v, C.foldr (fun κ A => br A (lg s) - κ • A) (lg k) (Φ v) = Φ (C.foldr (fun κ A => kaA (L s) A - κ • A) (L k) v) := C.rec (H.lk k m) fun κ C i v => by simp [br, i, H.ls, kaA]
theorem bs (a : G × G →₀ ℂ_[p]) (v) : (a.sum fun z c => c • br (lg z.1.1) (lg z.2.1) (Φ v)) = Φ ((a.sum fun z c => c • (L z.1 * L z.2 - L z.2 * L z.1)) v) := by simp [Finsupp.sum, br, H.lk]
theorem gc {c T} (g : GeneratorWeightsBelowDegree G s U (c + 2) T) : ∃ C, (∀ κ ∈ C, T κ) ∧ kaG (L s) (kU G L) (kB G L) C := g.imp fun C o => ⟨o.1, H.ad, fun N m => (span_le (p := (kB G L).comap (kaA (L s)))).2 (by
    rintro _ ⟨z, rfl⟩
    have a := fun k : G => (subset_span ⟨_, k.2, rfl⟩ : L k ∈ kU G L)
    exact Set.mem_of_eq_of_mem (x := kaA (L s) _) (s := kB G L) (by simp only [kaA, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]; noncomm_ring) (add_mem (bracket_mem_kB_of_mem_kU (H.ad _ (a z.1)) (a z.2)) (bracket_mem_kB_of_mem_kU (a z.1) (H.ad _ (a z.2))))) m, fun N m => by
  have f : ∀ N, C.foldr (fun κ A => kaA (L s) A - κ • A) N = (C.map fun κ => kaA (L s) - κ • 1).prod N := fun N => C.rec rfl fun κ C i => by simp [i]
  refine f N ▸ (span_le (p := (kB G L).comap _)).2 ?_ m
  rintro _ ⟨k, m, rfl⟩
  obtain ⟨a, b, w⟩ := o.2 k m
  refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨a, LinearMap.ext fun v => H.inj ?_⟩
  have u := (H.ho _).2 ⟨v, rfl⟩
  rw [← f, ← H.fo C m, w _ u.1 u.2.1 (logarithmCondition_mono (matrixLog_ho u) le_rfl (by omega)).2, H.bs, left_eq_add]
  refine Finset.sum_eq_zero fun q _ => smul_eq_zero_of_right _ (funext fun y => (tendsto_const_nhds.congr fun n => (mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)).symm).limUnder_eq)
  rw [← map_pow, MulAut.conj_apply]
  have i := U.pow_mem q.2 (p ^ n)
  by_cases w : y ∈ U
  · exact add_right_cancel ((u.2.2 _ (mul_mem (mul_mem i w) (inv_mem i)) _ i).symm.trans (by rw [inv_mul_cancel_right, u.2.2 _ i _ w, add_comm]))
  rw [u.2.1 y w, u.2.1 _ fun o => w ((mul_mem_cancel_left i).1 ((mul_mem_cancel_right (inv_mem i)).1 o))]⟩
end IsLayerForms
end
theorem exists_layer_coordinates_Ly : ForallGroupMultiplierLayer fun p _ Y G s _ e U => ∀ h (z : Fin h ⊕ Fin h → U), IsProPSurfaceGroup p (z ∘ .inl) (z ∘ .inr) → ∃ (φ : _ → Y.Q → ℚ_[p]) (A : _ → Matrix _ _ ℚ_[p]), (∀ (v : _ → ℂ_[p]) i, lgF φ v (z i) = v i) ∧ IsLayerForms G s U e (lgF φ) fun k => toLin' (bc (A k)) := by
  intro p _ Y G s q U mo ju sm ss hq nm _ cr h z sf
  obtain ⟨φ, r, A, f1, f2, -, -, f5⟩ := exists_layer_matrices_muBilinForm_skew cr sf
  have inj : Function.Injective (lgF (C := ℂ_[p]) φ) := fun u v o => funext fun i => by rw [← (f1 u).2, o, (f1 v).2]
  refine ⟨φ, A, fun v => (f1 v).2, ?_⟩
  replace f5 : ∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → (∀ v, lg k (lgF φ v) = lgF φ ((fun k => toLin' (bc (A k))) k v)) ∧ ∀ q, HasMultiplier₂ k q → ∀ u v, muBilinForm _ h ((fun k => toLin' (bc (A k))) k u) v + muBilinForm _ h u ((fun k => toLin' (bc (A k))) k v) = lm p (zC p q) * muBilinForm _ h u v :=
    fun k o => ⟨fun v => ((f5 k o).2.2.1 v).symm, fun q t => ((f5 k o).2.2.2 q t).elim fun c o => o.1 ▸ o.2⟩
  generalize (fun k => toLin' (bc (A k))) = L at f5
  generalize lgF (C := ℂ_[p]) φ = Φ at *
  have lk := fun k m => (f5 k (sm k m).1).1
  refine ⟨fun l => ⟨fun o => ⟨_, f2 l o⟩, fun ⟨v, o⟩ => o ▸ (f1 v).1⟩, inj, (f5 s ss).1, lk, (f5 s ss).2 q hq, fun N m x y => span_induction ?_ (by simp) (fun _ _ _ _ a b => by simp; linear_combination a + b)
    (fun c _ _ a => by simp; linear_combination c * a) m, fun N m => mem_comap.1 ((span_le (p := comap (kaA (L s)) (kU G L))).2 ?_ m), (ju U cr).imp fun n o => eq_bot_iff.2 fun B a => LinearMap.ext fun v => killedByPow_iff_forall_word.2 (fun w e => inj ((foldr_lg_eq_map_prod lk w v).symm.trans ((o w e _ (f1 v).1).trans (map_zero _).symm))) B a⟩ <;> rintro _ ⟨k, m, rfl⟩
  swap; · exact ((f5 k (sm k m).1).2 1 (sm k m).2 x y).trans (mul_eq_zero_of_left (tendsto_const_nhds.congr fun n => by simp).limUnder_eq _)
  obtain ⟨d, a, b⟩ := exists_bracket_log_eq_log_combination mo.1 (fun k m => (sm k m).1) (bracketOfLogarithms_of_Ju ju fun k m => (sm k m).1) ss nm cr m
  exact mem_comap.2 (neg_mem_iff.1 ((Finsupp.mem_span_image_iff_linearCombination _).2 ⟨d, a, LinearMap.ext fun v => inj (by rw [← lw_eq_linearCombination₂ lk a, ← b _ (f1 v).1]; simp [br, lk k m, (f5 s ss).1, kaA])⟩))
theorem exists_isLayerForms : ForallGroupMultiplierLayer fun _ _ _ G s _ e U => ∃ h Φ L, IsLayerForms (h := h) G s U e Φ L := fun p _ Y G s q U a b c d e f g cr => by
  obtain ⟨h, x, -, sf, -⟩ := C.exists_surface_generators_dual_basis Y cr.1
  exact (exists_layer_coordinates_Ly p Y G s q U a b c d e f g cr h x sf).elim fun _ ⟨_, o⟩ => ⟨_, _, _, o.2⟩
theorem kf_of (bq : LastStepWeightOnRay) : PositiveWeightsMaximalWordLength := by
  classical
  intro p _ Y G s q _ a b c d e f g cr φ gc
  have : ∃ n, ∀ U, IsOpenCharacteristicSubgroup U → ¬ ∃ (w : List G) (l : Y.Q → ℂ_[p]), w.length = n ∧ IsZeroExtendedHom U l ∧ w.foldr (lg ·.1) l ≠ 0 := (exists_nat_gt _).elim fun n o => ⟨n + 2, fun U u w => by
    obtain ⟨h, Φ, L, H⟩ := exists_isLayerForms p Y G s q U a b c d e f g u
    obtain ⟨C, x, y⟩ := H.gc (gc U u)
    refine o.not_ge (le_weight_of_pow_ne_bot y bracket_span_le_span_sq H.nl.choose_spec H.t existsUnique_muBilinForm_eq_dual H.sk φ x (fun β t => ?_) (H.mx.1 w))
    obtain ⟨κ, k, rfl | ⟨r, r0, t⟩⟩ := bq p Y G s q U a b c d e f g u _ β (gc U u) (H.bt.2 t)
    · simp
    rw [eq_add_of_sub_eq t, map_add, ← Rat.smul_def, map_rat_smul, Rat.smul_def]; have := zero_le_one.trans k; positivity⟩
  have dn : ∀ m n U, (∃ (w : List G) (l : Y.Q → ℂ_[p]), w.length = m + n ∧ IsZeroExtendedHom U l ∧ w.foldr (lg ·.1) l ≠ 0) → ∃ (w : List G) (l : Y.Q → ℂ_[p]), w.length = n ∧ IsZeroExtendedHom U l ∧ w.foldr (lg ·.1) l ≠ 0 := fun m n U ⟨w, l, x, y, z⟩ => ⟨w.drop m, l, by simp [x], y, fun o => z (by
    rw [← w.take_append_drop m, List.foldr_append, o]; exact (w.take m).rec rfl fun k _ i => by rw [List.foldr_cons, i]; exact funext fun y => (tendsto_const_nhds.congr fun n => by simp).limUnder_eq)⟩
  obtain ⟨k, o⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find this) fun o => by
    obtain ⟨l, _, cl, _, t⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
    exact (o ▸ Nat.find_spec this) ⊤ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ ⟨[], _, rfl, C.isForm_padicComplex_comp (m := fun y => (l y).toAdd) ⟨cl, by simp, by simp⟩, fun z => by
      simp [om, show ∀ y, (l y).toAdd = 0 from fun y => C.zC_injective ((congrFun z y).trans (map_zero _).symm)] at t⟩
  exact ⟨k, fun n => ⟨fun l => by simpa only [not_forall, not_not, exists_prop] using Nat.find_min this (m := n) (by omega), fun ⟨U, u, w⟩ => not_lt.1 fun l => Nat.find_spec this U u (dn (n - (k + 1)) _ U (by rwa [o, Nat.sub_add_cancel l]))⟩⟩
theorem mv_holds : MaximalWordLengthWeights := by
  intro p _ Y G s q U a b c d e f g cr κ k0 k gc mx ek bt t m β l o w n
  obtain ⟨h, Φ, L, H⟩ := exists_isLayerForms p Y G s q U a b c d e f g cr
  obtain ⟨C, x, y⟩ := H.gc gc
  obtain ⟨r, z⟩ := H.nl
  have F : ∀ γ v, v ∈ (L s).maxGenEigenspace γ → ¬ killedByPow (kU G L) 1 v → ∃ a : ℤ, a ≤ k + 1 ∧ γ = a * κ := fun γ v i j => by
    obtain ⟨m, -, u, c, c1, c2⟩ := exists_hasLengthTwoVector_sub_sum y bracket_span_le_span_sq z i j
    have := (mx _).2 ⟨U, cr, H.mx.2 u⟩
    rw [Finset.sum_eq_card_nsmul fun i _ => x _ (c1 i), Finset.card_fin, nsmul_eq_mul] at c2
    obtain t | t | t := bt _ (H.bt.2 c2)
    exacts [⟨m, by omega, by push_cast; linear_combination t⟩, ⟨m + 1, by omega, by push_cast; linear_combination t⟩, ⟨m + 2, by omega, by push_cast; linear_combination t⟩]
  obtain ⟨v, rfl⟩ := (H.ho l).1 o
  replace n := mt (H.z1.1 · t m) n
  obtain ⟨i, i1, rfl⟩ := F _ v (H.gw.1 w) n
  obtain ⟨_, u, N, n1, n2, n3⟩ := exists_weight_vector_not_killedByPow y bracket_span_le_span_sq z n
  obtain rfl := x _ u
  obtain ⟨v', v1, v2⟩ := exists_complementary_weight_not_killedByPow_one H.t existsUnique_muBilinForm_eq_dual H.sk n1 (apply_mem_maxGenEigenspace_sub n2 (H.gw.1 w)) fun q => n3 fun _ _ => by rw [q, map_zero]
  obtain ⟨j, j1, j2⟩ := F _ _ v1 v2
  have : i = k + 3 - j := Int.cast_injective (α := ℂ_[p]) (mul_right_cancel₀ k0 (by push_cast; linear_combination ek - j2))
  exact ⟨i, ⟨by omega, i1⟩, rfl⟩
theorem re_of (rw : RootWeightsAmongGenerators) : NonvanishingWordsWeightPairs := by
  intro p _ Y G s q U a b c d e f g cr T T' k k0 g3 g2 mx n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
  simp only [WordsVanishOnRootDuals, not_forall] at n
  obtain ⟨w, l, y, y', lw, r, r', ⟨o, m, ⟨h, z, χ, l', u, uv, du, t⟩, j⟩, n⟩ := n
  obtain ⟨φ, A, ev, H⟩ := exists_layer_coordinates_Ly p Y G s q U a b c d e f g cr h z uv.2.1
  obtain ⟨C, x, i⟩ := H.gc g2
  obtain ⟨v, rfl⟩ := (H.ho l).1 o
  obtain ⟨γ, κ, X, L, a1, a2, a3, a4, a5⟩ := exists_weight_sum_decomposition (k := k) i bracket_span_le_span_sq H.t existsUnique_muBilinForm_eq_dual H.sk (not_not.1 fun o => by have := (mx _).2 ⟨U, cr, H.mx.2 o⟩; omega) (lw ▸ word_prod_mem_pow_length w :) (.proj y' ∘ₗ lgF φ) (v := v) (foldr_lg_eq_map_prod H.lk w v ▸ n :)
  have R := fun i y r => rw p Y G s q U a b c d e f g cr T y _ _ g3 r ((H.ho _).2 ⟨X i, rfl⟩) (H.z1.1 (a1 i).2.1) (H.gw.2 (a1 i).1)
  refine ⟨γ, κ, L, fun i => ⟨?_, x _ (a1 i).2.2.1, H.bt.2 (a1 i).2.2.2⟩, fun i => x _ (a2 i), a3⟩
  fin_cases i
  · exact R 0 y' r' a4
  refine R 1 y r (du.2 _ ((H.ho _).2 ⟨_, rfl⟩) ▸ ?_)
  rw [funext (ev _), show (fun i => l' (z i)) = zC p u • v from funext fun i => by rw [t, map_mul, ← j, ev]; rfl]
  exact (LinearMap.congr_fun (map_smul (muBilinForm _ h) (zC p u) v) (X 1)).trans_ne (mul_ne_zero (u.isUnit.map _).ne_zero a5)
variable (cg : CompactAutomorphismGroups) (ph : WeightSignsExist) (ju : NoPlaneInnerError) (pl : P.PlanesFromVectors) (jh : NoPlaneConstantMoments) (r3 : R3) (hh : ConstantMomentsOrInnerKernel)
include cg ph ju pl jh r3 hh
theorem formsOfLayer_AF_Ly : ForallGroupMultiplierLayer fun p _ _ G s _ e O => ∀ h Φ L, IsLayerForms (h := h) G s O e Φ L → ∀ N ∈ kU G L, ∀ κ β (S : Submodule ℂ_[p] _), (∀ x ∈ S, L s x ∈ S ∧ N x ∈ S ∧ L s (N x) + κ • N x = N (L s x)) → ∀ v ∈ S, v ∈ (L s).maxGenEigenspace β → N v ≠ 0 → N (N v) = 0 →
    L s (N v) = (β - κ) • N v → β = 0 ∨ ∃ r : ℚ, 0 ≤ r ∧ β - κ = r * κ := by
  classical
  unfold P.PlanesFromVectors VirtuallySolubleAction.ForAllGroupRingPairs at pl
  unfold NoPlaneConstantMoments P.ForallUnipotentAtTorsion P.ForallWeightPlanes VirtuallySolubleAction.ForAllGroupRingPairs at jh
  unfold NoPlaneInnerError P.ForallWeightPlanes VirtuallySolubleAction.ForAllGroupRingPairs at ju
  intro p _ Y G s q O mo j sm ss _ nm fl cr h Φ L H N m κ β S st v i v1 v2 v3 v4
  replace sm := fun k m => (sm k m).1
  have vu := bracketOfLogarithms_of_Ju j sm
  obtain ⟨d₀, d1, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 m
  obtain ⟨U, uo, cu, K⟩ := hh p Y G s mo fl ss O cr
  obtain ⟨d, j, w1, w2, w3, w4⟩ := exists_weight_lift_supported mo.1 sm vu ss nm uo cu d1 κ (· ∈ S.map Φ) (by
    rintro _ ⟨x, a, rfl⟩; exact ⟨(H.ho _).2 ⟨x, rfl⟩, ⟨_, (st x a).1, (H.ls x).symm⟩, by simp only [lw_eq_linearCombination₂ H.lk d1, H.ls, ← (st x a).2.2, map_add, map_smul]⟩)
  obtain ⟨-, -, c2⟩ := cg p Y
  obtain ⟨-, c4, c5⟩ := c2 _ mo.1
  obtain ⟨Γ, g1, g2, g3, g4, -⟩ := (c4 fun k m => Subgroup.subset_closure (sm k m)).2 _ nm ss
  have ag := ((c2 Γ g1).2.1 (g4.trans inf_le_left)).1
  have su : ∀ k ∈ (Finsupp.single s (1 : ℂ_[p])).support ∪ d.support, k ∈ Γ := fun k h => (Finset.mem_union.1 h).elim (fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ g3) fun h => g2 (w1 k h)
  by_contra! z
  have a0 : β - κ ≠ 0 := by simpa using z.2 0 le_rfl
  have sg := ph _ _ β 0 a0 z.1 (by simpa using z.2)
  let E := S.equivMapOfInjective Φ H.inj
  let c := E.conjAlgEquiv ℂ_[p]
  have ce : ∀ A x, c A (E x) = E (A x) := fun A x => by simp [c]
  obtain ⟨n, v1⟩ := (End.mem_maxGenEigenspace ..).1 v1
  obtain ⟨x, a, pn⟩ := ag _ pl _ d U su cu.1 O _ (c ((L s).restrict fun x a => (st x a).1)) (c (.restrict _ fun x a => (st x a).2.1)) β κ (E ⟨v, i⟩) n uo (E.surjective.forall.2 fun x => by
      rw [ce, ce]; exact ⟨(H.ho _).2 ⟨x, rfl⟩, (twistedBracket_single_one ..).trans (H.ls x), (w2 _ (E x).2).trans (lw_eq_linearCombination₂ H.lk d1 x)⟩) (by rw [← map_mul, ← map_mul, ← map_smul, ← map_add]; exact congrArg c (LinearMap.ext fun x => Subtype.ext (st _ x.2).2.2)) (by
      rw [← map_one c, ← map_smul, ← map_sub, ← map_pow, ce, E.map_eq_zero_iff]
      refine Subtype.ext (.trans ?_ v1); clear v1
      exact n.rec rfl fun n i => by simp [pow_succ', ← i]) (by rw [ce, Ne, E.map_eq_zero_iff]; exact mt (congrArg Subtype.val) v2) (by rw [ce, ce, E.map_eq_zero_iff]; exact Subtype.ext v3) (by rw [ce, ce, ← map_smul]; exact congrArg E (Subtype.ext v4))
  have A : ad (.single s 1) d 0 κ = ad (.single s 1) d (β - κ) β := by ext1; simp only [ad, sub_zero, sub_sub_cancel]
  simp only [IsOneWeightModulo, AdjointWordsNilpotent, A] at w3 w4
  rcases K with ⟨c, K⟩ | K
  · obtain ⟨-, E, _, _, _, _, κ, ct, rfl⟩ := g1
    exact ag _ jh _ d U su cu.1 _ β x a a0 pn _ (inf_le_left.trans (inf_le_inf_right _ g2)) ⟨_, le_rfl, by simp, by
      rintro _ ⟨k, rfl⟩; exact ((c5 _).2 (ct.comp (.prodMk_right k)) (g4 ⟨k, rfl⟩).2).2 U cu⟩ (r3 p Y _ U mo.1 vu cu) j c w3 (fun _ => w4) K sg
  · exact ag _ ju _ d U su cu.1 _ β x a a0 pn j g1.1 (fun S h => (w3 S h).imp fun b o => ⟨fun k y => K (o.1 k y), o.2⟩) (fun _ => .inr w4) sg
theorem lastStepWeightOnRay_holds : LastStepWeightOnRay := by
  intro p _ Y G s q U a b c d e f g cr T β gc bt
  obtain ⟨h, Φ, L, H⟩ := exists_isLayerForms p Y G s q U a b c d e f g cr
  obtain ⟨C, x, y⟩ := H.gc gc
  obtain ⟨κ, k, N, m, v, v1, -, v2, v3, v4, v5⟩ := exists_weight_vector_apply_eigenvector y bracket_span_le_span_sq H.nl.choose_spec (H.bt.1 bt)
  obtain ⟨S, i, j⟩ := exists_invariant_submodule_bracket_eq H.ad m v3 v4 v5
  exact ⟨κ, x κ k, formsOfLayer_AF_Ly cg ph ju pl jh r3 hh p Y G s q U a b c d e f g cr h Φ L H N m κ β S j v i v1 v2 (killedByPow_apply_of_succ m v3 N ((pow_one (kU G L)).ge m)) v5⟩
end ProPGrothendieck.SO.A.U
