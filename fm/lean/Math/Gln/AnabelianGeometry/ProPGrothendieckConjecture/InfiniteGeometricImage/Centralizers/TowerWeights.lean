import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O W : Subgroup Y.Q} {k s t u σ : MulAut Y.Q} {f : Y.Q → ℤ_[p]} {S : ℤ_[p][X]}
abbrev pz (k : MulAut Y.Q) : Module.End ℤ_[p] (Y.Q → ℤ_[p]) := LinearMap.funLeft _ _ k
def NoRootOfUnityRoot (S : ℤ_[p][X]) : Prop := ∀ z : ℂ_[p], IsOfFinOrder z → S.eval₂ (zC p) z ≠ 0
def IsFixedAnnihilatedForm (U : Subgroup Y.Q) (u σ : MulAut Y.Q) (S : ℤ_[p][X]) (f : Y.Q → ℤ_[p]) : Prop := IsZeroExtendedHom U f ∧ f ∘ u = f ∧ aeval (pz σ) S f = 0
theorem pz_pow (n : ℕ) : pz k ^ n = pz (k ^ n) := n.rec rfl fun n q => by rw [pow_succ', pow_succ, q]; rfl
theorem aeval_pullback_apply_eq_sum (P : ℤ_[p][X]) (y) : aeval (pz k) P f y = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * f ((k ^ j) y) := by
  simp [aeval_eq_sum_range, pz_pow]
theorem zC_comp_aeval_pz (P : ℤ_[p][X]) : zC p ∘ aeval (pz k) P f = aeval (pb k) (P.map (zC p)) (zC p ∘ f) := _root_.funext fun y => by
  simp [pz_pow, aeval_eq_sum_range, natDegree_map_eq_of_injective zC_injective, pb_pow₂]
theorem isForm_aeval_pullback (c : Continuous k) (e : IsOpenInvariant k U) (P : ℤ_[p][X]) (h : IsZeroExtendedHom U f) : IsZeroExtendedHom U (aeval (pz k) P f) := Ho_of_mem_span (by
  rw [aeval_endomorphism]
  exact sum_mem fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span (by rw [pz_pow]; exact isForm_comp_of_isOpenInvariant h (continuous_coe_pow c n) (e.pow n))))
theorem form_eq_zero_of_eq_zero_on_open (h : IsZeroExtendedHom U f) (o : IsOpen (O : Set Y.Q)) (le : O ≤ U) (z : ∀ y ∈ O, f y = 0) : f = 0 :=
  _root_.funext fun y => zC_injective ((congrFun ((Ho_indicator_and_eq_zero_of_restrict (isForm_padicComplex_comp h) o le).2 fun y m => by simp [z y m]) y).trans (by simp))
theorem Ho_apply_pow (h : IsZeroExtendedHom U f) {y} (m : y ∈ U) (n : ℕ) : f (y ^ n) = n * f y := by
  obtain ⟨g, e⟩ := exists_monoidHom_eq_form h
  have := e (⟨y, m⟩ ^ n)
  rwa [map_pow, toAdd_pow, ← e, nsmul_eq_mul] at this
theorem commute_aeval_right {R A : Type} [CommRing R] [Ring A] [Algebra R A] {a b : A} (h : Commute a b) (P : R[X]) : Commute a (aeval b P) := by
  rw [aeval_eq_sum_range]; exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _
theorem commute_pz (h : Commute k s) : Commute (pz k) (pz s) := LinearMap.ext fun f => _root_.funext fun y => congrArg f (DFunLike.congr_fun h.symm.eq y)
theorem exists_isFixedAnnihilatedForm_div (h : IsFixedAnnihilatedForm O u σ S f) (le : W ≤ O) (a1 : IsOpenInvariant u W) (a2 : IsOpenInvariant σ W) {a : ℤ_[p]} (a0 : a ≠ 0) (d : ∀ y ∈ W, a ∣ f y) : ∃ g, IsFixedAnnihilatedForm W u σ S g ∧ ∀ y ∈ W, f y = a * g y := by
  classical
  let ρ : Module.End ℤ_[p] (Y.Q → ℤ_[p]) := ⟨⟨Set.indicator W, fun _ _ => Set.indicator_add' ..⟩, fun r f => Set.indicator_const_smul _ r f⟩
  have c : ∀ k, IsOpenInvariant k W → Commute ρ (pz k) := fun k e => LinearMap.ext fun f => _root_.funext fun y => by
    show Set.indicator W (f ∘ k) y = Set.indicator W f (k y)
    simp [Set.indicator, e.2 y]
  choose g hg using fun y => show a ∣ ρ f y by
    show a ∣ Set.indicator W f y
    by_cases m : y ∈ W
    · rw [Set.indicator_of_mem m]; exact d y m
    · rw [Set.indicator_of_notMem m]; exact dvd_zero _
  have e : ρ f = a • g := _root_.funext hg
  have i := smul_right_injective (Y.Q → ℤ_[p]) a0
  have w : ∀ y ∈ W, f y = a * g y := fun y m => (Set.indicator_of_mem m f).symm.trans (hg y)
  refine ⟨g, ⟨⟨?_, fun y m => mul_left_cancel₀ a0 (by rw [← hg, mul_zero]; exact Set.indicator_of_notMem m f), fun y m z n => mul_left_cancel₀ a0 (by
    rw [mul_add, ← w y m, ← w z n, ← w _ (mul_mem m n), h.1.2.2 y (le m) z (le n)])⟩, i ?_, i ?_⟩, w⟩
  · refine ((continuous_const_mul a).isClosedEmbedding (mul_right_injective₀ a0)).isInducing.continuous_iff.2 (Continuous.congr (f := Set.indicator W f) ?_ hg)
    exact h.1.1.indicator (by simp [IsClopen.frontier_eq ⟨W.isClosed_of_isOpen a1.1, a1.1⟩])
  · show a • pz u g = a • g
    rw [← map_smul, ← e, ← Module.End.mul_apply, ← (c u a1).eq]; exact congrArg ρ h.2.1
  · show a • _ = a • 0
    rw [← map_smul, ← e, ← Module.End.mul_apply, ← (commute_aeval_right (c σ a2) S).eq, Module.End.mul_apply, h.2.2, map_zero, smul_zero]
theorem exists_Ke_pow_of_le (c : Continuous k) (o : IsOpen (O : Set Y.Q)) : ∃ b ≠ 0, ∀ W, O ≤ W → IsOpenInvariant (k ^ (b : ℕ)) W := by
  obtain ⟨N, cr, le⟩ := exists_Cr_subset_of_isOpen Y o (one_mem _)
  have := normal_of_Cr cr
  obtain ⟨b, b0, fb, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr c)
  exact ⟨b, b0, fun W l => ⟨Subgroup.isOpen_mono l o, fun y => by rw [← mul_inv_cancel_left y ((k ^ b) y), W.mul_mem_cancel_right (l (le (fb y)))]⟩⟩
theorem exists_poly_annihilates_unipotent_complement (c : Continuous k) (e : IsOpenInvariant k O) : ∃ N ≠ 0, ∃ (n : ℕ) (R : ℤ_[p][X]), NoRootOfUnityRoot R ∧ ∀ f, IsZeroExtendedHom O f → aeval (pz (k ^ (N : ℕ))) R (((1 - pz (k ^ N)) ^ n) f) = 0 := by
  classical
  obtain ⟨h, x, l, -, B⟩ := exists_surface_generators_dual_basis Y e.1
  let A := (zC p).mapMatrix (mx l (Subtype.val ∘ x) k)
  obtain ⟨m, m0, hm⟩ : ∃ m ≠ 0, ∀ z ∈ A.charpoly.roots, IsOfFinOrder z → z ^ m = 1 := ⟨∏ z ∈ A.charpoly.roots.toFinset with IsOfFinOrder z, orderOf z,
    Finset.prod_ne_zero_iff.2 fun z o => (Finset.mem_filter.1 o).2.orderOf_pos.ne', fun z o w => orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 o, w⟩))⟩
  obtain ⟨P, q, p1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (mx l (Subtype.val ∘ x) (k ^ m)).charpoly_monic.ne_zero 1
  rw [dvd_iff_isRoot] at p1
  generalize rootMultiplicity 1 (mx l (Subtype.val ∘ x) (k ^ m)).charpoly = n at q
  have q' := (Matrix.charpoly_map _ (zC p)).trans (congrArg (Polynomial.map (zC p)) q)
  refine ⟨m, m0, n, P, fun z o w => ?_, fun f hf => _root_.funext fun y => zC_injective ?_⟩
  · rw [← eval_map] at w
    have : z ∈ spectrum ℂ_[p] (A ^ m) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (by
      rw [← map_pow, ← B.pow c e]; exact (congrArg (eval z) q').trans (by simp [w]))
    rw [spectrum.map_pow_of_pos A m0.bot_lt] at this
    obtain ⟨y, b, rfl⟩ := this
    beta_reduce at w
    rw [show y ^ m = 1 from hm y ((mem_roots A.charpoly_monic.ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 b)) (o.of_pow m0), eval_one_map] at w
    exact p1 (zC_injective (w.trans (map_zero _).symm))
  · have a := (Eo_aeval_pb_iff_aeval_matrix B (continuous_coe_pow c m) (e.pow m) _).2 (Matrix.aeval_self_charpoly _) _ (isForm_padicComplex_comp hf)
    rw [RingHom.mapMatrix_apply, q', ← zC_comp_aeval_pz] at a
    have b : aeval (pz (k ^ m)) ((X - C 1) ^ n * P) f = 0 := _root_.funext fun y => zC_injective ((congrFun a y).trans (by simp))
    have d : aeval (pz (k ^ m)) P * (1 - pz (k ^ m)) ^ n = (-1) ^ n * aeval (pz (k ^ m)) ((X - C 1) ^ n * P) := by
      have := congrArg (aeval (pz (k ^ m))) (show P * (1 - X) ^ n = (-1) ^ n * ((X - C 1) ^ n * P) by rw [← mul_assoc, ← mul_pow, mul_comm]; simp)
      simpa using this
    rw [← Module.End.mul_apply, d, Module.End.mul_apply, b, map_zero]
theorem isFixedAnnihilatedForm_dual_of_one_weight {J : Y.Q → Y.Q → ℤ_[p]} {a : ℤ_[p]} {P R : ℤ_[p][X]} {n : ℕ} (j1 : ∀ l, IsZeroExtendedHom O l ↔ ∃ y ∈ O, J y = l) (j2 : ∀ y z, J y z = -J z y)
    (cu : Continuous u) (cσ : Continuous σ) (ku : IsOpenInvariant u O) (kσ : IsOpenInvariant σ O) (cm : Commute u σ) (j3 : ∀ y z, J (u y) (u z) = J y z) (j4 : ∀ y z, J (σ y) (σ z) = a * J y z)
    (p1 : P.eval 1 ≠ 0) (hP : ∀ f, IsZeroExtendedHom O f → aeval (pz u) P f ∘ u = aeval (pz u) P f) (hR : ∀ f, IsZeroExtendedHom O f → aeval (pz σ) R (((1 - pz σ) ^ n) f) = 0)
    {y} (m : y ∈ O) (fy : J y ∘ u = J y) (z : ∀ f, IsFixedAnnihilatedForm O u σ R f → f y = 0) : IsFixedAnnihilatedForm O u σ ((X - C a) ^ n) (J y) := by
  have a1 : ∀ g, IsZeroExtendedHom O g → g (u y) = g y := fun g hg => by
    obtain ⟨w, -, rfl⟩ := (j1 g).1 hg
    obtain ⟨w, rfl⟩ := u.surjective w
    rw [j3, j2, j2 (u w), show J y (u w) = J y w from congrFun fy w]
  have a2 : ∀ (j : ℕ) g, IsZeroExtendedHom O g → g ((u ^ j) y) = g y := fun j => j.rec (fun _ _ => rfl) fun j ih g hg => by
    rw [pow_succ']; exact (ih _ (isForm_comp_of_isOpenInvariant hg cu ku)).trans (a1 g hg)
  have a3 : ∀ f, IsZeroExtendedHom O f → ((1 - pz σ) ^ n) f y = 0 := fun f hf => by
    have hg : IsZeroExtendedHom O (((1 - pz σ) ^ n) f) := by
      have := isForm_aeval_pullback cσ kσ ((1 - X) ^ n) hf
      rwa [map_pow (aeval (pz σ)), map_sub, map_one, aeval_X] at this
    have := z _ ⟨isForm_aeval_pullback cu ku P hg, hP _ hg, by
      rw [← Module.End.mul_apply, ← (commute_aeval_right (commute_aeval_right (commute_pz cm) R).symm P).symm.eq, Module.End.mul_apply, hR f hf, map_zero]⟩
    simp only [aeval_pullback_apply_eq_sum, a2 _ _ hg, ← Finset.sum_mul] at this
    exact (mul_eq_zero.1 this).resolve_left fun o => p1 (by simpa [eval_eq_sum_range] using o)
  have a4 : ∀ (c : ℕ) z, ((pz σ - algebraMap _ _ a) ^ c) (J y) z = ((1 - pz σ) ^ c) (fun w => J w ((σ ^ c) z)) y := fun c => c.rec (fun _ => rfl) fun c ih z => by
    have : (1 - pz σ) (fun w => J w ((σ ^ (c + 1)) z)) = (fun w => J w ((σ ^ c) (σ z))) - a • fun w => J w ((σ ^ c) z) := _root_.funext fun w => by
      show J w _ - J (σ w) _ = J w _ - a * J w _
      rw [← j4]; congr 2
      rw [pow_succ']; rfl
    rw [pow_succ' (pz σ - _), pow_succ (1 - pz σ), Module.End.mul_apply, Module.End.mul_apply, this, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, ← ih, ← ih]; rfl
  have hy := (j1 _).2 ⟨y, m, rfl⟩
  refine ⟨hy, fy, _root_.funext fun v => (em (v ∈ O)).elim (fun o => ?_) ((isForm_aeval_pullback cσ kσ _ hy).2.1 v)⟩
  rw [map_pow, map_sub, aeval_X, aeval_C, a4, show (fun w => J w ((σ ^ n) v)) = -J ((σ ^ n) v) from _root_.funext fun w => j2 _ _, map_neg, Pi.neg_apply, a3 _ ((j1 _).2 ⟨_, ((kσ.pow n).2 v).2 o, rfl⟩)]; simp
theorem towerWeights_nr {a : ℤ_[p]ˣ} (h : ¬ IsOfFinOrder a) (n : ℕ) : NoRootOfUnityRoot ((X - C (a : ℤ_[p])) ^ n) := fun z o w => by
  rw [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C] at w
  rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero w)] at o
  exact h ((Function.Injective.isOfFinOrder_iff (f := (zC p).toMonoidHom.comp (Units.coeHom _)) (zC_injective.comp Units.val_injective)).1 o)
variable (s t) in
def IsStrictInvariantTower : Prop := ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → IsOpen (nx p s t V : Set Y.Q) ∧ nx p s t V < V ∧ ∀ k ∈ Subgroup.closure {s, t} ⊔ In Y, IsOpenInvariant k V → IsOpenInvariant k (nx p s t V)
variable (T : IsStrictInvariantTower s t) {V : Subgroup Y.Q}
include T
theorem isOpen_iterate_tower_step (o : IsOpen (V : Set Y.Q)) (i : ℕ) : IsOpen ((nx p s t)^[i] V : Set Y.Q) := i.rec o fun i q => by rw [Function.iterate_succ_apply']; exact (T _ q).1
theorem Ke_tower_of_mem_closure (m : k ∈ Subgroup.closure {s, t} ⊔ In Y) (e : IsOpenInvariant k V) (i : ℕ) : IsOpenInvariant k ((nx p s t)^[i] V) := i.rec e fun i q => by rw [Function.iterate_succ_apply']; exact (T _ q.1).2.2 k m q
theorem tower_antitone (o : IsOpen (V : Set Y.Q)) : Antitone fun i => (nx p s t)^[i] V := antitone_nat_of_succ_le fun i => by
  rw [Function.iterate_succ_apply']; exact (T _ (isOpen_iterate_tower_step T o i)).2.1.le
theorem Ke_conj_tower (o : IsOpen (V : Set Y.Q)) {v} (m : v ∈ V) (i : ℕ) : IsOpenInvariant (conj v) ((nx p s t)^[i] V) := Ke_tower_of_mem_closure T (Subgroup.mem_sup_right ⟨v, rfl⟩) (IsNormalIn.ke ⟨le_rfl, V.le_normalizer⟩ o m) i
theorem apply_mem_hh_iff (m : k ∈ Subgroup.closure {s, t} ⊔ In Y) (e : IsOpenInvariant k V) (y) : k y ∈ hh p s t V ↔ y ∈ hh p s t V := by
  simp only [hh, Subgroup.mem_iInf, (Ke_tower_of_mem_closure T m e _).2]
theorem isClosed_tower_intersection (o : IsOpen (V : Set Y.Q)) : IsClosed (hh p s t V : Set Y.Q) := by
  rw [hh, Subgroup.coe_iInf]; exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (isOpen_iterate_tower_step T o i)
theorem No_hh (o : IsOpen (V : Set Y.Q)) : IsNormalIn V (hh p s t V) := ⟨iInf_le (fun i => (nx p s t)^[i] V) 0, fun v m z => (apply_mem_hh_iff T (Subgroup.mem_sup_right ⟨v, rfl⟩) (IsNormalIn.ke ⟨le_rfl, V.le_normalizer⟩ o m) z).symm⟩
theorem exists_iterate_tower_step_le (o : IsOpen (V : Set Y.Q)) (o' : IsOpen (O : Set Y.Q)) (le : hh p s t V ≤ O) : ∃ i, (nx p s t)^[i] V ≤ O :=
  CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => ((nx p s t)^[i] V : Set Y.Q)) (Antitone.directed_ge fun _ _ h => tower_antitone T o h) (fun i => Subgroup.isClosed_of_isOpen _ (isOpen_iterate_tower_step T o i))
    fun _ m => o'.mem_nhds (le (Subgroup.mem_iInf.2 (Set.mem_iInter.1 m)))
omit T in
theorem pow_pPow_mem_tower (i : ℕ) {y} (m : y ∈ V) : y ^ p ^ i ∈ (nx p s t)^[i] V := i.rec (by simpa using m) fun i q => by
  rw [Function.iterate_succ_apply', pow_succ, pow_mul]
  exact dvd_form_of_annihilated_no_root_of_unity.2 ⟨pow_mem q p, fun l a _ _ _ _ _ => by rw [Ho_apply_pow a.1 q]; exact Dvd.intro _ rfl⟩
omit T in
theorem prime_dvd_of_mem_tower_step {a n : ℕ} (a0 : a ≠ 0) (n0 : n ≠ 0) (r : NoRootOfUnityRoot S) (h : IsFixedAnnihilatedForm V (t ^ a) (s ^ n) S f) {y} (m : y ∈ nx p s t V) : (p : ℤ_[p]) ∣ f y := (dvd_form_of_annihilated_no_root_of_unity.1 m).2 f ⟨h.1, a, a0, h.2.1⟩ n n0 S h.2.2 r
omit T in
theorem left_pow_mem_closure_sup (n : ℕ) : s ^ n ∈ Subgroup.closure {s, t} ⊔ In Y := pow_mem (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))) _
omit T in
theorem right_pow_mem_closure_sup (n : ℕ) : t ^ n ∈ Subgroup.closure {s, t} ⊔ In Y := pow_mem (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))) _
theorem pPow_dvd_on_tower {a n : ℕ} (a0 : a ≠ 0) (n0 : n ≠ 0) (r : NoRootOfUnityRoot S) (j : ℕ) (le : V ≤ O) (a1 : IsOpenInvariant (t ^ a) V) (a2 : IsOpenInvariant (s ^ n) V) (h : IsFixedAnnihilatedForm O (t ^ a) (s ^ n) S f) {y} (m : y ∈ (nx p s t)^[j] V) : (p : ℤ_[p]) ^ j ∣ f y := by
  induction j generalizing V O f with
  | zero => simp
  | succ j ih =>
    obtain ⟨o, lt, kk⟩ := T V a1.1
    obtain ⟨g, h1, e⟩ := exists_isFixedAnnihilatedForm_div h le a1 a2 one_ne_zero fun _ _ => one_dvd _
    have b1 := kk _ (right_pow_mem_closure_sup a) a1
    have b2 := kk _ (left_pow_mem_closure_sup n) a2
    obtain ⟨g', h2, e'⟩ := exists_isFixedAnnihilatedForm_div h (lt.le.trans le) b1 b2 (Nat.cast_ne_zero.2 hp.1.ne_zero) fun y m => by rw [e y (lt.le m), one_mul]; exact prime_dvd_of_mem_tower_step a0 n0 r h1 m
    rw [e' y (tower_antitone T o j.zero_le m), pow_succ']
    exact mul_dvd_mul_left _ (ih le_rfl b1 b2 h2 m)
end ProPGrothendieck.SO.C
