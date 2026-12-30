import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O V : Subgroup Y.Q} {s t σ : MulAut Y.Q} {f : Y.Q → ℤ_[p]} {S : ℤ_[p][X]} {q : ℤ_[p]ˣ} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem eval_mul_eq_zero_of_eigen (o : IsOpen (O : Set Y.Q)) {L : Y.Q → ℂ_[p]} (hL : IsZeroExtendedHom O L) {K : Subgroup Y.Q} (k : ∀ y ∈ K, L y = 0) (w : ∀ g, IsZeroExtendedHom O g → (∀ y ∈ K, g y = 0) → aeval (pz σ) S g = 0) {γ : ℂ_[p]} {v}
    (e : ∀ j : ℕ, L ((σ ^ j) v) = γ ^ j * L v) : S.eval₂ (zC p) γ * L v = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun φ => by
  obtain ⟨_, x, b, -, B⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun i => φ (L (x i))
  choose A hA using hr
  have sm : ∀ (a : ℤ_[p]) z, φ (zC p a * z) = a.1 * φ z := fun a z => by rw [← smul_eq_mul, ← smul_eq_mul a.1, ← map_smul, Algebra.smul_def a.1]; rfl
  have q : ∀ y, ((∑ i, A i • b i) y : ℤ_[p]).1 = r.1.1 * φ (L y) := fun y => by
    rw [B.2 L hL y, map_sum, Finset.mul_sum, Finset.sum_apply]
    refine (map_sum PadicInt.Coe.ringHom _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [sm, mul_left_comm]
    exact (mul_comm (A i).1 (b i y).1).trans (congrArg _ (hA i))
  have t := congrArg Subtype.val (congrFun (w _ (Ho_of_mem_span (sum_mem fun i _ => Submodule.smul_mem _ (A i) (Submodule.subset_span (B.1 i).1))) fun y o => Subtype.ext (by rw [q, k y o]; simp)) v)
  rw [aeval_pullback_apply_eq_sum] at t
  replace t := (map_sum PadicInt.Coe.ringHom _ _).symm.trans t
  refine mul_left_cancel₀ (show r.1.1 ≠ 0 from fun o => nonZeroDivisors.coe_ne_zero r (Subtype.ext o)) (Eq.trans ?_ (t.trans (by simp)))
  rw [eval₂_eq_sum_range, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, sm, mul_left_comm, ← e, ← q]; rfl
theorem forms_proportional_on_free_quotient (w1 : W1) {K : Subgroup Y.Q} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] [TotallyDisconnectedSpace F] {π : O →* F} (Q : AbsoluteGrothendieck.UniformWeights.Quo O K π) (KO : K ≤ O)
    (fr : AbsoluteGrothendieck.SecondMomentDistributions.IsFreeProP p (⊤ : Subgroup F)) (c : Continuous σ) (e : IsOpenInvariant σ O) (eK : ∀ y, σ y ∈ K ↔ y ∈ K) {a : ℤ_[p]ˣ} (ha : ¬ IsOfFinOrder a)
    (h : ∀ O' ≤ O, K ≤ O' → IsOpenInvariant σ O' → ∃ N ≠ 0, ∃ n : ℕ, ∀ g, IsZeroExtendedHom O' g → (∀ y ∈ K, g y = 0) → aeval (pz (σ ^ (N : ℕ))) ((X - C ((a ^ N : ℤ_[p]ˣ) : ℤ_[p])) ^ n) g = 0)
    {g g' : Y.Q → ℤ_[p]} (h1 : IsZeroExtendedHom O g) (h2 : IsZeroExtendedHom O g') (k1 : ∀ y ∈ K, g y = 0) (k2 : ∀ y ∈ K, g' y = 0) {y z} (m : y ∈ O) (m' : z ∈ O) : g y * g' z = g z * g' y := by
  classical
  obtain ⟨cπ, sπ, kπ⟩ := Q
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen e.1).isCompact
  have : CompactSpace F := ⟨sπ.range_eq ▸ isCompact_range cπ⟩
  have hq := cπ.isClosedMap.isQuotientMap cπ sπ
  let τ : MulAut O := ⟨σ.toEquiv.subtypeEquiv fun y => (e.2 y).symm, fun y z => Subtype.ext (map_mul σ _ _)⟩
  have key : ∀ τ : MulAut O, (∀ y, π y = 1 → π (τ y) = 1) → ∃ f : F →* F, ∀ y, f (π y) = π (τ y) := fun τ w =>
    ⟨π.liftOfSurjective sπ ⟨π.comp τ.toMonoidHom, w⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨f1, e1⟩ := key τ fun y o => (kπ _).2 ((eK y).2 ((kπ y).1 o))
  obtain ⟨f2, e2⟩ := key τ⁻¹ fun y o => (kπ _).2 ((eK _).1 (by rw [show σ (τ⁻¹ y).1 = y from σ.apply_symm_apply _]; exact (kπ y).1 o))
  let s := f1.toMulEquiv f2 (MonoidHom.ext (sπ.forall.2 fun y => by simp [e1, e2])) (MonoidHom.ext (sπ.forall.2 fun y => by simp [e1, e2]))
  have es : ∀ y, s (π y) = π (τ y) := e1
  have cs : Continuous s := hq.continuous_iff.2 ((cπ.comp ((c.comp continuous_subtype_val).subtype_mk _)).congr fun y => (es y).symm)
  have op : ∀ N : Subgroup F, IsOpen (N : Set F) → IsOpen ((N.comap π).map O.subtype : Set Y.Q) := fun N o => e.1.isOpenMap_subtype_val _ (o.preimage cπ)
  have ds : ∀ g : Y.Q → ℤ_[p], IsZeroExtendedHom O g → (∀ y ∈ K, g y = 0) → ∃ l, IsZeroExtendedHom (⊤ : Subgroup F) l ∧ ∀ y, l (π y) = g y := fun g h k => by
    choose ι hι using hq.surjective
    have : ∀ y : O, g (ι (π y)).1 = g y := fun y => by
      rw [← mul_inv_cancel_left y (ι (π y)), Subgroup.coe_mul, h.2.2 _ y.2 _ (Subtype.property _), k _ ((kπ (y⁻¹ * ι (π y))).1 (by simp [hι])), add_zero]
    exact ⟨fun v => g (ι v).1, ⟨hq.continuous_iff.2 ((h.1.comp continuous_subtype_val).congr fun y => (this y).symm), fun _ o => (o trivial).elim,
      hq.surjective.forall.2 fun y _ => hq.surjective.forall.2 fun z _ => by simp only [← map_mul, this]; exact h.2.2 _ y.2 _ z.2⟩, this⟩
  obtain ⟨l, l1, l2⟩ := ds g h1 k1
  obtain ⟨l', l3, l4⟩ := ds g' h2 k2
  rw [← l2 ⟨y, m⟩, ← l2 ⟨z, m'⟩, ← l4 ⟨y, m⟩, ← l4 ⟨z, m'⟩]
  refine w1 p F s a Y.odd (fun N o _ => ?_) fr cs ha (fun N cr l β hl l0 eβ => ?_) l l' l1 l3 _ _
  · obtain ⟨j, w⟩ := Y.pro ⟨_, op N o⟩
    rw [← N.index_comap_of_surjective sπ]
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype _).symm.trans w))).imp fun _ => And.right
  have kN := Ke_of_Cr cr cs
  obtain ⟨O', hO⟩ : ∃ O', O' = (N.comap π).map O.subtype := ⟨_, rfl⟩
  have mO : ∀ y : O, y.1 ∈ O' ↔ π y ∈ N := fun y => hO ▸ Subgroup.mem_map_iff_mem O.subtype_injective
  have le : O' ≤ O := hO ▸ Subgroup.map_subtype_le _
  have eO : IsOpenInvariant σ O' := ⟨hO ▸ op N cr.1, fun y => (em (y ∈ O)).elim (fun o => (mO (τ ⟨y, o⟩)).trans (by rw [← es, kN.2, ← mO])) fun o => iff_of_false (fun w => o ((e.2 y).1 (le w))) fun w => o (le w)⟩
  obtain ⟨n, n0, d, w⟩ := h O' le (fun y o => (mO ⟨y, KO o⟩).2 ((kπ ⟨y, KO o⟩).2 o ▸ one_mem N)) eO
  obtain ⟨L, hL, eL⟩ := exists_extension_of_additive_on_open eO.1 (fun y : O' => l (π ⟨y, le y.2⟩)) (hl.1.comp (cπ.comp (continuous_subtype_val.subtype_mk _))) fun y z =>
    (congrArg l (map_mul π ⟨y, le y.2⟩ ⟨z, le z.2⟩)).trans (hl.2.2 _ ((mO ⟨y, _⟩).1 y.2) _ ((mO ⟨z, _⟩).1 z.2))
  have eσ : ∀ (j : ℕ), ∀ y ∈ O', L ((σ ^ j) y) = β ^ j * L y := fun j => j.rec (by simp) fun j ih y o => by
    rw [pow_succ, pow_succ, mul_assoc]
    refine (ih _ ((eO.2 y).2 o)).trans (congrArg _ ((eL ⟨_, (eO.2 y).2 o⟩).trans ?_))
    rw [eL ⟨y, o⟩]; exact (congrArg l (es ⟨y, le o⟩).symm).trans (congrFun eβ _)
  obtain ⟨v, hv⟩ := Function.ne_iff.1 l0
  obtain ⟨v, rfl⟩ := sπ v
  have vO := (mO v).2 (by_contra fun o => hv (hl.2.1 _ o))
  have z0 := eval_mul_eq_zero_of_eigen eO.1 hL (fun y o => (eL ⟨y, (mO ⟨y, KO o⟩).2 ((kπ ⟨y, KO o⟩).2 o ▸ one_mem N)⟩).trans ((congrArg l ((kπ ⟨y, KO o⟩).2 o)).trans (by simpa using hl.2.2 1 (one_mem _) 1 (one_mem _)))) w
    (γ := β ^ n) fun j => by rw [← pow_mul, ← pow_mul, eσ _ _ vO]
  have := eq_zero_of_pow_eq_zero (n := d) (x := β ^ n - zC p a ^ n) (by simpa [eval₂_pow] using (mul_eq_zero.1 z0).resolve_right fun o => hv ((eL ⟨v, vO⟩).symm.trans o))
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0.bot_lt, by rw [div_pow, sub_eq_zero.1 this, div_self (pow_ne_zero _ (a.isUnit.map (zC p)).ne_zero)]⟩
theorem padicInt_eq_zero_of_forall_pow_dvd₅ {a : ℤ_[p]} (h : ∀ j, (p : ℤ_[p]) ^ j ∣ a) : a = 0 := by_contra fun n => (FiniteMultiplicity.of_prime_left PadicInt.prime_p n).elim fun _ o => o (h _)
theorem exists_form_restrict_open (h : IsZeroExtendedHom V f) (le : O ≤ V) (o : IsOpen (O : Set Y.Q)) : ∃ g, IsZeroExtendedHom O g ∧ ∀ y ∈ O, f y = g y :=
  (exists_isFixedAnnihilatedForm_div (u := 1) (σ := 1) (S := 0) ⟨h, rfl, by simp⟩ le ⟨o, fun _ => .rfl⟩ ⟨o, fun _ => .rfl⟩ one_ne_zero fun _ _ => one_dvd _).imp fun _ w => ⟨w.1.1, by simpa using w.2⟩
theorem isForm_smul_sub_smul {g} (a : IsZeroExtendedHom O f) (b : IsZeroExtendedHom O g) (c d : ℤ_[p]) : IsZeroExtendedHom O (c • f - d • g) :=
  Ho_of_mem_span (sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span a)) (Submodule.smul_mem _ _ (Submodule.subset_span b)))
theorem cor_eq_sum_conj_out (o : IsOpen (O : Set Y.Q)) : ∃ _ : Fintype (V ⧸ O.subgroupOf V), ∀ (β : Y.Q → ℤ_[p]) z, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor V O β z = ∑ q : V ⧸ O.subgroupOf V, β (q.out.1⁻¹ * z * q.out.1) := by
  have := O.quotient_finite_of_isOpen o
  have := O.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (V ⧸ O.subgroupOf V)
  exact ⟨this, fun _ _ => finsum_eq_sum_of_fintype _⟩
variable (I) in
def IsAlternatingPairingFamily : Prop := ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → (∀ l, IsZeroExtendedHom U l ↔ ∃ y ∈ U, I U y = l) ∧ (∀ y z, I U y z = -I U z y) ∧ (∀ k q, HasMultiplier₂ k q → IsOpenInvariant k U → ∀ y z, I U (k y) (k z) = q * I U y z) ∧
  ∀ O ≤ U, IsOpen (O : Set Y.Q) → ∀ y ∈ O, IsNormOfForm U O (I U y) (I O y)
def IsTowerIndexPolynomial (s t : MulAut Y.Q) (V : Subgroup Y.Q) (a : ℕ) (P : ℤ_[p][X]) : Prop := a ≠ 0 ∧ P.eval 1 ≠ 0 ∧ (∀ y ∈ V, y⁻¹ * (t ^ a) y ∈ hh p s t V) ∧ ∀ O ≤ V, IsOpen (O : Set Y.Q) → hh p s t V ≤ O → IsOpenInvariant (t ^ a) O ∧
  ∀ f, IsZeroExtendedHom O f → aeval (pz (t ^ a)) P f ∘ ⇑(t ^ a) = aeval (pz (t ^ a)) P f
variable (T : IsStrictInvariantTower s t) (o : IsOpen (V : Set Y.Q))
include T o
theorem exists_tower_index_polynomial (t2 : T2) (hs : HasMultiplier₂ s q) (hq : ¬ IsOfFinOrder q) (ht : HasMultiplier₂ t 1) (cm : Commute s t) (ps : IsFrattiniTrivial p s) (pt : IsFrattiniTrivial p t) {r : ℕ} (r0 : r ≠ 0) : ∃ a P, r ∣ a ∧ IsTowerIndexPolynomial s t V a P := by
  obtain ⟨b, b0, kb⟩ := exists_Ke_pow_of_le ht.1 o
  have c0 := mul_ne_zero b0 r0
  obtain ⟨n, P, n0, p1, h1, h2⟩ := t2 p Y s (t ^ (b * r)) q hs hq (by simpa using hasMultiplier_pow ht (b * r)) (cm.pow_right _) ps (pt.pow _) V o
  have e : nx p s (t ^ (b * r)) = nx p s t := _root_.funext fun U => by
    rw [nx, nx, show PowerFixedForms p (t ^ (b * r)) U = PowerFixedForms p t U from Set.ext fun l => and_congr_right fun _ => ⟨fun ⟨n, n0, h⟩ => ⟨_, mul_ne_zero c0 n0, pow_mul t (b * r) n ▸ h⟩, fun ⟨n, n0, h⟩ => ⟨n, n0, pow_right_comm t n (b * r) ▸ comp_pow_eq_of_comp_eq h _⟩⟩]
  rw [hh, e, ← pow_mul] at h1
  rw [e, ← pow_mul] at h2
  have kV : IsOpenInvariant (t ^ (b * r * n)) V := by rw [mul_assoc, pow_mul]; exact (kb V le_rfl).pow _
  have cu := continuous_coe_pow ht.1 (b * r * n)
  refine ⟨_, P, (Dvd.intro_left b rfl).mul_right n, mul_ne_zero c0 n0, p1, h1, fun O le oO hl => ?_⟩
  have kO : IsOpenInvariant (t ^ (b * r * n)) O := ⟨oO, fun y => (em (y ∈ V)).elim (fun m => by rw [← mul_inv_cancel_left y ((t ^ _) y), O.mul_mem_cancel_right (hl (h1 y m))])
    fun m => iff_of_false (fun w => m ((kV.2 y).1 (le w))) fun w => m (le w)⟩
  refine ⟨kO, fun f hf => ?_⟩
  obtain ⟨i, li⟩ := exists_iterate_tower_step_le T o oO hl
  obtain ⟨g, hg, eg⟩ := exists_form_restrict_open hf li (isOpen_iterate_tower_step T o i)
  have := form_eq_zero_of_eq_zero_on_open (isForm_aeval_pullback cu kO ((X - 1) * P) hf) (isOpen_iterate_tower_step T o i) li fun y m => zC_injective (by
    have := congrFun ((zC_comp_aeval_pz _).trans (h2 i _ (isForm_padicComplex_comp hg))) y
    rw [aeval_pullback_apply_eq_sum, Finset.sum_congr rfl fun j _ => congrArg _ (eg _ ((((Ke_tower_of_mem_closure T (right_pow_mem_closure_sup _) kV i).pow j).2 y).2 m)), ← aeval_pullback_apply_eq_sum]
    exact this.trans (by simp))
  rw [map_mul, map_sub, aeval_X, map_one, Module.End.mul_apply, LinearMap.sub_apply, sub_eq_zero] at this
  exact this
omit o in
theorem pPow_dvd_on_shifted_tower {a n : ℕ} (a0 : a ≠ 0) (n0 : n ≠ 0) (r : NoRootOfUnityRoot S) {i} (le : (nx p s t)^[i] V ≤ O) (a1 : IsOpenInvariant (t ^ a) V) (a2 : IsOpenInvariant (s ^ n) V) (h : IsFixedAnnihilatedForm O (t ^ a) (s ^ n) S f) (j : ℕ) {y} (m : y ∈ (nx p s t)^[j + i] V) :
    (p : ℤ_[p]) ^ j ∣ f y := pPow_dvd_on_tower T a0 n0 r j le (Ke_tower_of_mem_closure T (right_pow_mem_closure_sup a) a1 i) (Ke_tower_of_mem_closure T (left_pow_mem_closure_sup n) a2 i) h (Function.iterate_add_apply _ j i V ▸ m)
omit T o
theorem isFixedAnnihilatedForm_pairing_multiplier_pow (J : IsAlternatingPairingFamily I) (hs : HasMultiplier₂ s q) (ht : HasMultiplier₂ t 1) (cm : Commute s t) {a b n : ℕ} {P} (C : IsTowerIndexPolynomial s t V a P) (le : O ≤ V) (hl : hh p s t V ≤ O) (kσ : IsOpenInvariant (s ^ b) O)
    (hR : ∀ f, IsZeroExtendedHom O f → aeval (pz (s ^ b)) S (((1 - pz (s ^ b)) ^ n) f) = 0) {y} (m : y ∈ O) (fy : I O y ∘ ⇑(t ^ a) = I O y) (z : ∀ f, IsFixedAnnihilatedForm O (t ^ a) (s ^ b) S f → f y = 0) :
    IsFixedAnnihilatedForm O (t ^ a) (s ^ b) ((X - Polynomial.C ((q ^ b : ℤ_[p]ˣ) : ℤ_[p])) ^ n) (I O y) :=
  have c := C.2.2.2 O le kσ.1 hl
  have j := J O kσ.1
  isFixedAnnihilatedForm_dual_of_one_weight j.1 j.2.1 (continuous_coe_pow ht.1 a) (continuous_coe_pow hs.1 b) c.1 kσ (cm.symm.pow_pow a b) (fun y z => (j.2.2.1 _ _ (hasMultiplier_pow ht a) c.1 y z).trans (by simp)) (j.2.2.1 _ _ (hasMultiplier_pow hs b) kσ) C.2.1 c.2 hR m fy z
theorem sq_dvd_relIndex_tower_step (T : IsStrictInvariantTower s t) (J : IsAlternatingPairingFamily I) (hs : HasMultiplier₂ s q) (hq : ¬ IsOfFinOrder q) (ht : HasMultiplier₂ t 1) (cm : Commute s t) (o : IsOpen (V : Set Y.Q)) (cx : ∀ r ≠ 0, ∃ a P, r ∣ a ∧ IsTowerIndexPolynomial s t V a P) (h3 : 2 < fx p t V) :
    p ^ 2 ∣ (nx p s t V).relIndex V := by_contra fun nd => by
  obtain ⟨oN, lt, -⟩ := T V o
  obtain ⟨e, he⟩ := Y.pro ⟨_, oN⟩
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp.1).1 ((Subgroup.relIndex_dvd_index_of_le lt.le).trans he.dvd)
  have ip : (nx p s t V).relIndex V = p := by
    rcases e with _ | _ | e
    · exact absurd (Subgroup.relIndex_eq_one.1 he) lt.2
    · simpa using he
    · exact absurd (he ▸ pow_dvd_pow p (by omega)) nd
  obtain ⟨x, xV, xN⟩ := SetLike.exists_of_lt lt
  have ei : ∀ a ≠ 0, ∀ n ≠ 0, ∀ S, NoRootOfUnityRoot S → IsOpenInvariant (t ^ a) V → IsOpenInvariant (s ^ n) V → ∀ f, IsFixedAnnihilatedForm V (t ^ a) (s ^ n) S f → f x = 0 → f = 0 := fun a a0 n n0 S r a1 a2 f h z =>
    form_eq_zero_of_eq_zero_on_open h.1 o le_rfl fun y m => padicInt_eq_zero_of_forall_pow_dvd₅ fun j => by
      induction j generalizing f with
      | zero => simp
      | succ j ih =>
        obtain ⟨g, eg⟩ := exists_monoidHom_eq_form h.1
        let D := ((Ideal.span {(p : ℤ_[p])}).toAddSubgroup.toSubgroup.comap g).map V.subtype
        have mD : ∀ y ∈ V, y ∈ D ↔ (p : ℤ_[p]) ∣ f y := fun y m => (Subgroup.mem_map_iff_mem (x := ⟨y, m⟩) V.subtype_injective).trans (by rw [eg ⟨y, m⟩]; exact Ideal.mem_span_singleton)
        have l1 : nx p s t V ≤ D := fun y m => (mD y (lt.le m)).2 (prime_dvd_of_mem_tower_step a0 n0 r h m)
        have l2 : V ≤ D := Subgroup.relIndex_eq_one.1 (((Nat.dvd_prime hp.1).1 (Dvd.intro_left _ ((Subgroup.relIndex_mul_relIndex _ _ _ l1 (Subgroup.map_subtype_le _)).trans ip))).resolve_right fun w => by
          have := (Subgroup.relIndex_mul_relIndex _ _ _ l1 (Subgroup.map_subtype_le _)).trans ip
          rw [w] at this
          exact xN (Subgroup.relIndex_eq_one.1 (mul_right_cancel₀ hp.1.ne_zero (this.trans (one_mul p).symm)) ((mD x xV).2 (z ▸ dvd_zero _))))
        have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
        obtain ⟨g', h', e'⟩ := exists_isFixedAnnihilatedForm_div h le_rfl a1 a2 p0 fun y m => (mD y m).1 (l2 m)
        rw [e' y m, pow_succ']
        exact mul_dvd_mul_left _ (ih g' h' ((mul_eq_zero.1 ((e' x xV).symm.trans z)).resolve_left p0))
  obtain ⟨b, b0, kb⟩ := exists_Ke_pow_of_le hs.1 o
  obtain ⟨N, N0, n, R, nr, hR⟩ := exists_poly_annihilates_unipotent_complement (p := p) (continuous_coe_pow hs.1 b) (kb V le_rfl)
  have kσ := (kb V le_rfl).pow N
  rw [← pow_mul] at hR kσ
  have σ0 := mul_ne_zero b0 N0
  obtain ⟨f0, ⟨h0, r0, r1, r2⟩, r3, r4⟩ : ∃ f0 ∈ PowerFixedForms p t V, aeval (pz (s ^ (b * N))) R f0 = 0 ∧ (f0 = 0 → ∀ f ∈ PowerFixedForms p t V, aeval (pz (s ^ (b * N))) R f = 0 → f = 0) := by
    by_cases w : ∃ f ∈ PowerFixedForms p t V, aeval (pz (s ^ (b * N))) R f = 0 ∧ f ≠ 0
    · exact w.imp fun f w => ⟨w.1, w.2.1, fun o => absurd o w.2.2⟩
    · exact ⟨0, mem_powerFixedForms_of_mem_span (zero_mem _), map_zero _, fun _ f a b => by_contra fun n => w ⟨f, a, b, n⟩⟩
  obtain ⟨w, wV, ew⟩ := ((J V o).1 f0).1 h0
  have := LinearMap.finrank_le_finrank_of_injective (f := ((LinearMap.proj w).prod (LinearMap.proj x) : (Y.Q → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] × ℤ_[p]) ∘ₗ (Submodule.span ℤ_[p] (PowerFixedForms p t V)).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨l, hl⟩ z => Subtype.ext ?_)
  · exact h3.not_ge (this.trans (by simp))
  obtain ⟨h1, r, s0, s1⟩ := mem_powerFixedForms_of_mem_span hl
  obtain ⟨a, P, ⟨d, rfl⟩, C⟩ := cx _ (mul_ne_zero s0 r1)
  obtain ⟨y, yV, rfl⟩ := ((J V o).1 l).1 h1
  have ku := (C.2.2.2 V le_rfl o (No_hh T o).1).1
  have z0 : IsFixedAnnihilatedForm V (t ^ (r * r0 * d)) (s ^ (b * N)) R f0 := ⟨h0, by rw [mul_comm r, mul_assoc, pow_mul]; exact comp_pow_eq_of_comp_eq r2 _, r3⟩
  refine ei _ C.1 _ σ0 _ (towerWeights_nr (mt (·.of_pow σ0) hq) n) ku kσ _ (isFixedAnnihilatedForm_pairing_multiplier_pow J hs ht cm C le_rfl (No_hh T o).1 kσ hR yV (by rw [mul_assoc, pow_mul]; exact comp_pow_eq_of_comp_eq s1 _) fun f hf => ?_) (congrArg Prod.snd z)
  by_cases q0 : f0 = 0
  · rw [r4 q0 f ⟨hf.1, _, C.1, hf.2.1⟩ hf.2.2]; rfl
  have := congrFun (ei _ C.1 _ σ0 _ nr ku kσ (f0 x • f - f x • f0) ⟨isForm_smul_sub_smul hf.1 h0 _ _, congrArg₂ (f0 x • · - f x • ·) hf.2.1 z0.2.1, by rw [map_sub, map_smul, map_smul, hf.2.2, r3]; simp⟩ (by simp [mul_comm])) y
  have y0 : f0 y = 0 := by rw [← ew, (J V o).2.1, show I V y w = 0 from congrArg Prod.fst z, neg_zero]
  exact (mul_eq_zero.1 (by simpa [y0] using this)).resolve_left fun e => q0 (ei _ C.1 _ σ0 _ nr ku kσ _ z0 e)
end ProPGrothendieck.SO.C
