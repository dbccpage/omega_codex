import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
section
variable {F Z : Type} [Field F] [AddCommGroup Z] [Module F Z] (T : Module.End F Z)
theorem pow_sub_pow_smul_one_pow_apply_eq_zero (β : F) {z : Z} {m : ℕ} (h : ((T - β • 1) ^ m) z = 0) (j : ℕ) : ((T ^ j - β ^ j • 1) ^ m) z = 0 := by
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow (Polynomial.X : Polynomial F) (Polynomial.C β) j) m
  have e := congrArg (fun P => Polynomial.aeval T P z) (hq.trans (mul_comm _ _))
  simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, h, map_zero] at e
  simpa [smul_pow] using e
theorem apply_eq_self_of_unipotent_of_pow [CharZero F] {M : ℕ} (M0 : M ≠ 0) : ∀ (m : ℕ) (z : Z), ((T - 1) ^ m) z = 0 → (T ^ M) z = z → T z = z := by
  intro m
  induction m with
  | zero => intro z h _; rw [show z = 0 from h, map_zero]
  | succ m ih =>
    intro z h e
    have w := ih (T z - z) (by rw [pow_succ, Module.End.mul_apply] at h; simpa using h) (by
      rw [map_sub, e, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, e])
    have k : ∀ j : ℕ, (T ^ j) z = z + j • (T z - z) := fun j => by
      induction j with
      | zero => simp
      | succ j i => rw [pow_succ', Module.End.mul_apply, i, map_add, map_nsmul, w, succ_nsmul]; abel
    have h0 : (M : F) • (T z - z) = 0 := by simpa [Nat.cast_smul_eq_nsmul] using (k M).symm.trans e
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 M0))
theorem sub_smul_one_pow_apply_of_eigenvector {a : F} {z : Z} (e : T z = a • z) (β : F) (m : ℕ) : ((T - β • 1) ^ m) z = (a - β) ^ m • z := by
  induction m with
  | zero => simp
  | succ m i => rw [pow_succ, Module.End.mul_apply, show (T - β • 1) z = (a - β) • z by simp [e, sub_smul], map_smul, i, smul_smul, pow_succ']
theorem pow_apply_of_eigenvector₃ {a : F} {z : Z} (e : T z = a • z) (m : ℕ) : (T ^ m) z = a ^ m • z := by
  induction m with
  | zero => simp
  | succ m i => rw [pow_succ, Module.End.mul_apply, e, map_smul, i, smul_smul, pow_succ']
theorem exists_fixed_ne_zero_of_unipotent (E : Submodule F Z) (hE : ∀ z ∈ E, T z ∈ E) : ∀ (m : ℕ) (z : Z), z ∈ E → z ≠ 0 → ((T - 1) ^ m) z = 0 → ∃ w ∈ E, w ≠ 0 ∧ T w = w := by
  intro m
  induction m with
  | zero => exact fun z _ n h => (n h).elim
  | succ m ih =>
    intro z a n h
    by_cases e : T z = z
    · exact ⟨z, a, n, e⟩
    · exact ih (T z - z) (E.sub_mem (hE z a) a) (sub_ne_zero.2 e) (by rw [pow_succ, Module.End.mul_apply] at h; simpa using h)
variable {T} in
theorem sub_one_pow_apply_congr_of_mem {T' : Module.End F Z} (E : Submodule F Z) (hE : ∀ z ∈ E, T z ∈ E) (h : ∀ z ∈ E, T' z = T z) (m : ℕ) : ∀ z ∈ E, ((T' - 1) ^ m) z = ((T - 1) ^ m) z := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m i =>
    intro z a
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, show (T' - 1) z = (T - 1) z by simp [h z a]]
    exact i _ (by simpa using E.sub_mem (hE z a) a)
variable {T} in
theorem t1_in (E : Submodule F Z) (hE : ∀ z ∈ E, T z ∈ E) (m : ℕ) : ∀ z ∈ E, ((T - 1) ^ m) z ∈ E := by
  induction m with
  | zero => exact fun _ a => a
  | succ m i => exact fun z a => by rw [pow_succ, Module.End.mul_apply]; exact i _ (by simpa using E.sub_mem (hE z a) a)
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
def formsOnSubgroup (W : Subgroup Y.Q) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {l | IsZeroExtendedHom W l}
  add_mem' a b := ⟨a.1.add b.1, fun y o => by simp [a.2.1 y o, b.2.1 y o], fun y u z v => by simp only [Pi.add_apply, a.2.2 y u z v, b.2.2 y u z v]; ring⟩
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  smul_mem' r _ a := ⟨continuous_const.mul a.1, fun y o => by simp [a.2.1 y o], fun y u z v => by simp only [Pi.smul_apply, smul_eq_mul, a.2.2 y u z v]; ring⟩
def isUnipotentOnForms (W : Subgroup Y.Q) (u : MulAut Y.Q) : Prop := ∃ m, EqOnHomology W ((pb u - 1) ^ m) 0
theorem isUnipotentOnForms_iff_exists_log {W : Subgroup Y.Q} {u : MulAut Y.Q} : isUnipotentOnForms W u ↔ ∃ N, IsUnipotentLogarithm W u N := ⟨fun ⟨m, h⟩ => ⟨_, m, h, rfl⟩, fun ⟨_, m, h, _⟩ => ⟨m, h⟩⟩
theorem pullback_mul₂ (a b : MulAut Y.Q) : pb (a * b) = pb b * pb a := rfl
theorem pullback_pow₂ (a : MulAut Y.Q) (n : ℕ) : pb (a ^ n) = pb a ^ n := by
  induction n with
  | zero => rfl
  | succ n i => rw [pow_succ', pullback_mul₂, i, pow_succ]
variable {W W' V : Subgroup Y.Q} {u : MulAut Y.Q}
theorem t1_st (c : Continuous u) (e : IsOpenInvariant u W) : ∀ l ∈ formsOnSubgroup W, pb u l ∈ formsOnSubgroup W := fun _ h => C.isForm_comp_of_isOpenInvariant h c e
theorem pullback_sub_one_pow_apply_eq_zero (hu : ∀ y ∈ W, u y ∈ W) (m : ℕ) : ∀ f : Y.Q → ℂ_[p], (∀ y ∈ W, f y = 0) → ∀ y ∈ W, ((pb u - 1) ^ m) f y = 0 := by
  induction m with
  | zero => exact fun _ h => h
  | succ m i => exact fun f h => by rw [pow_succ, Module.End.mul_apply]; exact i _ fun y a => by simp [pb, h y a, h _ (hu y a)]
theorem t1_z (o : IsOpen (W' : Set Y.Q)) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom W l) (z : ∀ y ∈ W', l y = 0) : l = 0 := funext fun y => by
  by_cases m : y ∈ W
  · have := W'.quotient_finite_of_isOpen o
    obtain ⟨n, n0, -, k⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := W') Subgroup.index_ne_zero_of_finite y
    have := (u_n h m n).symm.trans (z _ k)
    exact (smul_eq_zero.1 this).resolve_left n0.ne'
  · exact h.2.1 y m
theorem t1_up (c : Continuous u) (e : IsOpenInvariant u W) (e' : IsOpenInvariant u W') (le : W' ≤ W) (h : isUnipotentOnForms W' u) : isUnipotentOnForms W u := by
  obtain ⟨m, h⟩ := h
  refine ⟨m, fun l a => t1_z e'.1 (t1_in (formsOnSubgroup W) (t1_st c e) m l a) fun y b => ?_⟩
  obtain ⟨l', a', k⟩ := IR.exists_extension_of_continuous_additive₂ e'.1 (f := fun y : W' => l y) (a.1.comp continuous_subtype_val) fun u v => a.2.2 _ (le u.2) _ (le v.2)
  have := pullback_sub_one_pow_apply_eq_zero (fun y => (e'.2 y).2) m (l - l') (fun y b => by simp [k ⟨y, b⟩]) y b
  rw [map_sub, h l' a'] at this
  simpa using this
theorem t1_ci {q : Y.Q} (m : q ∈ W) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom W l) : pb (conj q) l = l := funext fun y => by
  show l (q * y * q⁻¹) = l y
  by_cases a : y ∈ W
  · obtain ⟨f, e⟩ := C.exists_monoidHom_eq_form h
    exact (e (⟨q, m⟩ * ⟨y, a⟩ * ⟨q, m⟩⁻¹)).trans ((congrArg Multiplicative.toAdd (by rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left])).trans (e ⟨y, a⟩).symm)
  · rw [h.2.1 _ a, h.2.1 _ fun b => a (by simpa [mul_assoc] using W.mul_mem (W.mul_mem (inv_mem m) b) m)]
theorem isUnipotentOnForms_mul_conj (c : Continuous u) (e : IsOpenInvariant u W) {q : Y.Q} (m : q ∈ W) (h : isUnipotentOnForms W u) : isUnipotentOnForms W (u * conj q) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, fun l a => (sub_one_pow_apply_congr_of_mem (formsOnSubgroup W) (t1_st c e) (fun z b => t1_ci m (t1_st c e z b)) n l a).trans (h l a)⟩
theorem isUnipotentOnForms_pow (h : isUnipotentOnForms W u) (j : ℕ) : isUnipotentOnForms W (u ^ j) := by
  obtain ⟨m, h⟩ := h
  exact ⟨m, fun l a => by rw [pullback_pow₂]; simpa using pow_sub_pow_smul_one_pow_apply_eq_zero (pb u) 1 (by simpa using h l a) j⟩
theorem t1_ev (h : isUnipotentOnForms W u) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom W l) (n : l ≠ 0) {s : ℂ_[p]} (e : pb u l = s • l) : s = 1 := by
  obtain ⟨m, h⟩ := h
  have := (sub_smul_one_pow_apply_of_eigenvector (pb u) e 1 m).symm.trans (by simpa using h l a)
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((smul_eq_zero.1 this).resolve_right n))
variable {B : Subgroup Y.Q} {κ : MulAut Y.Q}
theorem t1_kl (k : Kb V κ B) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom V l) (z : ∀ b ∈ B, l b = 0) : pb κ l = l := funext fun y => by
  show l (κ y) = l y
  by_cases a : y ∈ V
  · have := h.2.2 _ (mul_mem ((k.2 y).1.2 a) (inv_mem a)) _ a
    rwa [inv_mul_cancel_right, z _ ((k.2 y).2 a), zero_add] at this
  · rw [h.2.1 _ a, h.2.1 _ (mt (k.2 y).1.1 a)]
theorem trivialOnQuotient_pow (k : Kb V κ B) (e : ℕ) : Kb V (κ ^ e) B := by
  induction e with
  | zero => exact ⟨continuous_id, fun y => ⟨Iff.rfl, fun _ => by simp⟩⟩
  | succ e i =>
    refine ⟨pow_succ κ e ▸ i.1.comp k.1, fun y => ?_⟩
    rw [pow_succ, MulAut.mul_apply]
    exact ⟨(i.2 (κ y)).1.trans (k.2 y).1, fun a => by simpa using B.mul_mem ((i.2 (κ y)).2 ((k.2 y).1.2 a)) ((k.2 y).2 a)⟩
theorem preserves_of_trivialOnQuotient (o : IsOpen (V : Set Y.Q)) (k : Kb V κ B) : IsOpenInvariant κ V := ⟨o, fun y => (k.2 y).1⟩
theorem trivialOnQuotient_of_unipotent_of_pow {c : Y.Q} {M : ℕ} (M0 : M ≠ 0) (st : IsSaturatedLatticePreimage V B) (cu : Continuous u) (e : IsOpenInvariant u V) (un : isUnipotentOnForms V u) (k : Kb V κ B) (m : c ∈ V) (hM : u ^ M = κ * conj c) : Kb V u B := by
  obtain ⟨n, un⟩ := un
  refine ⟨cu, fun y => ⟨e.2 y, fun a => (st _).2 ⟨mul_mem ((e.2 y).2 a) (inv_mem a), fun l h z => ?_⟩⟩⟩
  have t : l (u y) = l y := congrFun (apply_eq_self_of_unipotent_of_pow (pb u) M0 n l (un l h) (by rw [← pullback_pow₂, hM, pullback_mul₂, Module.End.mul_apply, t1_kl k h z, t1_ci m h])) y
  have w := h.2.2 _ (mul_mem ((e.2 y).2 a) (inv_mem a)) _ a
  rw [inv_mul_cancel_right] at w
  linear_combination t - w
theorem mul_conj_eq_conj_mul (κ : MulAut Y.Q) (q : Y.Q) : κ * conj q = conj (κ q) * κ := MulEquiv.ext fun y => by simp
theorem t1_c0 (κ K : MulAut Y.Q) (w z : Y.Q) : conj w * κ * (conj z * K) = conj (w * κ z) * (κ * K) := by rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc κ, mul_conj_eq_conj_mul, mul_assoc]
theorem t1_c1 (κ : MulAut Y.Q) (w : Y.Q) (M : ℕ) : ∃ w', (conj w * κ) ^ M = conj w' * κ ^ M := by
  induction M with
  | zero => exact ⟨1, by simp⟩
  | succ M i =>
    obtain ⟨w', e⟩ := i
    exact ⟨w * κ w', by rw [pow_succ', e, pow_succ', t1_c0]⟩
theorem t1_c2 {N : Subgroup Y.Q} (tc : ∀ y, y⁻¹ * κ y ∈ N) (w : Y.Q) (e : ℕ) : ∃ c ∈ N, (conj w * κ) ^ e = conj (w ^ e * c) * κ ^ e := by
  induction e with
  | zero => exact ⟨1, N.one_mem, by simp⟩
  | succ e i =>
    obtain ⟨c, m, h⟩ := i
    refine ⟨c * ((w ^ e * c)⁻¹ * κ (w ^ e * c)), mul_mem m (tc _), ?_⟩
    rw [show w ^ (e + 1) * (c * ((w ^ e * c)⁻¹ * κ (w ^ e * c))) = w * κ (w ^ e * c) by rw [pow_succ']; group,
      pow_succ', h, pow_succ' κ, t1_c0]
theorem t1_P (o : IsOpen (V : Set Y.Q)) {k : MulAut Y.Q} (ck : Continuous k) (n : ℕ) (q : Y.Q) {n' : ℕ} (h' : n' ≠ 0) : ∃ M ≠ 0, ∃ e, ∃ c ∈ V, (k ^ n * conj q) ^ M = (k ^ n') ^ e * conj c := by
  obtain ⟨N, cr, le⟩ := C.exists_Cr_subset_of_isOpen Y o V.one_mem
  have := C.normal_of_Cr cr
  have := N.quotient_finite_of_isOpen cr.1
  obtain ⟨n1, h1, tc, -⟩ := C.exists_pow_trivial_on_level (p := p) (C.Ke_of_Cr cr ck)
  have tp : ∀ (j : ℕ) y, y⁻¹ * ((k ^ n1) ^ j) y ∈ N := fun j => by
    induction j with
    | zero => simp
    | succ j i =>
      intro y
      rw [pow_succ, MulAut.mul_apply]
      simpa [mul_assoc] using N.mul_mem (tc y) (i ((k ^ n1) y))
  obtain ⟨w, e1⟩ := t1_c1 (k ^ n) ((k ^ n) q) (n1 * n')
  obtain ⟨c, m, e2⟩ := t1_c2 (κ := (k ^ n) ^ (n1 * n')) (N := N) (fun y => by
    have := tp (n * n') y
    rwa [← pow_mul, show n1 * (n * n') = n * (n1 * n') by ring, pow_mul] at this) w N.index
  set K := (k ^ n') ^ (n * n1 * N.index) with hK
  have cK : Continuous K := C.continuous_coe_pow (C.continuous_coe_pow ck _) _
  refine ⟨n1 * n' * N.index, mul_ne_zero (mul_ne_zero h1 h') Subgroup.index_ne_zero_of_finite, n * n1 * N.index, K⁻¹ (w ^ N.index * c),
    le (cr.2 _ (C.continuous_inv_mulAut_of_t2 cK) _ (mul_mem (N.pow_index_mem w) m)), ?_⟩
  rw [mul_conj_eq_conj_mul K, MulAut.apply_inv_self, mul_conj_eq_conj_mul, pow_mul, e1, e2, hK]
  congr 1
  simp only [← pow_mul]
  congr 1
  ring
end ProPGrothendieck.SO.U
