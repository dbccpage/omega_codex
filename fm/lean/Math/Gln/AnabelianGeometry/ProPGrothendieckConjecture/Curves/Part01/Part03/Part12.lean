import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Polynomial Finset
theorem prime_pow_dvd_coeff_of_dvd_sum_eval {R : Type} [CommRing R] [IsDomain R] (p : R) (h0 : p ≠ 0) (n : ℕ) : ∀ a N : ℕ, ∃ b, ∀ (m : ℕ) (c : ℕ → R),
    (∀ k, N ≤ k → k ≤ b → p ^ b ∣ ∑ j ∈ range m, c j * (p ^ k) ^ j) → ∀ j < n, j < m → p ^ a ∣ c j := by
  induction n with
  | zero => exact fun _ _ => ⟨0, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro a N
    obtain ⟨b, hb⟩ := ih a N
    refine ⟨b + b + a + N, fun m c h j jn jm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e : ∀ k, ∑ j ∈ range (m + 1), c j * (p ^ k) ^ j = p ^ k * ∑ j ∈ range m, c (j + 1) * (p ^ k) ^ j + c 0 := fun k => by
      rw [sum_range_succ', mul_sum]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · simp
    have z : p ^ (b + b + a + N) ∣ c 0 := by
      have := h _ (by omega) le_rfl
      rwa [e, dvd_add_right (dvd_mul_right _ _)] at this
    rcases j with _ | j
    · exact (pow_dvd_pow _ (by omega)).trans z
    · refine hb m (fun j => c (j + 1)) (fun k k1 k2 => ?_) j (by omega) (by omega)
      have := h k k1 (by omega)
      rw [e, dvd_add_left z] at this
      exact (mul_dvd_mul_iff_left (pow_ne_zero k h0)).1 ((by rw [← pow_add]; exact pow_dvd_pow _ (by omega) : p ^ k * p ^ b ∣ _).trans this)
section
variable {M ι : Type} [Ring M]
def pcF (a y : ι → M) (w : List ι) : M[X] := (w.map fun i => C (a i) + C (y i) * X).prod
theorem coeff_zero_wordPolynomial_one (y : ι → M) (w : List ι) : (pcF (fun _ => 1) y w).coeff 0 = 1 := by
  induction w with
  | nil => simp [pcF]
  | cons i w ih =>
    unfold pcF at *
    rw [List.map_cons, List.prod_cons, mul_coeff_zero, ih]
    simp
theorem coeff_pcF_mem_filtration (y : ι → M) (J : ℕ → AddSubgroup M) (h0 : J 0 = ⊤) (h : ∀ i k, ∀ m ∈ J k, y i * m ∈ J (k + 1)) (w : List ι) : ∀ j, (pcF (fun _ => 1) y w).coeff j ∈ J j := by
  induction w with
  | nil => rintro (_ | j) <;> simp [pcF, h0, coeff_one]
  | cons i w ih =>
    rintro (_ | j)
    · simp [h0]
    unfold pcF at *
    rw [List.map_cons, List.prod_cons, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, one_mul]
    exact add_mem (ih _) (h _ _ _ (ih _))
theorem eval_wordPolynomial_eq_prod (a y : ι → M) (B : M) (h : ∀ i, Commute (a i) B ∧ Commute (y i) B) (w : List ι) : eval₂ (RingHom.id M) B (pcF a y w) = (w.map fun i => a i + y i * B).prod := by
  rw [pcF, eval₂_list_prod_noncomm, List.map_map]
  · congr 2
    ext i
    simp
  · intro f hf k
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
    rw [RingHom.id_apply, coeff_add, coeff_C_mul_X, coeff_C]
    refine .add_left ?_ ?_ <;> split_ifs
    exacts [(h i).1, .zero_left _, (h i).2, .zero_left _]
theorem prod_sub_prod_eq_sum_coeff_wordPolynomial (a y : ι → M) (w w' : List ι) : ∃ m, ∀ B, (∀ i, Commute (a i) B ∧ Commute (y i) B) →
    (w.map fun i => a i + y i * B).prod - (w'.map fun i => a i + y i * B).prod = ∑ j ∈ range m, (pcF a y w - pcF a y w').coeff j * B ^ j :=
  ⟨_, fun B h => by rw [← eval_wordPolynomial_eq_prod a y B h, ← eval_wordPolynomial_eq_prod a y B h, ← eval₂_sub, eval₂_eq_sum_range]; rfl⟩
theorem one_add_pow_eq_add_mul_sq (e : M) (n : ℕ) : ∃ r, (1 + e) ^ n = 1 + n * e + r * e ^ 2 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, ih⟩ := ih
    exact ⟨n + r + r * e, by rw [pow_succ, ih]; push_cast; noncomm_ring⟩
theorem mul_natCast_pow_eq (c : M) (n j : ℕ) : (c * n) ^ j = c ^ j * (n ^ j : ℕ) := by rw [(Nat.commute_cast c n).mul_pow, Nat.cast_pow]
theorem one_add_mul_prime_pow_prime_pow_eq (p : ℕ) (Y : M) (k : ℕ) : ∃ Z, (1 + Y * p) ^ p ^ k = 1 + Z * (p ^ (k + 1) : ℕ) := by
  induction k with
  | zero => exact ⟨Y, by simp⟩
  | succ k ih =>
    obtain ⟨Z, ih⟩ := ih
    obtain ⟨r, e⟩ := one_add_pow_eq_add_mul_sq (Z * (p ^ (k + 1) : ℕ)) p
    refine ⟨Z + r * Z * Z * (p ^ k : ℕ), ?_⟩
    rw [pow_succ, pow_mul, ih, e]
    simp only [← nsmul_eq_mul, ← nsmul_eq_mul', smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, add_assoc, sq, mul_assoc]
    congr 3 <;> ring
end
theorem exists_unipotent_filtration (p a : ℕ) [Fact p.Prime] {A P : Type} [Ring A] [Finite A] [Group P] [Finite P] (hP : IsPGroup p P) (hA : ((p ^ a : ℕ) : A) = 0) (L : P →* A) :
    ∃ (n : ℕ) (J : ℕ → AddSubgroup A), J 0 = ⊤ ∧ (∀ j, n ≤ j → J j = ⊥) ∧ ∀ g k, ∀ m ∈ J k, (L g - 1) * m ∈ J (k + 1) := by
  let φ : P →* MulAut (Multiplicative A) :=
    { toFun g :=
        { toFun m := .ofAdd (L g * m.toAdd)
          invFun m := .ofAdd (L g⁻¹ * m.toAdd)
          left_inv m := by simp [← mul_assoc, ← map_mul]
          right_inv m := by simp [← mul_assoc, ← map_mul]
          map_mul' m m' := by simp [mul_add] }
      map_one' := by ext; simp
      map_mul' g g' := by ext; simp [mul_assoc] }
  have : Finite (Multiplicative A ⋊[φ] P) := .of_equiv _ SemidirectProduct.equivProd.symm
  have H : IsPGroup p (Multiplicative A ⋊[φ] P) := fun h => by
    obtain ⟨k, e⟩ := hP (SemidirectProduct.rightHom h)
    rw [← map_pow, ← MonoidHom.mem_ker, ← SemidirectProduct.range_inl_eq_ker_rightHom] at e
    obtain ⟨m, e⟩ := e
    refine ⟨k + a, ?_⟩
    rw [pow_add, pow_mul, ← e, ← map_pow, ← map_one SemidirectProduct.inl]
    congr 1
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, hA, zero_mul, toAdd_one]
  obtain ⟨n, e⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 H.isNilpotent
  refine ⟨n, fun k => Subgroup.toAddSubgroup' (((⊤ : Subgroup (Multiplicative A ⋊[φ] P)).lowerCentralSeries k).comap SemidirectProduct.inl), by ext; simp, fun j l => ?_, fun g k m h => ?_⟩
  · refine eq_bot_iff.2 fun m h => ?_
    have h' : SemidirectProduct.inl (Multiplicative.ofAdd m) ∈ (⊤ : Subgroup (Multiplicative A ⋊[φ] P)).lowerCentralSeries n := Subgroup.lowerCentralSeries_antitone _ l h
    rw [e, Subgroup.mem_bot, ← map_one SemidirectProduct.inl] at h'
    exact congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective h')
  · have h' := inv_mem (Subgroup.commutator_mem_commutator (show SemidirectProduct.inl (Multiplicative.ofAdd m) ∈ (⊤ : Subgroup (Multiplicative A ⋊[φ] P)).lowerCentralSeries k from h) (Subgroup.mem_top (SemidirectProduct.inr g)))
    rw [commutatorElement_inv, commutatorElement_def, ← map_inv, ← SemidirectProduct.inl_aut, ← map_inv, ← map_mul] at h'
    rw [sub_mul, one_mul, sub_eq_add_neg]
    exact h'
section
variable (p : ℕ) [Fact p.Prime] {d ι : Type} [Fintype d] [DecidableEq d]
theorem trace_mul_natCast (c : Matrix d d ℤ_[p]) (n : ℕ) : (c * n).trace = c.trace * n := by
  rw [← nsmul_eq_mul', ← nsmul_eq_mul', Matrix.trace_smul]
def pcD (w w' : List ι) (Y : ι → Matrix d d ℤ_[p]) : Matrix d d ℤ_[p] := (w.map Y).prod - (w'.map Y).prod
theorem exists_exponent_for_words (a N : ℕ) : ∃ b, ∀ (w w' : List ι) (X₀ : ι → Matrix d d ℤ_[p]), (∀ Z : ι → Matrix d d ℤ_[p], (p : ℤ_[p]) ^ b ∣ (pcD (d := d) p w w' fun i => 1 + (X₀ i + Z i * (p ^ N : ℕ)) * p).trace) →
    ∀ Y : ι → Matrix d d ℤ_[p], (p : ℤ_[p]) ^ a ∣ (pcD (d := d) p w w' fun i => 1 + Y i * p).trace := by
  obtain ⟨b, hb⟩ := prime_pow_dvd_coeff_of_dvd_sum_eval (p : ℤ_[p]) NeZero.out a a (N + 1)
  refine ⟨b, fun w w' X₀ h Y => ?_⟩
  obtain ⟨m, e⟩ := prod_sub_prod_eq_sum_coeff_wordPolynomial (fun i => 1 + X₀ i * p) (fun i => Y i - X₀ i) w w'
  have e' := fun n : ℕ => congrArg Matrix.trace (e n fun i => ⟨Nat.commute_cast _ _, Nat.commute_cast _ _⟩)
  simp only [Matrix.trace_sum, ← Nat.cast_pow, trace_mul_natCast] at e'
  have := hb m _ fun k k1 _ => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le k1
    have := e' (p ^ (N + 1 + k))
    simp only [Nat.cast_pow (p ^ _)] at this
    rw [← Nat.cast_pow p (_ + k), ← this]
    convert h fun i => (Y i - X₀ i) * (p ^ k : ℕ) using 2
    unfold pcD
    congr 3 <;> ext1 i <;> rw [add_mul, add_assoc, mul_assoc, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul] <;> congr 4 <;> ring
  have e1 := e' p
  simp only [add_assoc, ← add_mul, add_sub_cancel] at e1
  rw [pcD, e1]
  refine dvd_sum fun j jm => ?_
  obtain l | l := lt_or_ge j a
  · exact (this j l (mem_range.1 jm)).mul_right _
  · rw [Nat.cast_pow]
    exact (pow_dvd_pow _ l).mul_left _
abbrev pcR (a : ℕ) : Matrix d d ℤ_[p] →+* Matrix d d (ZMod (p ^ a)) := (PadicInt.toZModPow a).mapMatrix
theorem pow_dvd_trace_of_trace_pcR_eq_zero (a : ℕ) (m : Matrix d d ℤ_[p]) (h : (pcR p a m).trace = 0) : (p : ℤ_[p]) ^ a ∣ m.trace := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, ← h]
  simp [Matrix.trace]
theorem natCast_prime_pow_matrix_zmod_eq_zero (a : ℕ) : ((p ^ a : ℕ) : Matrix d d (ZMod (p ^ a))) = 0 := by
  rw [← map_natCast (algebraMap (ZMod (p ^ a)) _), ZMod.natCast_self, map_zero]
theorem exists_exponent_for_words_pGroup {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (L : P →* Matrix d d ℤ_[p]) (R : Matrix d d ℤ_[p]) (hR : ∀ g, Commute (L g) R) (a : ℕ) :
    ∃ b, ∀ (w w' : List ι) (g : ι → P), (∀ Y : ι → Matrix d d ℤ_[p], (p : ℤ_[p]) ^ b ∣ (pcD (d := d) p w w' fun i => 1 + Y i * p).trace) →
      (p : ℤ_[p]) ^ a ∣ ((L (w.map g).prod - L (w'.map g).prod) * R).trace := by
  obtain ⟨n, J, J0, Jn, Js⟩ := exists_unipotent_filtration p a hP (natCast_prime_pow_matrix_zmod_eq_zero (d := d) p a) ((pcR p a).toMonoidHom.comp L)
  obtain ⟨b, hb⟩ := prime_pow_dvd_coeff_of_dvd_sum_eval (p : ℤ_[p]) NeZero.out n (a + n + (a + n)) 1
  refine ⟨b, fun w w' g h => ?_⟩
  obtain ⟨m, e⟩ := prod_sub_prod_eq_sum_coeff_wordPolynomial (fun _ => 1) (fun i => L (g i) - 1) w w'
  have c0 : (pcF (fun _ => 1) (fun i => L (g i) - 1) w - pcF (fun _ => 1) (fun i => L (g i) - 1) w').coeff 0 = 0 := by
    rw [coeff_sub, coeff_zero_wordPolynomial_one, coeff_zero_wordPolynomial_one, sub_self]
  have cj : ∀ j, (pcF (fun _ => 1) (fun i => L (g i) - 1) w - pcF (fun _ => 1) (fun i => L (g i) - 1) w').coeff j ∈ (J j).comap (pcR p a).toAddMonoidHom := fun j => by
    have := coeff_pcF_mem_filtration (fun i => L (g i) - 1) (fun j => (J j).comap (pcR p a).toAddMonoidHom) (by simp [J0]) fun i k m hm => by
      have := Js (g i) k _ hm
      change pcR (d := d) p a _ ∈ J (k + 1)
      rw [map_mul, map_sub, map_one]
      exact this
    rw [coeff_sub]
    exact sub_mem (this w j) (this w' j)
  generalize (pcF (fun _ => 1) (fun i => L (g i) - 1) w - pcF (fun _ => 1) (fun i => L (g i) - 1) w').coeff = W at e c0 cj
  have k := fun s : ℕ => hb m (fun j => (W j * (1 + R * s) ^ j).trace) fun k k1 _ => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' k1
    have := congrArg Matrix.trace (e ((1 + R * s) * (p ^ (k + 1) : ℕ)) fun i => ⟨.one_left _, .sub_left (.mul_right (.add_right (.one_right _) ((hR _).mul_right (Nat.commute_cast _ _))) (Nat.commute_cast _ _)) (.one_left _)⟩)
    simp only [Matrix.trace_sum, mul_natCast_pow_eq, ← mul_assoc, trace_mul_natCast] at this
    simp only [Nat.cast_pow (p ^ _)] at this
    rw [← Nat.cast_pow p (k + 1), ← this]
    have := h fun i => (L (g i) - 1) * (1 + R * s) * (p ^ k : ℕ)
    simp only [mul_assoc _ ((p ^ k : ℕ) : Matrix d d ℤ_[p]), ← Nat.cast_mul, ← pow_succ] at this
    exact this
  have e1 := e 1 fun i => ⟨.one_left _, .one_right _⟩
  simp only [mul_one, add_sub_cancel, one_pow] at e1
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  change _ ∣ (((w.map fun i => L (g i)).prod - (w'.map fun i => L (g i)).prod) * R).trace
  rw [e1, sum_mul, Matrix.trace_sum]
  refine dvd_sum fun j jm => ?_
  obtain l | l := lt_or_ge j n
  · rcases j.eq_zero_or_pos with rfl | j0
    · simp [c0]
    have k0 := k 0 j l (mem_range.1 jm)
    have k1 := k (p ^ (a + n)) j l (mem_range.1 jm)
    obtain ⟨r, e⟩ := one_add_pow_eq_add_mul_sq (R * (p ^ (a + n) : ℕ)) j
    simp only [Nat.cast_zero, mul_zero, add_zero, one_pow, mul_one] at k0
    simp only [e, mul_natCast_pow_eq, (Nat.cast_commute j _).eq, mul_add, ← mul_assoc, Matrix.trace_add, trace_mul_natCast, mul_one] at k1
    simp only [Nat.cast_pow] at k1
    rw [sq ((p : ℤ_[p]) ^ _), ← pow_add, dvd_add_left (dvd_mul_left _ _), dvd_add_right k0] at k1
    have nj : ¬ (p : ℤ_[p]) ^ n ∣ j := fun h => by
      have := (PadicInt.pow_p_dvd_int_iff (p := p) n j).1 (by simpa using h)
      have := Nat.le_of_dvd j0 (by exact_mod_cast this : p ^ n ∣ j)
      have := Nat.lt_pow_self (n := n) (Fact.out : p.Prime).one_lt
      omega
    obtain ⟨u, hu⟩ := (ValuationRing.dvd_total _ _).resolve_left nj
    refine (mul_dvd_mul_iff_right (mul_ne_zero (pow_ne_zero (a + n) (NeZero.out : (p : ℤ_[p]) ≠ 0)) (Nat.cast_ne_zero.2 j0.ne'))).1 (.trans ⟨u, ?_⟩ (k1.trans (dvd_of_eq (by ring))))
    rw [pow_add _ (a + n), pow_add _ a n]
    nth_rw 1 [hu]
    ring
  · refine pow_dvd_trace_of_trace_pcR_eq_zero p a _ ?_
    have := cj j
    rw [Jn j l] at this
    rw [map_mul, show pcR p a (W j) = 0 from this, zero_mul, Matrix.trace_zero]
def pcK (d : Type) [Fintype d] [DecidableEq d] (b : ℕ) : Subgroup (Matrix d d (ZMod (p ^ b)))ˣ where
  carrier := {u | ∃ Y, u.1 = 1 + Y * p}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro u u' ⟨Y, e⟩ ⟨Y', e'⟩
    exact ⟨Y + u.1 * Y', by rw [Units.val_mul, e', mul_add, mul_one, add_mul, ← add_assoc, ← e, mul_assoc]⟩
  inv_mem' := by
    rintro u ⟨Y, e⟩
    refine ⟨-(u⁻¹.1 * Y), ?_⟩
    rw [← u.inv_mul, e]
    noncomm_ring
theorem one_add_mul_prime_pow_prime_pow_eq_one (b : ℕ) (Y : Matrix d d (ZMod (p ^ b))) : (1 + Y * p) ^ p ^ b = 1 := by
  obtain ⟨Z, e⟩ := one_add_mul_prime_pow_prime_pow_eq p Y b
  rw [e, pow_succ, Nat.cast_mul, natCast_prime_pow_matrix_zmod_eq_zero]
  simp
theorem pcK_pow_prime_pow_eq_one (b : ℕ) (u : pcK p d b) : u ^ p ^ b = 1 := by
  obtain ⟨Y, e⟩ := u.2
  ext1; ext1
  simpa [e] using one_add_mul_prime_pow_prime_pow_eq_one p b Y
def pcU {b : ℕ} (Y : Matrix d d (ZMod (p ^ b))) : pcK p d b := ⟨(IsUnit.of_pow_eq_one (one_add_mul_prime_pow_prime_pow_eq_one p b Y) (NeZero.ne _)).unit, Y, rfl⟩
theorem isLocallyConstant_matrix_reduction (b : ℕ) : IsLocallyConstant (pcR (d := d) p b) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun m => ?_
  have : ∀ᶠ m' : Matrix d d ℤ_[p] in nhds m, ∀ i j, ‖m' i j - m i j‖ ≤ (p : ℝ) ^ (-b : ℤ) := by
    simp only [Filter.eventually_all]
    intro i j
    have c : Continuous fun m' : Matrix d d ℤ_[p] => ‖m' i j - m i j‖ := by fun_prop
    refine c.continuousAt.eventually_le_const ?_
    have := (Fact.out : p.Prime).pos
    simp only [sub_self, norm_zero]
    positivity
  refine this.mono fun m' h => Matrix.ext fun i j => ?_
  have := h i j
  rwa [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at this
theorem exists_word_map_eq_prod_of_isPGroup {Q G : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} {x : Fin (r + 2) → Q} (fe : IsFreeProPOn₂ p x) [Group G] [Finite G] (hG : IsPGroup p G) (t : Q →* G) (ht : IsLocallyConstant t) (q : Q) :
    ∃ w : List (Fin (r + 2)), t q = (w.map fun i => t (x i)).prod := by
  let H₀ : Submonoid G := { carrier := {g | ∃ w : List (Fin (r + 2)), g = (w.map fun i => t (x i)).prod}, one_mem' := ⟨[], rfl⟩, mul_mem' := by rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩; exact ⟨w ++ w', by simp⟩ }
  let H : Subgroup G := { H₀ with inv_mem' := fun {g} h => (Submonoid.powers_le (P := H₀)).2 h (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers g))) }
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := fe.2 H (hG.to_subgroup H) fun i => ⟨t (x i), [i], by simp⟩
  have := (fe.2 G hG (t ∘ x)).unique ⟨ht, rfl⟩ (y₂ := H.subtype.comp s) ⟨s1.comp H.subtype, funext fun i => congrArg Subtype.val (congrFun s2 i)⟩
  rw [show t q = s q from DFunLike.congr_fun this q]
  exact (s q).2
theorem exists_perm_representation_trace_detects_fixedPoint {P : Type} [Finite P] : ∃ (d : ℕ) (T : Equiv.Perm P →* Matrix (Fin d) (Fin d) ℤ_[p]), ∀ σ, ((p : ℤ_[p]) ^ d ∣ (T σ).trace → ∀ u, σ u ≠ u) ∧ ((∀ u, σ u ≠ u) → (T σ).trace = 0) := by
  let e := Finite.equivFin P
  refine ⟨_, Matrix.permMatrixHom.comp e.permCongrHom.toMonoidHom, fun σ => ?_⟩
  have : (Matrix.permMatrixHom.comp e.permCongrHom.toMonoidHom σ : Matrix _ _ ℤ_[p]).trace = (Function.fixedPoints ⇑(e.permCongr σ)⁻¹).ncard := Matrix.trace_permutation _
  rw [this]
  have f : ∀ u, e u ∈ Function.fixedPoints ⇑(e.permCongr σ)⁻¹ ↔ σ u = u := fun u => by
    rw [Function.mem_fixedPoints_iff, Equiv.Perm.inv_eq_iff_eq, eq_comm]
    simp
  refine ⟨fun h u hu => ?_, fun h => ?_⟩
  · have := (PadicInt.pow_p_dvd_int_iff (p := p) _ (Set.ncard _ : ℕ)).1 (by simpa only [Int.cast_natCast] using h)
    have := Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).2 ⟨_, (f u).2 hu⟩) (by exact_mod_cast this : p ^ Nat.card P ∣ _)
    have := Nat.lt_pow_self (n := Nat.card P) (Fact.out : p.Prime).one_lt
    have := Set.ncard_le_card (Function.fixedPoints ⇑(e.permCongr σ)⁻¹)
    rw [Nat.card_fin] at this
    omega
  · rw [Set.eq_empty_of_forall_notMem (s := Function.fixedPoints _) (e.surjective.forall.2 fun u hu => h u ((f u).1 hu))]
    simp
end
end ProPGrothendieck.CurveTowers.A
