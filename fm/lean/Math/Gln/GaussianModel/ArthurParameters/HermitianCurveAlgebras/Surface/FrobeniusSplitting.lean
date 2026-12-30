import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.Cover

namespace ArthurParameters.Spectator.Surface

open PowerSeries Lines
open scoped Polynomial

noncomputable section

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] (p : ℕ) {L : Lines k}

def keep (θ : Derivation k R R) : Module.End k R := 1 - θ.toLinearMap ^ (p - 1)

theorem keep_low {θ : Derivation k (Ser k) (Ser k)} {c : ℕ} (h : ∀ j, ∀ f ∈ L.low j, θ f ∈ L.low (j + c)) {j f} (hf : f ∈ L.low j) :
    keep p θ f ∈ L.low (j + p * c) := by
  have (n : ℕ) : (θ.toLinearMap ^ n) f ∈ L.low (j + n * c) := by
    induction n with
    | zero => simpa using hf
    | succ n ih => rw [pow_succ']; exact L.low_mono (h _ _ ih) (by push_cast; linarith)
  exact Submodule.sub_mem _ (L.low_mono hf (le_add_of_nonneg_right (by positivity))) (L.low_mono (this _) (by gcongr; omega))

def outerDeriv : Derivation k (Ser k) (Ser k) := .mk'
  { toFun f := PowerSeries.derivative f
    map_add' _ _ := map_add ..
    map_smul' _ _ := PowerSeries.ext (by simp [coeff_derivative]) }
  fun f g => by simp

def innerDeriv : Derivation k (Ser k) (Ser k) := .mk'
  { toFun f := mk fun m => Polynomial.derivative (coeff m f)
    map_add' _ _ := PowerSeries.ext (by simp)
    map_smul' _ _ := PowerSeries.ext (by simp) }
  fun f g => PowerSeries.ext fun m => by
    rw [smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]
    simp [coeff_mul, Finset.sum_add_distrib]

variable (L) in
def Lines.euler : Derivation k k⟦X⟧ k⟦X⟧ := (L.poly : k⟦X⟧) • PowerSeries.derivative

def Cover.cur (Y : Cover L) (g : Y.G) : Y.O →ₐ[k] k⟦X⟧ := (mapAlgHom (Polynomial.aeval 0)).comp ((AlgHom.fst ..).comp (Y.ev g))

variable {Y : Cover L}

theorem Cover.coeff_curveRestriction (g f i) : coeff i (Y.cur g f) = (coeff i (Y.ev g f).1).coeff 0 := (Polynomial.coeff_zero_eq_aeval_zero _).symm

@[simp] theorem Cover.curveRestriction_a_eq_zero (g) : Y.cur g Y.a = 0 := PowerSeries.ext fun i => by simp [coeff_curveRestriction, Lines.a, t]

@[simp] theorem Cover.curveRestriction_b_eq_poly (g) : Y.cur g Y.b = L.poly := by
  refine (Polynomial.aeval_algHom_apply (mapAlgHom (Polynomial.aeval (0 : k))) (X : Ser k) L.poly).symm.trans ?_
  rw [mapAlgHom_apply, map_X]
  exact Polynomial.eval₂_C_X_eq_coe

theorem Cover.Dual.a_dvd (D : Y.Dual) {f : Y.O} (h : ∀ g, Y.cur g f = 0) : Y.a ∣ f := by
  obtain ⟨j, hj⟩ := Y.exists_F f
  obtain ⟨_, e⟩ := D.exists_eq (Q := 1) hj fun g i _ => by rw [pow_one, Polynomial.X_dvd_iff, ← Y.coeff_curveRestriction, h, map_zero]
  exact ⟨_, pow_one Y.a ▸ e⟩

variable [hp : Fact p.Prime] [CharP k p]

omit hp in
theorem derivation_pow (θ : Derivation k R R) (h f : R) : θ (h ^ p * f) = h ^ p * θ f := by
  rw [θ.leibniz, θ.leibniz_pow, ← Nat.cast_smul_eq_nsmul k]; simp

omit hp in
theorem keep_mul (θ : Derivation k R R) (h f : R) : keep p θ (h ^ p * f) = h ^ p * keep p θ f := by
  simpa [keep, mul_sub, Module.End.pow_apply] using Function.Commute.iterate_left (g := (h ^ p * ·)) (derivation_pow p θ h) (p - 1) f

theorem keep_monomial {θ : Derivation k R R} {a b : R} (i j : ℕ) (ha : θ a = i * a) (hb : θ b = j * b) (m n : ℕ) (h : R) :
    keep p θ (h ^ p * (a ^ m * b ^ n)) = if p ∣ m * i + n * j then h ^ p * (a ^ m * b ^ n) else 0 := by
  have e : θ (a ^ m * b ^ n) = ((m * i + n * j : ℕ) : k) • (a ^ m * b ^ n) := by
    rw [Nat.cast_smul_eq_nsmul]
    cases m <;> cases n <;> simp [ha, hb] <;> ring
  generalize m * i + n * j = c at *
  have (r : ℕ) : (θ.toLinearMap ^ r) (a ^ m * b ^ n) = (c : k) ^ r • (a ^ m * b ^ n) := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, Derivation.coeFn_coe, e, smul_smul, pow_succ]
  rw [keep_mul, keep, LinearMap.sub_apply, this, ← map_natCast (ZMod.castHom (dvd_refl p) k), ← map_pow, ZMod.pow_card_sub_one]
  by_cases d : p ∣ c <;> simp only [ne_eq, ZMod.natCast_eq_zero_iff, d, not_true, not_false_iff, ite_true, ite_false, map_one, map_zero] <;> simp

theorem Lines.keep_euler (m n : ℕ) (h : k⟦X⟧) :
    keep p L.euler (h ^ p * (0 ^ m * (L.poly : k⟦X⟧) ^ n)) = if p ∣ n then h ^ p * (0 ^ m * (L.poly : k⟦X⟧) ^ n) else 0 := by
  simpa using keep_monomial p (θ := L.euler) (a := 0) (b := L.poly) 0 1 (by simp) (by simp [euler, derivative_coe, L.derivative]) m n h

variable [PerfectField k]

namespace Cover.Dual

variable (D : Y.Dual)
include D

theorem induction {C : Y.O → Prop} (mono : ∀ h m n, C (h ^ p * (Y.a ^ m * Y.b ^ n))) (add : ∀ f g, C f → C g → C (f + g)) (f : Y.O) : C f := by
  let M := MonoidHom.mrange (powMonoidHom p) ⊔ (.powers Y.a ⊔ .powers Y.b)
  let S := M.subsemiringClosure
  have pow (h : Y.O) : h ^ p ∈ S := AddSubmonoid.subset_closure (Submonoid.mem_sup_left ⟨h, rfl⟩)
  let A : Subalgebra k Y.O := ⟨S, fun c => by obtain ⟨c, rfl⟩ := surjective_frobenius k p c; simpa [frobenius_def] using pow (algebraMap k _ c)⟩
  have a : Y.a ∈ A := AddSubmonoid.subset_closure (Submonoid.mem_sup_right (Submonoid.mem_sup_left (Submonoid.mem_powers _)))
  have b : Y.b ∈ A := AddSubmonoid.subset_closure (Submonoid.mem_sup_right (Submonoid.mem_sup_right (Submonoid.mem_powers _)))
  have w : Y.w ∈ A := Y.w_eq ▸ A.prod_mem fun c _ => sub_mem a (mul_mem (algebraMap_mem _ c) b)
  have : f ∈ A := by
    obtain ⟨j, hj⟩ := Y.exists_F f
    obtain ⟨x, rfl⟩ := (D.frobenius p).exists_eq (Q := 0) hj (by simp)
    exact mul_mem (pow_mem a _) (sum_mem fun i _ => mul_mem (Y.const_induction (S := fun _ => A.toSubmodule) A.one_mem
      (fun _ _ h => ⟨h, A.mul_mem h a, A.mul_mem h b, A.mul_mem h w⟩) (x i).2) (pow (D.v i)))
  refine AddSubmonoid.closure_induction (fun f h => ?_) (by simpa [hp.1.ne_zero] using mono 0 0 0) (fun f g _ _ => add f g) this
  obtain ⟨_, ⟨h, rfl⟩, _, m, rfl⟩ := Submonoid.mem_sup.1 h
  obtain ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 m
  exact mono ..

theorem exists_split (f : Y.O) : ∃ h, (∀ g, Y.cur g h ^ p = keep p L.euler (Y.cur g f)) ∧ ∀ j, f ∈ Y.F (p * j) → h ∈ Y.F (j + (L.κ + 1)) := by
  have := charP_of_injective_algebraMap' k (A := k⟦X⟧) p
  have := charP_of_injective_algebraMap' k (A := Ser k) p
  let θ (z : L.Z) : Derivation k (Ser k) (Ser k) := L.t.2 z • outerDeriv
  let η : Derivation k (Ser k) (Ser k) := C L.poly • innerDeriv
  have θ_eq (z f) : θ z f = L.t.2 z * PowerSeries.derivative f := rfl
  have η_eq (f) : η f = C L.poly * innerDeriv f := rfl
  have co (f : Ser k) (m) : coeff m (innerDeriv f) = Polynomial.derivative (coeff m f) := coeff_mk m fun m => Polynomial.derivative (coeff m f)
  have ηb : η (C L.poly) = C L.poly := by
    rw [η_eq, show innerDeriv (C L.poly) = 1 from PowerSeries.ext fun m => by rw [co]; cases m <;> simp [L.derivative], mul_one]
  have ηX : η X = 0 := mul_eq_zero_of_right _ (PowerSeries.ext fun m => (co X m).trans (by rw [coeff_X]; split <;> simp))
  clear_value θ η
  obtain ⟨h, c, e⟩ : ∃ h, (∀ g, Y.cur g h ^ p = keep p L.euler (Y.cur g f)) ∧ ∀ g z, (Y.ev g h).2 z ^ p = keep p η (keep p (θ z) ((Y.ev g f).2 z)) := by
    induction f using D.induction p with
    | add f f' a b =>
      obtain ⟨h, a, a'⟩ := a
      obtain ⟨h', b, b'⟩ := b
      exact ⟨h + h', by simp [add_pow_char, a, b], by simp [add_pow_char, a', b']⟩
    | mono h m n =>
      have a (z) := keep_monomial p (θ := θ z) (a := L.a.2 z) (b := L.b.2 z) 1 0
        (by simp [θ_eq, Lines.a, Lines.b, t, PowerSeries.algebraMap_apply, mul_comm]) (by simp [θ_eq, Lines.b]) m n
      have b (z) := keep_monomial p (θ := η) (a := L.a.2 z) (b := L.b.2 z) 1 1 (by simp [Lines.a, Lines.b, t, ηb, ηX, mul_comm]) (by simp [Lines.b, ηb]) m n
      by_cases d : p ∣ m
      · by_cases d' : p ∣ n
        · refine ⟨h * (Y.a ^ (m / p) * Y.b ^ (n / p)), ?_, ?_⟩ <;> simp [L.keep_euler p, a, b, d, d', d.add d', mul_pow, ← pow_mul, Nat.div_mul_cancel]
        · refine ⟨0, ?_, ?_⟩ <;> simp [L.keep_euler p, a, b, d, d', Nat.dvd_add_right d, hp.1.ne_zero]
      · refine ⟨0, ?_, ?_⟩ <;> simp [a, d, hp.1.ne_zero, show m ≠ 0 by rintro rfl; simp at d]
  refine ⟨h, c, fun j hj g z => wt_of_pow (p := p) (e := 1) (i := L.Λ.card * ((p * j : ℕ) + p * L.κ + p * (1 : ℕ))) ?_ (by have := hp.1.pos; push_cast; linarith)⟩
  rw [pow_one, e]
  refine keep_low p (fun j f h => ?_) (keep_low p (fun j f h => ?_) (hj g z))
  · exact η_eq f ▸ L.mul_low (j := j) L.b_low (fun m i l => by rw [co, Polynomial.coeff_derivative, h m _ (by omega), zero_mul]) (by omega)
  · refine θ_eq z f ▸ L.mul_low (L.t_low z) (fun m i l => ?_) (zero_add _).le
    rw [coeff_derivative, ← Nat.cast_succ, Polynomial.coeff_mul_natCast, h _ i (by push_cast at *; linarith), zero_mul]

include p hp in
theorem ker_le (g : Y.G) : RingHom.ker (Y.cur g) ≤ .span {Y.a} ⊔ RingHom.ker (Y.cur g) ^ 2 := fun f z => by
  obtain ⟨c, h, rfl⟩ : ∃ c, ∃ h : Fin p → Y.O, f = Y.a * c + ∑ i, h i ^ p * Y.b ^ i.1 := by
    clear z
    induction f using D.induction p with
    | add f f' a b =>
      have := (Y.cur g).domain_nontrivial
      have := charP_of_injective_algebraMap' k (A := Y.O) p
      obtain ⟨c, h, rfl⟩ := a
      obtain ⟨c', h', rfl⟩ := b
      exact ⟨c + c', h + h', by simp [add_pow_char, add_mul, Finset.sum_add_distrib]; ring⟩
    | mono h m n =>
      rcases m with _ | m
      · refine ⟨0, Pi.single ⟨n % p, Nat.mod_lt _ hp.1.pos⟩ (h * Y.b ^ (n / p)), ?_⟩
        simp [Pi.single_apply, hp.1.ne_zero, mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.div_add_mod']
      · exact ⟨h ^ p * (Y.a ^ m * Y.b ^ n), 0, by simp [hp.1.ne_zero]; ring⟩
  refine Submodule.add_mem_sup (Ideal.mem_span_singleton.2 (by simp)) (sum_mem fun i _ => Ideal.mul_mem_right _ _ <|
    Ideal.pow_le_pow_right hp.1.two_le (Ideal.pow_mem_pow ?_ _))
  have d (j : Fin p) : p ∣ j + (p - i) ↔ j = i := by
    refine ⟨fun d => ?_, by rintro rfl; simp⟩
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega)
    omega
  have K := L.keep_euler p 0
  simp only [pow_zero, one_mul] at K
  simpa [Finset.sum_mul, mul_assoc, ← pow_add, K, d, L.poly_ne, hp.1.ne_zero] using congr(keep p L.euler ($(RingHom.mem_ker.1 z) * (L.poly : k⟦X⟧) ^ (p - i)))

end Cover.Dual

end

end ArthurParameters.Spectator.Surface
