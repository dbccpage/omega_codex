import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.ArtinHasseExistence
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical PowerSeries
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open ArtinHasseExponential
theorem exists_approx_solution_series_eq_one_add {R : Type} [CommRing R] (e : ℕ → R) (h0 : e 0 = 1) (h1 : e 1 = 1) (z : R) : ∃ u : ℕ → R, ∀ m,
    z ^ m ∣ u (m + 1) - u m ∧ z ∣ u m - 1 ∧ z ^ m ∣ ∑ n ∈ Finset.range m, e n * (z * u m) ^ n - (1 + z) := by
  let u : ℕ → R := fun m => Nat.rec 1 (fun m x => 1 - z * ∑ n ∈ Finset.range m, e (n + 2) * z ^ n * x ^ (n + 2)) m
  have hu : ∀ m, u (m + 1) = 1 - z * ∑ n ∈ Finset.range m, e (n + 2) * z ^ n * u m ^ (n + 2) := fun _ => rfl
  have a : ∀ m, z ^ m ∣ u (m + 1) - u m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [dvd_sub_comm]
      conv_rhs => rw [hu (m + 1)]; arg 1; rw [hu m]
      rw [sub_sub_sub_cancel_left, ← mul_sub, pow_succ', Finset.sum_range_succ, add_sub_right_comm, ← Finset.sum_sub_distrib]
      refine mul_dvd_mul_left _ (dvd_add (Finset.dvd_sum fun n _ => ?_) ((Dvd.intro_left _ rfl).mul_right _))
      rw [← mul_sub]
      exact (ih.trans (sub_dvd_pow_sub_pow ..)).mul_left _
  refine ⟨u, fun m => ⟨a m, by cases m <;> simp [hu, u], ?_⟩⟩
  have : ∑ n ∈ Finset.range (m + 2), e n * (z * u m) ^ n - (1 + z) = -z * (u (m + 1) - u m) := by
    rw [hu, Finset.sum_range_succ', Finset.sum_range_succ', zero_add, h0, h1,
      Finset.sum_congr rfl (g := fun n => z * z * (e (n + 2) * z ^ n * u m ^ (n + 2))) fun n _ => by ring, ← Finset.mul_sum]
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at this
  obtain ⟨y, hy⟩ := a m
  exact ⟨-z * y - e m * u m ^ m - e (m + 1) * z * u m ^ (m + 1), by rw [hy] at this; linear_combination this⟩
variable {p : ℕ} [hp : Fact p.Prime]
theorem isArtinHasseSeries_coeff_zero_and_coeff_one {R : Type} [CommRing R] {E : R⟦X⟧} (h : IsArtinHasseSeries p E) : coeff 0 E = 1 ∧ coeff 1 E = 1 := by
  have h0 : coeff 0 E = 1 := by simpa using h.1
  have := congrArg (coeff 1) h.2
  rw [cx, coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, h0, coeff_mk, if_pos ⟨0, rfl⟩] at this
  simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton, coeff_mk] at this
  rw [if_neg fun ⟨i, h⟩ => pow_ne_zero i hp.out.ne_zero h.symm] at this
  exact ⟨h0, by simpa using this⟩
def WittVectorStructureMap (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [CharP k p] : ℤ_[p] →+* WittVector p k :=
  (WittVector.map (ZMod.castHom dvd_rfl k)).comp (WittVector.equiv p).symm
theorem exists_wittVectorStructureMap_eq_of_frobenius_fixed {k : Type} [Field k] [CharP k p] (w : WittVector p k) (h : WittVector.map (frobenius k p) w = w) : ∃ a, WittVectorStructureMap p k a = w := by
  have : ∀ n, ∃ a, ZMod.castHom dvd_rfl k a = w.coeff n := fun n => by
    have := (Subfield.mem_bot_iff_pow_eq_self k p).2 (congrArg (·.coeff n) h)
    rwa [← ZMod.fieldRange_castHom_eq_bot p] at this
  choose a ha using this
  refine ⟨WittVector.equiv p (WittVector.mk p a), ?_⟩
  ext n
  simpa [WittVectorStructureMap] using ha n
theorem pow_dvd_map_sub_padicInt_appr {R : Type} [CommRing R] (f : ℤ_[p] →+* R) (a : ℤ_[p]) (B : ℕ) : (p : R) ^ B ∣ f a - (a.appr B : ℕ) := by
  simpa using map_dvd f (Ideal.mem_span_singleton.1 (PadicInt.appr_spec B a))
omit hp in
theorem sum_frobenius_orbit_pow_eq {k A : Type} [CommRing k] [AddCommGroup A] (g : k → A) {x : k} {f : ℕ} (h : x ^ p ^ f = x) (m : ℕ) :
    ∑ i ∈ Finset.range f, g ((x ^ p ^ i) ^ p ^ m) = ∑ i ∈ Finset.range f, g (x ^ p ^ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := (Finset.sum_range_succ' (fun i => g ((x ^ p ^ i) ^ p ^ m)) f).symm.trans (Finset.sum_range_succ _ f)
    rw [h, pow_zero, pow_one, add_left_inj, ih] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← pow_mul, ← pow_add]; congr 3; omega
theorem map_frobenius_sum_teichmuller_orbit {k : Type} [CommRing k] [CharP k p] {x : k} {f : ℕ} (h : x ^ p ^ f = x) :
    WittVector.map (frobenius k p) (∑ i ∈ Finset.range f, WittVector.teichmuller p (x ^ p ^ i)) = ∑ i ∈ Finset.range f, WittVector.teichmuller p (x ^ p ^ i) := by
  rw [map_sum]
  conv_rhs => rw [← sum_frobenius_orbit_pow_eq _ h 1]
  simp only [WittVector.map_teichmuller, frobenius_def, pow_one]
private def truncEvalMonoidHom {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) (π : R) (N : ℕ) (h : π ^ (N + 1) = 0) : A⟦X⟧ →* R where
  toFun F := (trunc (N + 1) F).eval₂ φ π
  map_one' := by simp
  map_mul' F G := by
    obtain ⟨Q, hQ⟩ : Polynomial.X ^ (N + 1) ∣ trunc (N + 1) (F * G) - trunc (N + 1) F * trunc (N + 1) G := Polynomial.X_pow_dvd_iff.2 fun d hd => by
      rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, coeff_mul_eq_coeff_trunc_mul_trunc _ _ hd, ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
    rw [eq_add_of_sub_eq hQ]
    simp [h]
theorem artinHasseSplitting_holds : ArtinHasseSplitting := by
  intro p hp
  obtain ⟨E, hE⟩ := exists_artinHasse p
  refine ⟨E, hE, fun R _ _ N => ⟨fun z hz => ?_, fun k _ _ _ φ x f j t π hπ hj _ hx ⟨y, hy⟩ ⟨c, hc⟩ => ?_⟩⟩
  · obtain ⟨u, hu⟩ := exists_approx_solution_series_eq_one_add (fun n => algebraMap ℤ_[p] R (coeff n E)) (by simp only [(isArtinHasseSeries_coeff_zero_and_coeff_one hE).1, map_one]) (by simp only [(isArtinHasseSeries_coeff_zero_and_coeff_one hE).2, map_one]) z
    obtain ⟨-, ⟨y, h1⟩, h2⟩ := hu N
    rw [hz, zero_dvd_iff, sub_eq_zero] at h2
    refine ⟨_, by rw [mul_pow, hz, zero_mul], associated_mul_unit_left _ _ ?_, h2⟩
    rw [eq_add_of_sub_eq h1]
    exact IsNilpotent.isUnit_add_one ⟨N, by rw [mul_pow, hz, zero_mul]⟩
  rcases N with _ | N
  · have := subsingleton_of_zero_eq_one (hπ.symm.trans (pow_zero π))
    exact Subsingleton.elim _ _
  have p0 : ∀ n, (p : WittVector p k) ^ n ≠ 0 := fun n => pow_ne_zero n (WittVector.p_nonzero p k)
  have al : ∀ a, φ (WittVectorStructureMap p k a) = algebraMap ℤ_[p] R a := fun a => by
    have h1 := pow_dvd_map_sub_padicInt_appr (φ.comp (WittVectorStructureMap p k)) a c
    have h2 := pow_dvd_map_sub_padicInt_appr (algebraMap ℤ_[p] R) a c
    rw [hc, zero_dvd_iff, sub_eq_zero] at h1 h2
    exact h1.trans h2.symm
  obtain ⟨a, rfl⟩ := exists_wittVectorStructureMap_eq_of_frobenius_fixed y (mul_left_cancel₀ (p0 j) (by
    have := congrArg (WittVector.map (frobenius k p)) hy
    rwa [map_sub, map_frobenius_sum_teichmuller_orbit hx, map_natCast, map_mul, map_pow, map_natCast, hy, eq_comm] at this))
  obtain ⟨B, hB⟩ : ∃ B, (N.factorial : WittVector p k) ∣ p ^ B := by
    obtain ⟨B, hB⟩ := IsDiscreteValuationRing.associated_pow_irreducible (Nat.cast_ne_zero.2 N.factorial_ne_zero) (PadicInt.irreducible_p (p := p))
    exact ⟨B, by simpa using map_dvd (WittVectorStructureMap p k) hB.dvd⟩
  obtain ⟨w, hw⟩ := pow_dvd_map_sub_padicInt_appr (WittVectorStructureMap p k) a (B + c)
  have l0 := IsLogDerivativeSeries₂.map hE (WittVectorStructureMap p k)
  set E' := map (WittVectorStructureMap p k) E
  set S := map (WittVectorStructureMap p k) (mk fun n => if ∃ i, n = p ^ i then 1 else 0) with hS
  have l1 := IsLogDerivativeSeries₂.prod (Finset.range f) fun i => l0.logRelation_rescale (WittVector.teichmuller p (x ^ p ^ i))
  have l2 := l0.pow (t + p ^ j * a.appr (B + c))
  have e1 : ∑ i ∈ Finset.range f, rescale (WittVector.teichmuller p (x ^ p ^ i)) S = C (∑ i ∈ Finset.range f, WittVector.teichmuller p (x ^ p ^ i)) * S := by
    ext1 n
    rw [map_sum, coeff_C_mul]
    simp only [coeff_rescale, hS, coeff_map, coeff_mk, ← Finset.sum_mul]
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      simp only [← map_pow, sum_frobenius_orbit_pow_eq _ hx]
    · simp
  have hu : IsUnit (E' ^ (t + p ^ j * a.appr (B + c))) := isUnit_iff_constantCoeff.2 (l2.1 ▸ isUnit_one)
  obtain ⟨G, hG⟩ := hu.dvd (a := ∏ i ∈ Finset.range f, rescale (WittVector.teichmuller p (x ^ p ^ i)) E')
  rw [e1, hG, eq_add_of_sub_eq hy, eq_add_of_sub_eq hw] at l1
  have g0 : constantCoeff G = 1 := by have := l1.1; rwa [map_mul, l2.1, one_mul] at this
  have g1 : X * CompatibilityTheory.PowerSeries.derivative _ G = C ((p : WittVector p k) ^ (B + c)) * (C (p ^ j * w) * G * S) := hu.mul_left_cancel (by
    have h1 := l1.2
    have h2 := l2.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    simp only [map_add, map_mul, map_pow, map_natCast] at h1 ⊢
    push_cast at h2
    linear_combination h1 - G * h2)
  have g2 : truncEvalMonoidHom φ π N hπ G = 1 := by
    refine (eval₂_trunc_eq_sum_range ..).trans ?_
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun n hn => ?_]
    · simp [g0]
    obtain ⟨v, hv⟩ := (Nat.cast_dvd_cast (Nat.dvd_factorial n.succ_pos (Finset.mem_range.1 hn))).trans hB
    have := congrArg (coeff (n + 1)) g1
    rw [cx, coeff_C_mul, pow_add, hv, mul_assoc, mul_assoc] at this
    rw [mul_left_cancel₀ (left_ne_zero_of_mul (hv ▸ p0 B)) this]
    simp [hc]
  have ev : ∀ b, truncEvalMonoidHom φ π N hπ (rescale b E') = ∑ n ∈ Finset.range (N + 1), algebraMap ℤ_[p] R (coeff n E) * (π * φ b) ^ n := fun b => by
    refine (eval₂_trunc_eq_sum_range ..).trans (Finset.sum_congr rfl fun n _ => ?_)
    rw [coeff_rescale, coeff_map, map_mul, map_pow, al]; ring
  have e2 := ev 1
  rw [rescale_one, RingHom.id_apply, map_one, mul_one] at e2
  have := congrArg (truncEvalMonoidHom φ π N hπ) hG
  rw [map_prod, map_mul, g2, mul_one, map_pow, e2, pow_add, pow_mul] at this
  simp only [ev] at this
  dsimp only at hj ⊢
  rw [this, hj, one_pow, mul_one]
end PadicSections.G.FunctionFieldLanglands.DworkTheory
