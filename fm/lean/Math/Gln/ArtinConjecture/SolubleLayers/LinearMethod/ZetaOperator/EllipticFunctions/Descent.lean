import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.EulerFormalGroup
noncomputable section
namespace ArtinSoluble.L.Op.EllipticFunctions.Ser
open PowerSeries IsLocalRing Finset

section
variable {R S : Type} [CommRing R] [CommRing S] {B : Subring R} {f g u v π : R⟦X⟧} {P Q : Polynomial R} {q : ℕ} {ρ d : R}

def SeriesWithCoeffIn (B : Subring R) : Subring R⟦X⟧ := (map B.subtype).range

theorem mem_In : f ∈ SeriesWithCoeffIn B ↔ ∀ n, coeff n f ∈ B :=
  ⟨by rintro ⟨F, rfl⟩ n; exact (coeff n F).2, fun h => ⟨.mk fun n => ⟨_, h n⟩, by ext; simp⟩⟩

theorem SeriesWithCoeffIn.X : X ∈ SeriesWithCoeffIn B := ⟨.X, by simp⟩

theorem SeriesWithCoeffIn.C (h : d ∈ B) : C d ∈ SeriesWithCoeffIn B := ⟨.C ⟨d, h⟩, by simp⟩

theorem SeriesWithCoeffIn.aeval (h : f ∈ SeriesWithCoeffIn B) (k : ∀ i, P.coeff i ∈ B) : P.aeval f ∈ SeriesWithCoeffIn B := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => mul_mem (SeriesWithCoeffIn.C (k i)) (pow_mem h i)

theorem map_sub' (i : R →+* S) (h : constantCoeff f = 0) (g : R⟦X⟧) :
    PowerSeries.map i (subst f g) = subst (PowerSeries.map i f) (PowerSeries.map i g) := map_subst (.of_constantCoeff_zero' h) g

theorem SeriesWithCoeffIn.subst (h : g ∈ SeriesWithCoeffIn B) (k : f ∈ SeriesWithCoeffIn B) (f0 : constantCoeff f = 0) : subst f g ∈ SeriesWithCoeffIn B := by
  obtain ⟨G, rfl⟩ := h; obtain ⟨F, rfl⟩ := k
  exact ⟨_, map_sub' _ (Subtype.ext f0) G⟩

theorem C_dvd : C d ∣ f ↔ ∀ n, d ∣ coeff n f :=
  ⟨by rintro ⟨g, rfl⟩; simp, fun h => by choose g e using h; exact ⟨.mk g, by ext; simp [e]⟩⟩

theorem triangular (J : Submodule B R) (hq : Odd q) (hv : v ∈ SeriesWithCoeffIn B) (v0 : ∃ w ∈ B, w * constantCoeff v = 1)
    (h : ∀ i, q ∣ i → P.coeff i ∈ J) (k : ∀ n, ¬ q ∣ n → coeff n (P.aeval (X ^ 2 * v)) ∈ J) (i : ℕ) : P.coeff i ∈ J := by
  obtain ⟨w, hw, e⟩ := v0
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  by_cases d : q ∣ i
  · exact h i d
  have := k (2 * i) (mt hq.coprime_two_right.dvd_of_dvd_mul_left d)
  simp only [Polynomial.aeval_eq_sum_range' (show P.natDegree < P.natDegree + i + 1 by omega), map_sum, map_smul, mul_pow, ← pow_mul,
    coeff_X_pow_mul', smul_eq_mul, mul_comm (P.coeff _)] at this
  rw [← add_sum_erase _ _ (a := i) (by simp), J.add_mem_iff_left] at this
  · simpa [Subring.smul_def, ← mul_assoc, ← mul_pow, e] using J.smul_mem (⟨w, hw⟩ ^ i) this
  · refine sum_mem fun j hj => ?_
    have := ne_of_mem_erase hj
    split_ifs
    exacts [J.smul_mem ⟨_, mem_In.1 (pow_mem hv j) _⟩ (ih j (by omega)), by simp]

theorem Head.zero (h : Head q Q 0) {n : ℕ} (l : q ≤ n) : Q.coeff n = 0 := by
  obtain rfl | l := l.eq_or_lt
  exacts [h.2, Polynomial.coeff_eq_zero_of_natDegree_lt (h.1.trans_lt l)]

theorem Head.map (h : Head q Q d) (i : R →+* S) : Head q (Q.map i) (i d) := ⟨Polynomial.natDegree_map_le.trans h.1, by simp [h.2]⟩

theorem IsMontgomeryLadderShape.map (h : IsMontgomeryLadderShape q P Q) (i : R →+* S) : IsMontgomeryLadderShape q (P.map i) (Q.map i) :=
  ⟨by simp [h.num0], by simp [h.den0], by simpa using h.num.map i, by simpa using h.den.map i⟩

theorem descent_base {p : ℕ} [Fact p.Prime] [CharP R p] (hq : Odd (p ^ 2)) (hu : IsUnit u) (Q0 : Q.coeff 0 = 1) (hQ : Head (p ^ 2) Q 0)
    (e : (X ^ 2 * u) ^ p ^ 2 = expand _ hq.pos.ne' (X ^ 2 * u) * Q.aeval (X ^ 2 * u)) : Q = 1 ∧ ∀ n, coeff n u ^ p ^ 2 = coeff n u := by
  have fr : u ^ p ^ 2 = expand _ hq.pos.ne' (PowerSeries.map (iterateFrobenius R p 2) u) := by
    rw [← map_expand]; exact (MvPowerSeries.map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero u 2).symm
  rw [mul_pow, map_mul, map_pow, expand_X, pow_right_comm, ← pow_mul, mul_assoc, X_pow_mul_inj, fr] at e
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  have e' := congrArg (expand _ hq.pos.ne' w * ·) e
  simp only [← mul_assoc, ← map_mul, hw, map_one, one_mul] at e'
  obtain rfl : Q = 1 := by
    refine sub_eq_zero.1 (Polynomial.ext (triangular (B := ⊤) (v := u) ⊥ hq (by simp [mem_In])
      ⟨constantCoeff w, trivial, by rw [← map_mul, hw, map_one]⟩ (fun i d => ?_) fun n d => ?_))
    · obtain rfl | i0 := i.eq_zero_or_pos
      exacts [by simp [Q0], by simp [hQ.zero (Nat.le_of_dvd i0 d), Polynomial.coeff_one, i0.ne']]
    · rw [map_sub, ← e', map_sub, coeff_expand, if_neg d]; simp [show n ≠ 0 by rintro rfl; simp at d]
  refine ⟨rfl, fun n => ?_⟩
  have := congrArg (coeff (p ^ 2 * n)) e
  rwa [map_one, mul_one, coeff_expand_mul, coeff_expand_mul] at this

theorem descent_step (hq : Odd q) (hB : ∀ r, ρ * d * r ∈ B) (ρd : ρ ∣ d) (hv : v ∈ SeriesWithCoeffIn B) (v0 : ∃ w ∈ B, w * constantCoeff v = 1)
    (P0 : P.coeff 0 = 0) (hP : Head q P 1) (Q0 : Q.coeff 0 = 1) (hQ : Head q Q 0) (σ : R⟦X⟧ →ₐ[R] R⟦X⟧) {x y : R⟦X⟧}
    (hy : y = X ^ 2 * v) (xy : C d ∣ x - y) (σy : σ y ∈ SeriesWithCoeffIn B) (hσ : ∀ f, C ρ ∣ σ f - expand q hq.pos.ne' f)
    (E : C ρ ∣ σ y - y ^ q) (Q1 : C ρ ∣ Q.aeval x - 1) (P' : C ρ ∣ P.derivative.aeval y) (Q' : C ρ ∣ Q.derivative.aeval y)
    (hg : g ∈ SeriesWithCoeffIn B) (Qg : C d ∣ Q.aeval x - g) (e : P.aeval x = σ x * Q.aeval x) : x ∈ SeriesWithCoeffIn B ∧ ∀ i, Q.coeff i ∈ B := by
  have yB : y ∈ SeriesWithCoeffIn B := hy ▸ mul_mem (pow_mem SeriesWithCoeffIn.X 2) hv
  obtain ⟨f, hf⟩ := xy
  rw [sub_eq_iff_eq_add'] at hf
  have flat {P : Polynomial R} (h : C ρ ∣ P.derivative.aeval y) : C ρ * C d ∣ P.aeval x - P.aeval y := by
    obtain ⟨k, e⟩ := (P.map (algebraMap R R⟦X⟧)).binomExpansion y (C d * f)
    simp only [Polynomial.derivative_map, Polynomial.eval_map_algebraMap] at e
    rw [hf, e, add_assoc, add_sub_cancel_left, sq]
    exact (mul_dvd_mul h (dvd_mul_right _ _)).add ((mul_dvd_mul ((map_dvd C ρd).mul_right _) (dvd_mul_right _ _)).mul_left _)
  have key : C d * expand q hq.pos.ne' f - (P - .X ^ q * Q).aeval y ∈ SeriesWithCoeffIn B := by
    obtain ⟨r, hr⟩ := (flat P').sub ((((flat Q').mul_left (y ^ q)).add (mul_dvd_mul E Qg)).add
      (mul_dvd_mul_right ((Q1.mul_left (σ f)).add (hσ f)) (C d)))
    have m : C ρ * C d * r ∈ SeriesWithCoeffIn B := mem_In.2 fun n => by rw [← map_mul, coeff_C_mul]; exact hB _
    have s : σ x = σ y + C d * σ f := by rw [hf, map_add, map_mul, show σ (C d) = C d from σ.commutes d]
    convert sub_mem m (mul_mem (sub_mem σy (pow_mem yB q)) hg) using 1
    rw [← hr, e, s]; simp; ring
  have hi {i} (l : q < i) : (P - .X ^ q * Q).coeff i = -Q.coeff (i - q) := by
    simp [Polynomial.coeff_X_pow_mul', l.le, Polynomial.coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt l)]
  have q0 := hq.pos
  have S : ∀ i, (P - .X ^ q * Q).coeff i ∈ B := by
    refine triangular ⟨B.toAddSubmonoid, fun c _ h => B.mul_mem c.2 h⟩ hq hv v0 ?_ fun n d => ?_
    · rintro _ ⟨_ | _ | i, rfl⟩ <;> show _ ∈ B
      · simp [P0, q0.ne]
      · simp [Polynomial.coeff_X_pow_mul', hP.2, Q0]
      · rw [mul_add, mul_add, hi (by omega), hQ.zero (by omega)]; simp
    · have := mem_In.1 key n
      rwa [map_sub, coeff_C_mul, coeff_expand, if_neg d, mul_zero, zero_sub, neg_mem_iff, hy] at this
  refine ⟨hf ▸ add_mem yB (mem_In.2 fun n => ?_), fun i => ?_⟩
  · have := mem_In.1 (add_mem key (SeriesWithCoeffIn.aeval yB S)) (q * n)
    rwa [sub_add_cancel, coeff_C_mul, coeff_expand_mul, ← coeff_C_mul] at this
  · obtain rfl | i0 := i.eq_zero_or_pos
    · simp [Q0]
    · have := S (q + i)
      rw [hi (by omega)] at this
      simpa using this

theorem descent_alg {p : ℕ} [hp : Fact p.Prime] [IsLocalRing R] (hq : Odd (p ^ 2)) (hρ : ¬ IsUnit ρ) (ρp : ρ ∣ p)
    (inv : ∀ a ∈ B, IsUnit a → ∃ w ∈ B, w * a = 1) (teich : ∀ a, ρ ∣ a ^ p ^ 2 - a → ∃ w ∈ B, ρ ∣ a - w)
    (hu : IsUnit u) (πB : π ∈ SeriesWithCoeffIn B) (π0 : constantCoeff π = 0) (hπ : C ρ ∣ π - X ^ p ^ 2)
    (P0 : P.coeff 0 = 0) (hP : Head (p ^ 2) P 1) (Q0 : Q.coeff 0 = 1) (hQ : Head (p ^ 2) Q 0) (Pρ : ∀ i, ρ ∣ (P - .X ^ p ^ 2).coeff i)
    (e : P.aeval (X ^ 2 * u) = subst π (X ^ 2 * u) * Q.aeval (X ^ 2 * u)) (n i : ℕ) : ∃ w ∈ B, ρ ^ (n + 1) ∣ coeff i u - w := by
  let m := Ideal.Quotient.mk (.span {ρ})
  have m0 (a) : m a = 0 ↔ ρ ∣ a := Ideal.Quotient.eq_zero_iff_dvd _ _
  have M0 (f : R⟦X⟧) : C ρ ∣ f ↔ PowerSeries.map m f = 0 := by simp [C_dvd, PowerSeries.ext_iff, m0]
  have : Nontrivial (R ⧸ Ideal.span {ρ}) := Ideal.Quotient.nontrivial_iff.2 (by simpa)
  have : CharP (R ⧸ Ideal.span {ρ}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((m0 _).2 ρp)
  have mP : P.map m = .X ^ p ^ 2 := by
    have : (P - .X ^ p ^ 2).map m = 0 := Polynomial.ext fun i => by rw [Polynomial.coeff_map]; exact (m0 _).2 (Pρ i)
    simpa [sub_eq_zero] using this
  let σ : R⟦X⟧ →ₐ[R] R⟦X⟧ := substAlgHom (.of_constantCoeff_zero' π0)
  have σe (f) : σ f = subst π f := congrFun (coe_substAlgHom _) f
  have mσ (f) : PowerSeries.map m (σ f) = expand _ hq.pos.ne' (PowerSeries.map m f) := by
    rw [σe, map_sub' m π0, expand_apply, show PowerSeries.map m π = X ^ p ^ 2 by simpa [M0, sub_eq_zero] using hπ]
  rw [← σe] at e
  have e' := congrArg (PowerSeries.map m) e
  rw [map_mul, map_aeval, map_aeval, mσ, mP, Polynomial.aeval_X_pow] at e'
  obtain ⟨mQ, mu⟩ := descent_base (Q := Q.map m) hq (hu.map (PowerSeries.map m)) (by simp [Q0]) (hQ.map m)
    (by rwa [map_mul, map_pow, map_X] at e')
  rw [mQ, map_one, mul_one] at e'
  let A (d : R) : Subring R := (B.map (Ideal.Quotient.mk (.span {d}))).comap (Ideal.Quotient.mk _)
  have mem (d a) : a ∈ A d ↔ ∃ w ∈ B, d ∣ a - w := by simp [A, Ideal.Quotient.eq, Ideal.mem_span_singleton, dvd_sub_comm]
  have le (d) : B ≤ A d := fun a h => ⟨a, h, rfl⟩
  have up (d) {f} (h : f ∈ SeriesWithCoeffIn B) : f ∈ SeriesWithCoeffIn (A d) := mem_In.2 fun n => le d (mem_In.1 h n)
  have down {d f} (h : f ∈ SeriesWithCoeffIn (A d)) : ∃ g ∈ SeriesWithCoeffIn B, C d ∣ f - g := by
    choose g a b using fun n => (mem _ _).1 (mem_In.1 h n)
    exact ⟨.mk g, by simpa [mem_In], by simpa [C_dvd]⟩
  suffices u ∈ SeriesWithCoeffIn (A (ρ ^ (n + 1))) ∧ ∀ i, Q.coeff i ∈ A (ρ ^ (n + 1)) from (mem _ _).1 (mem_In.1 this.1 i)
  induction n with
  | zero =>
    rw [pow_one]
    refine ⟨mem_In.2 fun n => (mem _ _).2 (teich _ ((m0 _).1 (by simpa [sub_eq_zero] using mu n))), fun i => ?_⟩
    show m _ ∈ B.map m
    rw [← Polynomial.coeff_map, mQ, Polynomial.coeff_one]; split_ifs
    exacts [one_mem _, zero_mem _]
  | succ n ih =>
    rw [pow_succ' ρ (n + 1)]
    have ρd := dvd_pow_self ρ n.add_one_ne_zero
    generalize ρ ^ (n + 1) = d at ih ρd
    obtain ⟨v, hv, uv⟩ := down ih.1
    obtain ⟨g, hg, Qg⟩ := down (SeriesWithCoeffIn.aeval (mul_mem (pow_mem SeriesWithCoeffIn.X 2) ih.1) ih.2)
    have mv : PowerSeries.map m u = PowerSeries.map m v := by simpa [M0, sub_eq_zero] using (map_dvd C ρd).trans uv
    have v0 : IsUnit (constantCoeff v) := (isUnit_or_isUnit_of_isUnit_add (a := coeff 0 (u - v))
      (by simpa using hu.map constantCoeff)).resolve_left fun h => hρ (isUnit_of_dvd_unit (ρd.trans (C_dvd.1 uv 0)) h)
    obtain ⟨w, hw, wv⟩ := inv _ (by simpa using mem_In.1 hv 0) v0
    have := descent_step (B := A (ρ * d)) hq (fun r => (mem _ _).2 ⟨0, zero_mem _, by simp⟩) ρd (up _ hv) ⟨w, le _ hw, wv⟩ P0 hP Q0 hQ σ
      (x := X ^ 2 * u) rfl (by rw [← mul_sub]; exact uv.mul_left _) (σe _ ▸ up _ (SeriesWithCoeffIn.subst (mul_mem (pow_mem SeriesWithCoeffIn.X 2) hv) πB π0))
      (fun f => by rw [M0, map_sub, mσ, map_expand, sub_self])
      (by rw [M0, map_sub, mσ, map_pow, map_mul, ← mv, ← map_mul, e', sub_self])
      (by simp [M0, map_aeval, mQ]) (by rw [M0, map_aeval, ← Polynomial.derivative_map, mP, Polynomial.derivative_X_pow]; simp)
      (by rw [M0, map_aeval, ← Polynomial.derivative_map, mQ]; simp) (up _ hg) Qg e
    exact ⟨mem_In.2 fun n => by simpa using mem_In.1 this.1 (n + 2), this.2⟩

end

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

theorem dvd_O {a b : O K} : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ :=
  ⟨by rintro ⟨c, rfl⟩; simpa using mul_le_of_le_one_right (norm_nonneg a.1) c.2, fun h =>
    ⟨⟨b / a, (norm_div _ _).trans_le (div_le_one_of_le₀ h (norm_nonneg _))⟩,
      Subtype.ext (mul_div_cancel_of_imp' fun e => by rwa [e, norm_zero, norm_le_zero_iff] at h).symm⟩⟩

theorem exists_teich (lt : ‖(p : K)‖ < 1) {a : K} (ha : ‖a‖ ≤ 1) : ∃ w, w ^ p ^ 2 = w ∧ ‖a - w‖ ≤ ‖a ^ p ^ 2 - a‖ := by
  let F : Polynomial K := .X ^ p ^ 2 - .X
  suffices ∃ w, F.eval w = 0 ∧ ‖a - w‖ ≤ ‖F.eval a‖ by simpa [F, sub_eq_zero] using this
  by_cases h : F.eval a = 0
  · exact ⟨a, h, by simp⟩
  have d : ‖F.derivative.eval a‖ = 1 := (norm_eq (y := -1) (by
    simpa [F, Polynomial.derivative_X_pow] using mul_lt_one_of_nonneg_of_lt_one_left (by simp)
      (pow_lt_one₀ (norm_nonneg _) lt two_ne_zero) (pow_le_one₀ (n := p ^ 2 - 1) (norm_nonneg a) ha))).trans (by simp)
  have e := congrArg norm ((IsAlgClosed.splits F).eval_derivative_div_eval_of_ne_zero h)
  obtain ⟨w, hw, l⟩ := IsUltrametricDist.exists_norm_multiset_sum_le (f := fun z => 1 / (a - z)) F.roots
  refine ⟨w, Polynomial.isRoot_of_mem_roots (hw fun r => by simp [r, d, h] at e), ?_⟩
  rw [← e, norm_div, norm_div, d, norm_one] at l
  exact le_of_one_div_le_one_div (norm_pos_iff.2 h) l

theorem descent (odd : p ≠ 2) (lt : ‖(p : K)‖ < 1) {W : Subring K} (cl : IsClosed (W : Set K)) (inv : ∀ a ∈ W, ‖a‖ = 1 → a⁻¹ ∈ W)
    (teich : ∀ a, a ^ p ^ 2 = a → a ∈ W) {γ π : K⟦X⟧} (hγ : γ ∈ IntegralSeries₂ K) (γ0 : constantCoeff γ = 0) (γ1 : ‖coeff 1 γ‖ = 1)
    (πW : π ∈ SeriesWithCoeffIn W) (π0 : constantCoeff π = 0) (hπ : CoeffsBoundedBy₂ ‖(p : K)‖ (π - X ^ p ^ 2)) {P Q : Polynomial (O K)} (L : IsMontgomeryLadderShape p P Q)
    (r : (.X * P : Polynomial (O K)).map (residue _) = .X ^ p ^ 2)
    (e : ((.X * P : Polynomial (O K)).map (O K).subtype).aeval (γ ^ 2) = sb π (γ ^ 2) * (Q.map (O K).subtype).aeval (γ ^ 2)) :
    γ ^ 2 ∈ SeriesWithCoeffIn W := by
  classical
  obtain ⟨u, hu, eu⟩ : ∃ u, IsUnit u ∧ γ ^ 2 = PowerSeries.map (O K).subtype (X ^ 2 * u) := by
    obtain ⟨G, rfl⟩ := mem_iff.1 hγ
    obtain ⟨g, rfl⟩ : X ∣ G := X_dvd_iff.2 (Subtype.ext γ0)
    exact ⟨g ^ 2, .pow 2 (isUnit_iff_constantCoeff.2 ((isUnit_O _).2 (by simpa using γ1))), by simp [mul_pow]⟩
  obtain ⟨π, rfl⟩ := (mem_iff (f := π)).1 (by
    rw [← sub_add_cancel π (X ^ p ^ 2)]
    exact add_mem (show π - X ^ p ^ 2 ∈ IntegralSeries₂ K from fun n => (hπ n).trans lt.le) (pow_mem X_mem (p ^ 2)))
  rw [eu, sb_eq_subst₂ π0, ← map_sub' _ (Subtype.ext π0), ← map_aeval, ← map_aeval, ← map_mul] at e
  obtain ⟨-, Q0, hP, hQ⟩ := L
  rw [if_neg (mt hp.out.even_iff.1 odd)] at hP hQ
  obtain ⟨ρ, hρ, mx⟩ := exists_max_image (insert (p : O K) (.X * P - .X ^ p ^ 2 : Polynomial (O K)).coeffs) (‖·.1‖) (by simp)
  have ρ1 : ‖ρ.1‖ < 1 := by
    obtain rfl | h := mem_insert.1 hρ
    · exact lt
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 h
    rw [← residue_O, ← Polynomial.coeff_map, Polynomial.map_sub, r]; simp
  have := descent_alg (B := W.comap (O K).subtype) (ρ := ρ) (π := π) (hp.out.odd_of_ne_two odd).pow (mt (isUnit_O ρ).1 ρ1.ne)
    (dvd_O.2 (mx _ (by simp))) (fun a h k => ?_) (fun a h => ?_) hu (mem_In.2 (mem_In.1 πW :)) (Subtype.ext π0)
    (C_dvd.2 fun n => dvd_O.2 (le_trans ?_ (mx p (by simp)))) (by simp) hP (Q.coeff_zero_eq_eval_zero.trans Q0) hQ
    (fun i => ?_) (map_injective (O K).subtype Subtype.val_injective e)
  · rw [eu, map_mul, map_pow, map_X]
    refine mul_mem (pow_mem SeriesWithCoeffIn.X 2) (mem_In.2 fun i => (Metric.mem_of_closed' cl).2 fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ρ1
    obtain ⟨w, hw, d⟩ := this n i
    exact ⟨w, hw, lt_of_le_of_lt (by simpa [dist_eq_norm] using dvd_O.1 ((pow_dvd_pow ρ n.le_succ).trans d)) hn⟩
  · obtain ⟨w, e⟩ := k.exists_left_inv
    exact ⟨w, show w.1 ∈ W from eq_inv_of_mul_eq_one_left (congrArg Subtype.val e) ▸ inv a h ((isUnit_O a).1 k), e⟩
  · obtain ⟨w, hw, l⟩ := exists_teich lt a.2
    have l : ‖a.1 - w‖ ≤ ‖ρ.1‖ := l.trans (dvd_O.1 h)
    exact ⟨⟨w, show ‖w‖ ≤ 1 by simpa using sub_le a.2 (l.trans ρ1.le)⟩, teich w hw, dvd_O.2 l⟩
  · rw [← map_X (O K).subtype, ← map_pow, ← map_sub] at hπ; exact hπ n
  · by_cases h : (.X * P - .X ^ p ^ 2 : Polynomial (O K)).coeff i = 0
    exacts [h ▸ dvd_zero _, dvd_O.2 (mx _ (mem_insert_of_mem (Polynomial.coeff_mem_coeffs h)))]

end ArtinSoluble.L.Op.EllipticFunctions.Ser
