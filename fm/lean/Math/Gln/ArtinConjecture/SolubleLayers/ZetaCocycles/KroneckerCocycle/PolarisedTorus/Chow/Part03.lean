import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.Chow.Part02
import Gln.ForMathlib.Compatibility.ShortNames
section
open Filter Topology Set Polynomial
namespace ArtinSoluble.ThetaChow
open UnitarySimilitudeShimura.ExtensionOfPoints
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ}
  {m : ℕ} {s : Fin (g + 1) → (Fin g → ℂ) → ℂ}

variable (Λ E) in
def Sieg : Prop := ∃ C : ℕ, ∀ m n (θ : Fin n → (Fin g → ℂ) → ℂ), (∀ i, IsTheta Λ E m (θ i)) →
  LinearIndependent ℂ θ → n ≤ C * (m + 1) ^ g

theorem Sys.alg (h : Sys Λ E m s) (hS : Sieg Λ E) {w : ℕ} {F} (hF : F ∈ Th Λ E (w * m)) :
    ∃ Q : (MvPolynomial (Fin (g + 1)) ℂ)[X], Q ≠ 0 ∧
      ∀ y, (Q.map (MvPolynomial.eval (AffineConeMap s y))).eval (F y.2 * y.1 ^ w) = 0 := by
  classical
  obtain ⟨C, hC⟩ := hS
  let r := C * ((g + w) * m + 1) ^ g
  let N := (g + w) * r
  let ι := (Fin g → Fin (r + 1)) × Fin (r + 1)
  let d : ι → Fin (g + 1) → ℕ := fun p => Fin.cons (N - (∑ j, (p.1 j : ℕ) + p.2 * w)) fun j => p.1 j
  have hd : ∀ p, ∑ i, d p i + p.2 * w = N := fun p => by
    have h1 : ∑ j, (p.1 j : ℕ) ≤ g * r := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (p.1 j : ℕ)) r
        fun j _ => Nat.le_of_lt_succ (p.1 j).2
    have h2 : p.2 * w ≤ r * w := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ p.2.2)
    have h3 : ∑ j, (p.1 j : ℕ) + p.2 * w ≤ N := by simp only [N]; nlinarith
    simp only [d, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    omega
  let u : ι → (Fin g → ℂ) → ℂ := fun p => (∏ i, s i ^ d p i) * F ^ (p.2 : ℕ)
  have hu : ∀ p, u p ∈ Th Λ E (N * m) := fun p => by
    have := Th.mul (Th.prod Finset.univ _ _ fun i _ => Th.pow (h.th i) (d p i)) (Th.pow hF p.2)
    rwa [← Finset.sum_mul, ← mul_assoc, ← add_mul, hd p] at this
  have hli : ¬ LinearIndependent ℂ u := fun hl => by
    have h1 := hC _ _ _ (fun i => hu ((Fintype.equivFin ι).symm i))
      (hl.comp _ (Fintype.equivFin ι).symm.injective)
    have h2 : Fintype.card ι = (r + 1) ^ g * (r + 1) := by simp [ι]
    have h3 : N * m + 1 ≤ ((g + w) * m + 1) * (r + 1) := by
      simp only [N]; nlinarith [Nat.zero_le ((g + w) * m), Nat.zero_le r]
    have h4 : C * (N * m + 1) ^ g ≤ r * (r + 1) ^ g := by
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 g)).trans (le_of_eq ?_)
      rw [mul_pow, ← mul_assoc]
    have h5 : 0 < (r + 1) ^ g := by positivity
    rw [h2] at h1
    nlinarith
  obtain ⟨l, hl, p₀, hp₀⟩ := Fintype.not_linearIndependent_iff.1 hli
  refine ⟨∑ p : ι, monomial p.2 (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (d p)) (l p)),
    fun h0 => hp₀ ?_, fun y => ?_⟩
  · have := congrArg (fun Q : (MvPolynomial (Fin (g + 1)) ℂ)[X] =>
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (d p₀)) (Q.coeff p₀.2)) h0
    simp only [finsetSum_coeff, MvPolynomial.coeff_sum, coeff_zero, MvPolynomial.coeff_zero] at this
    rw [Finset.sum_eq_single p₀ (fun p _ hp => ?_) (by simp)] at this
    · simpa using this
    · rw [coeff_monomial]
      split_ifs with h1
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro h2
        have h3 := Finsupp.equivFunOnFinite.symm.injective h2
        exact hp (Prod.ext (funext fun j => Fin.ext (congrFun h3 j.succ)) (Fin.ext h1))
      · simp
  · have := congrFun hl y.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Polynomial.map_sum, eval_finsetSum, ← mul_zero (y.1 ^ N), ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.map_monomial, eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
      ← hd p]
    simp only [u, AffineConeMap, Finsupp.equivFunOnFinite_symm_apply_apply, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
    ring

theorem diff_ev {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {k : ℕ} {Φ : Y → Fin k → ℂ}
    {F : Y → ℂ} (hΦ : Differentiable ℂ Φ) (hF : Differentiable ℂ F) (Q : (MvPolynomial (Fin k) ℂ)[X]) :
    Differentiable ℂ fun y => (Q.map (MvPolynomial.eval (Φ y))).eval (F y) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add]; exact hp.add hq
  | monomial n a => 
    simp only [Polynomial.map_monomial, eval_monomial]; exact ((diff_eval a).comp hΦ).mul (hF.pow n)

theorem Sys.fib (h : Sys Λ E m s) (hS : Sieg Λ E) {v}
    (hi : Function.Injective (fderiv ℂ (AffineConeMap s) (1, v))) :
    ∃ (c : MvPolynomial (Fin (g + 1)) ℂ) (n : ℕ) (τ : (Fin (g + 1) → ℂ) → Fin n → ℂ × (Fin g → ℂ)),
      Fib (rel Λ s) (AffineConeMap s) c τ ∧ ∃ y, MvPolynomial.eval (AffineConeMap s y) c ≠ 0 ∧ y.1 ≠ 0 := by
  obtain ⟨Q, hQ, h1⟩ := h.alg hS h.det_wronskianMatrix_mem_thetaSpace
  obtain ⟨Q', h2, h3⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 0
  have hJ := (h.good h.det_wronskianMatrix_mem_thetaSpace).diff
  have hv : (FirstJetMatrix s ((1 : ℂ), v).2).det * ((1 : ℂ), v).1 ^ (g + 1) ≠ 0 := by simpa using h.det_wronskianMatrix_ne_zero hi
  have h4 := ident hJ (diff_ev h.diff hJ Q') hv fun y hy => by
    have := h1 y
    rw [h2, Polynomial.map_mul, eval_mul] at this
    refine (mul_eq_zero.1 this).resolve_left ?_
    simp only [map_zero, sub_zero, Polynomial.map_pow, map_X, eval_pow, eval_X]
    exact pow_ne_zero _ hy
  have hc : Q'.coeff 0 ≠ 0 := by simpa [X_dvd_iff] using h3
  have h5 : ∀ y, MvPolynomial.eval (AffineConeMap s y) (Q'.coeff 0) ≠ 0 →
      (FirstJetMatrix s y.2).det * y.1 ^ (g + 1) ≠ 0 := fun y hy h0 => by
    have := h4 y
    rw [h0, ← coeff_zero_eq_eval_zero, coeff_map] at this
    exact hy this
  obtain ⟨n, τ, h6, h7⟩ := (h.cov {a | MvPolynomial.eval a (Q'.coeff 0) ≠ 0}
    fun y hy => h.etale (h5 y hy)).glob (conn_ne _)
    (isOpen_ne_fun (diff_eval _).continuous continuous_const)
  refine ⟨_, n, τ, ⟨hc, h6, h7⟩, ?_⟩
  obtain ⟨e, he⟩ := h.etale hv
  have : range (AffineConeMap s) ∈ 𝓝 (AffineConeMap s (1, v)) := by rw [← he.map_nhds_eq_of_equiv]; exact range_mem_map
  obtain ⟨_, hb, y, rfl⟩ := (dense_ne _ hc).inter_nhds_nonempty this
  exact ⟨y, hb, fun h0 => h5 y hb (by simp [h0])⟩
end ArtinSoluble.ThetaChow
end

section
open Filter Topology Set Polynomial
namespace ArtinSoluble.ThetaChow
open UnitarySimilitudeShimura.ExtensionOfPoints

theorem fg_of_delta {A P : Type} [CommRing A] [IsNoetherianRing A] [CommRing P] [Algebra A P]
    (B : Submodule A P) (δ b : P) (n : ℕ)
    (h1 : ∀ p ∈ B, ∃ Q : A[X], Q.natDegree ≤ n ∧ δ * p = aeval b Q) (h2 : ∀ p ∈ B, δ * p = 0 → p = 0) :
    B.FG := by
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.mulLeft A δ) ?_ ?_
  · refine Submodule.FG.of_le (Submodule.fg_span (finite_range fun i : Fin (n + 1) => b ^ (i : ℕ))) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Q, hQ, h⟩ := h1 p hp
    rw [LinearMap.mulLeft_apply, h, aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩)
  · have : B ⊓ LinearMap.ker (LinearMap.mulLeft A δ) = ⊥ :=
      eq_bot_iff.2 fun p hp => h2 p hp.1 hp.2
    rw [this]; exact Submodule.fg_bot

variable {g k : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ}
  {m : ℕ} {s : Fin k → (Fin g → ℂ) → ℂ}

noncomputable def phi (s : Fin k → (Fin g → ℂ) → ℂ) :
    MvPolynomial (Fin k) ℂ →ₐ[ℂ] ((Fin g → ℂ) → ℂ)[X] := MvPolynomial.aeval fun i => monomial 1 (s i)

theorem ev_phi (y : ℂ × (Fin g → ℂ)) (a) : ev y (phi s a) = MvPolynomial.eval (AffineConeMap s y) a := by
  induction a using MvPolynomial.induction_on with
  | C a => simp [phi, ev]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]; simp [phi, ev_monomial, AffineConeMap, mul_comm]

theorem Sys.phi_mem (h : Sys Λ E m s) (a) : phi s a ∈ GradedThetaRing Λ E m := by
  induction a using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.algHom_C]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [phi, MvPolynomial.aeval_X]
    exact mono_mem (by simpa using h.th j)

theorem ev_eval₂ (y : ℂ × (Fin g → ℂ)) (b) (Q : (MvPolynomial (Fin k) ℂ)[X]) :
    ev y (Q.eval₂ (phi s).toRingHom b) = (Q.map (MvPolynomial.eval (AffineConeMap s y))).eval (ev y b) := by
  rw [hom_eval₂, eval_map]
  congr 1
  exact RingHom.ext (ev_phi y)

theorem Sys.eval₂_mem (h : Sys Λ E m s) {b} (hb : b ∈ GradedThetaRing Λ E m) (Q : (MvPolynomial (Fin k) ℂ)[X]) :
    Q.eval₂ (phi s).toRingHom b ∈ GradedThetaRing Λ E m := by
  rw [eval₂_eq_sum]
  exact sum_mem fun i _ => mul_mem (h.phi_mem _) (pow_mem hb _)

variable (Λ E) in
def Sep : Prop := ∀ v w, v - w ∉ Λ → ∃ m₀, ∀ m ≥ m₀, ∃ θ, IsTheta Λ E m θ ∧ θ v ≠ 0 ∧ θ w = 0

theorem Sys.delta (h : Sys Λ E m s) (hm : 0 < m) (hs : Sep Λ E) {c n}
    {τ : (Fin k → ℂ) → Fin n → ℂ × (Fin g → ℂ)} (hf : Fib (rel Λ s) (AffineConeMap s) c τ) {y₀}
    (h0 : MvPolynomial.eval (AffineConeMap s y₀) c ≠ 0) (ht : y₀.1 ≠ 0) :
    ∃ δ b, (∀ p ∈ GradedThetaRing Λ E m, ∃ Q : (MvPolynomial (Fin k) ℂ)[X], Q.natDegree ≤ n ∧
      δ * p = Q.eval₂ (phi s).toRingHom b) ∧ ∀ p ∈ GradedThetaRing Λ E m, δ * p = 0 → p = 0 := by
  have R := hf.reps _ h0
  obtain ⟨i₀, hi₀⟩ := R.surj y₀ rfl
  have ht' : (τ (AffineConeMap s y₀) i₀).1 ≠ 0 := fun hh => ht (by rw [h.fst hi₀, hh, zero_mul])
  have hb : ∀ j, j ≠ i₀ → ∃ b ∈ GradedThetaRing Λ E m, ev (τ (AffineConeMap s y₀) i₀) b ≠ 0 ∧ ev (τ (AffineConeMap s y₀) j) b = 0 := by
    intro j hj
    obtain ⟨m₀, hm₀⟩ := hs (τ (AffineConeMap s y₀) i₀).2 (τ (AffineConeMap s y₀) j).2 fun hh =>
      hj (R.inj _ _ ⟨hh, (R.fib j).trans (R.fib i₀).symm⟩)
    obtain ⟨θ, h1, h2, h3⟩ := hm₀ (m₀ * m) (Nat.le_mul_of_pos_right _ hm)
    exact ⟨monomial m₀ θ, mono_mem h1, by simp [ev_monomial, h2, ht'], by simp [ev_monomial, h3]⟩
  choose! β b1 b2 b3 using hb
  let b := ∏ j ∈ Finset.univ.erase i₀, β j
  have hb : b ∈ GradedThetaRing Λ E m := prod_mem fun j hj => b1 j (Finset.ne_of_mem_erase hj)
  have gb := h.good_ev hb
  obtain ⟨Q₁, -, hQ₁⟩ := hf.interp (h.good_ev (one_mem _)) gb
  have hδ := h.eval₂_mem hb Q₁
  refine ⟨Q₁.eval₂ (phi s).toRingHom b, b, fun p hp => ?_, fun p hp hp0 => ?_⟩
  · obtain ⟨Q, hn, hQ⟩ := hf.interp (h.good_ev hp) gb
    refine ⟨Q, hn, sub_eq_zero.1 (ev_inj ?_)⟩
    refine ident ((diff_eval c).comp h.diff)
      (h.good_ev (sub_mem (mul_mem hδ hp) (h.eval₂_mem hb Q))).diff h0 fun y hy => ?_
    obtain ⟨i, hi⟩ := (hf.reps _ hy).surj y rfl
    rw [map_sub, map_mul, ev_eval₂, ev_eval₂, gb.inv _ _ hi, (h.good_ev hp).inv _ _ hi, hQ _ hy, hQ₁ _ hy,
      map_one]
    ring
  · refine ev_inj (ident (h.good_ev hδ).diff (h.good_ev hp).diff (p := τ (AffineConeMap s y₀) i₀) ?_ fun y hy => ?_)
    · rw [ev_eval₂, R.fib, hQ₁ _ h0, map_one, one_mul]
      refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have : ev (τ (AffineConeMap s y₀) j) b = 0 := by
        rw [map_prod]; exact Finset.prod_eq_zero hj (b3 j (Finset.ne_of_mem_erase hj))
      rw [this, sub_zero, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun j hj => b2 j (Finset.ne_of_mem_erase hj)
    · have := congrArg (ev y) hp0
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hy

theorem Sys.gen (h : Sys Λ E m s) {n : ℕ} {δ b}
    (h1 : ∀ p ∈ GradedThetaRing Λ E m, ∃ Q : (MvPolynomial (Fin k) ℂ)[X], Q.natDegree ≤ n ∧
      δ * p = Q.eval₂ (phi s).toRingHom b) (h2 : ∀ p ∈ GradedThetaRing Λ E m, δ * p = 0 → p = 0) :
    ∃ d, ∀ e ≥ d, Th Λ E ((e + 1) * m) ≤ Th Λ E m * Th Λ E (e * m) := by
  let := (phi s).toRingHom.toAlgebra
  let B : Submodule (MvPolynomial (Fin k) ℂ) ((Fin g → ℂ) → ℂ)[X] :=
    { carrier := GradedThetaRing Λ E m, add_mem' := add_mem, zero_mem' := zero_mem _
      smul_mem' := fun a p hp => mul_mem (h.phi_mem a) hp }
  obtain ⟨G, hG⟩ := fg_of_delta B δ b n h1 h2
  refine ⟨G.sup natDegree, fun e he f hf => ?_⟩
  have key : ∀ p ∈ Submodule.span (MvPolynomial (Fin k) ℂ) (G : Set ((Fin g → ℂ) → ℂ)[X]),
      p.coeff (e + 1) ∈ Th Λ E m * Th Λ E (e * m) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ((Finset.le_sup hp).trans he))]
      exact zero_mem _
    | zero => simp
    | add p q _ _ hp hq => rw [coeff_add]; exact add_mem hp hq
    | smul a p hp ih =>
      rw [hG] at hp
      change (phi s a * p).coeff _ ∈ _
      induction a using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.algHom_C, ← Algebra.smul_def, coeff_smul]; exact Submodule.smul_mem _ _ ih
      | add a a' ha ha' => (simp only [map_add, add_mul, coeff_add]; try rfl); exact add_mem ha ha'
      | mul_X a j _ =>
        have : phi s (MvPolynomial.X j) = C (s j) * X := by simp [phi, C_mul_X_eq_monomial]
        rw [map_mul, this, show phi s a * (C (s j) * X) * p = C (s j) * (X * (phi s a * p)) by ring,
          coeff_C_mul, coeff_X_mul]
        exact Submodule.mul_mem_mul (h.th j) (mul_mem (h.phi_mem a) hp e)
  simpa using key (monomial (e + 1) f) (by rw [hG]; exact mono_mem hf)
end ArtinSoluble.ThetaChow
end
