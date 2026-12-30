import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.PolynomialPrimes

open Filter Topology Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K

theorem loc_hom {P F : Type} [CommRing P] [CommRing F] (ψ : P →+* F) (φ : P →+* ℂ) (d : P) (hd : φ d ≠ 0)
    (h : ∀ B, ψ B = 0 → φ B = 0) (S : Subring F) (hS : ∀ f ∈ S, ∃ (m : ℕ) (B : P), ψ d ^ m * f = ψ B) :
    ∃ χ : S →+* ℂ, ∀ (f : S) B, f.1 = ψ B → χ f = φ B := by
  choose m B e using hS
  have key : ∀ (f : S) (k : ℕ) D, ψ d ^ k * f = ψ D → φ (B f f.2) / φ d ^ m f f.2 = φ D / φ d ^ k := fun f k D hD => by
    have := h (B f f.2 * d ^ k - D * d ^ m f f.2) (by
      simp only [map_sub, map_mul, map_pow, ← hD, ← e]; ring)
    rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd)]
    simpa [sub_eq_zero] using this
  refine ⟨⟨⟨⟨fun f => φ (B f f.2) / φ d ^ m f f.2, ?_⟩, fun f g => ?_⟩, ?_, fun f g => ?_⟩, fun f D hD => ?_⟩
  · simpa using key 1 0 1 (by simp)
  · refine (key _ (m f f.2 + m g g.2) (B f f.2 * B g g.2) (by rw [map_mul, ← e, ← e, Subring.coe_mul]; ring)).trans ?_
    rw [map_mul, pow_add, mul_div_mul_comm]
  · exact (key 0 0 0 (by simp)).trans (by simp)
  · refine (key _ (m f f.2 + m g g.2) (B f f.2 * d ^ m g g.2 + d ^ m f f.2 * B g g.2) (by
      simp only [map_add, map_mul, map_pow, ← e, Subring.coe_add]; ring)).trans ?_
    simp only [map_add, map_mul, map_pow, pow_add]
    rw [div_add_div _ _ (pow_ne_zero _ hd) (pow_ne_zero _ hd)]
  · exact (key f 0 D (by simpa using hD)).trans (by simp)

variable {K₀ K : IntermediateField ℚ ℂ} {n g b : ℕ} {Φ : Raw K₀ n g}

theorem localisedIntegers_le_toSubring : IntegersAwayFrom₂ K b ≤ K.toSubring := Subring.closure_le.2 (by
  rintro x (rfl | h)
  · exact K.inv_mem (natCast_mem K b)
  · exact h.1)
def ringHomToField (K : IntermediateField ℚ ℂ) (b : ℕ) : IntegersAwayFrom₂ K b →+* K := (IntegersAwayFrom₂ K b).subtype.codRestrict K fun x => localisedIntegers_le_toSubring x.2
theorem aeval_map_ringHomToField (x : Fin n → ℂ) (P : MP (Fin n) (IntegersAwayFrom₂ K b)) :
    MvPolynomial.aeval x (MvPolynomial.map (ringHomToField K b) P) = MvPolynomial.aeval x P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl

abbrev ev {R : Type} [CommRing R] [Algebra R ℂ] (x : Fin n → ℂ) (t : ℂ) : (MP (Fin n) R)[X] →+* ℂ :=
  eval₂RingHom (MvPolynomial.aeval x).toRingHom t
def psi (Φ : Raw K₀ n g) : (MP (Fin n) K₀)[X] →+* BaseFunction Φ := Pi.ringHom fun τ => ev (Φ.y τ) (Φ.a τ)
theorem psi_apply (B) (τ : Φ.T) : psi Φ B τ = ev (Φ.y τ) (Φ.a τ) B := rfl
def dK (Φ : Raw K₀ n g) : MP (Fin n) K₀ := MvPolynomial.map (ringHomToField K₀ Φ.b) Φ.d
theorem ev_C {R : Type} [CommRing R] [Algebra R ℂ] (x : Fin n → ℂ) (t) (P : MP (Fin n) R) :
    ev x t (C P) = MvPolynomial.aeval x P := eval₂_C _ _
theorem ev_d (x t) : ev x t (C (dK Φ)) = MvPolynomial.aeval x Φ.d := (ev_C _ _ _).trans (aeval_map_ringHomToField _ _)
theorem eval_map_ringHomToField (x : Fin n → ℂ) (t) (B : (MP (Fin n) (IntegersAwayFrom₂ K b))[X]) :
    ev x t (B.map (MvPolynomial.map (ringHomToField K b))) = ev x t B := by
  refine (eval₂_map _ _ _).trans ?_
  congr 1
  exact RingHom.ext (aeval_map_ringHomToField x)

theorem analyticOnNhd_eval_sheet (h : Pre Φ) (B : (MP (Fin n) K₀)[X]) : AnalyticOnNhd ℂ (fun τ => ev (Φ.y τ) (Φ.a τ) B) Φ.T := by
  induction B using Polynomial.induction_on' with
  | add p q a b => simp only [map_add]; exact a.add b
  | monomial k c =>
    simp only [coe_eval₂RingHom, eval₂_monomial]
    exact (analyticOnNhd_mvPolynomial_aeval h.chart.1 c).mul (h.an.1.pow k)

theorem sec_tend (h : Pre Φ) {z} (hz : z ∈ Φ.T) : Tendsto (fun x => Φ.sec z (x - Φ.y z)) (𝓝 (Φ.y z)) (𝓝 z) ∧
    ∀ᶠ x in 𝓝 (Φ.y z), Φ.sec z (x - Φ.y z) ∈ Φ.T ∧ Φ.y (Φ.sec z (x - Φ.y z)) = x := by
  obtain ⟨a, b, c⟩ := h.chart.2 z hz
  have t : Tendsto (fun x => x - Φ.y z) (𝓝 (Φ.y z)) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
  have u := a.continuousAt.tendsto.comp t
  rw [b] at u
  refine ⟨u, (u.eventually_mem (h.dom.1.mem_nhds hz)).and ?_⟩
  filter_upwards [t.eventually c] with x hx
  rw [hx]; abel

theorem y_free (h : Pre Φ) {R : Type} [CommRing R] [Algebra R ℂ] [FaithfulSMul R ℂ] {P : MP (Fin n) R} (hP : P ≠ 0) :
    ∃ τ ∈ Φ.T, MvPolynomial.aeval (Φ.y τ) P ≠ 0 := by
  by_contra e
  obtain ⟨z, hz⟩ := h.dom.2.1.nonempty
  refine hP (poly_zero (x₀ := Φ.y z) ?_)
  filter_upwards [(sec_tend h hz).2] with x hx
  exact by_contra fun k => e ⟨_, hx.1, by rwa [hx.2]⟩

theorem ker_psi (h : Pre Φ) : ∃ A : (MP (Fin n) K₀)[X], A.Monic ∧ Prime A ∧ ∀ B, psi Φ B = 0 ↔ A ∣ B := by
  obtain ⟨z, hz⟩ := h.dom.2.1.nonempty
  haveI : Nonempty Φ.T := ⟨⟨z, hz⟩⟩
  haveI : (RingHom.ker (psi Φ)).IsPrime := ⟨RingHom.ker_ne_top _, fun {a b} e => or_iff_not_imp_left.2 fun k => by
    obtain ⟨τ, hτ⟩ := Function.ne_iff.1 (mt RingHom.mem_ker.2 k)
    refine RingHom.mem_ker.2 (funext fun σ => cancel h.dom.1 h.dom.2.1.isPreconnected (analyticOnNhd_eval_sheet h a) (analyticOnNhd_eval_sheet h b) ⟨τ, τ.2, hτ⟩
      (fun z hz => ?_) σ σ.2)
    exact (map_mul _ _ _).symm.trans (congrFun (RingHom.mem_ker.1 e) ⟨z, hz⟩)⟩
  obtain ⟨A, -, -, m, -, e⟩ := h.etale
  refine exists_monic_prime_generator (RingHom.ker (psi Φ)) (m.map (MvPolynomial.map (ringHomToField K₀ Φ.b)))
    (RingHom.mem_ker.2 (funext fun τ => (eval_map_ringHomToField _ _ _).trans (e τ τ.2))) fun r hr => by_contra fun k => ?_
  obtain ⟨τ, hτ, k⟩ := y_free h k
  exact k ((ev_C _ _ _).symm.trans (congrFun (RingHom.mem_ker.1 hr) ⟨τ, hτ⟩))

theorem psi_c (c : K₀) : psi Φ (C (MvPolynomial.C c)) = fun _ => (c : ℂ) := funext fun τ => by
  rw [psi_apply, ev_C, MvPolynomial.aeval_C]; rfl
theorem psi_y (i) : psi Φ (C (MvPolynomial.X i)) = yy Φ i := funext fun τ => by
  rw [psi_apply, ev_C, MvPolynomial.aeval_X]; rfl
theorem psi_a : psi Φ X = fun τ : Φ.T => Φ.a τ := funext fun _ => eval₂_X _ _

theorem clear (h : Pre Φ) : ∀ f ∈ RegK Φ K₀, ∃ (m : ℕ) (B : _), psi Φ (C (dK Φ)) ^ m * f = psi Φ B := by
  have z : ∀ B, ∃ (m : ℕ) (D : _), psi Φ (C (dK Φ)) ^ m * psi Φ B = psi Φ D := fun B => ⟨0, B, by simp⟩
  intro f hf
  induction hf using Subring.closure_induction with
  | mem f hf =>
    rcases hf with hf | rfl | rfl | rfl
    · obtain ⟨B, rfl⟩ : f ∈ (psi Φ).range := Subring.closure_le.2 (by
        rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
        exacts [⟨_, psi_c ⟨c, localisedIntegers_le_toSubring hc⟩⟩, ⟨_, psi_y i⟩]) hf
      exact z B
    · exact psi_a (Φ := Φ) ▸ z X
    · refine ⟨1, C (MvPolynomial.C ((Φ.b : K₀) ^ cc Φ)⁻¹), funext fun τ => ?_⟩
      have := (h.dom.2.2 τ τ.2).1
      rw [psi_c, pow_one, Pi.mul_apply, psi_apply, ev_d, Pi.inv_apply, bd]
      push_cast; field_simp
    · have := z (C (MvPolynomial.C (Φ.b : K₀)⁻¹))
      rw [psi_c] at this
      exact_mod_cast this
  | zero => simpa using z 0
  | one => simpa using z 1
  | add f g _ _ a b =>
    obtain ⟨m, B, a⟩ := a
    obtain ⟨k, D, b⟩ := b
    exact ⟨m + k, B * C (dK Φ) ^ k + C (dK Φ) ^ m * D, by simp only [map_add, map_mul, map_pow, ← a, ← b]; ring⟩
  | neg f _ a =>
    obtain ⟨m, B, a⟩ := a
    exact ⟨m, -B, by rw [map_neg, ← a]; ring⟩
  | mul f g _ _ a b =>
    obtain ⟨m, B, a⟩ := a
    obtain ⟨k, D, b⟩ := b
    exact ⟨m + k, B * D, by rw [map_mul, ← a, ← b]; ring⟩

theorem y_mem (i) : yy Φ i ∈ RegK Φ K := Subring.subset_closure (.inl (Subring.subset_closure (.inr ⟨i, rfl⟩)))
theorem a_mem : (fun τ : Φ.T => Φ.a τ) ∈ RegK Φ K := Subring.subset_closure (.inr (.inl rfl))

theorem roots {Z c} (s : Std Φ Z c) (h : Pre Φ) {A} (hA : ∀ B, psi Φ B = 0 ↔ A ∣ B) {x} (hx : MvPolynomial.aeval x Φ.d ≠ 0) :
    (A.map (MvPolynomial.aeval x).toRingHom).Separable ∧ ∀ t, ev x t A = 0 ↔ ∃ τ ∈ Φ.T, Φ.y τ = x ∧ Φ.a τ = t := by
  refine ⟨?_, fun t => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨M, u, w, -, b, e⟩ := h.etale
    have d := map_dvd (MvPolynomial.aeval x).toRingHom ((hA _).1 (funext fun τ => (eval_map_ringHomToField _ _ M).trans (e τ τ.2)))
    rw [Polynomial.map_map, show RingHom.comp _ _ = (MvPolynomial.aeval x).toRingHom from RingHom.ext (aeval_map_ringHomToField x)] at d
    refine Separable.of_dvd ⟨C (MvPolynomial.aeval x Φ.d)⁻¹ * u.map (MvPolynomial.aeval x).toRingHom,
      C (MvPolynomial.aeval x Φ.d)⁻¹ * w.map (MvPolynomial.aeval x).toRingHom, ?_⟩ d
    rw [mul_assoc, mul_assoc, ← mul_add, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add,
      b, map_C, ← C_mul]
    exact congrArg C (inv_mul_cancel₀ hx)
  · obtain ⟨χ, hχ⟩ := loc_hom (psi Φ) (ev x t) (C (dK Φ)) (by rwa [ev_d]) (fun B hB => by
      obtain ⟨D, rfl⟩ := (hA B).1 hB
      rw [map_mul, e, zero_mul]) _ (clear h)
    obtain ⟨τ, hτ⟩ := s.full χ fun f a ha e => by
      rw [hχ f _ (e.trans (psi_c ⟨a, ha⟩).symm), ev_C, MvPolynomial.aeval_C]; rfl
    refine ⟨τ, τ.2, funext fun i => ?_, ?_⟩
    · refine (hτ ⟨_, y_mem i⟩).symm.trans ?_
      rw [hχ _ _ (psi_y i).symm, ev_C, MvPolynomial.aeval_X]
    · exact (hτ ⟨_, a_mem⟩).symm.trans ((hχ _ _ psi_a.symm).trans (eval₂_X _ _))
  · rintro ⟨τ, hτ, rfl, rfl⟩
    exact congrFun ((hA A).2 dvd_rfl) ⟨τ, hτ⟩

theorem card_roots {R : Type} [CommRing R] {A : R[X]} (m : A.Monic) (φ : R →+* ℂ) (s : (A.map φ).Separable) :
    ((A.map φ).roots.toFinset.card : WithBot ℕ) = A.degree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots s), IsAlgClosed.card_roots_eq_natDegree,
    ← degree_eq_natDegree (m.map φ).ne_zero, m.degree_map]

theorem red (B : (MP (Fin n) K₀)[X]) {A} (m : A.Monic) (hA : psi Φ A = 0) : ∃ D, D.degree < A.degree ∧ psi Φ D = psi Φ B := by
  refine ⟨B %ₘ A, degree_modByMonic_lt B m, ?_⟩
  conv_rhs => rw [← modByMonic_add_div B A, map_add, map_mul, hA, zero_mul, add_zero]

theorem map_ev (x : Fin n → ℂ) : (MvPolynomial.eval x).comp (MvPolynomial.map (algebraMap K₀ ℂ))
    = (MvPolynomial.aeval x).toRingHom := RingHom.ext fun P => MvPolynomial.eval_map _ _ P

end MumfordTateTateForms.LG.LevelRing.K

namespace MumfordTateTateForms.LG.LevelRing
open K

theorem minimalPolynomialRootsAreSheets_of (hB : BrgRow) : MinimalPolynomialRootsAreSheets := by
  intro K₀ n g Φ Z c s h
  obtain ⟨A, m, -, hA⟩ := ker_psi h
  have a0 : ∀ τ ∈ Φ.T, eval₂RingHom (MvPolynomial.eval (Φ.y τ)) (Φ.a τ) (A.map (MvPolynomial.map (algebraMap K₀ ℂ))) = 0 :=
    fun τ hτ => by
      rw [coe_eval₂RingHom, eval₂_map, map_ev]
      exact congrFun ((hA A).2 dvd_rfl) ⟨τ, hτ⟩
  refine ⟨A, m, fun B => ⟨fun e => ?_, ?_⟩, fun x hx => roots s h hA hx, fun f hf => ?_⟩
  · have m' := m.map (MvPolynomial.map (algebraMap K₀ ℂ))
    refine (modByMonic_eq_zero_iff_dvd m').1 (Polynomial.ext fun k => ?_)
    obtain ⟨z, hz⟩ := h.dom.2.1.nonempty
    refine poly_zero (x₀ := Φ.y z) ?_
    filter_upwards [(sec_tend h hz).2] with x hx
    obtain ⟨r1, r2⟩ := roots s h hA (x := x) (hx.2 ▸ (h.dom.2.2 _ hx.1).1)
    have := eq_zero_of_degree_lt_of_eval_finset_eq_zero (A.map (MvPolynomial.aeval x).toRingHom).roots.toFinset
      (f := (B %ₘ A.map (MvPolynomial.map (algebraMap K₀ ℂ))).map (MvPolynomial.eval x))
      (by rw [card_roots m _ r1, ← m.degree_map (MvPolynomial.map (algebraMap K₀ ℂ))]
          exact degree_map_le.trans_lt (degree_modByMonic_lt _ m')) fun t ht => by
        obtain ⟨τ, hτ, rfl, rfl⟩ := (r2 t).1 ((eval_map _ _).symm.trans (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ht)))
        have := e τ hτ
        rw [← modByMonic_add_div B (A.map (MvPolynomial.map (algebraMap K₀ ℂ))), ← coe_eval₂RingHom, map_add, map_mul,
          a0 τ hτ, zero_mul, add_zero] at this
        exact (eval_map _ _).trans this
    have := congrArg (coeff · k) this
    simpa using this
  · rintro ⟨D, rfl⟩ τ hτ
    rw [← coe_eval₂RingHom, map_mul, a0 τ hτ, zero_mul]
  · obtain ⟨k, B, e⟩ := clear h _ ((hB K₀ n g Φ h.b_ne fun τ => f τ).2 ⟨f, hf, fun _ => rfl⟩)
    obtain ⟨D, d, e'⟩ := red B m ((hA A).2 dvd_rfl)
    refine ⟨k, D, d, fun τ hτ => ?_⟩
    have := congrFun (e.trans e'.symm) ⟨τ, hτ⟩
    rwa [Pi.mul_apply, Pi.pow_apply, psi_apply, ev_d] at this

end MumfordTateTateForms.LG.LevelRing
