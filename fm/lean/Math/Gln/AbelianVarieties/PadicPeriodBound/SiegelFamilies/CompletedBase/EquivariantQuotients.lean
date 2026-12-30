import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.Sheets
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Filter Topology Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {f h : Fn n}

theorem poly_count [FiniteDimensional ℚ K₀] : Countable (MP (Fin n) K₀)[X] := by
  haveI : Countable K₀ := Countable.of_equiv _ (Module.finBasis ℚ K₀).equivFun.toEquiv.symm
  haveI : Countable (MP (Fin n) K₀) := Countable.of_equiv _ (MvPolynomial.basisMonomials (Fin n) K₀).repr.toEquiv.symm
  exact Countable.of_equiv _ (Polynomial.basisMonomials (MP (Fin n) K₀)).repr.toEquiv.symm

def Gen (Φ : Raw K₀ n g) : Set Φ.T := {τ | RingHom.ker (ev (Φ.y τ) (Φ.a τ)) = RingHom.ker (psi Φ)}

theorem gen_dense [FiniteDimensional ℚ K₀] (H : Pre Φ) : Dense (Gen Φ) := by
  haveI := poly_count (K₀ := K₀) (n := n)
  haveI := H.dom.1.locallyCompactSpace
  refine (dense_iInter_of_isOpen (f := fun B : {B // psi Φ B ≠ 0} => {τ : Φ.T | ev (Φ.y τ) (Φ.a τ) B.1 ≠ 0})
    (fun B => open_ne (analyticOnNhd_eval_sheet H B.1)) fun B => ?_).mono fun τ hτ => le_antisymm (fun B hB => ?_) fun B hB => ?_
  · obtain ⟨τ, hτ⟩ := Function.ne_iff.1 B.2
    exact dense_ne H.dom.1 H.dom.2.1.isPreconnected (analyticOnNhd_eval_sheet H B.1) ⟨τ, τ.2, hτ⟩
  · exact by_contra fun k => Set.mem_iInter.1 hτ ⟨B, k⟩ hB
  · exact congrFun (RingHom.mem_ker.1 hB) τ

theorem frac (hF : FieldRow) [FiniteDimensional ℚ K₀] (H : Pre Φ) (af : AnalyticOnNhd ℂ f Φ.T) (ah : AnalyticOnNhd ℂ h Φ.T)
    (hn : ∃ w ∈ Φ.T, h w ≠ 0) (e : ∀ (σ : ℂ ≃ₐ[K₀] ℂ) (τ τ' : Φ.T), (∀ r : RegK Φ K₀, σ (r.1 τ) = r.1 τ' ∧ (r.1 τ = 0 → r = 0)) →
      h τ ≠ 0 → h τ' ≠ 0 → σ (f τ / h τ) = f τ' / h τ') :
    ∃ B D, psi Φ D ≠ 0 ∧ ∀ τ ∈ Φ.T, ev (Φ.y τ) (Φ.a τ) D * f τ = ev (R := K₀) (Φ.y τ) (Φ.a τ) B * h τ := by
  haveI := poly_count (K₀ := K₀) (n := n)
  haveI := H.dom.2.1.nonempty.to_subtype
  have dn := (gen_dense H).inter_of_isOpen_right (dense_ne H.dom.1 H.dom.2.1.isPreconnected ah hn) (open_ne ah)
  obtain ⟨τ, g1, h1⟩ := dn.nonempty
  have e' : ∀ (σ : ℂ ≃+* ℂ) (τ' : Φ.T), (∀ B, σ (psi Φ B τ) = psi Φ B τ') → h τ' ≠ 0 → σ (f τ / h τ) = f τ' / h τ' :=
    fun σ τ' s => e (AlgEquiv.ofRingEquiv (f := σ) fun c => by
      have := s (C (MvPolynomial.C c))
      rw [psi_c] at this
      exact this) τ τ' (fun r => by
      obtain ⟨m, B, k⟩ := clear H _ r.2
      have d : ∀ z : Φ.T, psi Φ (C (dK Φ)) z ^ m ≠ 0 := fun z => pow_ne_zero _ (by
        rw [psi_apply, ev_d]; exact (H.dom.2.2 z z.2).1)
      refine ⟨mul_left_cancel₀ (d τ') ?_, fun r0 => Subtype.ext (funext fun z => mul_left_cancel₀ (d z) ?_)⟩
      · have := s B
        rw [← k, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, s] at this
        exact this
      · have : B ∈ RingHom.ker (psi Φ) := g1 ▸ RingHom.mem_ker.2 (by
          rw [← psi_apply, ← k, Pi.mul_apply, r0, mul_zero])
        exact (congrFun (k.trans (RingHom.mem_ker.1 this)) z).trans (mul_zero _).symm) h1
  obtain ⟨B, D, d, q⟩ : ∃ B D, psi Φ D τ ≠ 0 ∧ psi Φ B τ / psi Φ D τ = f τ / h τ := by
    obtain ⟨y, hy, z, hz, q⟩ := Subfield.mem_closure_iff.1 (hF.2.1 (Subfield.closure (ev (R := K₀) (Φ.y τ) (Φ.a τ)).range) _
      fun σ s => e' σ τ (fun B => s _ (Subfield.subset_closure ⟨B, rfl⟩)) h1)
    rw [Subring.closure_eq] at hy hz
    obtain ⟨B, rfl⟩ := hy
    obtain ⟨D, rfl⟩ := hz
    by_cases k : psi Φ D τ = 0
    · exact ⟨0, 1, by simp, by rw [← q, ← psi_apply D, k]; simp⟩
    · exact ⟨B, D, k, q⟩
  refine ⟨B, D, Function.ne_iff.2 ⟨τ, d⟩, eq_of_dense dn ((analyticOnNhd_eval_sheet H D).mul af) ((analyticOnNhd_eval_sheet H B).mul ah) ?_⟩
  rintro z ⟨g2, h2⟩
  obtain ⟨σ, s⟩ := hF.2.2.1 _ _ _ (g1.trans g2.symm)
  have := e' σ z s h2
  rw [← q, map_div₀, psi_apply, psi_apply, s, s, div_eq_div_iff (by rw [← s]; exact (map_ne_zero σ).2 d) h2] at this
  exact (mul_comm _ _).trans this.symm

theorem step {Z c} (s : Std Φ Z c) (H : Pre Φ) {A} (m : A.Monic) (hA : ∀ B, psi Φ B = 0 ↔ A ∣ B) (ah : AnalyticOnNhd ℂ h Φ.T)
    {w} (hw : w ∈ Φ.T) (hn : ∀ τ ∈ Ovr Φ w, h τ ≠ 0) {π : MP (Fin n) K₀} (hπ : Prime π) (h0 : MvPolynomial.aeval (Φ.y w) π = 0)
    {B : (MP (Fin n) K₀)[X]} (d : B.degree < A.degree)
    (e : ∀ τ ∈ Φ.T, MvPolynomial.aeval (Φ.y τ) π = 0 → ev (Φ.y τ) (Φ.a τ) B * h τ = 0) : C π ∣ B := by
  obtain ⟨r1, r2⟩ := roots s H hA (H.dom.2.2 w hw).1
  set S := (A.map (MvPolynomial.aeval (Φ.y w)).toRingHom).roots.toFinset with hS
  have ex : ∀ t : S, ∃ u : (Fin n → ℂ) → Fin n → ℂ, Tendsto (fun x => Φ.a (u x)) (𝓝 (Φ.y w)) (𝓝 t) ∧
      ∀ᶠ x in 𝓝 (Φ.y w), h (u x) ≠ 0 ∧ u x ∈ Φ.T ∧ Φ.y (u x) = x := fun t => by
    obtain ⟨τ, hτ, a, b⟩ := (r2 t).1 ((eval_map _ _).symm.trans (isRoot_of_mem_roots (Multiset.mem_toFinset.1 t.2)))
    obtain ⟨t1, t2⟩ := sec_tend H hτ
    rw [← a, ← b]
    exact ⟨_, (H.an.1 τ hτ).continuousAt.tendsto.comp t1,
      (((ah τ hτ).continuousAt.tendsto.comp t1).eventually_ne (hn τ ⟨hτ, a⟩)).and t2⟩
  choose u u1 u2 using ex
  have inj : ∀ᶠ x in 𝓝 (Φ.y w), ∀ t t', Φ.a (u t x) = Φ.a (u t' x) → t = t' :=
    eventually_all.2 fun t => eventually_all.2 fun t' => by
      by_cases k : t = t'
      · exact .of_forall fun _ _ => k
      · filter_upwards [((u1 t).sub (u1 t')).eventually_ne (sub_ne_zero.2 (mt Subtype.ext k))] with x a b
        exact absurd b (sub_ne_zero.1 a)
  refine (C_dvd_iff_dvd_coeff _ _).2 fun k => loc hπ h0 ?_
  filter_upwards [inj, eventually_all.2 u2] with x a b p
  have := eq_zero_of_degree_lt_of_eval_index_eq_zero (Finset.univ : Finset S) (v := fun t => Φ.a (u t x))
    (f := B.map (MvPolynomial.aeval x).toRingHom) (fun t _ t' _ => a t t')
    (by rw [Finset.card_univ, Fintype.card_coe, hS, card_roots m _ r1]; exact degree_map_le.trans_lt d) fun t _ => by
      have := e _ (b t).2.1 (by rwa [(b t).2.2])
      rw [(b t).2.2] at this
      exact (eval_map _ _).trans ((mul_eq_zero.1 this).resolve_right (b t).1)
  have := congrArg (coeff · k) this
  simpa using this

theorem lower {Z c} (s : Std Φ Z c) (H : Pre Φ) (af : AnalyticOnNhd ℂ f Φ.T) (ah : AnalyticOnNhd ℂ h Φ.T)
    {w} (hw : w ∈ Φ.T) (hn : ∀ τ ∈ Ovr Φ w, h τ ≠ 0) (Q : MP (Fin n) K₀) : Q ≠ 0 → ∀ E : MP (Fin n) K₀,
    MvPolynomial.aeval (Φ.y w) E ≠ 0 →
    (∃ B, ∀ τ ∈ Φ.T, MvPolynomial.aeval (Φ.y τ) (Q * E) * f τ = ev (R := K₀) (Φ.y τ) (Φ.a τ) B * h τ) → ∃ E : MP (Fin n) K₀,
    MvPolynomial.aeval (Φ.y w) E ≠ 0 ∧ ∃ B, ∀ τ ∈ Φ.T, MvPolynomial.aeval (Φ.y τ) E * f τ = ev (R := K₀) (Φ.y τ) (Φ.a τ) B * h τ := by
  obtain ⟨A, m, -, hA⟩ := ker_psi H
  induction Q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun k => absurd rfl k
  | h₂ Q u => exact fun _ E hE e => ⟨_, by rw [map_mul]; exact mul_ne_zero (u.map _).ne_zero hE, e⟩
  | h₃ Q π q hπ ih =>
    rintro - E hE ⟨B, e⟩
    by_cases k : MvPolynomial.aeval (Φ.y w) π = 0
    · obtain ⟨D, d, e'⟩ := red B m ((hA A).2 dvd_rfl)
      have e'' := fun τ hτ => (e τ hτ).trans (congrArg (· * h τ) (congrFun e' ⟨τ, hτ⟩).symm)
      obtain ⟨D, rfl⟩ := step s H m hA ah hw hn hπ k d fun τ hτ p => (e'' τ hτ).symm.trans (by simp [p])
      refine ih q E hE ⟨D, eq_of_dense (dense_ne H.dom.1 H.dom.2.1.isPreconnected (analyticOnNhd_mvPolynomial_aeval H.chart.1 π) (y_free H hπ.ne_zero))
        ((analyticOnNhd_mvPolynomial_aeval H.chart.1 _).mul af) ((analyticOnNhd_eval_sheet H D).mul ah) fun τ p => mul_left_cancel₀ p ?_⟩
      have := e'' τ τ.2
      rw [psi_apply, mul_assoc, map_mul, map_mul _ (C π), ev_C, mul_assoc, mul_assoc] at this
      exact this
    · exact ih q (π * E) (by rw [map_mul]; exact mul_ne_zero k hE) ⟨B, by rwa [← mul_assoc, mul_comm Q]⟩

theorem den {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] (b : ℕ) (P : MP (Fin n) K) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ e : MP (Fin n) (IntegersAwayFrom₂ K b), ∀ x : Fin n → ℂ, MvPolynomial.aeval x e = N * MvPolynomial.aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨N, _, h0, i, -⟩ := exists_nat_mul_isSmallAlgebraicInteger (x := a) (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic a))
    refine ⟨N, h0, MvPolynomial.C ⟨N * a, Subring.subset_closure (.inr ⟨mul_mem (natCast_mem K N) a.2, i⟩)⟩, fun x => ?_⟩
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
  | add p q a b =>
    obtain ⟨N, h0, e, a⟩ := a
    obtain ⟨M, h1, e', b⟩ := b
    exact ⟨N * M, mul_ne_zero h0 h1, M * e + N * e', fun x => by simp only [map_add, map_mul, map_natCast, a, b, Nat.cast_mul]; ring⟩
  | mul_X p i a =>
    obtain ⟨N, h0, e, a⟩ := a
    exact ⟨N, h0, e * MvPolynomial.X i, fun x => by simp only [map_mul, MvPolynomial.aeval_X, a, mul_assoc]⟩

theorem pol_reg (e : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) : (fun τ => MvPolynomial.aeval (Φ.y τ) e) ∈ Φ.Reg := by
  induction e using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact Φ.Reg.algebraMap_mem a
  | add p q a b => simp only [map_add]; exact add_mem a b
  | mul_X p i a =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact mul_mem a (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)))

theorem den' [FiniteDimensional ℚ K₀] (B : (MP (Fin n) K₀)[X]) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ r : Φ.Reg, ∀ τ, r.1 τ = N * ev (Φ.y τ) (Φ.a τ) B := by
  induction B using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨N, h0, e, a⟩ := a
    obtain ⟨M, h1, e', b⟩ := b
    refine ⟨N * M, mul_ne_zero h0 h1, M * e + N * e', fun x => ?_⟩
    change M * e.1 x + N * e'.1 x = _
    simp only [map_add, a, b, Nat.cast_mul]; ring
  | monomial k c =>
    obtain ⟨N, h0, e, a⟩ := den Φ.b c
    refine ⟨N, h0, ⟨_, mul_mem (pol_reg e) (pow_mem (Algebra.subset_adjoin (.inl rfl)) k)⟩, fun τ => ?_⟩
    simp only [coe_eval₂RingHom, eval₂_monomial, Pi.mul_apply, Pi.pow_apply, a, mul_assoc]; rfl

end MumfordTateTateForms.LG.LevelRing.K

namespace MumfordTateTateForms.LG.LevelRing
open K

theorem regRow_of (hF : FieldRow) : RegRow := by
  intro K₀ n g Φ Z c l s b _ f h w hw af ah hn e
  haveI := s.fin
  obtain ⟨B, D, d, e⟩ := frac hF b.pre af ah ⟨w, hw, hn w ⟨hw, rfl⟩⟩ e
  obtain ⟨A, -, p, hA⟩ := ker_psi b.pre
  obtain ⟨Q, q, u, v, k⟩ := bez p (mt (hA D).2 d)
  obtain ⟨E, hE, B, e⟩ := lower s b.pre af ah hw hn Q q 1 (by simp) ⟨v * B, fun τ hτ => by
    have a0 : K.ev (Φ.y τ) (Φ.a τ) A = 0 := congrFun ((hA A).2 dvd_rfl) ⟨τ, hτ⟩
    rw [mul_one, ← ev_C _ (Φ.a τ), ← k, map_add, map_mul, map_mul, map_mul, a0, mul_zero, zero_add, mul_assoc, e τ hτ, mul_assoc]⟩
  obtain ⟨N, h0, E', a⟩ := den Φ.b E
  obtain ⟨M, h1, r, a'⟩ := den' (Φ := Φ) B
  refine ⟨M * E', N * r, ?_, fun τ hτ => ?_⟩
  · rw [map_mul, map_natCast, a]
    exact mul_ne_zero (Nat.cast_ne_zero.2 h1) (mul_ne_zero (Nat.cast_ne_zero.2 h0) hE)
  · change _ = N * r.1 τ * h τ
    rw [map_mul, map_natCast, a, a']
    linear_combination (M * N : ℂ) * e τ hτ

end MumfordTateTateForms.LG.LevelRing
