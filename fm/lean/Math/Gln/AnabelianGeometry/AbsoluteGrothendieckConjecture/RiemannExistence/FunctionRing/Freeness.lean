import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
open Polynomial AbsoluteGrothendieck.RiemannExistenceFunctionRing
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Finite G] {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Set ℂ}

theorem sub_dvd_ev (x : R) (c : ℂ) (r : ℂ[X]) :
    x - algebraMap ℂ R c ∣ aeval x r - algebraMap ℂ R (r.eval c) := by
  have := map_dvd (aeval x) (X_sub_C_dvd_sub_C_eval (p := r) (a := c))
  simpa only [map_sub, aeval_X, aeval_C] using this

theorem good_int (h : Good ρ x D) (f : R) :
    ∃ Q : ℂ[X][X], Q.Monic ∧ Q.eval₂ (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom f = 0 := by
  let _ : Algebra ℂ[X] R := (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom.toAlgebra
  let _ : MulSemiringAction G R := MulSemiringAction.compHom R ρ
  have : Algebra.IsInvariant ℂ[X] R G := ⟨fun b hb => (h.inv b hb).imp fun _ e => e.symm⟩
  exact (Algebra.IsInvariant.isIntegral ℂ[X] R G).isIntegral f

theorem good_k0 (h : Good ρ x D) (c : ℂ) (f : R) : ∃ Φ : ℂ[X], Φ.Monic ∧ x - algebraMap ℂ R c ∣ aeval f Φ := by
  obtain ⟨Q, hQ, h0⟩ := good_int h f
  refine ⟨Q.map (evalRingHom c), hQ.map _, ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  set π := Ideal.Quotient.mk (Ideal.span {x - algebraMap ℂ R c}) with hπ
  have e : π.comp ((algebraMap ℂ R).comp (evalRingHom c)) = π.comp (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom :=
    RingHom.ext fun r => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (sub_dvd_ev x c r))).symm
  rw [aeval_def, eval₂_map, hom_eval₂, e, ← hom_eval₂, h0, map_zero]

theorem const_notMem {p : Ideal R} (hp : p.IsPrime) {d : ℂ} (hd : d ≠ 0) : algebraMap ℂ R d ∉ p := fun h =>
  hp.ne_top (Ideal.eq_top_of_isUnit_mem p h ((IsUnit.mk0 d hd).map _))

theorem good_k1 (h : Good ρ x D) {c : ℂ} {p : Ideal R} (hp : p.IsPrime) (ht : x - algebraMap ℂ R c ∈ p) (f : R) :
    ∃ c0 : ℂ, f - algebraMap ℂ R c0 ∈ p := by
  have : Algebra.IsIntegral ℂ (R ⧸ p) := ⟨fun z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨Φ, hΦ, hd⟩ := good_k0 h c f
    refine ⟨Φ, hΦ, ?_⟩
    rw [← aeval_def]
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ p) f Φ).trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (p.mem_of_dvd hd ht))⟩
  obtain ⟨c0, hc0⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := R ⧸ p)).2 (Ideal.Quotient.mk p f)
  exact ⟨c0, Ideal.Quotient.eq.1 hc0.symm⟩

theorem ev_notMem {p : Ideal R} (hp : p.IsPrime) {y : R} {c : ℂ} (hy : y - algebraMap ℂ R c ∈ p) {r : ℂ[X]}
    (hr : r.eval c ≠ 0) : aeval y r ∉ p := fun hm => const_notMem hp hr (by
  have := p.sub_mem hm (p.mem_of_dvd (sub_dvd_ev y c r) hy)
  rwa [sub_sub_cancel] at this)

theorem good_k2 (h : Good ρ x D) {c : ℂ} (hc : c ∉ D) {p : Ideal R} (hp : p.IsPrime) {f : R} (hf : f ∈ p) :
    ∃ w : R, w ∉ p ∧ x - algebraMap ℂ R c ∣ w * f := by
  obtain ⟨Φ, hΦ, hd⟩ := good_k0 h c f
  obtain ⟨Ψ, e, hΨ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Φ hΦ.ne_zero 0
  refine ⟨aeval f Ψ, ev_notMem hp (c := 0) (by simpa using hf) (fun h0 => hΨ (dvd_iff_isRoot.2 h0)), ?_⟩
  rw [← Ideal.mem_span_singleton]
  refine h.rad c hc ⟨rootMultiplicity 0 Φ + 1, Ideal.mem_span_singleton.2 (hd.trans ?_)⟩
  generalize rootMultiplicity 0 Φ = k at e
  rw [e, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_zero, sub_zero]
  exact ⟨aeval f Ψ ^ k * f, by ring⟩

theorem as_free : Free_Cut := by
  intro R _ _ G _ _ ρ x D c p δ h hc hp ht hδ
  have := h.dom
  set t := x - algebraMap ℂ R c with htd
  have hδt : ρ δ t = t := by rw [htd, map_sub, h.fix, AlgEquiv.commutes]
  have k3 : ∀ (n : ℕ) (f : R), ∃ w : R, w ∉ p ∧ t ^ n ∣ w * (ρ δ f - f) := by
    intro n
    induction n with
    | zero => exact fun f => ⟨1, fun h1 => hp.ne_top ((Ideal.eq_top_iff_one p).2 h1), by rw [pow_zero]; exact one_dvd _⟩
    | succ n ih =>
      intro f
      obtain ⟨c0, hc0⟩ := good_k1 h hp ht f
      obtain ⟨h0, hh0, f1, e⟩ := good_k2 h hc hp hc0
      have e' : ρ δ h0 * (ρ δ f - algebraMap ℂ R c0) = t * ρ δ f1 := by
        have := congrArg (ρ δ) e
        rwa [map_mul, map_mul, hδt, map_sub, AlgEquiv.commutes] at this
      obtain ⟨w1, hw1, y1, e1⟩ := ih f1
      obtain ⟨w2, hw2, y2, e2⟩ := ih h0
      refine ⟨w1 * w2 * (h0 * ρ δ h0), fun hm => ?_, w2 * h0 * y1 - w1 * f1 * y2, ?_⟩
      · rcases hp.mem_or_mem hm with hm | hm <;> rcases hp.mem_or_mem hm with hm | hm
        exacts [hw1 hm, hw2 hm, hh0 hm, hh0 ((hδ h0).2 hm)]
      · change h0 * (f - algebraMap ℂ R c0) = t * f1 at e
        linear_combination (w1 * w2 * h0) * e' - (w1 * w2 * ρ δ h0) * e + (t * w2 * h0) * e1 - (t * w1 * f1) * e2
  apply h.inj
  rw [map_one]
  refine AlgEquiv.ext fun f => ?_
  by_contra hne
  have hF : ρ δ f - f ≠ 0 := sub_ne_zero.2 hne
  set F := ρ δ f - f with hFd
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨q, hq⟩ := h.inv (∏ γ : G, ρ γ F) fun σ => by
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun γ => by simp
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero, Finset.prod_eq_zero_iff] at hq
    obtain ⟨γ, -, hγ⟩ := hq
    exact hF ((map_eq_zero_iff _ (ρ γ).injective).1 hγ)
  have hdv : F ∣ aeval x q := by
    rw [← hq]
    simpa using Finset.dvd_prod_of_mem (fun γ : G => ρ γ F) (Finset.mem_univ 1)
  obtain ⟨q1, e, hq1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 c
  generalize rootMultiplicity c q = k at e
  obtain ⟨w, hw, hd⟩ := k3 (k + 1) f
  have ht0 : t ≠ 0 := fun h0 => X_sub_C_ne_zero c (h.tr _ (by rw [map_sub, aeval_X, aeval_C]; exact h0))
  have hd2 : t ^ k * t ∣ t ^ k * (w * aeval x q1) := by
    have := hd.trans (mul_dvd_mul_left w hdv)
    rw [e, map_mul, map_pow, map_sub, aeval_X, aeval_C, pow_succ, mul_left_comm] at this
    exact this
  have hm := p.mem_of_dvd ((mul_dvd_mul_iff_left (pow_ne_zero k ht0)).1 hd2) ht
  exact (hp.mem_or_mem hm).elim hw (ev_notMem hp ht fun h0 => hq1 (dvd_iff_isRoot.2 h0))

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
