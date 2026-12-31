import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.JetConditionStatements

namespace AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tw_eval_aeval {V : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) (P : MvPolynomial (Fin m) ℂ_[p]) (v : V) :
    (MvPolynomial.aeval φ P) v = MvPolynomial.eval (fun i => φ i v) P := by
  have h := MvPolynomial.comp_aeval_apply (f := φ) (Pi.evalAlgHom ℂ_[p] (fun _ : V => ℂ_[p]) v) P
  simpa using h

theorem tw_hom_pow {V : Type} [Group V] (ψ : V → ℂ_[p]) (hψ : ∀ u v, ψ (u * v) = ψ u + ψ v) (a v : V) :
    ∀ k : ℕ, ψ (a ^ k * v) = k * ψ a + ψ v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, hψ, ih]; push_cast; ring

theorem tw_step {V : Type} [Group V] {m : ℕ} (φ : Fin m → V → ℂ_[p])
    (hφ : ∀ i u v, φ i (u * v) = φ i u + φ i v) (P : MvPolynomial (Fin m) ℂ_[p]) (x : Fin m → ℂ_[p])
    (hx : ∀ v, MvPolynomial.eval (fun i => x i + φ i v) P = 0) (a : V) (t : ℂ_[p]) :
    ∀ v, MvPolynomial.eval (fun i => (x i + t * φ i a) + φ i v) P = 0 := by
  intro v
  set Q : Polynomial ℂ_[p] := MvPolynomial.aeval
    (fun i => Polynomial.C (x i + φ i v) + Polynomial.C (φ i a) * Polynomial.X) P with hQ
  have hev : ∀ s : ℂ_[p], Q.eval s = MvPolynomial.eval (fun i => x i + φ i v + φ i a * s) P := by
    intro s
    rw [hQ, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp
  have hQ0 : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.range (fun k : ℕ => (k : ℂ_[p])))
    · rintro _ ⟨k, rfl⟩
      show Polynomial.IsRoot Q (k : ℂ_[p])
      rw [Polynomial.IsRoot, hev, show (fun i => x i + φ i v + φ i a * (k : ℂ_[p])) =
        (fun i => x i + φ i (a ^ k * v)) from funext fun i => by rw [tw_hom_pow _ (hφ i) a v k]; ring]
      exact hx (a ^ k * v)
    · exact Set.infinite_range_of_injective Nat.cast_injective
  have := hev t
  rw [hQ0, Polynomial.eval_zero] at this
  rw [show (fun i => x i + t * φ i a + φ i v) = (fun i => x i + φ i v + φ i a * t) from
    funext fun i => by ring]
  exact this.symm

theorem tw_alg_indep {V : Type} [Group V] {m : ℕ} (φ : Fin m → V → ℂ_[p])
    (hφ : ∀ i u v, φ i (u * v) = φ i u + φ i v) (hli : LinearIndependent ℂ_[p] φ)
    (P : MvPolynomial (Fin m) ℂ_[p]) (hP : ∀ v : V, MvPolynomial.eval (fun i => φ i v) P = 0) : P = 0 := by
  let Φ : V → Fin m → ℂ_[p] := fun v i => φ i v
  let S : Set (Fin m → ℂ_[p]) := {x | ∀ v, MvPolynomial.eval (fun i => x i + φ i v) P = 0}
  have hS0 : (0 : Fin m → ℂ_[p]) ∈ S := fun v => by simpa using hP v
  have hspan : ∀ z ∈ Submodule.span ℂ_[p] (Set.range Φ), ∀ x ∈ S, ∀ t : ℂ_[p], x + t • z ∈ S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      intro x hx t v
      simpa [Φ] using tw_step φ hφ P x hx a t v
    | zero => intro x hx t; simpa using hx
    | add z1 z2 _ _ h1 h2 =>
      intro x hx t
      have := h2 _ (h1 x hx t) t
      rwa [add_assoc, ← smul_add] at this
    | smul c z _ h =>
      intro x hx t
      have := h x hx (t * c)
      rwa [mul_smul] at this
  have htop : Submodule.span ℂ_[p] (Set.range Φ) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    have hc : ∀ i, f (Pi.single i 1) = 0 := by
      have hsum : ∑ i, f (Pi.single i 1) • φ i = 0 := by
        funext v
        have hv : f (Φ v) = 0 := hle (Submodule.subset_span ⟨v, rfl⟩)
        have hdec : Φ v = ∑ i, φ i v • Pi.single i (1 : ℂ_[p]) := by
          funext j; simp [Φ, Finset.sum_apply, Pi.single_apply]
        rw [hdec, map_sum] at hv
        simp only [map_smul, smul_eq_mul] at hv
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hv]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      exact fun i => (Fintype.linearIndependent_iff.mp hli) _ hsum i
    apply LinearMap.pi_ext'
    intro i
    apply LinearMap.ext_ring
    simpa using hc i
  apply MvPolynomial.funext
  intro x
  have hx : x ∈ Submodule.span ℂ_[p] (Set.range Φ) := by rw [htop]; trivial
  have := hspan x hx 0 hS0 1 1
  simp only [one_smul, zero_add] at this
  have h1 : ∀ i, φ i 1 = 0 := fun i => by
    have := hφ i 1 1; rw [mul_one] at this
    linear_combination -this
  simpa [h1] using this

end
end AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions
