import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open Complex Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem core (hgm : St_gm) (hl : St_lead) (ι : Type) [Fintype ι] (D J : Finset ι) (ε : ι → ℕ) (z : ι → ℂ) (s₀ : ℂ)
    (N : ℕ) (d₀ : ι → ℕ) (S : Finset ι) (hS : ∀ x, x ∈ S ↔ x ∈ D ∧ x ∉ J) (h1 : J ⊆ D) (h2 : ∀ x ∈ J, ε x = 0 ∧ z x = -s₀ ∧ d₀ x = 0)
    (h3 : ∀ x ∈ S, 0 < (s₀ + z x).re + 2 * N) (h4 : ∀ x, Even (ε x + d₀ x)) :
    ∃ a, Differentiable ℂ a ∧ ∀ (R : MvPolynomial ι ℂ) (c : ℂ),
      (∀ b : ι → ℝ, (∀ x ∈ J, b x = 0) → MvPolynomial.eval (fun x => (b x : ℂ)) R = c * ∏ x, (b x : ℂ) ^ d₀ x) →
      ∃ E, Differentiable ℂ E ∧ E s₀ = c ∧ ∀ (s : ℂ) (u : ι → ℂ), (∀ x ∈ D, u x = s + z x) → (∀ x, x ∉ D → u x = 1) →
        (∀ x ∈ D, 0 < (s + z x).re) → (s - s₀) ^ J.card * (a s *
        ∫ b : ι → ℝ, MvPolynomial.eval (fun x => (b x : ℂ)) (R * ∏ x ∈ S, MvPolynomial.X x ^ (2 * N)) *
          ∏ x, ((SignType.sign (b x) : ℝ) : ℂ) ^ ε x *
            exp ((u x - 1) * Real.log |b x|) * Real.exp (-Real.pi * b x ^ 2)) = E s := by
  have hSe : S = D \ J := by
    ext x
    rw [hS, Finset.mem_sdiff]
  subst hSe
  obtain ⟨a, ha, H⟩ := hl ι D J ε z s₀ N d₀ h1 h2 h3 h4
  refine ⟨a, ha, fun R c hR => ?_⟩
  obtain ⟨E, hE, hE0, hEs⟩ := H R _ c rfl hR
  refine ⟨E, hE, hE0, fun s u hu1 hu2 hs => ?_⟩
  have hu : u = fun x => if x ∈ D then s + z x else 1 := by
    funext x
    split_ifs with h
    · exact hu1 x h
    · exact hu2 x h
  subst hu
  rw [hgm ι _ ε (fun x => if x ∈ D then s + z x else 1) (fun x => by
    split_ifs with h
    · exact hs x h
    · simp)]
  exact hEs s hs

variable {n : ℕ}

def sub (k : Matrix (Fin n) (Fin n) ℝ) : Pol n →ₐ[ℂ] MvPolynomial (Tri n) ℂ :=
  MvPolynomial.aeval fun q : Fin n × Fin n => ∑ i : Fin n,
    if h : i ≤ q.2 then MvPolynomial.C (k q.1 i : ℂ) * MvPolynomial.X (⟨(i, q.2), h⟩ : Tri n) else 0

theorem eval_sub (k : Matrix (Fin n) (Fin n) ℝ) (b : Tri n → ℝ) (P : Pol n) :
    MvPolynomial.eval (fun x => (b x : ℂ)) (sub k P) = evM P (k * tri b) := by
  have : (MvPolynomial.eval (fun x => (b x : ℂ))).comp (sub k).toRingHom =
      MvPolynomial.eval (fun p : Fin n × Fin n => (((k * tri b) p.1 p.2 : ℝ) : ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sub]
    · intro q
      simp only [sub, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, map_sum,
        MvPolynomial.eval_X, Matrix.mul_apply, tri, of_apply, ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
  exact DFunLike.congr_fun this P

theorem frob (o M : Matrix (Fin n) (Fin n) ℝ) (h : oᵀ * o = 1) :
    ∑ a, ∑ b, (o * M) a b ^ 2 = ∑ a, ∑ b, M a b ^ 2 := by
  have key : ∀ X : Matrix (Fin n) (Fin n) ℝ, ∑ a, ∑ b, X a b ^ 2 = trace (Xᵀ * X) := by
    intro X
    simp only [trace, diag, mul_apply, transpose_apply, sq]
    exact Finset.sum_comm
  rw [key, key, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc oᵀ, h, Matrix.one_mul]

theorem sum_tri (b : Tri n → ℝ) : ∑ a, ∑ c, tri b a c ^ 2 = ∑ x, b x ^ 2 := by
  have h1 : ∑ x : Tri n, b x ^ 2 = ∑ x : Tri n, (fun q : Fin n × Fin n => tri b q.1 q.2 ^ 2) x.1 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [tri, x.2]
  have h2 := Finset.sum_subtype (Finset.univ.filter fun q : Fin n × Fin n => q.1 ≤ q.2)
    (p := fun q : Fin n × Fin n => q.1 ≤ q.2) (F := inferInstanceAs (Fintype (Tri n))) (by simp) (fun q : Fin n × Fin n => tri b q.1 q.2 ^ 2)
  rw [h1]
  refine Eq.trans ?_ h2
  rw [Finset.sum_filter_of_ne, Fintype.sum_prod_type]
  intro q _ hq
  by_contra hc
  exact hq (by simp [tri, hc])

theorem gauss (o : Matrix (Fin n) (Fin n) ℝ) (h : oᵀ * o = 1) (b : Tri n → ℝ) :
    Real.exp (-Real.pi * ∑ a, ∑ c, (o * tri b) a c ^ 2) = ∏ x, Real.exp (-Real.pi * b x ^ 2) := by
  rw [frob o _ h, sum_tri, Finset.mul_sum, Real.exp_sum]

end GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum
