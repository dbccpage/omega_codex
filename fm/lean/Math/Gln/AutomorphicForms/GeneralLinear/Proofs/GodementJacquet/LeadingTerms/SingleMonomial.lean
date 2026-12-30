import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LeadingTerms.BorelZetaMoment

open Complex Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem orth {κ : GL (Fin n) ℝ} (h : transposeInverse₃ κ = κ) : (κ⁻¹).valᵀ = κ.val ∧ transposeInverse₃ κ⁻¹ = κ⁻¹ := by
  have h1 : κ.invᵀ = κ.val := congrArg Units.val h
  have h2 : (κ⁻¹).val = κ.inv := rfl
  refine ⟨by rw [h2, h1], Units.ext ?_⟩
  show (κ⁻¹).invᵀ = (κ⁻¹).val
  have h3 : (κ⁻¹).inv = κ.val := rfl
  rw [h3, h2, ← h1, transpose_transpose]

theorem evM_mul (A B : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) : evM (A * B) x = evM A x * evM B x := map_mul _ _ _
theorem evM_pow (A : Pol n) (N : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) : evM (A ^ N) x = evM A x ^ N := map_pow _ _ _
theorem evM_prod_pow (d : Fin n × Fin n →₀ ℕ) (V : Fin n → Fin n → Pol n) (x : Matrix (Fin n) (Fin n) ℝ) :
    evM (∏ i, ∏ a, V i a ^ d (i, a)) x = ∏ i, ∏ a, evM (V i a) x ^ d (i, a) := by
  unfold evM
  simp only [map_prod, map_pow]

def Psi (Q : Pol n) (x : Mx n ℝ) : ℂ := MvPolynomial.eval (fun q => (x q.1 q.2 : ℂ)) Q *
  Real.exp (-Real.pi * ∑ a, ∑ b, x a b ^ 2)
theorem Psi_mem (Q : Pol n) : Psi Q ∈ PolynomialGaussianFunctions n := ⟨Q, fun _ => rfl⟩

theorem eval_sub_mul_prod_X_pow_eq_evM (p N : ℕ) (k : Matrix (Fin n) (Fin n) ℝ) (A P₀ : Pol n) (b : Tri n → ℝ)
    (h : evM P₀ (k * tri b) = (∏ i : Fin n with i.val < p, (b (dgT i) : ℂ)) ^ 2) (S : Finset (Tri n))
    (hS : ∀ x, x ∈ S ↔ x.1.1 = x.1.2 ∧ x.1.1.val < p) :
    MvPolynomial.eval (fun x => (b x : ℂ)) (sub k A * ∏ x ∈ S, MvPolynomial.X x ^ (2 * N)) = evM (A * P₀ ^ N) (k * tri b) := by
  rw [map_mul, eval_sub, evM_mul, evM_pow, h, map_prod]
  simp only [map_pow, MvPolynomial.eval_X]
  rw [prod_lt p S hS (fun x => (b x : ℂ) ^ (2 * N)), Finset.prod_pow, pow_mul]

theorem single (hgm : St_gm) (hl : St_lead) (m : ℕ) (c : ℕ → ℕ × ℂ) (s₀ : ℂ) (hm : 0 < m) (hmn : m ≤ n)
    (hc : ∀ i, n - m ≤ i → i < n → c i = (0, -s₀)) (V : Fin n → Fin n → Pol n) (e : Fin n → Fin n → ℕ) (P₀ : Pol n)
    (hV : ∀ κ : GL (Fin n) ℝ, transposeInverse₃ κ = κ → ∀ b : Tri n → ℝ,
      evM P₀ (κ.val * tri b) = (∏ i : Fin n with i.val < n - m, (b (dgT i) : ℂ)) ^ 2 ∧
      ((∀ i : Fin n, n - m ≤ i.val → b (dgT i) = 0) → ∀ i a : Fin n, i.val + 1 < n → evM (V i a) (κ.val * tri b) =
        (∏ j, ((skewDiagonalEntry (n - m) (tri b) j : ℝ) : ℂ) ^ (2 * e i j)) * (skewDiagonalEntry (n - m) (tri b) i : ℝ) * (κ.val a i : ℝ)))
    (d : Fin n × Fin n →₀ ℕ) (hd1 : ∀ i : Fin n, Even ((c i).1 + ∑ a, d (i, a)))
    (hd2 : ∀ i : Fin n, i.val + 1 = n → ∀ a, d (i, a) = 0) (N : ℕ) (hN : ∀ i : Fin n, 0 < (s₀ + (c i).2).re + 2 * N)
    (σ : ℝ) (hσ : ∀ i : Fin n, ∀ s : ℂ, σ < s.re → 0 < (s + (c i).2).re) :
    ∃ Ψ ∈ PolynomialGaussianFunctions n, ∃ a : ℂ → ℂ, Differentiable ℂ a ∧ ∀ κ : GL (Fin n) ℝ, transposeInverse₃ κ = κ → ∃ E, Differentiable ℂ E ∧
      E s₀ = ∏ i, ∏ a, (κ.val i a : ℂ) ^ d (i, a) ∧
      ∀ s : ℂ, σ < s.re → (s - s₀) ^ m * (a s * ZB volume (fun i => realQuasiCharacter₂ (c i)) (lt κ⁻¹ Ψ) s) = E s := by
  obtain ⟨D, hD⟩ : ∃ D : Finset (Tri n), ∀ x, x ∈ D ↔ x.1.1 = x.1.2 := ⟨Finset.univ.filter fun x : Tri n => x.1.1 = x.1.2, fun x => by simp⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Tri n), ∀ x, x ∈ J ↔ x.1.1 = x.1.2 ∧ n - m ≤ x.1.1.val :=
    ⟨Finset.univ.filter fun x : Tri n => x.1.1 = x.1.2 ∧ n - m ≤ x.1.1.val, fun x => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Tri n), ∀ x, x ∈ S ↔ x.1.1 = x.1.2 ∧ x.1.1.val < n - m :=
    ⟨Finset.univ.filter fun x : Tri n => x.1.1 = x.1.2 ∧ x.1.1.val < n - m, fun x => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩⟩
  have hDJ : ∀ x, x ∈ S ↔ x ∈ D ∧ x ∉ J := by
    intro x
    rw [hS, hD, hJ]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h3 => absurd h3.2 (not_le.2 h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, not_le.1 fun h3 => h2 ⟨h1, h3⟩⟩
  obtain ⟨a, ha, H⟩ := core hgm hl (Tri n) D J (ep c) (triangularRowExponent c) s₀ N (d0 (n - m) e d) S hDJ
    (fun x hx => (hD x).2 ((hJ x).1 hx).1)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := (hJ x).1 hx
      have h3 := hc x.1.1 h2 x.1.1.2
      have h4 : x = dgT x.1.1 := Subtype.ext (Prod.ext rfl h1.symm)
      refine ⟨by rw [ep, if_pos h1, h3], by rw [triangularRowExponent, h3], ?_⟩
      rw [h4]
      exact d0_diag _ e d h2)
    (fun x _ => hN x.1.1)
    (even_d0 (n - m) c (fun i hi => by rw [hc i hi i.2]) e d hd1)
  refine ⟨Psi ((∏ i, ∏ a, V i a ^ d (i, a)) * P₀ ^ N), Psi_mem _, a, ha, fun κ hκ => ?_⟩
  obtain ⟨ho1, ho2⟩ := orth hκ
  have hval : ∀ a i, (κ⁻¹).val a i = κ.val i a := fun a i => congrFun (congrFun ho1 i) a
  obtain ⟨E, hE, hE0, hEs⟩ := H (sub (κ⁻¹).val (∏ i, ∏ a, V i a ^ d (i, a)))
    (∏ i, ∏ a, (((κ⁻¹).val a i : ℝ) : ℂ) ^ d (i, a)) (fun b hb => by
      rw [eval_sub, evM_prod_pow, ← mono_eq]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => ?_
      by_cases hi : i.val + 1 < n
      · rw [((hV κ⁻¹ ho2 b).2 (fun j hj => hb _ ((hJ _).2 ⟨rfl, hj⟩))) i a hi]
      · rw [hd2 i (by omega) a, pow_zero, pow_zero])
  refine ⟨E, hE, hE0.trans (by simp only [hval]), fun s hs => ?_⟩
  have hz := borelZeta_eq_gaussian_moment_integral c κ⁻¹ (by rw [ho1]; exact κ.mul_inv) ((∏ i, ∏ a, V i a ^ d (i, a)) * P₀ ^ N)
    (sub (κ⁻¹).val (∏ i, ∏ a, V i a ^ d (i, a)) * ∏ x ∈ S, MvPolynomial.X x ^ (2 * N))
    (fun b => eval_sub_mul_prod_X_pow_eq_evM (n - m) N _ _ P₀ b (hV κ⁻¹ ho2 b).1 _ hS) (Psi _) (fun _ => rfl) s
    (fun x => if x.1.1 = x.1.2 then s + triangularRowExponent c x else 1) (fun i => if_pos rfl) (fun x hx => if_neg hx)
  rw [hz, ← card_J m hm hmn J hJ]
  exact hEs s _ (fun x hx => if_pos ((hD x).1 hx)) (fun x hx => if_neg fun h => hx ((hD x).2 h)) (fun x _ => hσ x.1.1 s hs)

end GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum
