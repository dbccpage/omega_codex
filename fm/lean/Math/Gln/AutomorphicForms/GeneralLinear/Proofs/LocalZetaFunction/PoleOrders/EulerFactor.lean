import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.MatrixCoefficientLinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrdersEulerFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.PoleOrderIdentity

variable {k : Type} [Field k] [NumberField k]

theorem eul_eval (A : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial A X = (eulerPolynomial₃ A).eval X := by
  induction A using Multiset.induction with
  | empty => simp [eulerFactorPolynomial, eulerPolynomial₃]
  | cons a A ih =>
    rw [eulerPolynomial_cons₂, Polynomial.eval_mul, ← ih]; simp [eulerFactorPolynomial]

theorem residueCardExp_add (v : Pl k) (n : ℕ) (s : ℂ) (a b : ℤ) : qe v n s (a + b) = qe v n s a * qe v n s b := by
  unfold qe; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem residueCardCpow_pow_eq (v : Pl k) (hq : 0 < q v) (n : ℕ) (s : ℂ) (i : ℕ) : qs v s ^ i = qe v n 0 (-(i : ℤ)) * qe v n s i := by
  unfold qs qe
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log hq.le, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → St_o2s → St_ser → LevelIffLocalLevel → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → WhittakerRays.St_o2 := by
  intro _ hq1 ho2s hser hlevj _ _ _ _ _ _ _ k _ _ _ _ v μ _ f o hg A hA φ hCl Ψ hΨ
  obtain ⟨hcf, -, M₁, -, hLev₁⟩ := id hCl
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  have hq : 0 < q v := by have := (hq1 k).1 v; linarith
  have hLv : Lev {v} M₁ φ := fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  have hLj := (hlevj k v f.n M₁ φ).1 hLv
  have ht0 : pv v M₁.val ≠ 0 := (M₁.isUnit.map (pv v)).ne_zero
  obtain ⟨⟨e₀, he₀⟩, hS⟩ := hser k v f.n μ (G k f.n) (finitePlaceEmbedding v) φ (pv v M₁.val) Cb ht0 hLj hCb Ψ hΨ
  obtain ⟨e₁, he₁⟩ := ho2s k v μ f o A hg hA φ hCl Ψ hΨ
  have hT0 : ∀ e < e₀, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ = 0 := fun e he => by rw [he₀ e he, io0]
  have hTA0 : ∀ e < e₀, TA v μ A Ψ e φ = 0 := by
    intro e he
    unfold TA
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hT0 (e - i) (by have : (0 : ℤ) ≤ i := Int.natCast_nonneg i; omega), smul_zero]
  refine ⟨(e₁ - e₀ + 1).toNat, fun r s => qe v f.n s (e₀ + r.val), fun r => TA v μ A Ψ (e₀ + r.val) φ, ((f.n : ℝ) + 1) / 2, ?_, ?_⟩
  · intro r
    unfold qe
    fun_prop
  intro s hs g
  have h0 := hS s g hs.le
  have h0' : HasSum (fun e : ℤ => qe v f.n s e * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ g) (LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g) := h0
  have h1 : ∀ i : ℕ, HasSum (fun e : ℤ => ((eulerPolynomial₃ A).coeff i * qe v f.n 0 (-(i : ℤ))) * (qe v f.n s e * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation (e - i) Ψ) φ g)) ((eulerPolynomial₃ A).coeff i * qs v s ^ i * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g) := by
    intro i
    have a1 := ((Equiv.subRight (i : ℤ)).hasSum_iff.2 h0').mul_left ((eulerPolynomial₃ A).coeff i * qe v f.n 0 (-(i : ℤ)) * qe v f.n s i)
    rw [residueCardCpow_pow_eq v hq f.n s i]
    have f1 : (fun e : ℤ => ((eulerPolynomial₃ A).coeff i * qe v f.n 0 (-(i : ℤ))) * (qe v f.n s e * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation (e - i) Ψ) φ g)) =
        fun e => (eulerPolynomial₃ A).coeff i * qe v f.n 0 (-(i : ℤ)) * qe v f.n s i * ((fun e => qe v f.n s e * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ g) ∘ ⇑(Equiv.subRight (i : ℤ))) e := by
      funext e
      simp only [Function.comp, Equiv.subRight_apply]
      have : qe v f.n s e = qe v f.n s i * qe v f.n s (e - i) := by rw [← residueCardExp_add]; congr 1; ring
      rw [this]; ring
    have f2 : (eulerPolynomial₃ A).coeff i * (qe v f.n 0 (-(i : ℤ)) * qe v f.n s i) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g = (eulerPolynomial₃ A).coeff i * qe v f.n 0 (-(i : ℤ)) * qe v f.n s i * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g := by ring
    rw [f1, f2]; exact a1
  have h2 := hasSum_sum (s := Finset.range (A.card + 1)) fun i _ => h1 i
  have e2 : ∑ i ∈ Finset.range (A.card + 1), (eulerPolynomial₃ A).coeff i * qs v s ^ i * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g = eulerFactorPolynomial A (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g := by
    rw [eul_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_eulerPolynomial_le A)), Finset.sum_mul]
  have e3 : (fun e : ℤ => ∑ i ∈ Finset.range (A.card + 1), ((eulerPolynomial₃ A).coeff i * qe v f.n 0 (-(i : ℤ))) * (qe v f.n s e * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation (e - i) Ψ) φ g)) = fun e => qe v f.n s e * TA v μ A Ψ e φ g := by
    funext e
    unfold TA
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [e2, e3] at h2
  let ι : Fin (e₁ - e₀ + 1).toNat ↪ ℤ := ⟨fun r => e₀ + r.val, fun a b h => by ext; simpa using h⟩
  have h3 : HasSum (fun e : ℤ => qe v f.n s e * TA v μ A Ψ e φ g) (∑ e ∈ Finset.univ.map ι, qe v f.n s e * TA v μ A Ψ e φ g) := by
    refine hasSum_sum_of_ne_finset_zero fun e he => ?_
    by_cases h : e < e₀
    · rw [hTA0 e h]; simp
    · by_cases h' : e₁ < e
      · rw [he₁ e h']; simp
      · exfalso
        apply he
        rw [Finset.mem_map]
        refine ⟨⟨(e - e₀).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        show e₀ + ((e - e₀).toNat : ℤ) = e
        omega
  rw [h2.unique h3, Finset.sum_map]
  rfl

end GeneralLinearForms.Proofs₂.PoleOrdersEulerFactor
