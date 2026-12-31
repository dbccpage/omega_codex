import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.RegularSingularSolutions.LeadingCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.RegularSingularSolutions.VanishingFiltration

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
open AbsoluteGrothendieck.L0 Matrix Module
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}

def del_ell (z : Fin R → CC) : (Fin R → CC) →ₗ[CC] CC where
  toFun a := ∑ i, a i * z i
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' t a := by simp [Finset.mul_sum, mul_assoc]

theorem del_ell_apply (z a : Fin R → CC) : del_ell z a = ∑ i, a i * z i := rfl

theorem del_aeval_eig (A : Matrix (Fin R) (Fin R) CC) (a : Fin R → CC) (μ : CC) (h : A *ᵥ a = μ • a)
    (P : Polynomial CC) : (Polynomial.aeval A P) *ᵥ a = P.eval μ • a := by
  have hpow : ∀ m : ℕ, (A ^ m) *ᵥ a = μ ^ m • a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n t =>
    rw [Polynomial.aeval_monomial, ← Matrix.mulVec_mulVec, hpow, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, Polynomial.eval_monomial, smul_smul]

theorem eval_integerWeightPolynomial_one_sub {J k : ℕ} (hk : k < J) : (IntegerWeightPolynomial CC J).eval (1 - (k : CC)) = 0 := by
  rw [IntegerWeightPolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.2 hk) (by simp)

theorem kernelSolutionsBound_proof : KernelSolutionsBound := by
  intro CC _ _ R r T dv u hdv0 hz hli hTh hd
  obtain ⟨L, hL⟩ : ∃ L : (Fin R → CC) →ₗ[CC] CC, L = del_ell (fun i => PowerSeries.coeff 1 (dv i)) :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Module.End CC (Fin R → CC), E = Matrix.toLin' (T.map PowerSeries.constantCoeff) :=
    ⟨_, rfl⟩
  let ι : (Fin r → CC) →ₗ[CC] (Fin R → PowerSeries CC) :=
    ∑ l, (LinearMap.proj l : (Fin r → CC) →ₗ[CC] CC).smulRight (u l)
  have hι : ∀ c, ι c = ∑ l, c l • u l := by
    intro c; simp [ι, LinearMap.sum_apply, LinearMap.smulRight_apply]
  let g : ℕ → (Fin r → CC) →ₗ[CC] (Fin R → CC) := fun k =>
    (LinearMap.pi fun i => (PowerSeries.coeff (R := CC) k).comp (LinearMap.proj i)).comp ι
  have hg : ∀ k c i, g k c i = PowerSeries.coeff k ((∑ l, c l • u l) i) := by
    intro k c i
    show PowerSeries.coeff k (ι c i) = _
    rw [hι]
  have hsep : ∀ c, (∀ k, g k c = 0) → c = 0 := by
    intro c hc
    have hw : (∑ l, c l • u l : Fin R → PowerSeries CC) = 0 := by
      funext i; ext k
      have h1 := congrFun (hc k) i
      rw [hg] at h1
      simpa using h1
    funext l
    exact Fintype.linearIndependent_iff.1 hli c hw l
  have hlead : ∀ j c, c ∈ del_F g j → g j c ∈ E.eigenspace (1 - (j : CC)) ⊓ LinearMap.ker L := by
    intro j c hc
    rw [mem_vanishingFiltration_iff] at hc
    have hw : ∀ i, ∀ k < j, PowerSeries.coeff k ((∑ l, c l • u l) i) = 0 := by
      intro i k hk; rw [← hg]; exact congrFun (hc k hk) i
    have hgj : g j c = fun i => PowerSeries.coeff j ((∑ l, c l • u l) i) := funext (hg j c)
    rw [Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, hE, Matrix.toLin'_apply, hgj]
      exact del_lead T _ j hw (del_Th_comb T u c hTh)
    · rw [LinearMap.mem_ker, hL, del_ell_apply, hgj]
      exact del_lead_d _ dv j hw hdv0 (del_d_comb u dv c hd)
  have him : ∀ j, del_im g j ≤ E.eigenspace (1 - (j : CC)) ⊓ LinearMap.ker L := by
    intro j x hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
    exact hlead j c hc
  have hind : iSupIndep (del_im g) := by
    have h0 := (Module.End.eigenspaces_iSupIndep E).comp
      (f := fun j : ℕ => 1 - (j : CC)) (fun a b hab => by simpa using hab)
    exact h0.mono fun j => (him j).trans inf_le_left
  obtain ⟨J, hJ⟩ := del_fil g hsep hind
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hJ
  have hSK : (⨆ k ∈ Finset.range J, del_im g k) ≤ LinearMap.ker L :=
    iSup₂_le fun k _ => (him k).trans inf_le_right
  obtain ⟨i0, hi0⟩ := hz
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hm : (Pi.single i0 1 : Fin R → CC) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hL, del_ell_apply] at hm
    simp [Pi.single_apply] at hm
    exact hi0 hm
  have hlt := Submodule.finrank_lt hne
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
  have hSle := Submodule.finrank_mono hSK
  refine ⟨by omega, fun hr => ⟨J, fun a ha => ?_⟩⟩
  have hSeq : (⨆ k ∈ Finset.range J, del_im g k) = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_le hSK (by omega)
  have haS : a ∈ (⨆ k ∈ Finset.range J, del_im g k) := by
    rw [hSeq, LinearMap.mem_ker, hL, del_ell_apply]; exact ha
  have hker : (⨆ k ∈ Finset.range J, del_im g k) ≤
      LinearMap.ker (Matrix.toLin' (Polynomial.aeval (T.map PowerSeries.constantCoeff) (IntegerWeightPolynomial CC J))) := by
    refine iSup₂_le fun k hk => (him k).trans (inf_le_left.trans ?_)
    intro b hb
    rw [Module.End.mem_eigenspace_iff, hE, Matrix.toLin'_apply] at hb
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, del_aeval_eig _ b _ hb,
      eval_integerWeightPolynomial_one_sub (Finset.mem_range.1 hk), zero_smul]
  have h2 := hker haS
  rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at h2

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
