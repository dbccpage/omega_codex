import Gln.ArtinConjecture.GaloisFields.Analysis.ConeRadialIntegration.Coordinates
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ConeRadialIntegral
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem diff_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℝ A] {ι : Type*} (u : Finset ι) (g : ι → F → A) (hg : ∀ i ∈ u, Differentiable ℝ (g i)) :
    Differentiable ℝ (fun x => ∏ i ∈ u, g i x) := fun x =>
  (HasFDerivAt.finsetProd (fun i hi => (hg i hi x).hasFDerivAt)).differentiableAt

theorem ofReal_diff {f : X.H → ℝ} (hf : Differentiable ℝ f) : Differentiable ℝ (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.differentiable.comp hf

theorem differentiable_dete : Differentiable ℝ (fun x : X.H => X.detProduct₂ x) := by
  unfold Setup.detProduct₂
  apply diff_prod
  intro σ _
  apply Complex.reCLM.differentiable.comp
  simp only [Matrix.det_apply, hm, Matrix.of_apply]
  apply Differentiable.fun_sum; intro τ _
  apply Differentiable.const_smul
  apply diff_prod; intro i _
  apply Differentiable.add
  · exact ofReal_diff X (by fun_prop)
  · exact (ofReal_diff X (by fun_prop)).const_mul _


variable (hq : X.q + X.q' + 1 = Fintype.card X.ι) (σ : Fin (Fintype.card X.ι) → X.Z)

def γ : J X ≃ Fin (Fintype.card X.ι) :=
  ((Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) (finSumFinEquiv (m := X.q') (n := X.q))).trans
    finSumFinEquiv).trans ((finCongr (by omega : 1 + (X.q' + X.q) = X.q + X.q' + 1)).trans (finCongr hq))

theorem γ_inl : ((γ X hq (.inl ())) : ℕ) = 0 := by simp [γ]
theorem γ_inr (k : Fin X.q' ⊕ Fin X.q) : ((γ X hq (.inr k)) : ℕ) = (finSumFinEquiv k : ℕ) + 1 := by
  simp [γ]; omega

def V : J X → X.H := Sum.elim (fun _ => ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ 0) (fun k => ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ (finSumFinEquiv k).succ)

theorem V_γ (j : J X) : (σ (γ X hq j)).1 = V X hq σ j := by
  rcases j with j | k
  · simp only [V, Sum.elim_inl, ArtinGalois.CupProductOnCone.reindexedSimplexVertices]; congr 2
  · simp only [V, Sum.elim_inr, ArtinGalois.CupProductOnCone.reindexedSimplexVertices]; congr 2; ext; simp [γ_inr]

theorem openSimplexCone_eq : X.openSimplexCone σ = {y | ∃ c : J X → ℝ, (∀ j, 0 < c j) ∧ y = ∑ j, c j • V X hq σ j} := by
  ext y
  simp only [Setup.openSimplexCone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun j => t (γ X hq j), fun j => ht _, ?_⟩
    rw [← (γ X hq).sum_comp]
    simp [V_γ]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => c ((γ X hq).symm i), fun i => hc _, ?_⟩
    rw [← (γ X hq).sum_comp]
    simp [V_γ]

def lam (t : Fin (X.q' + X.q) → ℝ) : J X → ℝ := Sum.elim (fun _ => 1 - ∑ i, t i) (fun k => t (finSumFinEquiv k))

theorem pt_eq (t : Fin (X.q' + X.q) → ℝ) : X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t = ∑ j, lam X t j • V X hq σ j := by
  rw [Fintype.sum_sum_type]
  simp only [Setup.pt, lam, V, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  rw [finSumFinEquiv.sum_comp (fun i => t i • ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ i.succ)]
  simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, ← Finset.sum_smul]
  abel

def openStdSimplexCoords (n : ℕ) : Set (Fin n → ℝ) := {t | (∀ i, 0 < t i) ∧ ∑ i, t i < 1}

theorem lam_pos {t : Fin (X.q' + X.q) → ℝ} (ht : t ∈ openStdSimplexCoords _) (j : J X) : 0 < lam X t j := by
  rcases j with j | k
  · simp [lam]; exact ht.2
  · exact ht.1 _

theorem lam_sum (t : Fin (X.q' + X.q) → ℝ) : ∑ j, lam X t j = 1 := by
  rw [Fintype.sum_sum_type]; simp only [lam, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  rw [finSumFinEquiv.sum_comp t]; ring

def hmL : (Fin N → Fin N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := ArtinGalois.Z.hm
  map_add' := hermitianMatrix_add₂
  map_smul' r x := by rw [hermitianMatrix_smul]; rfl

theorem cone_comb (hσ : ∀ i, (σ i).1 ∈ X.cone) (c : J X → ℝ) (hc : ∀ j, 0 < c j) :
    ∑ j, c j • V X hq σ j ∈ X.cone := by
  intro s
  have : ArtinGalois.Z.hm ((∑ j, c j • V X hq σ j) s) = ∑ j, c j • ArtinGalois.Z.hm (V X hq σ j s) := by
    rw [Finset.sum_apply]
    change hmL (∑ j, (c j • V X hq σ j) s) = _
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Pi.smul_apply, map_smul]; rfl
  rw [this]
  apply Matrix.posDef_sum ⟨.inl (), Finset.mem_univ _⟩
  intro j _
  apply Matrix.PosDef.smul _ (hc j)
  rw [← V_γ]; exact hσ _ s

theorem pt_cone (hσ : ∀ i, (σ i).1 ∈ X.cone) {t : Fin (X.q' + X.q) → ℝ} (ht : t ∈ openStdSimplexCoords _) :
    X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t ∈ X.cone := by
  rw [pt_eq]; exact cone_comb X hq σ hσ _ (lam_pos X ht)

theorem detProduct_smul (r : ℝ) (x : X.H) : X.detProduct₂ (r • x) = r ^ (Fintype.card X.Φ * N) * X.detProduct₂ x := by
  simp only [Setup.detProduct₂, Pi.smul_apply]
  have : ∀ s : X.Φ, (ArtinGalois.Z.hm (r • x s)).det.re = r ^ N * (ArtinGalois.Z.hm (x s)).det.re := by
    intro s
    rw [hermitianMatrix_smul, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm N]

theorem detProduct_pos {x : X.H} (hx : x ∈ X.cone) : 0 < X.detProduct₂ x := by
  apply Finset.prod_pos; intro s _
  exact (Complex.pos_iff.mp (hx s).det_pos).1


theorem adelicDet_pos (a : FiniteAdelicGeneralLinear₂ K N) : 0 < Setup.adet a := by
  unfold Setup.adet
  apply finprod_induction (fun x : ℝ => 0 < x) one_pos (fun x y hx hy => mul_pos hx hy)
  intro w
  exact norm_pos_iff.mpr (Matrix.isUnits_det_units (cpt w a)).ne_zero

def kk : ℕ := Fintype.card X.Φ * N

include hq in
theorem radialConstant_pos : 0 < kk X := by
  have h1 : Fintype.card X.ι = Fintype.card X.Φ * N * N := by simp [Setup.ι, Fintype.card_prod]; ring
  have h2 : 0 < Fintype.card X.ι := by omega
  rw [h1] at h2
  unfold kk
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at h2; exact lt_irrefl _ h2)

variable (a : FiniteAdelicGeneralLinear₂ K N)

def ρ0 (t : Fin (X.q' + X.q) → ℝ) : ℝ :=
  (X.detProduct₂ (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t) * Setup.adet a) ^ (-(1 / (kk X : ℝ)))

def RadialParameter (z : E X) : ℝ := ρ0 X hq σ a z.2 * Real.exp (z.1 / (kk X : ℝ))

def Ψ (z : E X) : X.H := RadialParameter X hq σ a z • X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2

def S0 : Set (E X) := Set.Icc (0 : ℝ) 1 ×ˢ openStdSimplexCoords (X.q' + X.q)

variable (hσ : ∀ i, (σ i).1 ∈ X.cone)
include hσ

theorem A_pos {t : Fin (X.q' + X.q) → ℝ} (ht : t ∈ openStdSimplexCoords _) :
    0 < X.detProduct₂ (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t) * Setup.adet a :=
  mul_pos (detProduct_pos X (pt_cone X hq σ hσ ht)) (adelicDet_pos a)

theorem ρ0_pos {t : Fin (X.q' + X.q) → ℝ} (ht : t ∈ openStdSimplexCoords _) : 0 < ρ0 X hq σ a t :=
  Real.rpow_pos_of_pos (A_pos X hq σ a hσ ht) _

theorem radial_scale_pos {z : E X} (hz : z.2 ∈ openStdSimplexCoords _) : 0 < RadialParameter X hq σ a z :=
  mul_pos (ρ0_pos X hq σ a hσ hz) (Real.exp_pos _)

theorem dete_mul_adet_eq_exp {z : E X} (hz : z.2 ∈ openStdSimplexCoords _) : X.detProduct₂ (Ψ X hq σ a z) * Setup.adet a = Real.exp z.1 := by
  have hk := radialConstant_pos X hq
  have hA := A_pos X hq σ a hσ hz
  have h1 : ρ0 X hq σ a z.2 ^ (Fintype.card X.Φ * N) * (X.detProduct₂ (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) * Setup.adet a) = 1 := by
    rw [ρ0, ← Real.rpow_mul_natCast hA.le]
    have : -(1 / (kk X : ℝ)) * ((Fintype.card X.Φ * N : ℕ) : ℝ) = -1 := by
      have hk' : ((Fintype.card X.Φ * N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (radialConstant_pos X hq).ne'
      rw [neg_mul, one_div, show ((Fintype.card X.Φ * N : ℕ) : ℝ) = (kk X : ℝ) from rfl, inv_mul_cancel₀]
      exact_mod_cast (radialConstant_pos X hq).ne'
    rw [show ((Fintype.card X.Φ * N : ℕ) : ℝ) = (kk X : ℝ) from rfl] at this
    rw [show (Fintype.card X.Φ * N : ℕ) = kk X from rfl, this, Real.rpow_neg_one, inv_mul_cancel₀ hA.ne']
  have h2 : Real.exp (z.1 / (kk X : ℝ)) ^ (Fintype.card X.Φ * N) = Real.exp z.1 := by
    rw [← Real.exp_nat_mul]; congr 1
    rw [show (Fintype.card X.Φ * N : ℕ) = kk X from rfl]; field_simp
  rw [Ψ, detProduct_smul, RadialParameter, mul_pow, h2]
  linear_combination (Real.exp z.1) * h1

end ArtinGaloisProofs.ConeRadialIntegral
