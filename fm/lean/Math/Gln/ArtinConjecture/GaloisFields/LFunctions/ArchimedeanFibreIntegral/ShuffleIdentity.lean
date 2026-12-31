import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.PermutationProducts
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField Matrix MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralOmega
open ArtinGalois.Z Equiv ArtinGaloisProofs.KernelOperatorEquivariance

def orientationSign {ι : Type} [Fintype ι] [DecidableEq ι] (q q' : ℕ) (b₀ : Unit ⊕ Fin q' ⊕ Fin q ≃ ι)
    (b₂ : Unit ⊕ Fin q' ⊕ ι ⊕ Fin q ≃ ι ⊕ ι) : ℤˣ :=
  Perm.sign (((R ι q q').trans ((Equiv.sumCongr b₀ (Equiv.refl ι)).trans b₂.symm)) : Perm (Unit ⊕ Fin q' ⊕ ι ⊕ Fin q))

theorem orientationSign_congr {K : Type} [Field K] {N : ℕ} {Φ Φ' : Finset (K →+* ℂ)} {q q1 q' q1' : ℕ}
    {b : Unit ⊕ Fin q' ⊕ Fin q ≃ Φ × Fin N × Fin N} {b' : Unit ⊕ Fin q1' ⊕ Fin q1 ≃ Φ' × Fin N × Fin N}
    {c : Unit ⊕ Fin q' ⊕ (Φ × Fin N × Fin N) ⊕ Fin q ≃ (Φ × Fin N × Fin N) ⊕ (Φ × Fin N × Fin N)}
    {c' : Unit ⊕ Fin q1' ⊕ (Φ' × Fin N × Fin N) ⊕ Fin q1 ≃ (Φ' × Fin N × Fin N) ⊕ (Φ' × Fin N × Fin N)}
    (h1 : Φ = Φ') (h2 : q = q1) (h3 : q' = q1') (h4 : HEq b b') (h5 : HEq c c') :
    orientationSign q q' b c = orientationSign q1 q1' b' c' := by
  subst h1 h2 h3; cases h4; cases h5; rfl

section X
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev Sk : Type := Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q

def Mx : Perm (Sk X) := (R X.ι X.q X.q').trans ((Equiv.sumCongr X.b₀ (Equiv.refl X.ι)).trans X.b₂.symm)

def vK (τ : Perm (Sk X)) (j : Sk X) : X.H × X.H := Sum.elim (fun i => (X.e i, 0)) (fun i => (0, X.e i)) (X.b₂ (τ j))

def F0 (x x' : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (τ : Perm (Sk X)) : ℂ :=
  X.dlog x (vK X τ (.inl ())).1 * (Matrix.of fun i j : X.ι => X.du x x' 1 (vK X τ (.inr (.inr (.inl i)))) j.1 j.2.1 j.2.2).det *
    (α (fun i => (vK X τ (.inr (.inl i))).1) ⬝ᵥ X.Q x x' 1 *ᵥ β fun i => (vK X τ (.inr (.inr (.inr i)))).2)

def wA (τ1 : Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q)) (τ' : Perm (X.ι ⊕ Fin X.q)) (j : X.ι ⊕ Fin X.q) : X.H × X.H :=
  Sum.elim (fun i => (0, X.e i)) (fun k => (X.e (X.b₀ (τ1 (.inr (.inr k)))), 0)) (τ' j)

def P (x x' : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (τ1 : Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q)) (τ' : Perm (X.ι ⊕ Fin X.q)) : ℂ :=
  X.dlog x (X.e (X.b₀ (τ1 (.inl ())))) * (Matrix.of fun i j : X.ι => X.du x x' 1 (wA X τ1 τ' (.inl i)) j.1 j.2.1 j.2.2).det *
    (α (fun i => X.e (X.b₀ (τ1 (.inr (.inl i))))) ⬝ᵥ X.Q x x' 1 *ᵥ β fun i => (wA X τ1 τ' (.inr i)).2)

theorem b2M (g : Perm (Sk X)) (j : Sk X) :
    X.b₂ ((Mx X * g) j) = Sum.map X.b₀ id (R X.ι X.q X.q' (g j)) := by
  simp [Mx, Perm.mul_apply, Equiv.sumCongr_apply]

theorem vK_shuffle_eq_sum_elim (τ1 : Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q)) (τ' : Perm (X.ι ⊕ Fin X.q)) (j : Sk X) :
    vK X (Mx X * (φ1 X.ι X.q X.q' τ1 * φ2 X.ι X.q X.q' τ')) j =
      Sum.elim (fun i => (X.e i, 0)) (fun i => (0, X.e i)) (Sum.map X.b₀ id (Sum.map τ1 id (R X.ι X.q X.q' (φ2 X.ι X.q X.q' τ' j)))) := by
  unfold vK
  rw [b2M, Perm.mul_apply, φ1_apply, Equiv.apply_symm_apply]

theorem P_eq (x x' : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (τ1 : Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q)) (τ' : Perm (X.ι ⊕ Fin X.q)) :
    P X x x' α β τ1 τ' = F0 X x x' α β (Mx X * (φ1 X.ι X.q X.q' τ1 * φ2 X.ι X.q X.q' τ')) := by
  have hw : ∀ w, vK X (Mx X * (φ1 X.ι X.q X.q' τ1 * φ2 X.ι X.q X.q' τ')) (.inr (.inr w)) = wA X τ1 τ' w := by
    intro w
    rw [vK_shuffle_eq_sum_elim, φ2_apply]
    simp only [Sum.map_inr, id]
    unfold wA
    generalize τ' w = y
    rcases y with i | k <;> rfl
  have h0 : (vK X (Mx X * (φ1 X.ι X.q X.q' τ1 * φ2 X.ι X.q X.q' τ')) (.inl ())).1 = X.e (X.b₀ (τ1 (.inl ()))) := by
    rw [vK_shuffle_eq_sum_elim]; rfl
  have h1 : ∀ i, (vK X (Mx X * (φ1 X.ι X.q X.q' τ1 * φ2 X.ι X.q X.q' τ')) (.inr (.inl i))).1 =
      X.e (X.b₀ (τ1 (.inr (.inl i)))) := by
    intro i; rw [vK_shuffle_eq_sum_elim]; rfl
  unfold F0 P
  simp only [hw, h0, h1]

theorem hermitianMatrix_map_zero : hm (0 : Fin N → Fin N → ℝ) = 0 := by
  ext a b; simp [hm]

theorem dlog_zero (x : X.H) : X.dlog x 0 = 0 := by
  unfold Setup.dlog
  simp [hermitianMatrix_map_zero]

theorem vK_Mx_mul_eq_sum_elim (g : Perm (Sk X)) (j : Sk X) :
    vK X (Mx X * g) j = Sum.elim (fun i => (X.e i, 0)) (fun i => (0, X.e i)) (Sum.map X.b₀ id (R X.ι X.q X.q' (g j))) := by
  unfold vK; rw [b2M]

theorem F0_left (x x' : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (g : Perm (Sk X)) (hg : F0 X x x' α β (Mx X * g) ≠ 0) :
    (R X.ι X.q X.q' (g (.inl ()))).isLeft ∧ ∀ i, (R X.ι X.q X.q' (g (.inr (.inl i)))).isLeft := by
  constructor
  · by_contra h
    apply hg
    obtain ⟨k, hk⟩ : ∃ k, R X.ι X.q X.q' (g (.inl ())) = .inr k := by
      cases hr : R X.ι X.q X.q' (g (.inl ())) with
      | inl t => rw [hr] at h; simp at h
      | inr k => exact ⟨k, rfl⟩
    unfold F0
    rw [vK_Mx_mul_eq_sum_elim, hk]
    simp [dlog_zero]
  · intro i
    by_contra h
    apply hg
    obtain ⟨k, hk⟩ : ∃ k, R X.ι X.q X.q' (g (.inr (.inl i))) = .inr k := by
      cases hr : R X.ι X.q X.q' (g (.inr (.inl i))) with
      | inl t => rw [hr] at h; simp at h
      | inr k => exact ⟨k, rfl⟩
    have h0 : (α fun i => (vK X (Mx X * g) (.inr (.inl i))).1) = 0 := by
      apply α.map_coord_zero i
      rw [vK_Mx_mul_eq_sum_elim, hk]; rfl
    unfold F0
    rw [h0, zero_dotProduct, mul_zero]

theorem eps_sq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem ker_eq (x x' : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.ker x x' 1 α β = ((orientationSign X.q X.q' X.b₀ X.b₂ : ℤ) : ℂ) * topPairingFun X x α (fun v => kA X x x' • permutationSumAlternating X x x' β v) := by
  set ε : ℂ := ((orientationSign X.q X.q' X.b₀ X.b₂ : ℤ) : ℂ) with hεdef
  have hεε : ε * ε = 1 := eps_sq _
  have hE : ∀ σ : X.Φ, X.u x x' 1 σ * (1 : GL (Fin N) K).val.map σ.1 = X.u x x' 1 σ := fun σ => by simp
  have hL : X.ker x x' 1 α β = ((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      cexp (-∑ σ : X.Φ, (X.u x x' 1 σ).trace) * ∑ τ : Perm (Sk X), ((Perm.sign τ : ℤ) : ℂ) * F0 X x x' α β τ := by
    unfold Setup.ker
    simp only [hE]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold F0 vK
    ring
  have hR : topPairingFun X x α (fun v => kA X x x' • permutationSumAlternating X x x' β v) = ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      (kA X x x' * ∑ τ1, ∑ τ', ((Perm.sign τ1 : ℤ) : ℂ) * ((Perm.sign τ' : ℤ) : ℂ) * P X x x' α β τ1 τ') := by
    unfold topPairingFun permutationSumAlternating
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ1 _ => ?_
    simp only [dotProduct_smul, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    unfold P wA
    ring
  let Fg : Perm (Sk X) → ℂ := fun g => ((Perm.sign (Mx X * g) : ℤ) : ℂ) * F0 X x x' α β (Mx X * g)
  have hterm : ∀ τ1 τ', ((Perm.sign τ1 : ℤ) : ℂ) * ((Perm.sign τ' : ℤ) : ℂ) * P X x x' α β τ1 τ' =
      ε * Fg (φ1 X.ι X.q X.q' τ1 * φ2 X.ι X.q X.q' τ') := by
    intro τ1 τ'
    simp only [Fg]
    have s1 : Perm.sign (φ1 X.ι X.q X.q' τ1) = Perm.sign τ1 := by
      exact sign_φ1 (X := X) τ1
    have s2 : Perm.sign (φ2 X.ι X.q X.q' τ') = Perm.sign τ' := by
      exact sign_φ2 (X := X) τ'
    rw [P_eq, map_mul, map_mul, s1, s2]
    have hM : Perm.sign (Mx X) = orientationSign X.q X.q' X.b₀ X.b₂ := by unfold orientationSign Mx; convert rfl
    rw [hM]
    push_cast
    rw [show ε * (ε * (((Perm.sign τ1 : ℤ) : ℂ) * ((Perm.sign τ' : ℤ) : ℂ)) * F0 X x x' α β (Mx X * (φ1 X.ι X.q X.q' τ1 * φ2 X.ι X.q X.q' τ'))) =
      (ε * ε) * (((Perm.sign τ1 : ℤ) : ℂ) * ((Perm.sign τ' : ℤ) : ℂ) * F0 X x x' α β (Mx X * (φ1 X.ι X.q X.q' τ1 * φ2 X.ι X.q X.q' τ'))) by ring,
      hεε, one_mul]
  have hF : ∀ g, Fg g ≠ 0 → ∃ a b, g = φ1 X.ι X.q X.q' a * φ2 X.ι X.q X.q' b := by
    intro g hg
    obtain ⟨h0, h1⟩ := F0_left X x x' α β g (right_ne_zero_of_mul hg)
    exact good_fact (X := X) g h0 h1
  have hS : ∑ τ1, ∑ τ', ((Perm.sign τ1 : ℤ) : ℂ) * ((Perm.sign τ' : ℤ) : ℂ) * P X x x' α β τ1 τ' =
      ε * ((X.q.factorial : ℂ) * ∑ τ : Perm (Sk X), ((Perm.sign τ : ℤ) : ℂ) * F0 X x x' α β τ) := by
    simp only [hterm, ← Finset.mul_sum]
    have hc : ∑ g : Perm (Sk X), Fg g = ∑ τ : Perm (Sk X), ((Perm.sign τ : ℤ) : ℂ) * F0 X x x' α β τ :=
      Fintype.sum_equiv (Equiv.mulLeft (Mx X)) Fg (fun τ => ((Perm.sign τ : ℤ) : ℂ) * F0 X x x' α β τ)
        fun g => by rw [Equiv.coe_mulLeft]
    rw [sum_prod (X := X) Fg hF, hc]
  rw [hL, hR, hS]
  unfold kA
  have hq := Nat.factorial_ne_zero X.q
  have hq' := Nat.factorial_ne_zero X.q'
  have hn := Nat.factorial_ne_zero (Fintype.card X.ι)
  have key : (((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ))⁻¹ =
      ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
        (X.q.factorial : ℂ) := by
    push_cast
    field_simp
  rw [key]
  linear_combination (-(((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
    (X.q.factorial : ℂ) * cexp (-∑ σ : X.Φ, (X.u x x' 1 σ).trace) *
    ∑ τ : Perm (Sk X), ((Perm.sign τ : ℤ) : ℂ) * F0 X x x' α β τ)) * hεε

end X

theorem shP : ShP := by
  intro K _ _ N X₀
  refine ⟨orientationSign X₀.q X₀.q' X₀.b₀ X₀.b₂, fun X hX x x' α β => ?_⟩
  rw [ker_eq, orientationSign_congr hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2]

end ArtinGaloisProofs.KernelIntegralOmega
