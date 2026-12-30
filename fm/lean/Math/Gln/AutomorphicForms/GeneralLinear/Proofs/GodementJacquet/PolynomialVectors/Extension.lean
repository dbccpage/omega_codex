import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PolynomialVectors.Characters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OrthogonalGroupPolynomialExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem diagonalUnit_one_eq_one : (dg (1 : Fin n → ℝˣ) : GL (Fin n) ℝ) = 1 :=
  Units.ext (by show diagonal (fun i => (((1 : Fin n → ℝˣ) i : ℝˣ) : ℝ)) = 1; simp)

theorem uni_one : Uni (1 : GL (Fin n) ℝ) := fun a b _ => by
  show (1 : Matrix (Fin n) (Fin n) ℝ) a b = _; rw [Matrix.one_apply]

theorem uni_conj (t : Fin n → ℝˣ) (y : GL (Fin n) ℝ) (hy : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  intro a b hba
  show (diagonal (fun i => (t i : ℝ)) * y.val * diagonal (fun i => (((t i)⁻¹ : ℝˣ) : ℝ))) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hy a b hba]
  split_ifs with h
  · subst h; rw [mul_one, Units.mul_inv]
  · simp

theorem uni_mul (hm : MatApi ℝ n) {y y' : GL (Fin n) ℝ} (hy : Uni y) (hy' : Uni y') : Uni (y * y') :=
  ((hm.z0 _).2.1).2 ((hm.zs 0).2.1 _ _ ((hm.z0 y).2.1.1 hy) ((hm.z0 y').2.1.1 hy'))

theorem transposeInv_mul₅ (g h : GL (Fin n) ℝ) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := Units.ext (transpose_mul _ _)

theorem tinv_dg_of_inv_eq_self (s : Fin n → ℝˣ) (hs : ∀ i, (s i)⁻¹ = s i) : transposeInverse₃ (dg s) = dg s := by
  refine Units.ext ?_
  show (diagonal fun i => (((s i)⁻¹ : ℝˣ) : ℝ))ᵀ = diagonal fun i => ((s i : ℝˣ) : ℝ)
  rw [diagonal_transpose]
  congr 1; funext i; rw [hs i]

theorem smooth_add_fun {f g : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (hg : IsSmoothOnRealGroup g) : IsSmoothOnRealGroup fun x => f x + g x := fun g0 => by
  obtain ⟨Φ, h1, h2⟩ := hf g0
  obtain ⟨Ψ, h3, h4⟩ := hg g0
  exact ⟨fun x => Φ x + Ψ x, h1.add h3, fun h => congrArg₂ (· + ·) (h2 h) (h4 h)⟩

theorem ind_iff (c : ℕ → ℕ × ℂ) (f : GL (Fin n) ℝ → ℂ) :
    Ind (fun i => realQuasiCharacter₂ (c i)) f ↔ ∀ y t g, Uni y → f (y * dg t * g) = hh c t * f g := Iff.rfl

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_r1 → RealIwasawaDecompositionSmooth → St_ext := by
  intro hmat _ _ hiws n c
  have hm : MatApi ℝ n := hmat ℝ n
  refine ⟨isModerateCharacterFamily_realQuasiCharacter c, ?_, ?_, ?_⟩
  · let W : Submodule ℂ (GL (Fin n) ℝ → ℂ) :=
      { carrier := SmoothRealPrincipalSeries n c
        add_mem' := fun {a b} ha hb => ⟨(ind_iff c _).2 fun y t g hy => by
            simp only [Pi.add_apply]
            rw [(ind_iff c a).1 ha.1 y t g hy, (ind_iff c b).1 hb.1 y t g hy]; ring,
          smooth_add_fun ha.2 hb.2⟩
        zero_mem' := ⟨(ind_iff c _).2 fun y t g _ => by simp, fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩⟩
        smul_mem' := fun z {a} ha => ⟨(ind_iff c _).2 fun y t g hy => by
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [(ind_iff c a).1 ha.1 y t g hy]; ring,
          smo_const_mul z ha.2⟩ }
    exact congrArg SetLike.coe (Submodule.span_eq W)
  · intro f hf t o ht _
    have := (ind_iff c f).1 hf.1 1 t o uni_one
    rw [one_mul] at this
    rw [this, hh_eq_prod_pow_of_norm_eq_one c t ht]
  · intro P hP
    obtain ⟨τ, κ, h1, h2, hsm1, hsm2⟩ := hiws n
    let F : GL (Fin n) ℝ → ℂ := fun g => hh c (τ g) * evM P (κ g).val
    refine ⟨F, ⟨(ind_iff c F).2 ?_, ?_⟩, ?_⟩
    · intro y t g hy
      obtain ⟨hκt, hτp, y₁, hy₁, hg⟩ := h1 g
      have hsn : ∀ i, ((SignType.sign (t i).val : SignType) : ℝ) ≠ 0 := fun i => by
        rw [sign_eq]; exact div_ne_zero (t i).ne_zero (abs_ne_zero.2 (t i).ne_zero)
      let s : Fin n → ℝˣ := fun i => Units.mk0 _ (hsn i)
      let t' : Fin n → ℝˣ := fun i => Units.mk0 |(t i).val| (abs_ne_zero.2 (t i).ne_zero)
      have hst : t = s * t' := funext fun i => Units.ext (by
        simp only [Pi.mul_apply, Units.val_mul, s, t', Units.val_mk0]; exact (sign_mul_abs _).symm)
      have hs1 : ∀ i, ‖(s i).val‖ = 1 := fun i => by
        simp only [s, Units.val_mk0]
        rw [sign_eq, Real.norm_eq_abs, abs_div, abs_abs, div_self (abs_ne_zero.2 (t i).ne_zero)]
      have hsinv : ∀ i, (s i)⁻¹ = s i := fun i => by
        refine Units.ext ?_
        rw [Units.val_inv_eq_inv_val]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← abs_mul_abs_self, ← Real.norm_eq_abs, hs1 i, mul_one]
      have hy₂ : Uni (y * (dg t * y₁ * (dg t)⁻¹)) := uni_mul hm hy (uni_conj t y₁ hy₁)
      have hpos : ∀ i, 0 < ((t' * τ g) i).val := fun i => by
        simp only [Pi.mul_apply, Units.val_mul, t', Units.val_mk0]
        exact mul_pos (abs_pos.2 (t i).ne_zero) (hτp i)
      have ho : transposeInverse₃ (dg s * κ g) = dg s * κ g := by rw [transposeInv_mul₅, tinv_dg_of_inv_eq_self s hsinv, hκt]
      have hc : t' * τ g * s = t * τ g := by rw [hst]; ac_rfl
      have heq : y * dg t * g = y * (dg t * y₁ * (dg t)⁻¹) * dg (t' * τ g) * (dg s * κ g) := by
        have hd : dg (t' * τ g) * dg s = dg t * dg (τ g) := by rw [← hm.dg.1, hc, hm.dg.1]
        conv_lhs => rw [hg]
        calc y * dg t * (y₁ * dg (τ g) * κ g) = y * (dg t * y₁ * (dg t)⁻¹) * (dg t * dg (τ g)) * κ g := by group
          _ = _ := by rw [← hd]; group
      have hu := h2 _ (t' * τ g) (dg s * κ g) hy₂ ho hpos
      have hp := hP s (κ g) hs1 hκt
      simp only at hp
      have hht : hh c t = hh c s * hh c t' := by rw [hst, torusCharacter_mul₂]
      show hh c (τ (y * dg t * g)) * evM P (κ (y * dg t * g)).val = hh c t * (hh c (τ g) * evM P (κ g).val)
      rw [heq, hu.1, hu.2, torusCharacter_mul₂, hp, hht, hh_eq_prod_pow_of_norm_eq_one c s hs1]
      ring
    · have e : F = fun g => cexp (∑ i : Fin n, ((c i.val).2 + ((((n : ℝ) - 1) / 2 - i.val : ℝ) : ℂ)) *
          (Real.log (τ g i).val : ℂ)) * MvPolynomial.eval (fun p : Fin n × Fin n => ((κ g).val p.1 p.2 : ℂ)) P := by
        funext g
        simp only [F]
        rw [torusCharacter_of_pos c (τ g) (h1 g).2.1]; rfl
      show IsSmoothOnRealGroup F
      rw [e]
      exact smooth_mul_fun (smo_comp_cexp (smooth_sum_fun _ fun i => smo_const_mul _ (hsm1 i))) (smo_mvPolynomial_eval P fun p => hsm2 p.1 p.2)
    · intro o ho
      have := h2 1 1 o uni_one ho (fun i => by show (0 : ℝ) < (((1 : Fin n → ℝˣ) i : ℝˣ) : ℝ); simp)
      rw [one_mul, diagonalUnit_one_eq_one, one_mul] at this
      show hh c (τ o) * evM P (κ o).val = evM P o.val
      rw [this.1, this.2, torusCharacter_one₂, one_mul]

end GeneralLinearForms.GodementJacquet.OrthogonalGroupPolynomialExtension
