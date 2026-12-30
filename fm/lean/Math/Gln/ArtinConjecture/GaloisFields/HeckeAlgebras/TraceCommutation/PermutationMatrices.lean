import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ModuloQMinusOne.MonomialMatrices
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ModuloQMinusOne.MonomialCosets
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ModuloQMinusOne.OrbitsConvolution
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceMapHeckeCommute
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44
variable {x : LocalCorrespondence.LF} {n : ℕ}

def pm (σ : Equiv.Perm (Fin n)) : G x n :=
  ⟨Matrix.of fun a b => if σ b = a then 1 else 0, Matrix.of fun a b => if σ a = b then 1 else 0,
    by
      ext p q
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm p)]
      · simp [Matrix.one_apply]
      · intro c _ hc
        rw [Matrix.of_apply, if_neg (fun h => hc (by rw [← h, Equiv.symm_apply_apply])), zero_mul]
      · simp,
    by
      ext p q
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ p)]
      · simp [Matrix.one_apply, eq_comm]
      · intro c _ hc
        rw [Matrix.of_apply, if_neg (Ne.symm hc), zero_mul]
      · simp⟩

def te (ϖ : x.Kˣ) (e : Fin n → ℤ) : G x n := diagonalGL₂ fun a => ϖ ^ e a

theorem permMatrix_val₂ (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (pm (x := x) σ).val a b = if σ b = a then 1 else 0 := rfl

theorem torusElement_val (ϖ : x.Kˣ) (e : Fin n → ℤ) :
    (te ϖ e).val = Matrix.diagonal fun a => ((ϖ ^ e a : x.Kˣ) : x.K) := rfl

theorem torusElement_mul_permMatrix_val (ϖ : x.Kˣ) (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (te ϖ e * pm σ).val a b = if σ b = a then ((ϖ ^ e a : x.Kˣ) : x.K) else 0 := by
  rw [Units.val_mul, torusElement_val, Matrix.diagonal_mul, permMatrix_val₂]
  split_ifs <;> simp

theorem pt_val (ϖ : x.Kˣ) (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (pm σ * te ϖ e).val a b = if σ b = a then ((ϖ ^ e b : x.Kˣ) : x.K) else 0 := by
  rw [Units.val_mul, torusElement_val, Matrix.mul_diagonal, permMatrix_val₂]
  split_ifs <;> simp

theorem pm_one : pm (x := x) (1 : Equiv.Perm (Fin n)) = 1 :=
  Units.ext (Matrix.ext fun a b => by simp [permMatrix_val₂, Matrix.one_apply, eq_comm])

theorem torusElement_zero (ϖ : x.Kˣ) : te ϖ (0 : Fin n → ℤ) = 1 :=
  Units.ext (by simp [torusElement_val])

theorem te_add_eq_mul (ϖ : x.Kˣ) (e e' : Fin n → ℤ) : te ϖ (e + e') = te ϖ e * te ϖ e' :=
  Units.ext (by
    rw [Units.val_mul, torusElement_val, torusElement_val, torusElement_val, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    rw [Pi.add_apply, _root_.zpow_add, Units.val_mul])

theorem te_inv_eq_te_neg (ϖ : x.Kˣ) (e : Fin n → ℤ) : (te ϖ e)⁻¹ = te ϖ (-e) :=
  inv_eq_of_mul_eq_one_right (by rw [← te_add_eq_mul, add_neg_cancel, torusElement_zero])

theorem permMatrix_mul₄ (σ τ : Equiv.Perm (Fin n)) : pm (x := x) σ * pm τ = pm (σ * τ) :=
  Units.ext (Matrix.ext fun a b => by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (τ b)]
    · rw [permMatrix_val₂, permMatrix_val₂, permMatrix_val₂, if_pos rfl, mul_one]
      exact if_congr Iff.rfl rfl rfl
    · intro c _ hc; simp [permMatrix_val₂, Ne.symm hc]
    · simp)

theorem permMatrix_inv₂ (σ : Equiv.Perm (Fin n)) : (pm (x := x) σ)⁻¹ = pm σ⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [permMatrix_mul₄, mul_inv_cancel, pm_one])

theorem pm_mul_te_eq_te_mul_pm (ϖ : x.Kˣ) (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    pm σ * te ϖ e = te ϖ (fun a => e (σ.symm a)) * pm σ :=
  Units.ext (Matrix.ext fun a b => by
    rw [pt_val, torusElement_mul_permMatrix_val]
    split_ifs with h
    · subst h; simp
    · rfl)

theorem monomial_torusElement_mul_permMatrix (ϖ : x.Kˣ) (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : Mono ϖ (te ϖ e * pm σ) := by
  refine ⟨σ, fun b => e (σ b), fun a b => ?_⟩
  rw [torusElement_mul_permMatrix_val]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem monomial_torusElement₂ (ϖ : x.Kˣ) (e : Fin n → ℤ) : Mono ϖ (te ϖ e) := by
  have := monomial_torusElement_mul_permMatrix ϖ e 1
  rwa [pm_one, mul_one] at this

theorem monomial_permMatrix (ϖ : x.Kˣ) (σ : Equiv.Perm (Fin n)) : Mono ϖ (pm (x := x) σ) := by
  have := monomial_torusElement_mul_permMatrix ϖ 0 σ
  rwa [torusElement_zero, one_mul] at this

theorem mono_cases {ϖ : x.Kˣ} {g : G x n} (h : Mono ϖ g) : ∃ e σ, g = te ϖ e * pm σ := by
  obtain ⟨s, e, hg⟩ := h
  refine ⟨fun a => e (s.symm a), s, Units.ext (Matrix.ext fun a b => ?_)⟩
  rw [hg, torusElement_mul_permMatrix_val]
  split_ifs with h
  · subst h; simp
  · rfl

theorem zpow_inj' {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {a b : ℤ}
    (h : ((ϖ ^ a : x.Kˣ) : x.K) = ((ϖ ^ b : x.Kˣ) : x.K)) : a = b := by
  have h1 := congrArg (fun z => Valued.v z) h
  simp only [v_zpow hϖ, WithZero.exp_inj] at h1
  omega

theorem torusElement_mul_permMatrix_inj {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {e e' : Fin n → ℤ} {σ σ' : Equiv.Perm (Fin n)}
    (h : te ϖ e * pm σ = te ϖ e' * pm σ') : e = e' ∧ σ = σ' := by
  have hv : ∀ a b, (te ϖ e * pm σ).val a b = (te ϖ e' * pm σ').val a b := fun a b => by rw [h]
  have hs : σ = σ' := Equiv.ext fun b => by
    have h1 := hv (σ b) b
    rw [torusElement_mul_permMatrix_val, torusElement_mul_permMatrix_val, if_pos rfl] at h1
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h1
    exact Units.ne_zero _ h1
  subst hs
  refine ⟨funext fun a => ?_, rfl⟩
  have h1 := hv a (σ.symm a)
  rw [torusElement_mul_permMatrix_val, torusElement_mul_permMatrix_val, if_pos (by simp), if_pos (by simp)] at h1
  exact zpow_inj' hϖ h1

def PreservesBlocks₂ (i : ℕ) (σ : Equiv.Perm (Fin n)) : Prop := ∀ b : Fin n, b.val < i → (σ b).val < i

theorem te_mul_pm_mem_KO_iff {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {e : Fin n → ℤ} {σ : Equiv.Perm (Fin n)} :
    te ϖ e * pm σ ∈ RamanujanSelberg.KO x.v n ↔ e = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_integralGL_iff_entries.1 h
    funext a
    have k1 := h1 a (σ.symm a)
    have k2 := h2 (σ.symm a) a
    rw [torusElement_mul_permMatrix_val, if_pos (by simp), v_zpow hϖ] at k1
    rw [_root_.mul_inv_rev, permMatrix_inv₂, te_inv_eq_te_neg, pt_val, if_pos (by simp [Equiv.Perm.inv_def]), v_zpow hϖ] at k2
    rw [← WithZero.exp_zero, WithZero.exp_le_exp] at k1 k2
    simp only [Pi.neg_apply, neg_neg] at k2
    show e a = 0
    omega
  · rintro rfl
    rw [torusElement_zero, one_mul, mem_integralGL_iff_entries]
    refine ⟨fun p q => ?_, fun p q => ?_⟩
    · rw [permMatrix_val₂]; split_ifs <;> simp
    · rw [permMatrix_inv₂, permMatrix_val₂]; split_ifs <;> simp

theorem torusElement_mul_permMatrix_mem_parahoric_iff {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {e : Fin n → ℤ} {σ : Equiv.Perm (Fin n)} :
    te ϖ e * pm σ ∈ J1g (x := x) (n := n) i ↔ e = 0 ∧ PreservesBlocks₂ i σ := by
  rw [mem_parahoricSubgroup, te_mul_pm_mem_KO_iff hϖ]
  refine and_congr_right fun he => ?_
  subst he
  rw [torusElement_zero, one_mul]
  constructor
  · intro h b hb
    by_contra hne
    have := h.2 (σ b) b (by omega) hb
    rw [permMatrix_val₂, if_pos rfl, map_one] at this
    exact lt_irrefl _ this
  · intro h
    refine ⟨fun p q => ?_, fun p q hp hq => ?_⟩
    · rw [permMatrix_val₂]; split_ifs <;> simp
    · have := h q hq
      rw [permMatrix_val₂, if_neg (fun e => by subst e; omega)]
      simp

theorem permMatrix_level_criterion {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {σ : Equiv.Perm (Fin n)} :
    pm (x := x) σ ∈ J1g (x := x) (n := n) i ↔ PreservesBlocks₂ i σ := by
  have := torusElement_mul_permMatrix_mem_parahoric_iff (i := i) hϖ (e := (0 : Fin n → ℤ)) (σ := σ)
  rwa [torusElement_zero, one_mul, eq_self_iff_true, true_and] at this

theorem preservesBlocks_one (i : ℕ) : PreservesBlocks₂ i (1 : Equiv.Perm (Fin n)) := fun _ h => h

theorem preservesBlocks_mul {i : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : PreservesBlocks₂ i σ) (h' : PreservesBlocks₂ i τ) : PreservesBlocks₂ i (σ * τ) :=
  fun b hb => h _ (h' b hb)

theorem preservesBlocks_inv {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {σ : Equiv.Perm (Fin n)} (h : PreservesBlocks₂ i σ) : PreservesBlocks₂ i σ⁻¹ := by
  have := (J1g (x := x) (n := n) i).inv_mem ((permMatrix_level_criterion hϖ).2 h)
  rw [permMatrix_inv₂] at this
  exact (permMatrix_level_criterion hϖ).1 this

theorem permMatrix_inv_mul_torusElement_mul_permMatrix (ϖ : x.Kˣ) (e : Fin n → ℤ) (σ τ : Equiv.Perm (Fin n)) :
    (pm τ)⁻¹ * (te ϖ e * pm σ) = te ϖ (fun a => e (τ a)) * pm (τ⁻¹ * σ) := by
  rw [permMatrix_inv₂, ← mul_assoc, pm_mul_te_eq_te_mul_pm, mul_assoc, permMatrix_mul₄]
  rfl

end ArtinGaloisProofs.TraceMapHeckeCommute
