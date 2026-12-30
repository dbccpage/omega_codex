import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.BoundedFunctions
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

def U0 (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K := Q.uJ n r j X yd yk (fun _ => 0)
def NN (n r j : ℕ) (zz : Fin r × Fin (n - j - 1) → Q.x.K) (z : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Q.nZ n r j zz * Q.nCol n r j z

section U
variable (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)

theorem U_top (i c : Fin n) (hi : i.val < r) : U0 Q n r j X yd yk i c = if i = c then 1 else 0 := by
  by_cases h : i = c
  · simp [U0, QL.uJ, h]
  · simp only [U0, QL.uJ, Matrix.of_apply, if_neg h]
    rw [dif_neg (by omega), dif_neg (by omega)]
    split_ifs <;> rfl

theorem U_diag (i : Fin n) : U0 Q n r j X yd yk i i = 1 := by simp [U0, QL.uJ]

theorem U_zero (i c : Fin n) (hi : r ≤ i.val) (hc : c.val < i.val) (h : r ≤ c.val ∨ j ≤ i.val) :
    U0 Q n r j X yd yk i c = 0 := by
  have hne : i ≠ c := fun e => by subst e; omega
  simp only [U0, QL.uJ, Matrix.of_apply, if_neg hne]
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

theorem U_anti (hrj : r < j) (hjr : j + r ≤ n) (i c : Fin n) (hi : r ≤ i.val) (hic : i.val < c.val)
    (hk : ¬(j ≤ i.val ∧ n - r ≤ c.val)) : Q.σ (U0 Q n r j X yd yk i c) = -U0 Q n r j X yd yk i c := by
  have hne : i ≠ c := fun e => by subst e; omega
  simp only [U0, QL.uJ, Matrix.of_apply, if_neg hne]
  rw [dif_pos ⟨hi, by omega, hic⟩, dif_neg (by omega), map_mul, sig_d, sig_e]; ring

theorem conj_U0_lowerLeft_eq_neg (i c : Fin n) (hi : r ≤ i.val) (hij : i.val < j) (hc : c.val < r) :
    Q.σ (U0 Q n r j X yd yk i c) = -U0 Q n r j X yd yk i c := by
  have hne : i ≠ c := fun e => by subst e; omega
  simp only [U0, QL.uJ, Matrix.of_apply, if_neg hne]
  rw [dif_neg (by omega), dif_pos ⟨hi, hij, hc⟩, map_mul, sig_d, sig_e]; ring

theorem U0_apply_TYd_of_add_le (hrj : r < j) (hjr : j + r ≤ n) (d : TYd n r j) :
    U0 Q n r j X yd yk ⟨r + d.1.1.val, by have := d.1.1.isLt; omega⟩ ⟨r + d.1.2.val, by have := d.1.2.isLt; omega⟩ =
      Q.δv * Q.e.f (yd d) := by
  have h1 : d.1.1.val < d.1.2.val := d.2.1
  have h2 := d.2.2
  simp only [U0, QL.uJ, Matrix.of_apply]
  rw [if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), dif_pos ⟨by omega, by omega, by omega⟩,
    dif_neg (by omega)]
  simp only [Nat.add_sub_cancel_left, Fin.eta, Prod.mk.eta, Subtype.coe_eta]

theorem U0_apply_TYk_of_add_le (hrj : r < j) (hjr : j + r ≤ n) (e : TYk n r j) :
    U0 Q n r j X yd yk ⟨r + e.1.1.val, by have := e.1.1.isLt; omega⟩ ⟨r + e.1.2.val, by have := e.1.2.isLt; omega⟩ =
      yk e := by
  have h1 : e.1.1.val < e.1.2.val := e.2.1
  have h2 := e.2.2
  simp only [U0, QL.uJ, Matrix.of_apply]
  rw [if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), dif_pos ⟨by omega, by omega, by omega⟩,
    dif_pos (by omega)]
  simp only [Nat.add_sub_cancel_left, Fin.eta, Prod.mk.eta, Subtype.coe_eta]

theorem U_X (hrj : r < j) (hjr : j + r ≤ n) (p : Fin (j - r) × Fin r) :
    U0 Q n r j X yd yk ⟨r + p.1.val, by have := p.1.isLt; omega⟩ ⟨p.2.val, by have := p.2.isLt; omega⟩ =
      Q.δv * Q.e.f (X p) := by
  have h1 := p.1.isLt; have h2 := p.2.isLt
  simp only [U0, QL.uJ, Matrix.of_apply]
  rw [if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), dif_neg (by omega), dif_pos ⟨by omega, by omega, by omega⟩]
  simp only [Nat.add_sub_cancel_left, Fin.eta, Prod.mk.eta]

theorem U_det (hrj : r < j) : (U0 Q n r j X yd yk).det = 1 := by
  let b : Fin n → ℕ := fun i => if i.val < r then n + i.val else i.val
  have hb : (U0 Q n r j X yd yk).BlockTriangular b := by
    intro i c hlt
    simp only [b] at hlt
    by_cases hic : i = c
    · subst hic; exact absurd hlt (lt_irrefl _)
    simp only [U0, QL.uJ, Matrix.of_apply, if_neg hic]
    have := i.isLt; have := c.isLt
    split_ifs at hlt ⊢ <;> first | rfl | omega
  rw [hb.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have hsq : (U0 Q n r j X yd yk).toSquareBlock b a = 1 := by
    refine Matrix.ext fun ⟨i, hi⟩ ⟨c, hc⟩ => ?_
    rw [Matrix.one_apply]
    show U0 Q n r j X yd yk i c = _
    by_cases e : i = c
    · subst e; simp [U_diag]
    · have hbne : b i ≠ b c := fun h => e (by
        simp only [b] at h; apply Fin.ext; have := i.isLt; have := c.isLt; split_ifs at h <;> omega)
      exact absurd (hi.trans hc.symm) hbne
  rw [hsq, Matrix.det_one]
end U
end ArtinGaloisProofs.CoreIntegrability
