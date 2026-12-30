import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.RowRecursion
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne cAt cont_cAt)
open ArtinGaloisProofs.WhittakerOfAverage (cAt_two)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

def recoverZ (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (Tm : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K) :
    Fin r × Fin (n - j - 1) → Q.x.K := (recoverColumnStep Q h hrj h2 Tm)^[n + r + 2] 0

def recoverY (h : r ≤ n) (Tm : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K) (zq : Fin r × Fin (n - j - 1) → Q.x.K) :
    (TYd n r j → Q.y.K) × (TYk n r j → Q.x.K) := (recoverRowStep Q h Tm zq)^[n] (0, 0)

def orbitMapLeftInverse (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)
    (Tm : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K) :
    (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))) :=
  (recoverLowerLeftCoords Q h hjn Tm (recoverY Q h Tm (recoverZ Q h hrj h2 Tm)),
    ((recoverY Q h Tm (recoverZ Q h hrj h2 Tm)).1, ((recoverY Q h Tm (recoverZ Q h hrj h2 Tm)).2, recoverZ Q h hrj h2 Tm)))

variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)

theorem recoverZ_eq (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : recoverZ Q h hrj h2 (OrbitalReindexedPoint Q h X yd yk z) = z := by
  have H : ∀ L : ℕ, ∀ p, rkZ (n := n) (r := r) (j := j) p < L →
      (recoverColumnStep Q h hrj h2 (OrbitalReindexedPoint Q h X yd yk z))^[L] 0 p = z p := by
    intro L
    induction L with
    | zero => intro p hp; omega
    | succ L ih =>
      intro p hp
      rw [Function.iterate_succ_apply']
      exact recoverColumnStep_eq Q h hrj h2 X yd yk z _ p fun p' hp' => ih p' (by omega)
  funext p
  exact H _ p (by
    unfold rkZ; have := p.2.isLt; have := p.1.isLt
    split_ifs <;> omega)

include hrj h2 in
theorem recoverY_eq (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : recoverY Q h (OrbitalReindexedPoint Q h X yd yk z) z = (yd, yk) := by
  have H : ∀ L : ℕ, (∀ d : TYd n r j, d.1.2.val < L → ((recoverRowStep Q h (OrbitalReindexedPoint Q h X yd yk z) z)^[L] (0, 0)).1 d = yd d) ∧
      (∀ e : TYk n r j, e.1.2.val < L → ((recoverRowStep Q h (OrbitalReindexedPoint Q h X yd yk z) z)^[L] (0, 0)).2 e = yk e) := by
    intro L
    induction L with
    | zero => exact ⟨fun d hd => absurd hd (Nat.not_lt_zero _), fun e he => absurd he (Nat.not_lt_zero _)⟩
    | succ L ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · intro d hd
        exact (recoverRowStep_Tb_eq Q h hrj h2 X yd yk z _ d.1.2
          (fun d' hd' => ih.1 d' (by have := Fin.lt_def.1 hd'; omega))
          (fun e' he' => ih.2 e' (by have := Fin.lt_def.1 he'; omega))).1 d rfl
      · intro e he
        exact (recoverRowStep_Tb_eq Q h hrj h2 X yd yk z _ e.1.2
          (fun d' hd' => ih.1 d' (by have := Fin.lt_def.1 hd'; omega))
          (fun e' he' => ih.2 e' (by have := Fin.lt_def.1 he'; omega))).2 e rfl
  have H' := H n
  refine Prod.ext (funext fun d => H'.1 d (by have := d.1.2.isLt; omega)) (funext fun e => H'.2 e (by have := e.1.2.isLt; omega))

theorem orbitMapLeftInverse_Tb (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : orbitMapLeftInverse Q h hrj h2 hjn (OrbitalReindexedPoint Q h X yd yk z) = (X, (yd, (yk, z))) := by
  simp only [orbitMapLeftInverse, recoverZ_eq Q h hrj h2, recoverY_eq Q h hrj h2, recoverLowerLeftCoords_Tb Q h hrj hjn]

end ArtinGaloisProofs.InertOrbitalIntegrability
