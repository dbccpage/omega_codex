import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.HodgeTateTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
set_option autoImplicit false
open Matrix PadicHodge
open scoped TensorProduct

noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem N_leib (x y : Qp p ⊗[ℤ_[p]] Bst p) :
    BstMonodromy.baseChange (Qp p) (x * y) = BstMonodromy.baseChange (Qp p) x * y + x * BstMonodromy.baseChange (Qp p) y := by
  induction x with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add]; ring
  | tmul a f =>
    induction y with
    | zero => simp
    | add c d hc hd => rw [mul_add, map_add, hc, hd, map_add]; ring
    | tmul c g =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_add]
      congr 1
      simp [BstMonodromy, Polynomial.derivative_mul]
      ring

def monodromyKernel₂ (p : ℕ) [Fact p.Prime] : Subring (Qp p ⊗[ℤ_[p]] Bst p) where
  carrier := {x | BstMonodromy.baseChange (Qp p) x = 0}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := by
    change BstMonodromy.baseChange (Qp p) (x + y) = 0
    rw [map_add, show BstMonodromy.baseChange (Qp p) x = 0 from hx, show BstMonodromy.baseChange (Qp p) y = 0 from hy, add_zero]
  neg_mem' {x} hx := by
    change BstMonodromy.baseChange (Qp p) (-x) = 0
    rw [map_neg, show BstMonodromy.baseChange (Qp p) x = 0 from hx, neg_zero]
  one_mem' := by
    change BstMonodromy.baseChange (Qp p) 1 = 0
    rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul]
    simp [BstMonodromy]
  mul_mem' {x y} hx hy := by
    change BstMonodromy.baseChange (Qp p) (x * y) = 0
    rw [N_leib, show BstMonodromy.baseChange (Qp p) x = 0 from hx, show BstMonodromy.baseChange (Qp p) y = 0 from hy]
    simp

theorem det_mem_monodromyKernel {k : ℕ} (M : Matrix (Fin k) (Fin k) (Qp p ⊗[ℤ_[p]] Bst p)) (h : ∀ a b, M a b ∈ monodromyKernel₂ p) :
    M.det ∈ monodromyKernel₂ p := by
  let M' : Matrix (Fin k) (Fin k) (monodromyKernel₂ p) := fun a b => ⟨M a b, h a b⟩
  have e : M = M'.map (monodromyKernel₂ p).subtype := rfl
  have := RingHom.map_det (monodromyKernel₂ p).subtype M'
  rw [RingHom.mapMatrix_apply] at this
  rw [e, ← this]
  exact (M'.det).2

theorem lam_kerN (i : ℕ) (M : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) (h : M.map (BstMonodromy.baseChange (Qp p)) = 0) :
    (ArtinGalois.AutomorphyLiftingGlobalData.lam i M).map (BstMonodromy.baseChange (Qp p)) = 0 := by
  ext a b
  rw [Matrix.map_apply, Matrix.zero_apply]
  have hM : ∀ x y, M x y ∈ monodromyKernel₂ p := fun x y => by
    have := congrFun (congrFun h x) y
    simp only [Matrix.map_apply, Matrix.zero_apply] at this
    exact this
  exact det_mem_monodromyKernel _ fun c d => hM _ _

theorem act_exteriorPowerRep_lam {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B] (σ : Γ p → B →ₐ[R] B)
    (i : ℕ) (U : LRep p n) (g : Γ p) (X : Matrix (Fin n) (Fin n) (Qp p ⊗[R] B)) :
    act σ (ExteriorPowerRep i U) g (ArtinGalois.AutomorphyLiftingGlobalData.lam i X) = ArtinGalois.AutomorphyLiftingGlobalData.lam i (act σ U g X) := by
  simp only [act, val_LU_eq_lam]
  rw [lam_map, lam_map, ← lam_mul]

theorem isWeilDeligne_exteriorPowerRep {H : Subgroup (Γ p)} (i : ℕ) {U : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    (h : IsWeilDeligneRepOf H U r 0) : IsWeilDeligneRepOf H (ExteriorPowerRep i U) (fun g => ArtinGalois.AutomorphyLiftingGlobalData.lam i (r g)) 0 := by
  obtain ⟨hr, H', V, o, le, a1, a2, a3⟩ := h
  refine ⟨isRepL_exteriorPowerRep i hr, H', (lam_unit i V).unit, o, le, fun g hg => ?_, ?_, fun g hg a b d => ?_⟩
  · rw [IsUnit.unit_spec, act_exteriorPowerRep_lam, a1 g hg]
  · rw [IsUnit.unit_spec, Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
    rw [Matrix.map_zero _ (map_zero _), Matrix.mul_zero] at a2
    exact lam_kerN i _ a2
  · rw [IsUnit.unit_spec, act_exteriorPowerRep_lam, ← AlgHom.coe_pow, ← AlgHom.coe_pow, lam_map, lam_map, lam_map, ← lam_mul,
      AlgHom.coe_pow, AlgHom.coe_pow, a3 g hg a b d]

end ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
