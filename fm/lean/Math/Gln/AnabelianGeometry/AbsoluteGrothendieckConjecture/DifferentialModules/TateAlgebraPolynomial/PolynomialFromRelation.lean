import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.ModelVectors

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem mulVec_vm_sum_smul {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {m : ℕ}
    (B : Matrix (Fin r) (Fin r) S) (a : Fin m → R) (n : Fin m → Fin r → R) :
    B *ᵥ vectorMapRingHom ψ (∑ i, a i • n i) = ∑ i, ψ (a i) • B *ᵥ vectorMapRingHom ψ (n i) := by
  rw [vm_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vm_smul, Matrix.mulVec_smul]

theorem eq_of_mulVec_vm_eq {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (hψ : Function.Injective ψ)
    (B : Matrix (Fin r) (Fin r) S) (hB : IsUnit B.det) {w w' : Fin r → R}
    (h : B *ᵥ vectorMapRingHom ψ w = B *ᵥ vectorMapRingHom ψ w') : w = w' := by
  have hB' : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 hB
  have h2 : B⁻¹ *ᵥ (B *ᵥ vectorMapRingHom ψ w) = B⁻¹ *ᵥ (B *ᵥ vectorMapRingHom ψ w') := by rw [h]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec,
    Matrix.one_mulVec] at h2
  exact eq_of_vm_eq ψ hψ h2

theorem sh_mulVec_vm_of_relation (y : Point CC μ0 r) {R : Type} [CommRing R] (ψ : R →+* y.Ψ) (al : CC →+* R)
    (D : R → R) (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r) y.Ψ)
    (hal : ∀ c, ψ (al c) = algebraMap CC y.Ψ c) (hD : ∀ f, ψ (D f) = y.D (ψ f))
    (hB : y.Gauge B (A.map ψ)) (x l : CC) {m : ℕ} (n : Fin m → Fin r → R)
    (U : Matrix (Fin m) (Fin m) R)
    (hU : ∀ j, modelRingConnection D A (n j) - al x • n j = al l • ∑ i, U i j • n i) (j : Fin m) :
    y.sh x (B *ᵥ vectorMapRingHom ψ (n j)) = l • ∑ i, ψ (U i j) • B *ᵥ vectorMapRingHom ψ (n i) := by
  have h1 : B *ᵥ vectorMapRingHom ψ (al x • n j) = x • B *ᵥ vectorMapRingHom ψ (n j) := by
    rw [vm_smul, Matrix.mulVec_smul, hal, point_smul_eq_algebraMap_smul]
  rw [point_sh_apply, na_mulVec_vm_of_gauge y ψ D A B hD hB, ← h1, ← Matrix.mulVec_sub, ← vm_sub, hU j, vm_smul,
    Matrix.mulVec_smul, hal, ← point_smul_eq_algebraMap_smul, mulVec_vm_sum_smul]

theorem CP_charpoly_map_of_relation (y : Point CC μ0 r) {R : Type} [CommRing R] (ψ : R →+* y.Ψ) (al : CC →+* R)
    (D : R → R) (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r) y.Ψ)
    (hal : ∀ c, ψ (al c) = algebraMap CC y.Ψ c) (hD : ∀ f, ψ (D f) = y.D (ψ f))
    (hB : y.Gauge B (A.map ψ)) (x l : CC) (lam : ℝ) {m : ℕ} (n : Fin m → Fin r → R)
    (U : Matrix (Fin m) (Fin m) R)
    (hU : ∀ j, modelRingConnection D A (n j) - al x • n j = al l • ∑ i, U i j • n i)
    (hli : LinearIndependent y.Ψ (fun j => B *ᵥ vectorMapRingHom ψ (n j)))
    (hsp : (Submodule.span y.Ψ (Set.range (fun j => B *ᵥ vectorMapRingHom ψ (n j))) : Set (Fin r → y.Ψ)) =
      y.GrowthSpace₂ x lam)
    (hn : ∀ i j, ‖ψ (U i j)‖ ≤ 1) : y.IsGrowthSpaceCharPoly x lam l (U.charpoly.map ψ) :=
  ⟨m, fun j => B *ᵥ vectorMapRingHom ψ (n j), U.map ψ, hli, hsp,
    fun j => by simpa [Matrix.map_apply] using sh_mulVec_vm_of_relation y ψ al D A B hal hD hB x l n U hU j,
    fun i j => hn i j, (Matrix.charpoly_map U ψ).symm⟩

theorem linearIndependent_mulVec_vm_of_left_inverse {R S : Type} [CommRing R] [Field S] (ψ : R →+* S) {m : ℕ}
    (n : Fin m → Fin r → R) (L : Matrix (Fin m) (Fin r) R) (hL : ∀ j, L *ᵥ n j = Pi.single j 1)
    (B : Matrix (Fin r) (Fin r) S) (hB : IsUnit B.det) :
    LinearIndependent S (fun j => B *ᵥ vectorMapRingHom ψ (n j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hB' : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 hB
  have h1 : B *ᵥ (∑ j, g j • vectorMapRingHom ψ (n j)) = B *ᵥ 0 := by
    rw [mulVec_sum_smul, hg, Matrix.mulVec_zero]
  have h2 : ∑ j, g j • vectorMapRingHom ψ (n j) = 0 := (Matrix.mulVec_injective_iff_isUnit.2 hB') h1
  have h3 : L.map ψ *ᵥ (∑ j, g j • vectorMapRingHom ψ (n j)) = g := by
    rw [Matrix.mulVec_sum]
    funext i
    simp only [Matrix.mulVec_smul, ← vm_mulVec₂, hL, vm_single_one, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  intro i
  rw [← h3, h2, Matrix.mulVec_zero]; rfl

end
end AbsoluteGrothendieck.DifferentialModuleFamily
