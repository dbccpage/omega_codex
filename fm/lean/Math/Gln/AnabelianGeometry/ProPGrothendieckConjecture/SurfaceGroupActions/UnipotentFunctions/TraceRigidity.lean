import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.JordanDecomposition

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix Polynomial C
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem trace_conj_aeval_eq {Θ : Fam p X.E} (r : IsRigidFamily₃ Θ) {ρ : X.E →* Matrix ι ι ℚ_[p]} (h : IsVirtuallyOuterRep ρ) (g : ℂ_[p][X]) (B : Matrix ι ι ℂ_[p])
    (b : (∃ q, B = bc (ρ (X.j q))) ∨ ∀ T θ : Matrix ι ι ℂ_[p], T.charpoly = (Θ ι ρ).charpoly → T * θ = θ * T + θ → Commute (aeval T g) θ) {e} (m : e ∈ X.G) :
    (B * (bc (ρ e) * aeval (Θ ι ρ) g * bc (ρ e⁻¹))).trace = (B * aeval (Θ ι ρ) g).trace := by
  have v : ∀ T : Matrix ι ι ℂ_[p], MvPolynomial.eval (fun x => T x.1 x.2) (B.map MvPolynomial.C * aeval (mvPolynomialX ι ι ℂ_[p]) g).trace = (B * aeval T g).trace := fun T => by
    have := aeval_algHom_apply (MvPolynomial.aeval (R := ℂ_[p]) fun x : ι × ι => T x.1 x.2).mapMatrix (mvPolynomialX ι ι ℂ_[p]) g
    rw [mvPolynomialX_mapMatrix_aeval] at this
    rw [this]
    simp [trace, mul_apply]
  have := r ι ρ _ h (fun T θ c k s => by
    rw [v, v]
    obtain ⟨u, w, z⟩ := exists_conj_add_of_commutator_eq_self s
    rw [← (Units.mul_inv_eq_iff_eq_mul u).2 (mul_aeval_eq_aeval_mul_of_semiconj w.symm g)]
    rcases b with ⟨q, rfl⟩ | b
    · rw [← mul_assoc, ← mul_assoc, (z _ (k (ρ (X.j q)) ⟨q, rfl⟩).2).eq, trace_mul_comm, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    · rw [← (z _ (b T θ c s)).eq, Units.mul_inv_cancel_right]) e m
  rw [v, v] at this
  rw [← this, mul_aeval_eq_aeval_mul_of_semiconj (a := bc (ρ e) * Θ ι ρ * bc (ρ e⁻¹)) (by rw [mul_assoc _ _ (bc (ρ e)), bc_inv_mul_bc, mul_one]), mul_assoc _ (bc (ρ e)), mul_eq_one_comm.1 (bc_inv_mul_bc ρ e), mul_one]
theorem commute_bc_aeval {Θ : Fam p X.E} (r : IsRigidFamily₃ Θ) {ρ : X.E →* Matrix ι ι ℚ_[p]} (h : IsVirtuallyOuterRep ρ) (g : ℂ_[p][X])
    (b : ∀ T θ : Matrix ι ι ℂ_[p], T.charpoly = (Θ ι ρ).charpoly → T * θ = θ * T + θ → Commute (aeval T g) θ) {e} (m : e ∈ X.G) : Commute (bc (ρ e)) (aeval (Θ ι ρ) g) := by
  have : bc (ρ e) * aeval (Θ ι ρ) g * bc (ρ e⁻¹) = aeval (Θ ι ρ) g := Matrix.ext fun i j => by simpa [trace_single_mul] using trace_conj_aeval_eq r h g (single j i 1) (.inr b) m
  show _ = _
  conv_rhs => rw [← this, mul_assoc, bc_inv_mul_bc, mul_one]
theorem jd_holds₂ : JordanDecomposition₂ := fun p _ X Θ nt => by
  choose ν h using fun (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]) => exists_jordan_decomposition (Θ ι ρ)
  refine ⟨ν, h, ⟨fun ρ _ => ?_, fun ι κ _ _ _ _ ρ ρ' c c' => ⟨fun A e => (h ι ρ).nat (h κ ρ') ((nt.2 ι κ ρ ρ' c c').1 A e), fun r e => ?_⟩⟩, fun r ι _ _ ρ a e m => ?_⟩
  · simpa [trace] using (isNilpotent_trace_of_isNilpotent (h _ ρ).1).eq_zero
  · simpa using (h _ r).nat ((h ι ρ).jordanNilpotentPart_kronecker_sum (h κ ρ')) (A := 1) (by rw [(nt.2 ι κ ρ ρ' c c').2 r e, one_mul, mul_one])
  obtain ⟨f, -, w⟩ := exists_polynomial_isFunctionalCalculus id (Θ ι ρ).charpoly_monic.ne_zero
  have := commute_bc_aeval r a (Polynomial.X - f) (fun T θ c s => matrix_ext_of_generalizedEigenvectors T fun z v g => ?_) m
  · rwa [map_sub, aeval_X, show aeval (Θ ι ρ) f = Θ ι ρ - ν ι ρ by simpa using (w _ _ (aeval_self_charpoly _)).nat (h ι ρ).fc (A := 1) (by simp), sub_sub_cancel] at this
  have u := w _ T (c ▸ aeval_self_charpoly T)
  rw [map_sub, aeval_X, sub_mul, mul_sub, s, sub_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec _ (aeval T f), u _ _ (g.shift s), ← mulVec_mulVec _ _ (aeval T f), u _ _ g, mulVec_smul]
  simp [add_smul]
end ProPGrothendieck.SurfaceGroupOuterActions.K
