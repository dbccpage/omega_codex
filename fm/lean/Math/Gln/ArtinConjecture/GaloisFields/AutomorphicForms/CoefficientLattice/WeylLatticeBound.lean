import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CoefficientLattice.WeightSum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CoefficientTransport
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open NumberField IsDedekindDomain AutomorphyLiftingStatement LocalLiftingRing
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.CoefficientPlaceEmbedding
variable {p : ℕ} [hp : Fact p.Prime]

def WeylLatticeCondition (ι : Ql p ≃+* ℂ) {N d : ℕ} (ξ0 : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (a : Fin N → ℤ) (X : GL (Fin d) ℂ) : Prop :=
  ∀ (g : GL (Fin N) (Ql p)) i j,
    let m : Ql p := ι.symm ((X.val * ξ0 (Matrix.GeneralLinearGroup.map ι.toRingHom g) * X⁻¹.val) i j)
    (∀ E : Cf p, (∀ r s, g.val r s ∈ E) → m ∈ E) ∧
    ((∀ r s, ‖g.val r s‖ ≤ 1 ∧ ‖g⁻¹.val r s‖ ≤ 1) → ‖m‖ ≤ 1) ∧
    ∀ t : Fin N → Ql p, g.val = Matrix.diagonal t → (Antitone fun r => ‖t r‖) → ‖m‖ ≤ ∏ r, ‖t r‖ ^ a r

def mu (ι : Ql p ≃+* ℂ) {N d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (X : GL (Fin d) ℂ) :
    GL (Fin N) (Ql p) →* Matrix (Fin d) (Fin d) (Ql p) :=
  (RingHom.mapMatrix ι.symm.toRingHom).toMonoidHom.comp
    ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.cjH X).comp (ξ.comp (Matrix.GeneralLinearGroup.map ι.toRingHom)))

theorem mu_apply (ι : Ql p ≃+* ℂ) {N d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (X : GL (Fin d) ℂ)
    (h : GL (Fin N) (Ql p)) (i j : Fin d) :
    mu ι ξ X h i j = ι.symm ((X.val * ξ (Matrix.GeneralLinearGroup.map ι.toRingHom h) * X⁻¹.val) i j) := rfl

def tw {N d : ℕ} (fl : Prop) [Decidable fl] (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ :=
  if fl then ξ.comp invTransposeHom₂ else ξ

def sg {N : ℕ} {R : Type} [CommRing R] (fl : Prop) [Decidable fl] : GL (Fin N) R →* GL (Fin N) R :=
  if fl then invTransposeHom₂ else MonoidHom.id _

theorem mu_tw (ι : Ql p ≃+* ℂ) {N d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (X : GL (Fin d) ℂ)
    (fl : Prop) [Decidable fl] (h : GL (Fin N) (Ql p)) (i j : Fin d) :
    mu ι (tw fl ξ) X h i j = mu ι ξ X (sg fl h) i j := by
  unfold tw sg
  split_ifs
  · rw [mu_apply, mu_apply, MonoidHom.comp_apply, ← map_invTransposeHom]
  · rfl

theorem integral_entries_of_integral_entries {N : ℕ} (fl : Prop) [Decidable fl] (h : GL (Fin N) (Ql p))
    (hh : ∀ r s, ‖h.val r s‖ ≤ 1 ∧ ‖(h⁻¹).val r s‖ ≤ 1) :
    ∀ r s, ‖(sg fl h).val r s‖ ≤ 1 ∧ ‖((sg fl h)⁻¹).val r s‖ ≤ 1 := by
  unfold sg
  split_ifs
  · intro r s
    show ‖(invTransposeHom₂ h).val r s‖ ≤ 1 ∧ ‖((invTransposeHom₂ h)⁻¹).val r s‖ ≤ 1
    rw [invTransposeHom_val, invTransposeHom_inv_val]
    exact ⟨(hh s r).2, (hh s r).1⟩
  · exact hh


theorem mu_mem (ι : Ql p ≃+* ℂ) {N d : ℕ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin N → ℤ} {X : GL (Fin d) ℂ}
    (hX : WeylLatticeCondition ι ξ a X) (fl : Prop) [Decidable fl] (E : Cf p) (h : GL (Fin N) (Ql p))
    (h1 : ∀ r s, h.val r s ∈ E) (h2 : ∀ r s, (h⁻¹).val r s ∈ E) (i j : Fin d) :
    mu ι (tw fl ξ) X h i j ∈ E := by
  rw [mu_tw]
  refine (hX (sg fl h) i j).1 E ?_
  unfold sg
  split_ifs
  · intro r s
    show (invTransposeHom₂ h).val r s ∈ E
    rw [invTransposeHom_val]
    exact h2 s r
  · exact h1

theorem mu_int (ι : Ql p ≃+* ℂ) {N d : ℕ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin N → ℤ} {X : GL (Fin d) ℂ}
    (hX : WeylLatticeCondition ι ξ a X) (fl : Prop) [Decidable fl] (h : GL (Fin N) (Ql p))
    (hh : ∀ r s, ‖h.val r s‖ ≤ 1 ∧ ‖(h⁻¹).val r s‖ ≤ 1) (i j : Fin d) :
    ‖mu ι (tw fl ξ) X h i j‖ ≤ 1 := by
  rw [mu_tw]
  exact (hX (sg fl h) i j).2.1 (integral_entries_of_integral_entries fl h hh)

def ReversalPermMatrix (N : ℕ) : GL (Fin N) (Ql p) :=
  ⟨(Fin.revPerm.toPEquiv).toMatrix, (Fin.revPerm.toPEquiv).toMatrix, by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [PEquiv.toMatrix_apply, Matrix.one_apply],
    by rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [PEquiv.toMatrix_apply, Matrix.one_apply]⟩

theorem norm_Pm_entry_bound (N : ℕ) : ∀ r s, ‖(ReversalPermMatrix (p := p) N).val r s‖ ≤ 1 ∧ ‖((ReversalPermMatrix (p := p) N)⁻¹).val r s‖ ≤ 1 := by
  intro r s
  constructor <;>
  · show ‖(Fin.revPerm.toPEquiv).toMatrix r s‖ ≤ 1
    rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp

theorem invTransposeHom_diagonal {N : ℕ} (u : Fin N → (Ql p)ˣ) :
    invTransposeHom₂ (SymplecticTransfer.dg u) = ReversalPermMatrix N * SymplecticTransfer.dg (fun r => (u (Fin.rev r))⁻¹) * (ReversalPermMatrix N)⁻¹ := by
  ext i j
  rw [invTransposeHom_val]
  show (Matrix.diagonal fun i => ((u i)⁻¹ : (Ql p)ˣ).val)ᵀ i j =
    (((Fin.revPerm.toPEquiv).toMatrix * Matrix.diagonal (fun r => ((u (Fin.rev r))⁻¹ : (Ql p)ˣ).val) *
      (Fin.revPerm.toPEquiv).toMatrix : Matrix (Fin N) (Fin N) (Ql p))) i j
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp [Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]


theorem mu_bound (ι : Ql p ≃+* ℂ) {N d : ℕ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin N → ℤ} {X : GL (Fin d) ℂ}
    (hX : WeylLatticeCondition ι ξ a X) (ha : ∀ r, a (Fin.rev r) = -a r) (u : Fin N → (Ql p)ˣ)
    (hu : Antitone fun r => ‖(u r : Ql p)‖) (fl : Prop) [Decidable fl] (x y : GL (Fin N) (Ql p))
    (hx : ∀ r s, ‖x.val r s‖ ≤ 1 ∧ ‖(x⁻¹).val r s‖ ≤ 1) (hy : ∀ r s, ‖y.val r s‖ ≤ 1 ∧ ‖(y⁻¹).val r s‖ ≤ 1)
    (i j : Fin d) : ‖mu ι (tw fl ξ) X (x * SymplecticTransfer.dg u * y) i j‖ ≤ ∏ r, ‖(u r : Ql p)‖ ^ a r := by
  have β0 : 0 ≤ ∏ r, ‖(u r : Ql p)‖ ^ a r := Finset.prod_nonneg fun r _ => zpow_nonneg (norm_nonneg _) _
  have key : ∀ i j, ‖mu ι ξ X (sg fl (SymplecticTransfer.dg u)) i j‖ ≤ ∏ r, ‖(u r : Ql p)‖ ^ a r := by
    unfold sg
    split_ifs
    · intro i j
      show ‖mu ι ξ X (invTransposeHom₂ (SymplecticTransfer.dg u)) i j‖ ≤ _
      rw [invTransposeHom_diagonal, map_mul, map_mul]
      have hv : ∀ i j, ‖mu ι ξ X (SymplecticTransfer.dg fun r => (u (Fin.rev r))⁻¹) i j‖ ≤ ∏ r, ‖(u r : Ql p)‖ ^ a r := by
        intro i j
        have hanti : Antitone fun r => ‖(((u (Fin.rev r))⁻¹ : (Ql p)ˣ) : Ql p)‖ := fun r r' hrr' => by
          simp only [Units.val_inv_eq_inv_val, norm_inv]
          exact inv_anti₀ (norm_pos_iff.2 (u _).ne_zero) (hu (Fin.rev_le_rev.2 hrr'))
        refine ((hX (SymplecticTransfer.dg fun r => (u (Fin.rev r))⁻¹) i j).2.2
          (fun r => (((u (Fin.rev r))⁻¹ : (Ql p)ˣ) : Ql p)) rfl hanti).trans (le_of_eq ?_)
        calc ∏ r, ‖(((u (Fin.rev r))⁻¹ : (Ql p)ˣ) : Ql p)‖ ^ a r
            = ∏ r, ‖(u (Fin.rev r) : Ql p)‖ ^ a (Fin.rev r) :=
              Finset.prod_congr rfl fun r _ => by
                rw [Units.val_inv_eq_inv_val, norm_inv, inv_zpow, ha, zpow_neg]
          _ = ∏ r, ‖(u r : Ql p)‖ ^ a r := Fintype.prod_equiv Fin.revPerm _ _ fun r => rfl
      have hP : ∀ i j, ‖mu ι ξ X (ReversalPermMatrix N) i j‖ ≤ 1 := fun i j => (hX (ReversalPermMatrix N) i j).2.1 (norm_Pm_entry_bound N)
      have hP' : ∀ i j, ‖mu ι ξ X (ReversalPermMatrix N)⁻¹ i j‖ ≤ 1 := fun i j => (hX (ReversalPermMatrix N)⁻¹ i j).2.1 (by
        intro r s
        have := norm_Pm_entry_bound (p := p) N r s
        rw [inv_inv]
        exact ⟨this.2, this.1⟩)
      have := mul_entry_le (mul_nonneg zero_le_one β0) zero_le_one (mul_entry_le zero_le_one β0 hP hv) hP' i j
      simpa using this
    · intro i j
      exact (hX (SymplecticTransfer.dg u) i j).2.2 _ rfl hu
  rw [mu_tw, map_mul, map_mul, map_mul, map_mul]
  have hx' : ∀ i j, ‖mu ι ξ X (sg fl x) i j‖ ≤ 1 := fun i j => (hX (sg fl x) i j).2.1 (integral_entries_of_integral_entries fl x hx)
  have hy' : ∀ i j, ‖mu ι ξ X (sg fl y) i j‖ ≤ 1 := fun i j => (hX (sg fl y) i j).2.1 (integral_entries_of_integral_entries fl y hy)
  have := mul_entry_le (mul_nonneg zero_le_one β0) zero_le_one (mul_entry_le zero_le_one β0 hx' key) hy' i j
  simpa using this

end ArtinGaloisProofs.CoefficientPlaceEmbedding
