import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SatakeLocalReciprocity

theorem smooth_ell {F : DworkFamily.St.Fld} [NumberField F] {n e : ℕ} (he : 2 ≤ e) {w : RamanujanSelberg.Pl F}
    (ϖ : (w.adicCompletion F)ˣ) (ψ₀ : AddChar (ArtinGalois.FieldTowers.Res w) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.FieldTowers.Res w))
    (φ' : RamanujanSelberg.G F n → ℂ) (hϖ : RamanujanSelberg.Unif w ϖ)
    (hiso : ∀ (x : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers F)) (g : GL (Fin n) (w.adicCompletion F)),
      g.val = 1 + ϖ.val ^ (e - 1) • x.map (fun y => (y : w.adicCompletion F)) →
      ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = ψ₀ (Matrix.trace (β * x.map (IsLocalRing.residue _))) * φ' h) :
    IsOpen {k | ∀ g, φ' (g * RamanujanSelberg.finitePlaceEmbedding w k) = φ' g} := by
  let S : Subgroup (GL (Fin n) (w.adicCompletion F)) :=
    { carrier := {k | ∀ g, φ' (g * RamanujanSelberg.finitePlaceEmbedding w k) = φ' g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := ha (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  change IsOpen (↑S : Set (GL (Fin n) (w.adicCompletion F)))
  have hϖO : (ϖ.val : w.adicCompletion F) ∈ w.adicCompletionIntegers F := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    unfold RamanujanSelberg.Unif at hϖ
    rw [hϖ, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.2 (by norm_num)
  have hres : IsLocalRing.residue (w.adicCompletionIntegers F) ⟨ϖ.val, hϖO⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have h1 : Valued.v (((u⁻¹ : (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F) :
        w.adicCompletion F) ≤ 1 := ((u⁻¹ : (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F).2
    have h2 : (ϖ.val : w.adicCompletion F) *
        (((u⁻¹ : (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F) : w.adicCompletion F) = 1 := by
      have := congrArg (fun z : w.adicCompletionIntegers F => (z : w.adicCompletion F)) u.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one, hu] at this
      exact this
    have h3 := congrArg Valued.v h2
    unfold RamanujanSelberg.Unif at hϖ
    rw [map_mul, hϖ, map_one] at h3
    have h4 : WithZero.exp (-1 : ℤ) * Valued.v (((u⁻¹ : (w.adicCompletionIntegers F)ˣ) :
        w.adicCompletionIntegers F) : w.adicCompletion F) ≤ WithZero.exp (-1 : ℤ) :=
      mul_le_of_le_one_right' h1
    rw [h3, ← WithZero.exp_zero] at h4
    exact absurd (WithZero.exp_le_exp.1 h4) (by norm_num)
  have hV : IsOpen {g : GL (Fin n) (w.adicCompletion F) |
      ∀ i j, (ϖ.val ^ e)⁻¹ * (g.val - 1) i j ∈ w.adicCompletionIntegers F} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hc : Continuous fun g : GL (Fin n) (w.adicCompletion F) => (ϖ.val ^ e)⁻¹ * (g.val - 1) i j :=
      continuous_const.mul (((Units.continuous_val.sub continuous_const).matrix_elem i j))
    exact (Valued.isOpen_valuationSubring _).preimage hc
  refine Subgroup.isOpen_of_mem_nhds S (g := 1) (Filter.mem_of_superset (hV.mem_nhds ?_) ?_)
  · intro i j
    simp only [Units.val_one, sub_self, Matrix.zero_apply, mul_zero]
    exact zero_mem _
  · intro g hg h
    let X : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers F) :=
      Matrix.of fun i j => ⟨ϖ.val, hϖO⟩ * ⟨_, hg i j⟩
    have hpow : ϖ.val ^ (e - 1) * ϖ.val = ϖ.val ^ e := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hgX : g.val = 1 + ϖ.val ^ (e - 1) • X.map (fun y => (y : w.adicCompletion F)) := by
      refine Matrix.ext fun i j => ?_
      simp only [X, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
        MulMemClass.coe_mul, smul_eq_mul]
      rw [← mul_assoc, hpow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ϖ.ne_zero), one_mul,
        Matrix.sub_apply]
      ring
    have hX : X.map (IsLocalRing.residue _) = 0 := by
      refine Matrix.ext fun i j => ?_
      simp only [X, Matrix.map_apply, Matrix.of_apply, map_mul, hres, zero_mul, Matrix.zero_apply]
    show φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h
    rw [hiso X g hgX h, hX, mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one, one_mul]

end ArtinGaloisProofs.SatakeLocalReciprocity
