import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.LocalDivisibility

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped Classical MatrixGroups Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassCongruenceSubgroup
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {n : ℕ}

theorem sub1 (v : Pl ℚ) (γ : GL (Fin n) ℚ) (a b : Fin n) (B : AdeleComponentProperties ℚ) :
    ((gv v (rat γ)).val - 1) a b = algebraMap ℚ _ ((γ.val - 1) a b) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, (localComponent_rational_apply v γ a b B).1, map_sub]
  congr 1
  by_cases h : a = b
  · subst h; simp
  · simp [h]

theorem det_map_rat_real (γ : GL (Fin n) ℚ) : (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ).val.det = ((γ.val.det : ℚ) : ℝ) := by
  have : (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ).val = (algebraMap ℚ ℝ).mapMatrix γ.val := rfl
  rw [this, ← RingHom.map_det]; rfl

theorem fwd (B : AdeleComponentProperties ℚ) (C : AdelicGLComponentProperties ℚ n) (R : Set (Fin n)) (N : ℕ) (hN : N ≠ 0) (γ : GL (Fin n) ℚ) (hd : 0 < γ.val.det)
    (h : ∀ v : Pl ℚ, gv v (rat γ) ∈ KO v n ∧ ∀ a ∈ R, ∀ b, ‖((gv v (rat γ)).val - 1) a b‖ ≤ ‖(N : v.adicCompletion ℚ)‖) :
    ∃ σ, γ = SpecialLinearGroup.mapGL ℚ σ ∧ GaR R N σ := by
  have h1 : ∀ a b, ∃ z : ℤ, (z : ℚ) = γ.val a b := fun a b => (itg B _).1 fun v => by
    rw [← (localComponent_rational_apply v γ a b B).1]; exact (((C.ko v _).1 (h v).1) a b).1
  have h2 : ∀ a b, ∃ z : ℤ, (z : ℚ) = γ.inv a b := fun a b => (itg B _).1 fun v => by
    rw [← (localComponent_rational_apply v γ a b B).2]; exact (((C.ko v _).1 (h v).1) a b).2
  choose A hA using h1
  choose A' hA' using h2
  have eA : (Matrix.of A).map (Int.castRingHom ℚ) = γ.val := by ext a b; exact hA a b
  have eA' : (Matrix.of A').map (Int.castRingHom ℚ) = γ.inv := by ext a b; exact hA' a b
  have hm : Matrix.of A * Matrix.of A' = 1 := by
    apply Matrix.map_injective (Int.castRingHom ℚ).injective_int
    show (Matrix.of A * Matrix.of A').map (Int.castRingHom ℚ) = (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℚ)
    rw [Matrix.map_mul, eA, eA', γ.val_inv]
    simp
  have hu : IsUnit (Matrix.of A).det := IsUnit.of_mul_eq_one _ (by rw [← det_mul, hm, det_one])
  have hdet : (((Matrix.of A).det : ℤ) : ℚ) = γ.val.det := by
    rw [← eA]; exact (Int.castRingHom ℚ).map_det _
  have hp : 0 < (Matrix.of A).det := by rw [← hdet] at hd; exact_mod_cast hd
  have h1 : (Matrix.of A).det = 1 := by
    rcases Int.isUnit_iff.1 hu with h | h
    · exact h
    · omega
  refine ⟨⟨Matrix.of A, h1⟩, ?_, ?_⟩
  · ext a b
    exact (hA a b).symm
  · intro a ha b
    refine (cong B N hN _).1 fun v => ?_
    have := (h v).2 a ha b
    rw [sub1 v γ a b B] at this
    convert this using 3
    rw [Matrix.sub_apply, Matrix.sub_apply, ← hA a b]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]

theorem bwd (B : AdeleComponentProperties ℚ) (C : AdelicGLComponentProperties ℚ n) (R : Set (Fin n)) (N : ℕ) (hN : N ≠ 0) (σ : SpecialLinearGroup (Fin n) ℤ) (hσ : GaR R N σ)
    (v : Pl ℚ) : gv v (rat (SpecialLinearGroup.mapGL ℚ σ)) ∈ KO v n ∧
      ∀ a ∈ R, ∀ b, ‖((gv v (rat (SpecialLinearGroup.mapGL ℚ σ))).val - 1) a b‖ ≤ ‖(N : v.adicCompletion ℚ)‖ := by
  refine ⟨(C.ko v _).2 fun a b => ⟨?_, ?_⟩, fun a ha b => ?_⟩
  · rw [(localComponent_rational_apply v _ a b B).1]
    exact (itg B _).2 ⟨σ.val a b, rfl⟩ v
  · rw [(localComponent_rational_apply v _ a b B).2]
    refine (itg B _).2 ⟨(σ⁻¹).val a b, ?_⟩ v
    have : (SpecialLinearGroup.mapGL ℚ σ).inv = (SpecialLinearGroup.mapGL ℚ σ⁻¹).val := by
      rw [map_inv]; rfl
    rw [this]; rfl
  · rw [sub1 v _ a b B]
    have := (cong B N hN _).2 (hσ a ha b) v
    convert this using 3
    rw [Matrix.sub_apply, Matrix.sub_apply]
    have e : (SpecialLinearGroup.mapGL ℚ σ).val a b = ((σ.val a b : ℤ) : ℚ) := rfl
    rw [e]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.RealPlaceAdelicEmbedding → ClassicalMaassForms.St_q0 → ClassicalMaassForms.St_y2 := by
  intro hb hg hq n τ R N γ hN
  obtain ⟨e, -⟩ := hg ℚ τ
  have hr := (hq n τ e).2.2.2.2.2.1
  have B := hb.bas ℚ
  have C := hb.cmp ℚ n
  constructor
  · rintro ⟨h0, h⟩
    rw [hr, det_map_rat_real] at h0
    exact fwd B C R N hN γ (by exact_mod_cast h0) h
  · rintro ⟨σ, rfl, hσ⟩
    refine ⟨?_, bwd B C R N hN σ hσ⟩
    rw [hr, det_map_rat_real]
    have : (SpecialLinearGroup.mapGL ℚ σ).val.det = 1 := by
      have : (SpecialLinearGroup.mapGL ℚ σ).val = (σ.map (Int.castRingHom ℚ)).val := rfl
      rw [this]; exact (σ.map (Int.castRingHom ℚ)).2
    rw [this]; norm_num

end GeneralLinearForms.Proofs₂.MaassCongruenceSubgroup
