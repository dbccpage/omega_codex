import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.NonzeroUniformWeights.Basic

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.U1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

theorem u1_eproj {W : Type} [AddCommGroup W] [Module ℂ_[p] W]
    (A : Module.End ℂ_[p] W) (S : Finset ℤ) (k : ℤ)
    (hA : aeval A (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0)
    (h1 : ∀ φ, A φ = (k : ℂ_[p]) • φ → aeval A (u1_P p S k) φ = φ) :
    LinearMap.IsProj (Module.End.eigenspace A (k : ℂ_[p])) (aeval A (u1_P p S k)) :=
  ⟨fun x => Module.End.mem_eigenspace_iff.2 (GaloisTransport.apply_aeval_lagrange_basis A _ id (u1_nodal p A S k hA)
      (Finset.mem_insert_self _ _) x),
    fun x hx => h1 x (Module.End.mem_eigenspace_iff.1 hx)⟩

theorem u1_trace_inf {W : Type} [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W]
    (E Q : Module.End ℂ_[p] W) (U X : Submodule ℂ_[p] W) (hE : LinearMap.IsProj U E)
    (hQ : LinearMap.IsProj X Q) (hc : Commute E Q) :
    LinearMap.trace ℂ_[p] W (E * Q) = (Module.finrank ℂ_[p] (U ⊓ X : Submodule ℂ_[p] W) : ℂ_[p]) := by
  have h : LinearMap.IsProj (U ⊓ X) (E * Q) := by
    refine ⟨fun x => ⟨hE.map_mem _, ?_⟩, fun x hx => ?_⟩
    · rw [hc.eq, Module.End.mul_apply]
      exact hQ.map_mem _
    · rw [Module.End.mul_apply, hQ.map_id x hx.2, hE.map_id x hx.1]
  exact h.trace

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem u1_mem_iso (M V : Subgroup F) (χ : V →* ℂ_[p]ˣ) (φ : ContinuousPadicComplexHoms p M) :
    φ ∈ Iso p M V χ ↔ ∀ (v : V) (x y : M), (y : F) = v * x * (v : F)⁻¹ →
      (φ : M → ℂ_[p]) y = (χ v : ℂ_[p]) * (φ : M → ℂ_[p]) x := Iff.rfl

theorem u1_chi_coset (M V : Subgroup F) (χ : V →* ℂ_[p]ˣ) (hχ : ∀ m : V, (m : F) ∈ M → χ m = 1)
    (a b : V) (hab : a⁻¹ * b ∈ M.subgroupOf V) : χ a = χ b := by
  have h1 := hχ _ (Subgroup.mem_subgroupOf.1 hab)
  rw [map_mul, map_inv] at h1
  exact inv_mul_eq_one.1 h1

def u1_avg (M V : Subgroup F) [Fintype (V ⧸ M.subgroupOf V)] (χ : V →* ℂ_[p]ˣ)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M) :=
  (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹ •
    ∑ x : V ⧸ M.subgroupOf V, (((χ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) •
      c' ((Quotient.out x : V) : F)

theorem u1_c_apply (M : Subgroup F) (hM : M.Normal) (v : F) (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M))
    (hc : CSpecC p M v c) (φ : ContinuousPadicComplexHoms p M) (x : M) :
    (c φ : M → ℂ_[p]) x = (φ : M → ℂ_[p]) ⟨v * x * v⁻¹, hM.conj_mem _ x.2 v⟩ :=
  hc φ x _ rfl

theorem u1_avg_c (M V : Subgroup F) (hM : M.Normal) [Fintype (V ⧸ M.subgroupOf V)]
    (χ : V →* ℂ_[p]ˣ) (hχ : ∀ m : V, (m : F) ∈ M → χ m = 1)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hc' : ∀ x, CSpecC p M x (c' x)) (w : V) :
    c' (w : F) * u1_avg p M V χ c' = (χ w : ℂ_[p]) • u1_avg p M V χ c' := by
  unfold u1_avg
  rw [mul_smul_comm, smul_comm ((χ w : ℂ_[p])) ((Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹)]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  have hcomp : ∀ x : V ⧸ M.subgroupOf V, c' (w : F) * c' ((Quotient.out x : V) : F) =
      c' ((Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V)) : V) : F) := by
    intro x
    rw [conjPullback_mul_conjPullback p M hM (w : F) ((Quotient.out x : V) : F) _ _
      (c' (((Quotient.out x : V) : F) * (w : F))) (hc' _) (hc' _) (hc' _)]
    apply conjPullback_eq_of_inv_mul_mem p M hM c' hc'
    have e1 : (QuotientGroup.mk (Quotient.out x * w) : V ⧸ M.subgroupOf V) =
        Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    have e2 := QuotientGroup.eq.1 e1
    rw [Subgroup.mem_subgroupOf] at e2
    simpa [mul_assoc] using e2
  have hchi : ∀ x : V ⧸ M.subgroupOf V,
      χ (Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V))) = χ (Quotient.out x) * χ w := by
    intro x
    rw [← map_mul]
    symm
    apply u1_chi_coset p M V χ hχ
    have e1 : (QuotientGroup.mk (Quotient.out x * w) : V ⧸ M.subgroupOf V) =
        Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    exact QuotientGroup.eq.1 e1
  apply Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk w : V ⧸ M.subgroupOf V))
  intro x
  rw [mul_smul_comm, hcomp x, Equiv.coe_mulRight, hchi x, smul_smul]
  congr 1
  rw [mul_inv, Units.val_mul, mul_comm (((χ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]), ← mul_assoc,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem u1_avg_proj (M V : Subgroup F) (hM : M.Normal) [Fintype (V ⧸ M.subgroupOf V)]
    (χ : V →* ℂ_[p]ˣ) (hχ : ∀ m : V, (m : F) ∈ M → χ m = 1)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hc' : ∀ x, CSpecC p M x (c' x)) :
    LinearMap.IsProj (Iso p M V χ) (u1_avg p M V χ c') := by
  refine ⟨fun φ => (u1_mem_iso p M V χ _).2 fun v x y hxy => ?_, fun φ hφ => ?_⟩
  · rw [← hc' v (u1_avg p M V χ c' φ) x y hxy]
    have := congrArg (fun T : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M) => ((T φ : ContinuousPadicComplexHoms p M) : M → ℂ_[p]) x)
      (u1_avg_c p M V hM χ hχ c' hc' v)
    simpa using this
  · have hcv : ∀ v : V, c' (v : F) φ = (χ v : ℂ_[p]) • φ := by
      intro v
      apply Subtype.ext
      funext x
      rw [u1_c_apply p M hM _ _ (hc' _)]
      exact (u1_mem_iso p M V χ φ).1 hφ v x _ rfl
    have hne : (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    unfold u1_avg
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hcv, smul_smul]
    have h1 : ∀ x : V ⧸ M.subgroupOf V,
        (((χ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * (χ (Quotient.out x) : ℂ_[p]) = 1 := by
      intro x
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [h1, one_smul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul, inv_mul_cancel₀ hne, one_smul]

end

theorem twist_keeps_weight_multiplicity : TwistKeepsWeightMultiplicity p := by
  intro H0 F _ _ _ _ _ _ ρ hyp V M hVo hMo hMn hMV ψ ψ' hψ hψ'M hψ'Z Th hTh k hk
  obtain ⟨hfdM, -, -, ⟨S, hS⟩, hC⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p H0 F ρ hyp M hMn hMo
  choose c' hc' using fun x => (hC x).1
  have hcom : ∀ x, Commute Th (c' x) := fun x => (hC x).2.2 Th (c' x) hTh (hc' x)
  have : Finite (V ⧸ M.subgroupOf V) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ V M hVo hMo
  let _ : Fintype (V ⧸ M.subgroupOf V) := Fintype.ofFinite _
  have hS' := hS Th hTh
  obtain ⟨h1, h2, -⟩ := u1_proj p Th S k hS'
  have hE := u1_eproj p Th S k hS' h1
  have hce : ∀ x, Commute (aeval Th (u1_P p S k)) (c' x) := fun x =>
    u1_comm_aeval p Th (c' x) (hcom x) _
  have key : ∀ χ : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → χ m = 1) →
      (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V χ :
          Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) : ℂ_[p]) =
        (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹ * ∑ x : V ⧸ M.subgroupOf V,
          (((χ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
            LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S k) * c' ((Quotient.out x : V) : F)) := by
    intro χ hχ
    have hcA : Commute (aeval Th (u1_P p S k)) (u1_avg p M V χ c') := by
      unfold u1_avg
      exact (Commute.sum_right _ _ _ fun x _ => (hce _).smul_right _).smul_right _
    rw [← u1_trace_inf p _ _ _ _ hE (u1_avg_proj p M V hMn χ hχ c' hc') hcA]
    unfold u1_avg
    rw [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  have hmul : ∀ m : V, (m : F) ∈ M → (ψ * ψ') m = 1 := fun m hm => by
    rw [MonoidHom.mul_apply, hψ m hm, hψ'M m hm, mul_one]
  have hterm : ∀ x : V ⧸ M.subgroupOf V,
      ((((ψ * ψ') (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
          LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S k) * c' ((Quotient.out x : V) : F)) =
        (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
          LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S k) * c' ((Quotient.out x : V) : F)) := by
    intro x
    by_cases hx : ∃ m ∈ M, ((Quotient.out x : V) : F) * m ∈ GaloisEigenclassElements p ρ
    · obtain ⟨m, hm, hZm⟩ := hx
      have h3 := hψ'Z (Quotient.out x * ⟨m, hMV hm⟩) hZm
      rw [map_mul, hψ'M ⟨m, hMV hm⟩ hm, mul_one] at h3
      rw [MonoidHom.mul_apply, h3, mul_one]
    · push Not at hx
      rw [AbsoluteGrothendieck.SenOperatorFreeProP.Top.galois_weightSpaceTraceVanishing_holds p H0 F ρ hyp M hMn hMo k _ Th _ _ hk hTh (hc' _) h1 h2 hx,
        mul_zero, mul_zero]
  have e1 := key (ψ * ψ') hmul
  have e2 := key ψ hψ
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← e2] at e1
  exact_mod_cast e1

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.U1
