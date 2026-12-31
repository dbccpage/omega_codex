import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.LocalConditionTransport
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section qfin
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem isComplete_baseRing_quotient_addPow (h𝔟 : 𝔟 ≠ ⊤) : IsCompleteNoetherianLocal₅ p (S.B.R ⧸ AnnihilatingIdeal S 𝔟) := by
  refine completeLocal_quotient (complete_baseRing S) _ fun h => ?_
  have h1 : 𝔟 ≤ IsLocalRing.maximalIdeal S.B.R := IsLocalRing.le_maximalIdeal h𝔟
  have h2 : Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)} ≤ IsLocalRing.maximalIdeal S.B.R :=
    Ideal.span_singleton_le_iff_mem _ |>.2 (Ideal.pow_mem_of_mem _ (p_mem_max S) _ (by omega))
  have := sup_le h1 h2
  unfold AnnihilatingIdeal at h; rw [h] at this
  exact (IsLocalRing.maximalIdeal.isMaximal S.B.R).ne_top (top_le_iff.1 this)

theorem tn_matrix_eq_of_congr (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {k : ℕ} (e : Matrix (Fin p) (Fin p) (A0 S))
    (e1 : Matrix (Fin p) (Fin p) (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m)))
    (he : e1.map (Ideal.Quotient.factor (le1 S 𝔟 k)) = e.map (Ideal.Quotient.factor (le0 S 𝔟)))
    (x : GradedQuotientModule S 𝔟) :
    (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree k) (tn e x)).map (fun a => (a : S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m))) =
      io S 𝔟 k x • e1 := by
  ext a b
  have h1 := congrFun (congrFun he a) b
  simp only [Matrix.map_apply] at h1
  have := act S 𝔟 hfree (e1 a b) (e a b) h1 x
  simp only [Matrix.map_apply, entrywiseAddEquiv_apply, Matrix.smul_apply, smul_eq_mul]
  show (gradedModuleAddEquiv S 𝔟 hfree k (e a b • x) : S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m)) = _
  rw [← this, Submodule.coe_smul, smul_eq_mul, gradedModuleAddEquiv_coe, mul_comm]

theorem twistedLift_auxiliaryPrimeCondition (h𝔟 : 𝔟 ≠ ⊤) (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) (hPF : ProjFacts) {j : ℕ}
    (hj : S.m ≤ j) (ρ'' σq1 : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m))) (hl'' : IsLift S.δ S.s S.F ρ'')
    {φ τ : G} (hφk : φ ∈ Gal (kF S.δ S.F)) (hφs : φ S.s ≠ S.s) {d0 : S.B.R}
    (hd0 : d0 - 1 ∈ pa p S.m S.𝔞) (et : Matrix (Fin p) (Fin p) (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m)))
    (het : IsProj (σq1 φ) et) (hτ : (σq1 τ).val = 1 + (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)) d0 - 1) • et)
    (hφC : push (Ideal.Quotient.factor (le1 S 𝔟 j)) σq1 φ = push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb φ)
    (hφj : push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) ρ'' φ =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) σq1 φ)
    (e : Matrix (Fin p) (Fin p) (A0 S)) (he : IsProj (S.rb φ) e) (x : GradedQuotientModule S 𝔟)
    (hρτ : (ρ'' τ).val = op ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))))
      (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) (tn e x)) * (σq1 τ).val) :
    ∃ d, d - 1 ∈ pa p S.m S.𝔞 ∧ IsTameProjectorForm (ρ'' φ) (ρ'' τ) (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)) d) := by
  have hm1 : 1 ≤ S.m := by unfold NewtonLiftingData.m; omega
  have hC := isComplete_baseRing_quotient_addPow S 𝔟 h𝔟
  obtain ⟨e0, -, -, huniq⟩ := (hPF p S.δ S.s S.F _ (push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb)
    S.mod.p7 S.mod.ok hC (push_isLift _ (Ideal.Quotient.factor_surjective _) S.mod.lift)).1 φ hφk hφs
  have h1 := isProj_map _ (Ideal.Quotient.factor_surjective (le1 S 𝔟 j)) het
  have h2 := isProj_map _ (Ideal.Quotient.factor_surjective (le0 S 𝔟)) he
  have hφC' : Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor (le1 S 𝔟 j)) (σq1 φ) =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb φ := hφC
  rw [hφC'] at h1
  have hee : et.map (Ideal.Quotient.factor (le1 S 𝔟 j)) = e.map (Ideal.Quotient.factor (le0 S 𝔟)) := by
    rw [huniq _ h1, huniq _ h2]
  obtain ⟨e2, -, he2, -⟩ := (hPF p S.δ S.s S.F _ ρ'' S.mod.p7 S.mod.ok (isComplete_baseRing_quotient_level S 𝔟 h𝔟 (by omega)) hl'').1 φ
    hφk hφs
  have hcong := proj_cong hPF (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m)))
    (Ideal.Quotient.factor_surjective _) S.mod.p7 S.mod.ok (isComplete_baseRing_quotient_level S 𝔟 h𝔟 (by omega : 1 ≤ j))
    (push_isLift _ (Ideal.Quotient.factor_surjective _) hl'') hφk hφs rfl hφj.symm he2 het
  have hmem : ∀ a b, e2 a b - et a b ∈ (FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))) := by
    intro a b
    have := congrFun (congrFun hcong a) b
    simp only [Matrix.map_apply] at this
    exact ker_mem S 𝔟 (Nat.le_add_right j S.m) this
  obtain ⟨⟨a0, ha0⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  set ξ := io S 𝔟 j (Submodule.Quotient.mk ⟨a0, ha0⟩) with hξ
  have hξJ : ξ ∈ (FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))) := gradedEmbedding_mem_transitionKernel S 𝔟 j _
  have hξv : ξ = Ideal.Quotient.mk _ ((p : S.B.R) ^ j * a0) := gradedEmbedding_mk S 𝔟 j _
  refine ⟨d0 + (p : S.B.R) ^ j * a0, ?_, e2, he2, ?_⟩
  · rw [add_sub_right_comm]
    exact Ideal.add_mem _ hd0 (pa_antitone S.𝔞 hj (mem_powMulIdeal_iff.2 ⟨a0, ha0, rfl⟩))
  · have hJJ : ∀ y ∈ (FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))), ξ * y = 0 := by
      intro y hy
      have := Ideal.mul_mem_mul hξJ hy
      rw [Jk_mul_Jk_eq_bot S 𝔟 (by omega), Ideal.mem_bot] at this
      exact this
    have hξd : ξ * (Ideal.Quotient.mk _ d0 - 1) = 0 := by
      rw [mul_comm]; exact dm1_mul S 𝔟 hd0 hξJ
    rw [hρτ, op_val, tn_matrix_eq_of_congr S 𝔟 hfree e et hee, hτ, map_add, ← hξv]
    have key : (1 + ξ • et) * (1 + (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)) d0 - 1) • et) =
        1 + (ξ + (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)) d0 - 1)) • et := by
      rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
        het.1, smul_smul, hξd, zero_smul, add_zero, add_smul]
      abel
    rw [key, show Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)) d0 + ξ - 1 =
      ξ + (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)) d0 - 1) by ring]
    congr 1
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← sub_eq_zero, ← mul_sub, add_mul]
    have hy : et a b - e2 a b ∈ (FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))) := by
      have := Ideal.neg_mem_iff _ |>.2 (hmem a b)
      rwa [neg_sub] at this
    rw [hJJ _ hy, dm1_mul S 𝔟 hd0 hy, add_zero]

end qfin
end ArtinGaloisProofs.LiftingIterationStep
