import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.Top.HomotopyCayleyHamilton groupCohomology

section
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

def cochainChainPairing {m : ℕ} (c : (Fin m → G) → Module.Dual k V) : ((Fin m → G) →₀ V) →ₗ[k] k :=
  Finsupp.lsum k c

omit [Group G] in
theorem cochainChainPairing_single₂ {m : ℕ} (c : (Fin m → G) → Module.Dual k V) (g : Fin m → G) (a : V) :
    cochainChainPairing c (Finsupp.single g a) = c g a := by
  simp [cochainChainPairing]

theorem dualKillsP_pair (ρ : Representation k G V) (i j : ℕ) (b : (Fin i → G) → Module.Dual k V)
    (x : (Fin j → G) →₀ V) :
    cochainChainPairing b (dd ρ j i x) =
      cochainChainPairing (((inhomogeneousCochains (Rep.of ρ.dual)).d i j).hom b) x := by
  by_cases h : i + 1 = j
  · subst h
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g a =>
      rw [groupBoundary_single, map_add, map_sum, cochainChainPairing_single₂, cochainChainPairing_single₂, inhomogeneousCochains.d_def]
      simp only [map_zsmul, cochainChainPairing_single₂]
      change _ = (ρ.dual (g 0) (b fun l => g l.succ) +
        ∑ l : Fin (i + 1), (-1 : k) ^ ((l : ℕ) + 1) • b (Fin.contractNth l (· * ·) g)) a
      simp [Representation.dual_apply, Module.Dual.transpose_apply, zsmul_eq_mul, LinearMap.sum_apply]
  · rw [dd_eq_zero_of_ne ρ h, (inhomogeneousCochains (Rep.of ρ.dual)).shape i j (by simpa using h)]
    simp [cochainChainPairing]

omit [Group G] in
theorem dualKillsP_mapRange {m : ℕ} (c : (Fin m → G) → Module.Dual k V) (φ : V →ₗ[k] V)
    (x : (Fin m → G) →₀ V) :
    cochainChainPairing c (Finsupp.mapRange.linearMap φ x) = cochainChainPairing (fun g => (c g).comp φ) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, cochainChainPairing_single₂, cochainChainPairing_single₂]
    rfl

omit [Group G] in
theorem dualKillsP_lsingle {m : ℕ} (f : Module.Dual k ((Fin m → G) →₀ V)) (x : (Fin m → G) →₀ V) :
    f x = cochainChainPairing (fun g => f ∘ₗ Finsupp.lsingle g) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a => rw [cochainChainPairing_single₂]; rfl

theorem dualKillsP_sep {M : Type} [AddCommGroup M] [Module k M] (B : Submodule k M) (y : M) (hy : y ∉ B) :
    ∃ f : Module.Dual k M, (∀ z ∈ B, f z = 0) ∧ f y ≠ 0 := by
  have hq : B.mkQ y ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using hy
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (M ⧸ B), f (B.mkQ y) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hq ((Module.forall_dual_apply_eq_zero_iff k _).1 hc)
  exact ⟨f.comp B.mkQ, fun z hz => by simp [(Submodule.Quotient.mk_eq_zero B).2 hz], hf⟩

end

theorem dualKills_holds : CohomologyComparison.DualKills := by
  intro k G V _ _ _ _ ρ φ _ n hco
  unfold CohomologyComparison.CoK at hco
  unfold CohomologyComparison.KillsInhomogeneousHomology
  intro x hx
  by_contra hne
  push Not at hne
  have hy : Finsupp.mapRange.linearMap φ x ∉ LinearMap.range (dd ρ (n + 1) n) := by
    rintro ⟨y, hy⟩
    exact hne y hy.symm
  obtain ⟨f, hfB, hfy⟩ := dualKillsP_sep _ _ hy
  have hcoc : ((inhomogeneousCochains (Rep.of ρ.dual)).d n (n + 1)).hom
      (fun g => f ∘ₗ Finsupp.lsingle g) = 0 := by
    funext g
    refine LinearMap.ext fun a => ?_
    have e := dualKillsP_pair ρ n (n + 1) (fun g => f ∘ₗ Finsupp.lsingle g) (Finsupp.single g a)
    rw [cochainChainPairing_single₂, ← dualKillsP_lsingle] at e
    rw [← e]
    exact hfB _ ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hco _ hcoc
  apply hfy
  rw [dualKillsP_lsingle f, dualKillsP_mapRange, hb, ← dualKillsP_pair ρ (n - 1) n b x, hx, map_zero]

end ArtinAllFieldsProofs.EfAuto
