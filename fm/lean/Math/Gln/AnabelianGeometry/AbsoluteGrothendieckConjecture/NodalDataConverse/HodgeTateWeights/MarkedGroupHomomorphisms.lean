import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.EigenCombination
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.HodgeTateWeights.InvariantVectorDuality

namespace AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)}
variable {F : Type} [Group F] [TopologicalSpace F]

theorem ht_comb {ι : Type} [Fintype ι] {π : ι → F → ℤ_[p]} (hπ : ∀ j, IsHom p ⊤ (π j)) (c : ι → ℂ_[p]) :
    isContinuousHomToCp p ⊤ fun u : (⊤ : Subgroup F) => ∑ j, c j * (rankOneBaseCp p).ι (π j u) := by
  refine ⟨continuous_finsetSum _ fun j _ => continuous_const.mul (u0_h2_isHomC p (hπ j)).1, fun u v => ?_⟩
  have e := fun j => (u0_h2_isHomC p (hπ j)).2 u v
  simp only [e, mul_add, Finset.sum_add_distrib]

def ht_Rep {ι : Type} [Fintype ι] (e : ι → (⊤ : Subgroup F)) (π : ι → F → ℤ_[p]) : Prop :=
  (∀ j, IsHom p ⊤ (π j)) ∧ ∀ φ : (⊤ : Subgroup F) → ℂ_[p], isContinuousHomToCp p ⊤ φ →
    ∀ u, φ u = ∑ j, φ (e j) * (rankOneBaseCp p).ι (π j u)

theorem ht_rep [IsTopologicalGroup F] [CompactSpace F] {g m : ℕ} {α β : Fin g → F} {x : Fin (m + 1) → F}
    (hM : MarkSys p α β x) : ∃ π : (Fin g ⊕ Fin g) ⊕ Fin m → F → ℤ_[p], ht_Rep (iso0_gen α β x) π := by
  classical
  obtain ⟨π, hπ, hπe, -⟩ := exists_dual_homs p (iso0_mmgen p hM)
  refine ⟨π, hπ, fun φ hφ u => ?_⟩
  have hh : φ - (fun u : (⊤ : Subgroup F) => ∑ j, φ (iso0_gen α β x j) * (rankOneBaseCp p).ι (π j u)) ∈
      ContinuousPadicComplexHoms p (⊤ : Subgroup F) := Submodule.sub_mem _ hφ (ht_comb hπ _)
  have h0 := markSys_hom_eq_zero_of_generators p hM hh fun k => by
    simp only [Pi.sub_apply, hπe, apply_ite (rankOneBaseCp p).ι, map_one, map_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
  exact sub_eq_zero.1 (congrFun h0 u)

theorem ht_inv {ι : Type} [Fintype ι] {e : ι → (⊤ : Subgroup F)} {π : ι → F → ℤ_[p]} (hR : ht_Rep e π)
    (S : Set F) (z z' : F) (hl : ∀ l : F → ℤ_[p], IsHom p ⊤ l → (∀ d ∈ S, l d = 0) → l z' = l z)
    {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : isContinuousHomToCp p ⊤ φ) (h0 : ∀ d ∈ S, φ (iso0_t d) = 0) :
    φ (iso0_t z') = φ (iso0_t z) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun μ => ?_)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p])
    (fun j => μ (φ (e j)))
  choose a ha using hs
  have hs0 : ((s : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero s (Subtype.ext h)
  have key : ∀ u : F, ((∑ j, a j * π j u : ℤ_[p]) : ℚ_[p]) = ((s : ℤ_[p]) : ℚ_[p]) * μ (φ (iso0_t u)) := by
    intro u
    rw [hR.2 φ hφ (iso0_t u), map_sum, Finset.mul_sum]
    refine (map_sum (PadicInt.Coe.ringHom (p := p)) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    have e1 : φ (e j) * (rankOneBaseCp p).ι (π j (iso0_t u : (⊤ : Subgroup F))) = ((π j u : ℤ_[p]) : ℚ_[p]) • φ (e j) := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    have e2 : ((a j : ℤ_[p]) : ℚ_[p]) = ((s : ℤ_[p]) : ℚ_[p]) * μ (φ (e j)) := ha j
    rw [e1, map_smul, smul_eq_mul, map_mul]
    change ((a j : ℤ_[p]) : ℚ_[p]) * ((π j u : ℤ_[p]) : ℚ_[p]) = _
    rw [e2]
    ring
  have h := hl (fun u => ∑ j, a j * π j u) (isHom_comb p π hR.1 a) fun d hd => by
    have h1 := key d
    rw [h0 d hd, map_zero, mul_zero] at h1
    exact Subtype.ext h1
  have h2 := (key z').symm.trans ((congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) h).trans (key z))
  rw [map_sub, mul_left_cancel₀ hs0 h2, sub_self]

theorem ht_fd {ι : Type} [Fintype ι] {e : ι → (⊤ : Subgroup F)} {π : ι → F → ℤ_[p]} (hR : ht_Rep e π) :
    ContinuousPadicComplexHoms p (⊤ : Subgroup F) ≤
      Submodule.span ℂ_[p] (Set.range fun j => fun u : (⊤ : Subgroup F) => (rankOneBaseCp p).ι (π j u)) := by
  intro φ hφ
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => φ (e j), funext fun u => ?_⟩
  rw [hR.2 φ hφ u, Finset.sum_apply]
  rfl

theorem ht_smul_hom {U : Subgroup F} {φ : U → ℂ_[p]} (hφ : isContinuousHomToCp p U φ) (σ : padicInertiaSubgroup p) :
    isContinuousHomToCp p U fun u => σ • φ u :=
  ⟨(AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
    ((rankOneBaseCp p).isom σ)).continuous.comp hφ.1, fun u v => by simp only [hφ.2 u v, padicInertia_smul_add]⟩

theorem ht_rho_hom {ρ : H0 →* MulAut F} (hA : isJointlyContinuousAction p H0 F ρ) {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : isContinuousHomToCp p ⊤ φ) (σ : H0) : isContinuousHomToCp p ⊤ fun u : (⊤ : Subgroup F) => φ (iso0_t (ρ σ u)) :=
  ⟨hφ.1.comp ((hA.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _), fun u v => by
    rw [← hφ.2]
    exact congrArg φ (Subtype.ext (map_mul (ρ σ) _ _))⟩

def ht_tw (ρ : H0 →* MulAut F) (σ : H0) (φ : (⊤ : Subgroup F) → ℂ_[p]) : (⊤ : Subgroup F) → ℂ_[p] :=
  fun u => (σ : padicInertiaSubgroup p)⁻¹ • φ (iso0_t (ρ σ u))

theorem ht_tw_hom {ρ : H0 →* MulAut F} (hA : isJointlyContinuousAction p H0 F ρ) {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : isContinuousHomToCp p ⊤ φ) (σ : H0) : isContinuousHomToCp p ⊤ (ht_tw ρ σ φ) :=
  ht_smul_hom (ht_rho_hom hA hφ σ) _

end
end AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
