import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.CommutatorDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis
namespace AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  {ρ : H0 →* MulAut V} {g m : ℕ}

omit [Fact p.Prime] in
theorem surfaceBasis_alpha (α β : Fin g → V) (x : Fin (m + 1) → V) (i : Fin g) :
    (bs α β x (ab m (finProdFinEquiv (i, 0))) : V) = α i := by
  simp [bs, ab, surfaceBasisTop, gn]

omit [Fact p.Prime] in
theorem surfaceBasis_beta (α β : Fin g → V) (x : Fin (m + 1) → V) (i : Fin g) :
    (bs α β x (ab m (finProdFinEquiv (i, 1))) : V) = β i := by
  simp [bs, ab, surfaceBasisTop, gn]

omit [Fact p.Prime] in
theorem surfaceBasis_cusp_index (α β : Fin g → V) (x : Fin (m + 1) → V) (c : Fin m) :
    (bs α β x (cu g c) : V) = x c.castSucc := by
  simp [bs, cu]

def basisCommutator (α β : Fin g → V) (x : Fin (m + 1) → V) (i : Fin g) : (⊤ : Subgroup V) :=
  bs α β x (ab m (finProdFinEquiv (i, 0))) * bs α β x (ab m (finProdFinEquiv (i, 1))) *
    (bs α β x (ab m (finProdFinEquiv (i, 0))))⁻¹ * (bs α β x (ab m (finProdFinEquiv (i, 1))))⁻¹

omit [Fact p.Prime] in
theorem last_cusp_eq_inv_prod_basisCommutator_mul (α β : Fin g → V) (x : Fin (m + 1) → V) (hrel : rel α β x = 1) :
    (⟨x (Fin.last m), Subgroup.mem_top _⟩ : (⊤ : Subgroup V)) =
      ((List.ofFn (basisCommutator α β x)).prod * (List.ofFn fun c : Fin m => bs α β x (cu g c)).prod)⁻¹ := by
  apply Subtype.ext
  have hL : ∀ L : List (⊤ : Subgroup V), ((L.prod : (⊤ : Subgroup V)) : V) = (L.map Subtype.val).prod :=
    fun L => map_list_prod (⊤ : Subgroup V).subtype L
  show x (Fin.last m) = _
  rw [Subgroup.coe_inv, Subgroup.coe_mul, hL, hL, List.map_ofFn, List.map_ofFn,
    AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.last_cusp_eq_inv_of_relator_eq_one α β x hrel]
  simp [Function.comp_def, basisCommutator, surfaceBasis_alpha, surfaceBasis_beta, surfaceBasis_cusp_index]

variable {α β : Fin g → V} {x : Fin (m + 1) → V}
  (hg : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2 + m) (bs α β x)) (hK : actionPreservesSubgroup p ρ H0 (⊤ : Subgroup V))

theorem foxCharacter_prod_basisCommutator_mul_cusps : fθk p hg ((List.ofFn (basisCommutator α β x)).prod * (List.ofFn fun c : Fin m => bs α β x (cu g c)).prod) = 1 := by
  rw [map_mul, fθk_one_list p hg _ (fun c hc => ?_), fθk_one_list p hg _ (fun c hc => ?_), one_mul]
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact foxCharacter_cusp_eq_one p hg i
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact fθk_comm p hg _ _

theorem foxCharacter_last_cusp (hrel : rel α β x = 1) : fθk p hg ⟨x (Fin.last m), Subgroup.mem_top _⟩ = 1 := by
  have h := fθk_inv p hg ((List.ofFn (basisCommutator α β x)).prod * (List.ofFn fun c : Fin m => bs α β x (cu g c)).prod)
  rw [foxCharacter_prod_basisCommutator_mul_cusps, one_mul] at h
  rw [last_cusp_eq_inv_prod_basisCommutator_mul α β x hrel, h]

theorem foxDerivativeCuspZero_last_cusp (hrel : rel α β x = 1) (j : Fin (g * 2 + m)) :
    foxDerivativeCuspZero p hg ⟨x (Fin.last m), Subgroup.mem_top _⟩ j = -foxRelationVector p g m j := by
  have h := fθk_inv p hg ((List.ofFn (basisCommutator α β x)).prod * (List.ofFn fun c : Fin m => bs α β x (cu g c)).prod)
  rw [foxCharacter_prod_basisCommutator_mul_cusps, one_mul] at h
  have hw : fθk p hg (List.ofFn (basisCommutator α β x)).prod = 1 :=
    fθk_one_list p hg _ fun c hc => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
      exact fθk_comm p hg _ _
  rw [last_cusp_eq_inv_prod_basisCommutator_mul α β x hrel, fDk_inv, h, one_mul, fDk_crossed, hw, one_mul,
    fDk_list p hg _ (fun c hc => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc; exact fθk_comm p hg _ _),
    fDk_list p hg _ (fun c hc => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc; exact foxCharacter_cusp_eq_one p hg i),
    List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn, neg_inj]
  simp only [Function.comp_apply, basisCommutator, fDk_comm, fθk_ab, fDk_gen]
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨⟨i0, t0⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [foxRelationVector, Fin.addCases_left, symplecticIndexSwap_apply, Equiv.symm_apply_apply, Pi.single_apply]
    have hc : ∀ c : Fin m, ¬ (Fin.castAdd m (finProdFinEquiv (i0, t0)) = Fin.natAdd (g * 2) c) :=
      fun c => handle_index_ne_cusp_index _ c
    simp only [hc, if_false, Finset.sum_const_zero, add_zero, Fin.castAdd_inj,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    fin_cases t0 <;> simp [Finset.sum_ite_eq]
  | right c =>
    simp only [foxRelationVector, Fin.addCases_right, Pi.single_apply]
    have hc : ∀ k : Fin (g * 2), ¬ (Fin.natAdd (g * 2) c = Fin.castAdd m k) :=
      fun k h => handle_index_ne_cusp_index k c h.symm
    simp [hc, Fin.natAdd_inj]

theorem foxMatrix_mulVec_relation_eigenvector (hAct : isJointlyContinuousAction p H0 V ρ) (hMk : Marked p ρ x) (hM : MarkSys p α β x)
    (e : Multiplicative ℤ_[p] →* V) (he : Continuous e) (he1 : e (Multiplicative.ofAdd 1) = x (Fin.last m))
    (hρx : ∀ σ : H0, ρ σ (x (Fin.last m)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))
    (σ : H0) :
    fU p hg hK σ *ᵥ (fun j => galoisSubst p (fa p hg hK) σ (foxRelationVector p g m j)) =
      fun i => inertiaCyclotomicCharVal p σ • foxRelationVector p g m i := by
  have hrel : rel α β x = 1 := hM.2.2.1
  set xL : (⊤ : Subgroup V) := ⟨x (Fin.last m), Subgroup.mem_top _⟩ with hxL
  set e' : Multiplicative ℤ_[p] →* (⊤ : Subgroup V) :=
    e.codRestrict (⊤ : Subgroup V) fun _ => Subgroup.mem_top _ with he'
  have he'c : Continuous e' := he.subtype_mk _
  have he'1 : e' (Multiplicative.ofAdd 1) = xL := Subtype.ext he1
  have hθ1 : fθk p hg (e' (Multiplicative.ofAdd 1)) = 1 := by rw [he'1]; exact foxCharacter_last_cusp p hg hrel
  have hrV : restrictedAutomorphism hK σ σ.2 xL = e' (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) :=
    Subtype.ext (hρx σ)
  funext i
  have h1 := fox_chain_rule_cusp_vars_zero p hg hK hAct hMk σ xL i
  change foxDerivativeCuspZero p hg (restrictedAutomorphism hK σ σ.2 xL) i =
    ∑ l, fU p hg hK σ i l * galoisSubst p (fa p hg hK) σ (foxDerivativeCuspZero p hg xL l) at h1
  rw [hrV, derivation_padicPow_eq_smul p (fun v => foxDerivativeCuspZero p hg v i) (fθk p hg) (fun v w => fDk_crossed p hg v w i)
    (fun k => fDk_lc p hg k i) e' he'c hθ1 _, he'1] at h1
  change ∑ l, fU p hg hK σ i l * galoisSubst p (fa p hg hK) σ (foxRelationVector p g m l) = inertiaCyclotomicCharVal p σ • foxRelationVector p g m i
  rw [hxL] at h1
  simp only [foxDerivativeCuspZero_last_cusp p hg hrel, galoisSubst_neg, mul_neg, Finset.sum_neg_distrib, smul_neg] at h1
  rw [← neg_inj, ← h1]

end
end AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
