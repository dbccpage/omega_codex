import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Transfer.ConjugationInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms

namespace AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B)

theorem exists_isHom_descend_of_kills_cusps {l : c.F → ℤ_[p]} (hl : IsHom p ⊤ l) (h0 : KillsInterCuspSubgroup (⊤ : Subgroup c.F) fun v => l v) :
    ∃ m : B.F → ℤ_[p], IsHom p ⊤ m ∧ ∀ y, m (c.pr y) = l y := by
  have hq := c.pr_surjective₅
  let m : B.F → ℤ_[p] := fun z => l (Function.surjInv hq z)
  have hm : ∀ v, m (c.pr v) = l v := fun v => by
    have h1 : c.pr (Function.surjInv hq (c.pr v)) = c.pr v := Function.surjInv_eq hq _
    have h2 := hl.2 (Function.surjInv hq (c.pr v) * v⁻¹) trivial v trivial
    have h3 : l (Function.surjInv hq (c.pr v) * v⁻¹) = 0 :=
      h0 ⟨_, trivial⟩ ((c.pr_ker _).1 (by simp [h1]))
    rw [inv_mul_cancel_right, h3, zero_add] at h2
    exact h2
  have hc : Continuous m := (c.pr_cont.isClosedMap.isQuotientMap c.pr_cont hq).continuous_iff.2
    ((continuousOn_univ.1 hl.1).congr fun v => (hm v).symm)
  refine ⟨m, ⟨hc.continuousOn, fun s _ t _ => ?_⟩, hm⟩
  obtain ⟨s, rfl⟩ := hq s
  obtain ⟨t, rfl⟩ := hq t
  rw [← map_mul, hm, hm, hm, hl.2 _ trivial _ trivial]

theorem exists_isHom_trace_eq_prime_pow_mul {k : ℕ} {M : Subgroup c.F} (hM : Lev c k M) (V0 : Subgroup c.F) (hV : M ≤ V0) :
    ∃ t : Fin (M.relIndex V0) → c.F, (∀ i, t i ∈ V0) ∧ ∀ l : c.F → ℤ_[p], IsHom p ⊤ l →
      KillsInterCuspSubgroup (⊤ : Subgroup c.F) (fun v => l v) → ∃ b : c.F → ℤ_[p], IsHom p M b ∧ KillsInterCuspSubgroup M (fun v : M => b v) ∧
        ∀ v ∈ M, ∑ i, b ((t i)⁻¹ * v * t i) = (p : ℤ_[p]) ^ k * l v := by
  classical
  have hMo := DepthThreeHypothesesOverSubgroup.isOpen_map_proj c hM.1.2.1
  have hVo := DepthThreeHypothesesOverSubgroup.isOpen_map_proj c (Subgroup.isOpen_mono hV hM.1.2.1)
  obtain ⟨_⟩ := OrthogonalProcyclicFiniteness₂.nonempty_fintype_quotient_subgroupOf (U := V0.map c.pr) hMo
  have hker : c.pr.ker ≤ M := fun y hy => hM.1.2.2 ((c.pr_ker y).1 hy)
  have hidx : M.relIndex V0 = Fintype.card (V0.map c.pr ⧸ (M.map c.pr).subgroupOf (V0.map c.pr)) := by
    rw [← Nat.card_eq_fintype_card]
    conv_lhs => rw [← Subgroup.comap_map_eq_self hker, Subgroup.relIndex_comap]
    rfl
  let e := (Fintype.equivFinOfCardEq hidx.symm).symm
  choose t ht hte using fun i => ((e i).out : V0.map c.pr).2
  refine ⟨t, ht, fun l hl h0 => ?_⟩
  obtain ⟨m, hm, hme⟩ := exists_isHom_descend_of_kills_cusps c hl h0
  obtain ⟨b, hb, hbe⟩ := exists_isHom_corestriction_eq_mul p B.hyp.1.2.2.1 B.hyp.2.1 hVo hMo (Subgroup.map_mono hV)
    (hM.1.1.map _ c.pr_surjective₅) (p ^ k) (by
      rintro _ ⟨u, -, rfl⟩
      exact ⟨u ^ p ^ k, hM.2.2 u, map_pow _ _ _⟩) (OrthogonalProcyclicFiniteness₂.padicHom_restrict_of_le p le_top hm)
  refine ⟨fun y => b (c.pr y), ⟨hb.1.comp c.pr_cont.continuousOn fun y hy => ⟨y, hy, rfl⟩, fun x hx y hy => ?_⟩,
    fun r hr => ?_, fun v hv => ?_⟩
  · simp only [map_mul]
    exact hb.2 _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  · simp only [(c.pr_ker _).2 hr]
    exact OrthogonalProcyclicFiniteness₂.padicHom_map_one p hb
  · have := hbe _ ⟨v, hv, rfl⟩
    rw [hme, ← Equiv.sum_comp e] at this
    push_cast at this
    rw [← this]
    simp only [map_mul, map_inv, hte]

theorem sum_mul_mem_hm {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {V : Subgroup F} {ι : Type} [Fintype ι]
    (a : ι → ℂ_[p]) {φ : ι → V → ℂ_[p]} (hφ : ∀ i, φ i ∈ HomsKillingCusps p V) : (fun v => ∑ i, a i * φ i v) ∈ HomsKillingCusps p V :=
  ⟨⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hφ i).1.1, fun u v => by
    simp only [(hφ _).1.2, mul_add, Finset.sum_add_distrib]⟩, fun r hr => by simp [(hφ _).2 r hr]⟩

variable (p) in
theorem traceFromLevel_of_openSubgroupsAreSurfaceGroups (hsurfaceSubgroups : OpenSubgroupSurfaceQuotient p) : TransferProperties p := by
  classical
  intro B c k M hM g α β hS
  refine ⟨fun q φ hφ ψ hψ => form_conj_invariant c.hyp.1.1 hM.1.1 hS k q (hM.2.2 q) hφ hψ, fun V0 hV => ?_⟩
  obtain ⟨t, ht, hte⟩ := exists_isHom_trace_eq_prime_pow_mul c hM V0 hV
  refine ⟨t, ht, fun κ hκ C hC => ?_⟩
  obtain ⟨g0, a, b, h0, -⟩ := (hsurfaceSubgroups B c).1 ⊤ ⟨inferInstance, by simp, le_top⟩
  choose e he heK hee using fun j : Fin g0 ⊕ Fin g0 =>
    h0.ex (fun i => if j = .inl i then 1 else 0) (fun i => if j = .inr i then 1 else 0)
  choose d hd hdK hde using fun j => hte (e j) (he j) (heK j)
  let x : Fin g0 ⊕ Fin g0 → ℂ_[p] := fun j => κ (Sum.elim a b j)
  have hE := sum_mul_mem_hm x fun j => padicIntToComplexPadic_comp_mem_hm (he j) (heK j)
  have hrep : ∀ v, κ v = ∑ j, x j * padicIntToComplexPadic p (e j v) := fun v => by
    have hD : (fun v => κ v - ∑ j, x j * padicIntToComplexPadic p (e j v)) ∈ HomsKillingCusps p (⊤ : Subgroup c.F) :=
      ⟨⟨hκ.1.1.sub hE.1.1, fun u v => by
        have := hE.1.2 u v
        simp only at this
        simp only [hκ.1.2, this]
        ring⟩, fun r hr => by
        have := hE.2 r hr
        simp only at this
        simp only [hκ.2 r hr, this, sub_zero]⟩
    have := h0.bd _ hD 0 le_rfl (fun i => by
      constructor <;> simp [hee, x, apply_ite (rankOneBaseCp p).ι]) v
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hnp : ‖((p : ℂ_[p]) ^ k)⁻¹‖ = (p : ℝ) ^ k := by
    have : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), padicComplex_norm_algebraMap, Padic.norm_p]
    rw [norm_inv, norm_pow, this, inv_pow, inv_inv]
  refine ⟨_, sum_mul_mem_hm (fun j => ((p : ℂ_[p]) ^ k)⁻¹ * x j) fun j => padicIntToComplexPadic_comp_mem_hm (hd j) (hdK j), fun v => ?_, fun v => ?_⟩
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro j _
    rw [norm_mul, norm_mul, hnp]
    exact (mul_le_of_le_one_right (by positivity) (SenOperatorTraceBound.Ba.norm_padicIntToComplexPadic_le_one p _)).trans
      (mul_le_mul_of_nonneg_left (hC _) (by positivity))
  · rw [hrep]
    simp only [cj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (rankOneBaseCp p).ι (hde j v v.2)
    rw [map_sum, map_mul, map_pow, map_natCast] at this
    rw [← Finset.mul_sum, this]
    field_simp
end
end AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
