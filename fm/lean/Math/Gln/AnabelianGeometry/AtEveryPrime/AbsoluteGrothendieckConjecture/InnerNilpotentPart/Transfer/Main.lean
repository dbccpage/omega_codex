import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Transfer.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B)

theorem exists_isHom_descend_of_kills_cusps_atEveryPrime {l : c.F → ℤ_[p]} (hl : IsHom p ⊤ l) (h0 : KillsInterCuspSubgroup (⊤ : Subgroup c.F) fun v => l v) :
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

theorem exists_isHom_trace_eq_prime_pow_mul_atEveryPrime {k : ℕ} {M : Subgroup c.F} (hM : LevAtEveryPrime c k M) (V0 : Subgroup c.F) (hV : M ≤ V0) :
    ∃ t : Fin (M.relIndex V0) → c.F, (∀ i, t i ∈ V0) ∧ ∀ l : c.F → ℤ_[p], IsHom p ⊤ l →
      KillsInterCuspSubgroup (⊤ : Subgroup c.F) (fun v => l v) → ∃ b : c.F → ℤ_[p], IsHom p M b ∧ KillsInterCuspSubgroup M (fun v : M => b v) ∧
        ∀ v ∈ M, ∑ i, b ((t i)⁻¹ * v * t i) = (p : ℤ_[p]) ^ k * l v := by
  classical
  have hMo := DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c hM.1.2.1
  have hVo := DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c (Subgroup.isOpen_mono hV hM.1.2.1)
  obtain ⟨_⟩ := OrthogonalProcyclicFiniteness₂.nonempty_fintype_quotient_subgroupOf (U := V0.map c.pr) hMo
  have hker : c.pr.ker ≤ M := fun y hy => hM.1.2.2 ((c.pr_ker y).1 hy)
  have hidx : M.relIndex V0 = Fintype.card (V0.map c.pr ⧸ (M.map c.pr).subgroupOf (V0.map c.pr)) := by
    rw [← Nat.card_eq_fintype_card]
    conv_lhs => rw [← Subgroup.comap_map_eq_self hker, Subgroup.relIndex_comap]
    rfl
  let e := (Fintype.equivFinOfCardEq hidx.symm).symm
  choose t ht hte using fun i => ((e i).out : V0.map c.pr).2
  refine ⟨t, ht, fun l hl h0 => ?_⟩
  obtain ⟨m, hm, hme⟩ := exists_isHom_descend_of_kills_cusps_atEveryPrime c hl h0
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

section

variable (p) in
def ConjugationPreservesIntersectionFormOfFixedPair : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] (H0 : Subgroup (padicInertiaSubgroup p)) (ρ : H0 →* MulAut F) (V : Subgroup F) (g : ℕ) (α β : Fin g → V) (hV : V.Normal) (hS : IsSurfaceGroupQuotient p ρ V g α β) (q : F) (φ0 ψ0 : V → ℂ_[p]) (_ : φ0 ∈ HomsKillingCusps p V) (_ : ψ0 ∈ HomsKillingCusps p V) (_ : cj p hV q φ0 = φ0) (_ : cj p hV q ψ0 = ψ0) (_ : om p α β φ0 ψ0 ≠ 0)
    {φ ψ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) (hψ : ψ ∈ HomsKillingCusps p V),
    om p α β (cj p hV q φ) (cj p hV q ψ) = om p α β φ ψ

variable (p) in
def ExistsConjugationFixedPairWithNonzeroIntersectionForm : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] (H0 : Subgroup (padicInertiaSubgroup p)) (ρ : H0 →* MulAut F) (M : Subgroup F) (hM : M.Normal) (g : ℕ) (α β : Fin g → M)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (π : F →* G) (g0 : ℕ) (A B : Fin g0 → (⊤ : Subgroup G)),
    ProP p G → SurfSys p ⊤ g0 A B → Continuous π → (∀ y, π y = 1 ↔ y ∈ (ClosedNormalSubgroupData.N : Subgroup F)) → IsOpen (M.map π : Set G) → IsSurfaceGroupQuotient p ρ M g α β →
    ∃ φ ∈ HomsKillingCusps p M, ∃ ψ ∈ HomsKillingCusps p M, InnerNilpotentPart.om p α β φ ψ ≠ 0 ∧ ∀ q : F, cj p hM q φ = φ ∧ cj p hM q ψ = ψ

theorem conjugationPreservesIntersectionFormOfFixedPair_holds : ConjugationPreservesIntersectionFormOfFixedPair p := by
  intro F _ _ _ _ H0 ρ V g α β hV hS q φ0 ψ0 h0 h0' e0 e0' n φ ψ hφ hψ
  have h1 : om p α β ((om p α β φ0 ψ0)⁻¹ • φ0) ψ0 = 1 := by
    rw [← inv_mul_cancel₀ n]
    generalize (om p α β φ0 ψ0)⁻¹ = a
    simp only [om, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [form_conj_eq_mul_form_conj hV hS q hφ hψ (smul_mem_hm _ h0) h0' h1, show cj p hV q ((om p α β φ0 ψ0)⁻¹ • φ0) = (om p α β φ0 ψ0)⁻¹ • cj p hV q φ0 from rfl, e0, e0', h1, mul_one]

open AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 in
theorem existsConjugationFixedPairWithNonzeroIntersectionForm_holds : ExistsConjugationFixedPairWithNonzeroIntersectionForm p := by
  intro F _ _ _ _ H0 ρ M hM g α β G _ _ _ _ _ _ π g0 A B hP hS c ke ho sr
  obtain ⟨g1, a, b, s1, y, y0, hy⟩ := h2_good_all p AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.surfaceIndexPStep_holds p) hP hS _ ho
  obtain ⟨l, m, hl, hm, h1⟩ := h2_dual_pair p hS
  have k : ∀ l : G → ℤ_[p], IsHom p ⊤ l → (fun v : M => padicIntToComplexPadic p (l (π v))) ∈ HomsKillingCusps p M ∧ ∀ q, cj p hM q (fun v : M => padicIntToComplexPadic p (l (π v))) = fun v : M => padicIntToComplexPadic p (l (π v)) := fun l hl =>
    ⟨padicIntToComplexPadic_comp_mem_hm (l := fun x => l (π x)) ⟨((continuousOn_univ.1 hl.1).comp c).continuousOn, fun x _ y _ => by beta_reduce; rw [map_mul, hl.2 _ trivial _ trivial]⟩ fun r hr => by
      simp only [(ke _).2 hr]; exact OrthogonalProcyclicFiniteness₂.padicHom_map_one p hl, fun q => funext fun v => congrArg (padicIntToComplexPadic p) (by
      have u := hl.2 (π q) trivial (π (q⁻¹ * v * q)) trivial
      rw [← map_mul, mul_assoc, mul_inv_cancel_left, map_mul, hl.2 _ trivial _ trivial, ← mul_assoc] at u
      show l (π (q⁻¹ * v * q)) = _
      linear_combination -u)⟩
  refine ⟨_, (k l hl).1, _, (k m hm).1, fun z => y0 ?_, fun q => ⟨(k l hl).2 q, (k m hm).2 q⟩⟩
  obtain ⟨f, hf, hK, -⟩ := sr.int 1 (fun _ v => padicIntToComplexPadic p (l (π v))) (fun _ v => padicIntToComplexPadic p (m (π v))) (fun _ => ⟨(k l hl).1, (k m hm).1⟩) (by simpa using z)
  choose a' a1 a2 using fun j => (a j).2
  choose b' b1 b2 using fun j => (b j).2
  have x := AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation.intersection_sum_eq_zero_of_heisenberg_cochain (F := M) (fun (_ : Fin 1) v => padicIntToComplexPadic p (l (π v))) (fun _ v => padicIntToComplexPadic p (m (π v))) (fun v => f v) (fun j => ⟨a' j, a1 j⟩) (fun j => ⟨b' j, b1 j⟩) (fun _ => (k l hl).1.1.2)
    (fun x y => by rw [← hf.2.2 x y, Subgroup.coe_mul]; ring) (by
      refine (congrArg f (one_mul _).symm).trans (hK 1 _ ((ke _).1 ?_))
      have r := congrArg (M.map π).subtype s1.2.1
      rw [map_list_prod, List.map_ofFn, map_one] at r
      refine (map_list_prod (π.comp M.subtype) _).trans ?_
      rw [List.map_ofFn, ← r]
      congr 2; funext j
      simp [a2, b2])
  have e := hy l m hl hm
  rw [h1, mul_one] at e
  refine AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence.padicIntToComplexPadic_injective₂ p ?_
  rw [← e]
  simp only [Fin.sum_univ_one, a2, b2] at x
  simp only [SecondMomentModules.om, map_sum, map_sub, map_mul, map_zero]
  exact x

end

variable (p) in
theorem traceFromLevel_of_openSubgroupsAreSurfaceGroups_atEveryPrime (hsurfaceSubgroups : OpenSubgroupSurfaceQuotientAtEveryPrime p) : TransferPropertiesAtEveryPrime p := by
  classical
  intro B c k M hM g α β hS
  obtain ⟨φ0, m0, ψ0, n0, z0, f0⟩ := existsConjugationFixedPairWithNonzeroIntersectionForm_holds c.F _ c.ρ M hM.1.1 g α β B.F c.pr _ _ _ B.hyp.1.2.2.1 B.hyp.2.1 c.pr_cont c.pr_ker (DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c hM.1.2.1) hS
  refine ⟨fun q φ hφ ψ hψ => conjugationPreservesIntersectionFormOfFixedPair_holds c.F _ c.ρ M g α β hM.1.1 hS q φ0 ψ0 m0 n0 (f0 q).1 (f0 q).2 z0 hφ hψ, fun V0 hV => ?_⟩
  obtain ⟨t, ht, hte⟩ := exists_isHom_trace_eq_prime_pow_mul_atEveryPrime c hM V0 hV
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
