import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.LevelTraces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms

namespace AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas cj)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) {V M : Subgroup c.F}

theorem kl_desc_atEveryPrime (hV : IsOpen (V : Set c.F)) {l : c.F → ℤ_[p]} (hl : IsHom p V l) (h0 : KillsInterCuspSubgroup V fun v : V => l v) :
    ∃ m : B.F → ℤ_[p], IsHom p (V.map c.pr) m ∧ ∀ y ∈ V, m (c.pr y) = l y := by
  classical
  have hq := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage_surjective c V
  have hqc : Continuous (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage c V) := (c.pr_cont.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  let m : B.F → ℤ_[p] := fun z => if h : z ∈ V.map c.pr then l (Function.surjInv hq ⟨z, h⟩ : V) else 0
  have hm : ∀ y ∈ V, m (c.pr y) = l y := fun y hy => by
    have h : c.pr y ∈ V.map c.pr := ⟨y, hy, rfl⟩
    have h1 : c.pr (Function.surjInv hq ⟨c.pr y, h⟩ : V) = c.pr y :=
      congrArg Subtype.val (Function.surjInv_eq hq ⟨c.pr y, h⟩)
    have h4 := V.mul_mem (Function.surjInv hq ⟨c.pr y, h⟩).2 (V.inv_mem hy)
    have h2 := hl.2 _ h4 y hy
    have h3 : l ((Function.surjInv hq ⟨c.pr y, h⟩ : V) * y⁻¹) = 0 := h0 ⟨_, h4⟩ ((c.pr_ker _).1 (by simp [h1]))
    rw [inv_mul_cancel_right, h3, zero_add] at h2
    exact (dif_pos h).trans h2
  refine ⟨m, ⟨continuousOn_iff_continuous_domRestrict.2 ((hqc.isClosedMap.isQuotientMap hqc hq).continuous_iff.2
    ((continuousOn_iff_continuous_domRestrict.1 hl.1).congr fun v => (hm v v.2).symm)), ?_⟩, hm⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [← map_mul, hm _ (V.mul_mem hs ht), hm _ hs, hm _ ht, hl.2 _ hs _ ht]

theorem exists_hom_bounded_trace_from_level_atEveryPrime (hV : IsOpenNormalOverN V) (hM : IsOpenNormalOverN M) (hle : M ≤ V) {k : ℕ} (hk : ∀ u ∈ V, u ^ p ^ k ∈ M) {g : ℕ} {α β : Fin g → V}
    (h0 : IsSurfaceGroupQuotient p c.ρ V g α β) : ∃ t : Fin (M.relIndex V) → c.F, (∀ i, t i ∈ V) ∧
      ∀ κ ∈ HomsKillingCusps p V, ∀ C : ℝ, (∀ v, ‖κ v‖ ≤ C) → ∃ b ∈ HomsKillingCusps p M,
        (∀ v, ‖b v‖ ≤ (p : ℝ) ^ k * C) ∧ ∀ v : M, ∑ i, cj p hM.1 (t i) b v = κ ⟨v, hle v.2⟩ := by
  classical
  have hMo := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c hM.2.1
  have hVo := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c hV.2.1
  obtain ⟨_⟩ := OrthogonalProcyclicFiniteness₂.nonempty_fintype_quotient_subgroupOf (U := V.map c.pr) hMo
  have hker : c.pr.ker ≤ M := fun y hy => hM.2.2 ((c.pr_ker y).1 hy)
  have hidx : M.relIndex V = Fintype.card (V.map c.pr ⧸ (M.map c.pr).subgroupOf (V.map c.pr)) := by
    rw [← Nat.card_eq_fintype_card]
    conv_lhs => rw [← Subgroup.comap_map_eq_self hker, Subgroup.relIndex_comap]
    rfl
  let E := (Fintype.equivFinOfCardEq hidx.symm).symm
  choose t ht hte0 using fun i => ((E i).out : V.map c.pr).2
  have hte : ∀ l : c.F → ℤ_[p], IsHom p V l → KillsInterCuspSubgroup V (fun v : V => l v) → ∃ b : c.F → ℤ_[p], IsHom p M b ∧
      KillsInterCuspSubgroup M (fun v : M => b v) ∧ ∀ v ∈ M, ∑ i, b ((t i)⁻¹ * v * t i) = (p : ℤ_[p]) ^ k * l v := by
    intro l hl h0
    obtain ⟨m, hm, hme⟩ := kl_desc_atEveryPrime c hV.2.1 hl h0
    obtain ⟨b, hb, hbe⟩ := InnerNilpotentPart.TransferCorestriction.exists_isHom_corestriction_eq_mul p B.hyp.1.2.2.1 B.hyp.2.1 hVo hMo (Subgroup.map_mono hle)
      (hM.1.map _ c.pr_surjective₅) (p ^ k) (by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u ^ p ^ k, hk u hu, map_pow _ _ _⟩) hm
    refine ⟨fun y => b (c.pr y), ⟨hb.1.comp c.pr_cont.continuousOn fun y hy => ⟨y, hy, rfl⟩, fun x hx y hy => ?_⟩,
      fun r hr => ?_, fun v hv => ?_⟩
    · simp only [map_mul]
      exact hb.2 _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    · simp only [(c.pr_ker _).2 hr]
      exact OrthogonalProcyclicFiniteness₂.padicHom_map_one p hb
    · have := hbe _ ⟨v, hv, rfl⟩
      rw [hme v (hle hv), ← Equiv.sum_comp E] at this
      push_cast at this
      rw [← this]
      simp only [map_mul, map_inv, hte0]
  refine ⟨t, ht, fun κ hκ C hC => ?_⟩
  choose e he heK hee using fun j : Fin g ⊕ Fin g =>
    h0.ex (fun i => if j = .inl i then 1 else 0) (fun i => if j = .inr i then 1 else 0)
  choose d hd hdK hde using fun j => hte (e j) (he j) (heK j)
  let x : Fin g ⊕ Fin g → ℂ_[p] := fun j => κ (Sum.elim α β j)
  have hE := InnerNilpotentPart.TransferCorestriction.sum_mul_mem_hm x fun j => InnerNilpotentPart.TransferCorestriction.padicIntToComplexPadic_comp_mem_hm (he j) (heK j)
  have hrep : ∀ v, κ v = ∑ j, x j * padicIntToComplexPadic p (e j v) := fun v => by
    have hD : (fun v => κ v - ∑ j, x j * padicIntToComplexPadic p (e j v)) ∈ HomsKillingCusps p V :=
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
    rw [norm_inv, norm_pow, InnerNilpotentPart.TransferCorestriction.norm_prime_padicComplex₄, inv_pow, inv_inv]
  refine ⟨_, InnerNilpotentPart.TransferCorestriction.sum_mul_mem_hm (fun j => ((p : ℂ_[p]) ^ k)⁻¹ * x j) fun j => InnerNilpotentPart.TransferCorestriction.padicIntToComplexPadic_comp_mem_hm (hd j) (hdK j),
    fun v => ?_, fun v => ?_⟩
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

theorem kl_idx_atEveryPrime {g : ℕ} {α β : Fin g → V} (h0 : IsSurfaceGroupQuotient p c.ρ V g α β) (k : ℕ) :
    p ^ (k * (g + g)) ∣ (st_M p V k).relIndex V := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  choose e he heK hee using fun j : Fin g ⊕ Fin g =>
    h0.ex (fun i => if j = .inl i then 1 else 0) (fun i => if j = .inr i then 1 else 0)
  let θ : V →* Multiplicative (Fin g ⊕ Fin g → ZMod (p ^ k)) := MonoidHom.mk'
    (fun v => Multiplicative.ofAdd fun j => PadicInt.toZModPow k (e j v)) fun u v => by
      rw [← ofAdd_add]
      congr 1
      funext j
      simp [(he j).2 _ u.2 _ v.2]
  have hs : θ.range = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have : y = ∏ j, θ (Sum.elim α β j) ^ (y.toAdd j).val := by
      apply Multiplicative.toAdd.injective
      funext i
      rw [toAdd_prod, Finset.sum_apply, Finset.sum_eq_single i]
      · rcases i with i | i <;> simp [θ, hee]
      · intro j _ hj
        have : e i (Sum.elim α β j : V) = 0 := by
          rcases j with j | j
          · exact ((hee i j).1).trans (if_neg hj.symm)
          · exact ((hee i j).2).trans (if_neg hj.symm)
        simp [θ, this]
      · simp
    rw [this]
    exact Subgroup.prod_mem _ fun j _ => Subgroup.pow_mem _ (MonoidHom.mem_range.2 ⟨_, rfl⟩) _
  have h1 : θ.ker.index = p ^ (k * (g + g)) := by
    rw [Subgroup.index_ker, hs, Subgroup.card_top]
    simp [Nat.card_eq_fintype_card, pow_mul, pow_add]
  rw [← h1]
  refine Subgroup.index_dvd_of_le fun v hv => ?_
  apply Multiplicative.toAdd.injective
  funext j
  have : e j v ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact hv.2 _ (he j) (heK j)
  exact this

end

end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
