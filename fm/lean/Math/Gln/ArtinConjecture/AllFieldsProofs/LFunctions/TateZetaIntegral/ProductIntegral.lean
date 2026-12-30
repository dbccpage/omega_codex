import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.SchwartzFourierTransform
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K ArtinAllFieldsLemmas.SchwartzMeanExistence ArtinSoluble.X.Katz

variable {K : Type} [Field K] [NumberField K]

abbrev AdelicMultiplicativeGroup (K : Type) [Field K] [NumberField K] : Type := ArtinSoluble.X.Katz.SquareMatrix₂ 1 (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)

def co (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : AdelicMultiplicativeGroup K →+ w.adicCompletion K where
  toFun u := Ad.ev w (u 0 0)
  map_zero' := map_zero _
  map_add' u v := map_add _ _ _

theorem continuous_co (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : Continuous (co w) :=
  (Ad.continuous_ev w).comp ((continuous_apply 0).comp (continuous_apply 0))

theorem mem_integralOutside_iff_forall_mem_localIntegers {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} {u : AdelicMultiplicativeGroup K} : u ∈ ArtinSoluble.X.Katz.integralMatricesOff S ↔ ∀ w ∉ S, co w u ∈ OO w :=
  forall₂_congr fun w _ => ⟨fun h => mem_localIntegers_iff_norm_le_one₂.2 (h 0 0), fun h i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact mem_localIntegers_iff_norm_le_one₂.1 h⟩

def L0 (K : Type) [Field K] [NumberField K] : AddSubgroup (AdelicMultiplicativeGroup K) := ⨅ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (OO w).comap (co w)

theorem mem_L0 {u : AdelicMultiplicativeGroup K} : u ∈ L0 K ↔ ∀ w, co w u ∈ OO w := by simp [L0, AddSubgroup.mem_iInf]

theorem coe_L0 : (L0 K : Set (AdelicMultiplicativeGroup K)) = ArtinSoluble.X.Katz.integralMatricesOff ∅ := Set.ext fun u => by simp [mem_L0, mem_integralOutside_iff_forall_mem_localIntegers]

theorem coe_L0' : (L0 K : Set (AdelicMultiplicativeGroup K)) = (fun u : AdelicMultiplicativeGroup K => u 0 0) ⁻¹' (Ad.integralFiniteAdeles₈ K : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)) := Set.ext fun u => by
  rw [SetLike.mem_coe, mem_L0]
  exact forall_congr' fun w => by rw [Ad.val_eq]; exact HeightOneSpectrum.mem_adicCompletionIntegers _ _ _

theorem isOpen_L0 : IsOpen (L0 K : Set (AdelicMultiplicativeGroup K)) := by
  rw [coe_L0']; exact Ad.isOpen_integral_finiteAdeles₂.preimage ((continuous_apply 0).comp (continuous_apply 0))

theorem isCompact_L0 : IsCompact (L0 K : Set (AdelicMultiplicativeGroup K)) := by
  rw [show (L0 K : Set (AdelicMultiplicativeGroup K)) = (fun a : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K => (Matrix.of fun _ _ => a : AdelicMultiplicativeGroup K)) '' (Ad.integralFiniteAdeles₈ K : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)) from
    Set.ext fun u => ⟨fun h => ⟨u 0 0, by rwa [coe_L0'] at h, by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl⟩,
      fun ⟨a, ha, e⟩ => by rw [coe_L0', ← e]; exact ha⟩]
  exact Ad.isCompact_integral_finiteAdeles.image (continuous_pi fun _ => continuous_pi fun _ => continuous_id)

theorem index_ne_zero' {Λ : AddSubgroup (AdelicMultiplicativeGroup K)} (ho : IsOpen (Λ : Set (AdelicMultiplicativeGroup K))) : Λ.relIndex (L0 K) ≠ 0 := by
  have : CompactSpace (L0 K) := isCompact_iff_compactSpace.1 isCompact_L0
  have : Finite (L0 K ⧸ Λ.addSubgroupOf (L0 K)) := AddSubgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
  exact AddSubgroup.index_ne_zero_of_finite

variable (F : Finset (ArtinAllFieldsProofs.Z.FinitePlaceType K))

def prodFn (g : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, w.adicCompletion K → ℂ) : AdelicMultiplicativeGroup K → ℂ :=
  (ArtinSoluble.X.Katz.integralMatricesOff (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K))).indicator fun u => ∏ w ∈ F, g w (co w u)

theorem prod_supp {g : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, w.adicCompletion K → ℂ} (hg : ∀ w ∈ F, ArtinAllFieldsProofs.Z.IsLocalSchwartz w (g w)) :
    ∃ C : Set (AdelicMultiplicativeGroup K), IsCompact C ∧ ∀ u, prodFn F g u ≠ 0 → u ∈ C := by
  have hc : IsCompact ((fun z : ∀ w : F, w.1.adicCompletion K => (Matrix.of fun _ _ => ∑ w : F, single w.1 (z w) : AdelicMultiplicativeGroup K)) ''
      (Set.pi Set.univ fun w : F => tsupport (g w.1)) + (L0 K : Set (AdelicMultiplicativeGroup K))) :=
    IsCompact.add (s := (fun z : ∀ w : F, w.1.adicCompletion K => (Matrix.of fun _ _ => ∑ w : F, single w.1 (z w) : AdelicMultiplicativeGroup K)) '' (Set.pi Set.univ fun w : F => tsupport (g w.1))) (t := (L0 K : Set (AdelicMultiplicativeGroup K))) ((isCompact_univ_pi fun w : F => (hg w.1 w.2).2).image (continuous_pi fun _ => continuous_pi fun _ =>
      continuous_finsetSum _ fun w _ => (continuous_single w.1).comp (continuous_apply w))) isCompact_L0
  refine ⟨_, hc, fun u hu => ?_⟩
  have hi : u ∈ ArtinSoluble.X.Katz.integralMatricesOff (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) := by_contra fun h => hu (Set.indicator_of_notMem h _)
  rw [prodFn, Set.indicator_of_mem hi] at hu
  refine ⟨_, ⟨fun w : F => co w.1 u, fun w _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 hu w.1 w.2), rfl⟩,
    u - Matrix.of fun _ _ => ∑ w : F, single w.1 (co w.1 u), mem_L0.2 fun v => ?_, add_sub_cancel _ _⟩
  rw [map_sub]
  show co v u - Ad.ev v (∑ w : F, single w.1 (co w.1 u)) ∈ _
  rw [map_sum]
  by_cases hv : v ∈ F
  · rw [Finset.sum_eq_single ⟨v, hv⟩ (fun b _ hb => ev_single_ne (fun e => hb (Subtype.ext e.symm)) _) (by simp),
      ev_single_self, sub_self]
    exact zero_mem _
  · rw [Finset.sum_eq_zero fun b _ => ev_single_ne (v := v) (w := b.1) (fun e => hv (by rw [e]; exact b.2)) _, sub_zero]
    exact mem_integralOutside_iff_forall_mem_localIntegers.1 hi v hv

theorem mean_prod {g : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, w.adicCompletion K → ℂ} (hg : ∀ w ∈ F, ArtinAllFieldsProofs.Z.IsLocalSchwartz w (g w)) :
    ArtinSoluble.X.Katz.mean (prodFn F g) = ∏ w ∈ F, ArtinAllFieldsProofs.Z.mean w (g w) := by
  have hex : ∀ w : F, ∃ Λ : AddSubgroup (w.1.adicCompletion K), IsOpen (Λ : Set (w.1.adicCompletion K)) ∧ Λ ≤ OO w.1 ∧
      ∀ x, ∀ y ∈ Λ, g w.1 (x + y) = g w.1 x := fun w => by
    obtain ⟨Λ, o, l, h⟩ := exists_lat (exists_periods (hg w.1 w.2))
    exact ⟨Λ, o, l, fun x y hy => h hy x⟩
  choose Lw how hlw hpw using hex
  let L1 : AddSubgroup (AdelicMultiplicativeGroup K) := (⨅ w : F, (Lw w).comap (co w.1)) ⊓ L0 K
  have mem1 : ∀ {u}, u ∈ L1 ↔ (∀ w : F, co w.1 u ∈ Lw w) ∧ u ∈ L0 K := by
    intro u; simp [L1, AddSubgroup.mem_iInf]
  have ho1 : IsOpen (L1 : Set (AdelicMultiplicativeGroup K)) := by
    rw [AddSubgroup.coe_inf, AddSubgroup.coe_iInf]
    exact (isOpen_iInter_of_finite fun w : F => (how w).preimage (continuous_co w.1)).inter isOpen_L0
  have hint : ∀ {x y : AdelicMultiplicativeGroup K}, y ∈ L0 K → (x + y ∈ ArtinSoluble.X.Katz.integralMatricesOff (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) ↔ x ∈ ArtinSoluble.X.Katz.integralMatricesOff (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K))) := by
    intro x y hy
    rw [mem_integralOutside_iff_forall_mem_localIntegers, mem_integralOutside_iff_forall_mem_localIntegers]
    refine forall₂_congr fun w _ => ?_
    rw [map_add]
    exact (OO w).add_mem_cancel_right (mem_L0.1 hy w)
  have inv : ∀ (g' : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, w.adicCompletion K → ℂ), (∀ w : F, ∀ x, ∀ y ∈ Lw w, g' w.1 (x + y) = g' w.1 x) →
      ∀ x, ∀ y ∈ L1, prodFn F g' (x + y) = prodFn F g' x := by
    intro g' h x y hy
    unfold prodFn
    by_cases hx : x ∈ ArtinSoluble.X.Katz.integralMatricesOff (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hint (mem1.1 hy).2).2 hx)]
      exact Finset.prod_congr rfl fun w hw => by rw [map_add]; exact h ⟨w, hw⟩ _ _ ((mem1.1 hy).1 ⟨w, hw⟩)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun k => hx ((hint (mem1.1 hy).2).1 k))]
  let sec : (∀ w : F, w.1.adicCompletion K ⧸ Lw w) → AdelicMultiplicativeGroup K := fun q => Matrix.of fun _ _ => ∑ w : F, single w.1 (q w).out
  have co_sec : ∀ q (w : F), co w.1 (sec q) = (q w).out := by
    intro q w
    show Ad.ev w.1 (∑ v : F, single v.1 (q v).out) = _
    rw [map_sum, Finset.sum_eq_single w (fun b _ hb => ev_single_ne (fun e => hb (Subtype.ext e.symm)) _) (by simp), ev_single_self]
  have co_off : ∀ q v, v ∉ F → co v (sec q) = 0 := by
    intro q v hv
    show Ad.ev v (∑ w : F, single w.1 (q w).out) = _
    rw [map_sum, Finset.sum_eq_zero fun b _ => ev_single_ne (v := v) (w := b.1) (fun e => hv (by rw [e]; exact b.2)) _]
  let σ : (∀ w : F, w.1.adicCompletion K ⧸ Lw w) → AdelicMultiplicativeGroup K ⧸ L1 := fun q => QuotientAddGroup.mk (sec q)
  have σinj : Function.Injective σ := fun a b e => funext fun w => by
    have := (mem1.1 (QuotientAddGroup.eq.1 e)).1 w
    rw [map_add, map_neg, co_sec, co_sec] at this
    rw [← QuotientAddGroup.out_eq' (a w), ← QuotientAddGroup.out_eq' (b w)]
    exact QuotientAddGroup.eq.2 this
  have key : ∀ (g' : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, w.adicCompletion K → ℂ), (∀ w : F, ∀ x, ∀ y ∈ Lw w, g' w.1 (x + y) = g' w.1 x) →
      (∀ w : F, {q : w.1.adicCompletion K ⧸ Lw w | g' w.1 q.out ≠ 0}.Finite) →
      ∑ᶠ x : AdelicMultiplicativeGroup K ⧸ L1, prodFn F g' x.out = ∏ w : F, ∑ᶠ q : w.1.adicCompletion K ⧸ Lw w, g' w.1 q.out := by
    intro g' hp hfin
    have hsup : Function.support (fun x : AdelicMultiplicativeGroup K ⧸ L1 => prodFn F g' x.out) ⊆ Set.range σ := by
      intro x hx
      have hi : x.out ∈ ArtinSoluble.X.Katz.integralMatricesOff (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) := by_contra fun h => hx (Set.indicator_of_notMem h _)
      refine ⟨fun w => QuotientAddGroup.mk (co w.1 x.out), ?_⟩
      rw [← QuotientAddGroup.out_eq' x]
      refine QuotientAddGroup.eq.2 (mem1.2 ⟨fun w => ?_, mem_L0.2 fun v => ?_⟩)
      · rw [map_add, map_neg, co_sec, QuotientAddGroup.out_eq' x]
        exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
      · rw [map_add, map_neg, QuotientAddGroup.out_eq' x]
        by_cases hv : v ∈ F
        · rw [co_sec _ ⟨v, hv⟩]
          exact hlw ⟨v, hv⟩ (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _))
        · rw [co_off _ v hv, neg_zero, zero_add]
          exact mem_integralOutside_iff_forall_mem_localIntegers.1 hi v hv
    have hval : ∀ q, prodFn F g' (σ q).out = ∏ w : F, g' w.1 (q w).out := by
      intro q
      rw [out_eq (inv g' hp), prodFn, Set.indicator_of_mem (mem_integralOutside_iff_forall_mem_localIntegers.2 fun v hv => by rw [co_off q v hv]; exact zero_mem _),
        ← Finset.prod_coe_sort]
      exact Finset.prod_congr rfl fun w _ => by rw [co_sec]
    rw [← finsum_mem_univ, finsum_mem_inter_support_eq' (fun x : AdelicMultiplicativeGroup K ⧸ L1 => prodFn F g' x.out) Set.univ (Set.range σ)
      (fun x hx => ⟨fun _ => hsup hx, fun _ => trivial⟩), finsum_mem_range σinj, finsum_congr hval,
      finsum_eq_sum_of_support_subset _ (s := Fintype.piFinset fun w => (hfin w).toFinset) (fun q hq => by
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Set.Finite.mem_toFinset]
        exact fun w => Finset.prod_ne_zero_iff.1 hq w (Finset.mem_univ w)),
      ← Finset.prod_univ_sum (fun w : F => (hfin w).toFinset) fun w q => g' w.1 q.out]
    exact Finset.prod_congr rfl fun w _ => (finsum_eq_sum_of_support_subset _ (by intro q hq; simpa using hq)).symm
  have hfs : ∀ (w : F) {h : w.1.adicCompletion K → ℂ}, ArtinAllFieldsProofs.Z.IsLocalSchwartz w.1 h → (∀ x, ∀ y ∈ Lw w, h (x + y) = h x) →
      {q : w.1.adicCompletion K ⧸ Lw w | h q.out ≠ 0}.Finite := fun w h hh hp => finite_support hh (how w) hp
  have hsum := key g hpw fun w => hfs w (hg w.1 w.2) (hpw w)
  let one : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, w.adicCompletion K → ℂ := fun w => (OO w : Set (w.adicCompletion K)).indicator 1
  have one_inv : ∀ w : F, ∀ x, ∀ y ∈ Lw w, one w.1 (x + y) = one w.1 x := fun w x y hy => by
    simp only [one, Set.indicator_apply, SetLike.mem_coe, (OO w.1).add_mem_cancel_right (hlw w hy), Pi.one_apply]
  have one_sch : ∀ w, ArtinAllFieldsProofs.Z.IsLocalSchwartz w (one w) := fun w =>
    ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ⟨{z | z - x ∈ OO w}, (isOpen_localIntegers w).preimage (continuous_sub_right x), by simp,
      fun z hz => by
        simp only [one, Set.indicator_apply, SetLike.mem_coe, Pi.one_apply]
        rw [show z = x + (z - x) by ring]
        simp only [(OO w).add_mem_cancel_right (show z - x ∈ OO w from hz)]⟩,
      HasCompactSupport.intro (isCompact_O w) fun x hx => Set.indicator_of_notMem hx _⟩
  have hidx : (L1.relIndex (L0 K) : ℂ) = ∏ w : F, ((Lw w).relIndex (OO w.1) : ℂ) := by
    rw [← ArtinAllFieldsLemmas.SchwartzMeanNormalisation.finsum_cosets L1 (L0 K) inf_le_right,
      finsum_congr (g := fun x : AdelicMultiplicativeGroup K ⧸ L1 => prodFn F one x.out) fun x => ?_, key one one_inv fun w => hfs w (one_sch w.1) (one_inv w)]
    · exact Finset.prod_congr rfl fun w _ => ArtinAllFieldsLemmas.SchwartzMeanNormalisation.finsum_cosets _ _ (hlw w)
    · by_cases hx : x.out ∈ L0 K
      · rw [Set.indicator_of_mem (SetLike.mem_coe.2 hx), prodFn, Set.indicator_of_mem (mem_integralOutside_iff_forall_mem_localIntegers.2 fun v _ => mem_L0.1 hx v),
          Pi.one_apply, Finset.prod_eq_one fun w _ => Set.indicator_of_mem (mem_L0.1 hx w) _]
      · rw [Set.indicator_of_notMem (fun k => hx k), prodFn]
        by_cases hi : x.out ∈ ArtinSoluble.X.Katz.integralMatricesOff (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K))
        · rw [Set.indicator_of_mem hi]
          obtain ⟨v, hv⟩ := not_forall.1 (mem_L0.not.1 hx)
          have hvF : v ∈ F := by_contra fun h => hv (mem_integralOutside_iff_forall_mem_localIntegers.1 hi v h)
          exact (Finset.prod_eq_zero hvF (Set.indicator_of_notMem hv _)).symm
        · rw [Set.indicator_of_notMem hi]
  obtain ⟨C, hC, hCs⟩ := prod_supp F hg
  have hfin : ∀ {Λ : AddSubgroup (AdelicMultiplicativeGroup K)}, IsOpen (Λ : Set (AdelicMultiplicativeGroup K)) → (∀ x, ∀ y ∈ Λ, prodFn F g (x + y) = prodFn F g x) →
      {q : AdelicMultiplicativeGroup K ⧸ Λ | prodFn F g q.out ≠ 0}.Finite := by
    intro Λ ho hp
    have := QuotientAddGroup.discreteTopology ho
    refine ((hC.image continuous_quotient_mk').finite_of_discrete).subset fun q hq => ?_
    exact ⟨q.out, hCs _ hq, QuotientAddGroup.out_eq' q⟩
  have h1 : (L1.relIndex (L0 K) : ℂ) * ∏ w ∈ F, ArtinAllFieldsProofs.Z.mean w (g w) = ∑ᶠ x : AdelicMultiplicativeGroup K ⧸ L1, prodFn F g x.out := by
    rw [hsum, hidx, ← Finset.prod_coe_sort F, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headMeanExists_holds K w.1 (g w.1) (hg w.1 w.2) (Lw w) (how w) (hlw w) (hpw w)
  have hall : ∀ Λ Λ₀ : AddSubgroup (AdelicMultiplicativeGroup K), (Λ₀ : Set (AdelicMultiplicativeGroup K)) = ArtinSoluble.X.Katz.integralMatricesOff ∅ → IsOpen (Λ : Set (AdelicMultiplicativeGroup K)) → Λ ≤ Λ₀ →
      (∀ x, ∀ y ∈ Λ, prodFn F g (x + y) = prodFn F g x) →
      (Λ.relIndex Λ₀ : ℂ) * (∏ w ∈ F, ArtinAllFieldsProofs.Z.mean w (g w)) = ∑ᶠ x : AdelicMultiplicativeGroup K ⧸ Λ, prodFn F g x.out := by
    intro Λ Λ₀ h0 ho hl hp
    obtain rfl : Λ₀ = L0 K := SetLike.coe_injective (h0.trans coe_L0.symm)
    have hM : IsOpen ((Λ ⊓ L1 : AddSubgroup (AdelicMultiplicativeGroup K)) : Set (AdelicMultiplicativeGroup K)) := ho.inter ho1
    have a := AddSubgroup.relIndex_mul_relIndex (Λ ⊓ L1) Λ _ inf_le_left hl
    have b := AddSubgroup.relIndex_mul_relIndex (Λ ⊓ L1) L1 _ inf_le_right inf_le_right
    have ne := index_ne_zero' hM
    have ne1 : (Λ ⊓ L1).relIndex Λ ≠ 0 := left_ne_zero_of_mul (a.symm ▸ ne)
    have s1 := sum_refine inf_le_left ne1 hp (hfin ho hp)
    have s2 := sum_refine (Λ := L1) inf_le_right (left_ne_zero_of_mul (b.symm ▸ ne)) (inv g hpw) (hfin ho1 (inv g hpw))
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 ne1 : ((Λ ⊓ L1).relIndex Λ : ℂ) ≠ 0) ?_
    rw [← s1, s2, ← h1, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, a, b]
  have hspec := Classical.epsilon_spec (p := fun c : ℂ => ∀ Λ Λ₀ : AddSubgroup (AdelicMultiplicativeGroup K), (Λ₀ : Set (AdelicMultiplicativeGroup K)) = ArtinSoluble.X.Katz.integralMatricesOff ∅ →
    IsOpen (Λ : Set (AdelicMultiplicativeGroup K)) → Λ ≤ Λ₀ → (∀ x, ∀ y ∈ Λ, prodFn F g (x + y) = prodFn F g x) →
    (Λ.relIndex Λ₀ : ℂ) * c = ∑ᶠ x : AdelicMultiplicativeGroup K ⧸ Λ, prodFn F g x.out) ⟨_, hall⟩
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (index_ne_zero' ho1))
    ((hspec L1 _ coe_L0 ho1 inf_le_right (inv g hpw)).trans h1.symm)

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
