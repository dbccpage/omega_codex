import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DirectionExistence.SubgroupDirection

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps pv adjointDualOperator IsInnerNilpotentPart O3)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V : Subgroup F}

open Classical in
def subgroupExtendByZeroLinear (p : ℕ) [Fact p.Prime] (V : Subgroup F) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) where
  toFun h := fun y => if hy : y ∈ V then h ⟨y, hy⟩ else 0
  map_add' f g := by funext y; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext y; simp only [Pi.smul_apply]; split_ifs <;> simp

omit [TopologicalSpace F] [ClosedNormalSubgroupData F] in
theorem ext_v (h : V → ℂ_[p]) (y : F) (hy : y ∈ V) : subgroupExtendByZeroLinear p V h y = h ⟨y, hy⟩ := dif_pos hy

omit [TopologicalSpace F] [ClosedNormalSubgroupData F] in
theorem form_congr_of_supported_of_eqOn {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (h : Sup V l) {m m2 : F → ℂ_[p]} (e : ∀ v ∈ V, m v = m2 v) :
    l m = l m2 := by
  rw [← sub_eq_zero, ← map_sub]
  exact h _ fun v hv => by rw [Pi.sub_apply, e v hv, sub_self]

theorem restrict_mem_QQ_univ {V2 : Subgroup F} (h : V2 ≤ V) {m : F → ℂ_[p]} (hm : (fun v : V => m v) ∈ BidegreeSpan p ρ V Set.univ) :
    (fun v : V2 => m v) ∈ BidegreeSpan p ρ V2 Set.univ := by
  have : ∀ g ∈ BidegreeSpan p ρ V Set.univ, (fun v : V2 => g ⟨v, h v.2⟩) ∈ BidegreeSpan p ρ V2 Set.univ := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, hm⟩ := hm
      exact Submodule.subset_span ⟨d, hd, FirstOrderJetsCompleteCurves.U.poly_mon_restr p ρ h d hm⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ a hx
  exact this _ hm

theorem isOpenNormalOverN_inf {V2 : Subgroup F} (h : IsOpenNormalOverN V) (h2 : IsOpenNormalOverN V2) : IsOpenNormalOverN (V ⊓ V2) :=
  ⟨haveI := h.1; haveI := h2.1; inferInstance, h.2.1.inter h2.2.1, le_inf h.2.2 h2.2.2⟩

theorem exists_direction_for_all_subgroups (lV : (V : Subgroup F) → (V →₀ ℂ_[p]))
    (hc : ∀ (V V2 : Subgroup F) (h : V2 ≤ V), IsOpenNormalOverN V → IsOpenNormalOverN V2 → ∀ φ ∈ HomsKillingCusps p V,
      pv p (lV V2) (fun v : V2 => φ ⟨v, h v.2⟩) = pv p (lV V) φ)
    (hl : ∀ V : Subgroup F, IsOpenNormalOverN V → ∃ l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], SupportedInBidegrees p ρ V {(1, 0)} l ∧
      ∀ φ ∈ HomsKillingCusps p V, ∀ m : F → ℂ_[p], (∀ v : V, m v = φ v) → l m = pv p (lV V) φ) 
    (hq : ∀ V : Subgroup F, IsOpenNormalOverN V → ∀ φ ∈ HomsKillingCusps p V, φ ∈ BidegreeSpan p ρ V Set.univ) (V0 : Subgroup F) (h0 : IsOpenNormalOverN V0) :
    ∃ l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p ρ l ∧ ∀ V : Subgroup F, IsOpenNormalOverN V →
      ∀ φ ∈ HomsKillingCusps p V, ∀ m : F → ℂ_[p], (∀ v : V, m v = φ v) → l m = pv p (lV V) φ := by
  choose lam hH hv using hl
  have hle : ∀ (V V2 : Subgroup F) (h : V2 ≤ V) (o : IsOpenNormalOverN V) (o2 : IsOpenNormalOverN V2) (m : F → ℂ_[p]),
      (fun v : V => m v) ∈ BidegreeSpan p ρ V Set.univ → lam V2 o2 m = lam V o m := by
    intro V V2 h o o2 m hm
    have key : ∀ g ∈ BidegreeSpan p ρ V Set.univ, lam V2 o2 (subgroupExtendByZeroLinear p V g) = lam V o (subgroupExtendByZeroLinear p V g) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨d, -, hg⟩ := hg
        have e1 : (fun v : V => subgroupExtendByZeroLinear p V g v) = g := funext fun v => ext_v g v v.2
        have e2 : (fun v : V2 => subgroupExtendByZeroLinear p V g v) = fun v : V2 => g ⟨v, h v.2⟩ := funext fun v => ext_v g v (h v.2)
        have hg2 := FirstOrderJetsCompleteCurves.U.poly_mon_restr p ρ h d hg
        by_cases e : d = (1, 0)
        · subst e
          rw [hv V o g (mem_hm_of_mem_hw p ρ (mem_monomials_one_zero_iff.1 hg)) _ (congrFun e1),
            hv V2 o2 _ (mem_hm_of_mem_hw p ρ (mem_monomials_one_zero_iff.1 hg2)) _ (congrFun e2), hc V V2 h o o2 g (mem_hm_of_mem_hw p ρ (mem_monomials_one_zero_iff.1 hg))]
        · rw [(hH V o).2 d e _ (by rw [e1]; exact hg), (hH V2 o2).2 d e _ (by rw [e2]; exact hg2)]
      | zero => simp only [map_zero]
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
      | smul a x _ hx => simp only [map_smul, hx]
    have e : ∀ v ∈ V, m v = subgroupExtendByZeroLinear p V (fun v : V => m v) v := fun v hv => (ext_v (fun v : V => m v) v hv).symm
    rw [form_congr_of_supported_of_eqOn (hH V o).1 e, form_congr_of_supported_of_eqOn (hH V2 o2).1 fun v hv => e v (h hv), key _ hm]
  have heq : ∀ (V V2 : Subgroup F) (o : IsOpenNormalOverN V) (o2 : IsOpenNormalOverN V2) (m : F → ℂ_[p]), (fun v : V => m v) ∈ BidegreeSpan p ρ V Set.univ →
      (fun v : V2 => m v) ∈ BidegreeSpan p ρ V2 Set.univ → lam V2 o2 m = lam V o m := fun V V2 o o2 m hm hm2 =>
    (hle V2 _ inf_le_right o2 (isOpenNormalOverN_inf o o2) m hm2).symm.trans (hle V _ inf_le_left o (isOpenNormalOverN_inf o o2) m hm)
  let P : Submodule ℂ_[p] (F → ℂ_[p]) :=
    { carrier := {m | ∃ V : Subgroup F, IsOpenNormalOverN V ∧ (fun v : V => m v) ∈ BidegreeSpan p ρ V Set.univ}
      zero_mem' := ⟨V0, h0, Submodule.zero_mem _⟩
      add_mem' := fun ⟨V, o, h⟩ ⟨V2, o2, h2⟩ => ⟨V ⊓ V2, isOpenNormalOverN_inf o o2,
        Submodule.add_mem _ (restrict_mem_QQ_univ inf_le_left h) (restrict_mem_QQ_univ inf_le_right h2)⟩
      smul_mem' := fun a _ ⟨V, o, h⟩ => ⟨V, o, Submodule.smul_mem _ a h⟩ }
  let l0 : P → ℂ_[p] := fun m => lam m.2.choose m.2.choose_spec.1 m
  have hl0 : ∀ (m : P) (V : Subgroup F) (o : IsOpenNormalOverN V), (fun v : V => (m : F → ℂ_[p]) v) ∈ BidegreeSpan p ρ V Set.univ →
      l0 m = lam V o m := fun m V o hm => heq V _ o _ m hm m.2.choose_spec.2
  let l1 : P →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := l0
      map_add' := fun m m2 => by
        obtain ⟨V, o, h⟩ := m.2
        obtain ⟨V2, o2, h2⟩ := m2.2
        have a1 := restrict_mem_QQ_univ (V2 := V ⊓ V2) inf_le_left h
        have a2 := restrict_mem_QQ_univ (V2 := V ⊓ V2) inf_le_right h2
        rw [hl0 m _ (isOpenNormalOverN_inf o o2) a1, hl0 m2 _ (isOpenNormalOverN_inf o o2) a2, hl0 (m + m2) _ (isOpenNormalOverN_inf o o2) (Submodule.add_mem _ a1 a2),
          Submodule.coe_add, map_add]
      map_smul' := fun a m => by
        obtain ⟨V, o, h⟩ := m.2
        rw [hl0 m V o h, hl0 (a • m) V o (Submodule.smul_mem _ a h), Submodule.coe_smul, map_smul, RingHom.id_apply] }
  obtain ⟨l, hl⟩ := LinearMap.exists_extend l1
  have hlv : ∀ (V : Subgroup F) (o : IsOpenNormalOverN V) (m : F → ℂ_[p]), (fun v : V => m v) ∈ BidegreeSpan p ρ V Set.univ →
      l m = lam V o m := fun V o m hm =>
    (LinearMap.congr_fun hl ⟨m, V, o, hm⟩).trans (hl0 ⟨m, V, o, hm⟩ V o hm)
  refine ⟨l, fun V o => ⟨fun m hm => ?_, fun d hd m hm => ?_⟩, ?_⟩
  · rw [hlv V o m (by rw [show (fun v : V => m v) = 0 from funext fun v => hm v v.2]; exact Submodule.zero_mem _),
      (hH V o).1 m hm]
  · rw [hlv V o m (Submodule.subset_span ⟨d, trivial, hm⟩), (hH V o).2 d hd m hm]
  · intro V o φ hφ m hm
    rw [hlv V o m (by rw [show (fun v : V => m v) = φ from funext hm]; exact hq V o φ hφ), hv V o φ hφ m hm]
end
end AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
