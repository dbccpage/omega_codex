import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.Descent

namespace AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem np_mem_SK_DG (hT : DerivativeWeightProps p ρ T V) (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (j b : ℕ) {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) :
    CorrectedNilpotentPart T l f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) := by
  have := sub_smul_mem_quotientBidegreeFunctionals p hT.toTlA j b (sub_smul_mem_quotientBidegreeFunctionals p hT.toTlA j b (hT.st j b f hf).1 (hT.semisimplePartMem j b f hf) 1)
    (leftAction_mem_and_commute_derivative p hT.toTlA hl j b hf).2.1 1
  simp only [one_smul] at this
  exact this

theorem correctedNilpotentPart_eq_zero_of_vanishing (hT : DerivativeWeightProps p ρ T V) (hV : IsOpenNormalOverN V) (hl : Sup V l) (j b : ℕ) {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b))
    (h0 : ∀ v ∈ V, f v = 0) {z : F} (hz : z ∈ V) : CorrectedNilpotentPart T l f z = 0 := by
  have h1 := (hT.loc _ f (hT.st j b f hf).2.1 V hV.2.1 hV.2.2).1 h0 z hz
  have h2 := (hT.locs j f (sk_DG_subset_sk_DJ p j b hf) V hV.2.1 hV.2.2).1 h0 z hz
  have h3 : DifferenceContractionEnd l f z = 0 := hl _ fun w hw => by rw [h0 _ (V.mul_mem hw hz), h0 w hw, sub_zero]
  simp only [CorrectedNilpotentPart, LinearMap.sub_apply, Pi.sub_apply, h1, h2, h3, sub_zero]

theorem generator_mem_subgroup {g : ℕ} (α β : Fin g → V) (r : Fin g × Bool) : gn α β r ∈ V := by
  unfold gn
  split_ifs
  exacts [(β _).2, (α _).2]

theorem sum_correctedNilpotentPart_boundary_eq_zero (hT : DerivativeWeightProps p ρ T V) (hV : IsOpenNormalOverN V) (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (j b : ℕ) (hY : NilpotentPartScalarOnKernel p ρ T l V (TotalAndWeightOneDegreeBelow (j + 1) b))
    {ι : Type} [Fintype ι] {x : ι → F} (hx : ∀ r, x r ∈ V) {e : ι → F → ℂ_[p]} (he : ∀ r, e r ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b))
    {u : ι → ι → F → ℂ_[p]} (hu : ∀ r s, u r s ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j + 1) b) ∧ u s r = -u r s)
    (heu : ∀ r, ∀ v ∈ V, e r v = ∑ s, (tr (x s) (u r s) v - u r s v)) : ∑ r, CorrectedNilpotentPart T l (e r) (x r) = 0 := by
  obtain ⟨S, -, hS⟩ := hT.sub j b
  have mem : ∀ f, f ∈ S ↔ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) := fun f => by rw [← hS]; rfl
  have h1 : ∀ r, CorrectedNilpotentPart T l (e r) (x r) =
      ∑ s, (CorrectedNilpotentPart T l (u r s) (x s * x r) - CorrectedNilpotentPart T l (u r s) (x s) - CorrectedNilpotentPart T l (u r s) (x r)) := fun r => by
    have h2 := correctedNilpotentPart_eq_zero_of_vanishing hT hV hl.1 j b (f := e r - ∑ s, (tr (x s) (u r s) - u r s))
      ((mem _).1 (S.sub_mem ((mem _).2 (he r)) (S.sum_mem fun s _ =>
        (mem _).2 ((hT.st _ b _ (hu r s).1).2.2.1 _ (hx s)).2)))
      (fun v hv => by simp only [Pi.sub_apply, Finset.sum_apply, heu r v hv, sub_self]) (hx r)
    rw [map_sub, map_sum, Pi.sub_apply, sub_eq_zero, Finset.sum_apply] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sub, np_tr_comm p hT hl.1 _ (sk_DG_subset_sk_DJ p _ b (hu r s).1) (hx s)]
    rfl
  have h3 : ∀ r s, CorrectedNilpotentPart T l (u r s) (x s * x r) = CorrectedNilpotentPart T l (u r s) (x r * x s) := fun r s => by
    have h4 := map_mul_of_mem_abelianisationKernel p ρ (np_mem_SK_DG hT hl _ b (hu r s).1).1 (commutator_mem_abelianisationKernel p (hx s) (hx r)) (x r * x s)
    rw [hY _ (hu r s).1 _ (commutator_mem_abelianisationKernel p (hx s) (hx r)), zero_add] at h4
    rw [← h4]
    simp [cm, mul_assoc]
  simp only [h1]
  have h5 := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun r s : ι =>
    CorrectedNilpotentPart T l (u r s) (x s * x r) - CorrectedNilpotentPart T l (u r s) (x s) - CorrectedNilpotentPart T l (u r s) (x r))
  have h6 : ∑ s, ∑ r, (CorrectedNilpotentPart T l (u r s) (x s * x r) - CorrectedNilpotentPart T l (u r s) (x s) - CorrectedNilpotentPart T l (u r s) (x r)) =
      -∑ s, ∑ r, (CorrectedNilpotentPart T l (u s r) (x r * x s) - CorrectedNilpotentPart T l (u s r) (x r) - CorrectedNilpotentPart T l (u s r) (x s)) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    rw [h3 r s, (hu r s).2, map_neg]
    simp only [Pi.neg_apply]
    ring
  rw [h6] at h5
  linear_combination (1 / 2 : ℂ_[p]) * h5

omit [ClosedNormalSubgroupData F] in
theorem exists_supported_form_factor [IsTopologicalGroup F] {E : Type} [AddCommGroup E] [Module ℂ_[p] E] [FiniteDimensional ℂ_[p] E]
    (Φ : E →ₗ[ℂ_[p]] (F → ℂ_[p])) (G : E →ₗ[ℂ_[p]] ℂ_[p]) (h : ∀ e, (∀ v ∈ V, Φ e v = 0) → G e = 0) :
    ∃ y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], Sup V y ∧ (∀ f, Continuous f → Continuous (RightDefectOperator y f)) ∧ ∀ e, G e = y (Φ e) := by
  have hG : G ∈ Submodule.span ℂ_[p] (Set.range fun v : V => (LinearMap.proj (v : F)).comp Φ) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun e he => h e fun v hv => (Submodule.mem_iInf _).1 he ⟨v, hv⟩
  clear h
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨v, rfl⟩ := hG
    refine ⟨LinearMap.proj (v : F), fun m hm => hm v v.2, fun f hf => ?_, fun e => rfl⟩
    exact ((hf.comp (continuous_id.mul continuous_const)).sub hf).sub continuous_const
  | zero => exact ⟨0, fun _ _ => rfl, fun _ _ => continuous_const, fun _ => rfl⟩
  | add G G' _ _ h h' =>
    obtain ⟨y, h1, h2, h3⟩ := h
    obtain ⟨y', h1', h2', h3'⟩ := h'
    exact ⟨y + y', fun m hm => by simp [h1 m hm, h1' m hm], fun f hf => (h2 f hf).add (h2' f hf),
      fun e => by simp [h3, h3']⟩
  | smul a G _ h =>
    obtain ⟨y, h1, h2, h3⟩ := h
    exact ⟨a • y, fun m hm => by simp [h1 m hm], fun f hf => (h2 f hf).const_smul a, fun e => by simp [h3]⟩

theorem kernel_to_module_of_closedFamiliesAreBoundaries (p : ℕ) [Fact p.Prime] (hG : GenericOrGeneratorStatement p) (hT : SenOperatorWeightFacts p) (hK : KoszulClosedFamiliesAreBoundaries p) : HP_Cut p := by
  intro B c T hSt l hl V hV j b hY
  classical
  have tl := hT B c T hSt V hV.1
  have hl := hl V hV.1
  obtain ⟨⟨g, α, β, hg, hi⟩, -⟩ := hG B c V hV.1
  obtain ⟨S, hSf, hS⟩ := tl.sub j b
  have mem : ∀ f, f ∈ S ↔ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b) := fun f => by rw [← hS]; rfl
  obtain ⟨y, hy, hc, hyG⟩ := exists_supported_form_factor (V := V) (E := Fin g × Bool → S)
    (∑ r, (tr (gn α β r) - 1) ∘ₗ S.subtype ∘ₗ LinearMap.proj r)
    (∑ r, LinearMap.proj (gn α β r) ∘ₗ CorrectedNilpotentPart T l ∘ₗ S.subtype ∘ₗ LinearMap.proj r) fun e he => by
      obtain ⟨u, hu, heu⟩ := (hK B c V hV.1 g α β hg (by have := hV.2; omega) j b).2 (fun r => e r)
        (fun r => (mem _).1 (e r).2) fun v hv => by simpa [LinearMap.sum_apply] using he v hv
      simpa [LinearMap.sum_apply] using sum_correctedNilpotentPart_boundary_eq_zero tl hV.1 hl j b hY (generator_mem_subgroup α β) (fun r => (mem _).1 (e r).2) hu heu
  have h1 : ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), ∀ r, CorrectedNilpotentPart T l f (gn α β r) = RightDefectOperator y f (gn α β r) := fun f hf r => by
    have := hyG (Pi.single r ⟨f, (mem f).2 hf⟩)
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp),
      Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp)] at this
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, Submodule.subtype_apply] at this
    exact this
  have h2 : ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), ∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup c.F), CorrectedNilpotentPart T l f n = RightDefectOperator y f n := fun f hf n hn => by
    have h3 := np_mem_SK_DG tl hl j b hf
    rw [rf_apply_abelianisationKernel_eq_zero p c.ρ hf.1 y (mem_abelianisationKernel_of_mem_N p hV.1.2.2 hn), ← h3.1.2.1, ← h3.2 1 n hn, one_mul]
  have h4 : ∀ w ∈ V, (∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f w = RightDefectOperator y f w) → ∀ z : c.F,
      (∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f z = RightDefectOperator y f z) →
      ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f (w * z) = RightDefectOperator y f (w * z) := fun w hw h z hz f hf => by
    have h5 := hz _ ((tl.st j b f hf).2.2.1 w hw).1
    rw [np_tr_comm p tl hl.1 j (sk_DG_subset_sk_DJ p j b hf) hw, rf_tr_comm] at h5
    have h6 : CorrectedNilpotentPart T l f (w * z) - CorrectedNilpotentPart T l f w = RightDefectOperator y f (w * z) - RightDefectOperator y f w := h5
    linear_combination h6 + h f hf
  refine ⟨y, hy, fun f hf z hz => (hg.den {z | z ∈ V ∧ ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f z = RightDefectOperator y f z} ?_
    ⟨V.one_mem, fun f hf => h2 f hf 1 (Subgroup.one_mem _)⟩
    (fun w hw r => ⟨V.mul_mem hw.1 (generator_mem_subgroup α β r), h4 w hw.1 hw.2 _ fun f hf => h1 f hf r⟩)
    (fun w hw n hn => ⟨V.mul_mem hw.1 (hV.1.2.2 hn), h4 w hw.1 hw.2 _ fun f hf => h2 f hf n hn⟩) z hz).2 f hf⟩
  refine (V.isClosed_of_isOpen hV.1.2.1).inter ?_
  show IsClosed {z : c.F | ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f z = RightDefectOperator y f z}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_eq (np_mem_SK_DG tl hl j b hf).1.1 (hc f hf.1.1)

end AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
