import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DirectionExistence.Gluing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DirectionExistence.NilpotentPartQuotient

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps pv adjointDualOperator IsInnerNilpotentPart O3)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V : Subgroup F}

omit [TopologicalSpace F] [ClosedNormalSubgroupData F] in
theorem adl_mapDomain_val_apply (lV : V →₀ ℂ_[p]) (f : F → ℂ_[p]) (y : F) :
    adjointDualOperator p (lV.mapDomain Subtype.val) f y = pv p lV fun v => f (v * y) - f (y * v) := by
  show (lV.mapDomain Subtype.val).sum (fun v a => a * (f (v * y) - f (y * v))) = _
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rfl

theorem translate_sub_mem_SK [IsTopologicalGroup F] {D : Set (ℕ × ℕ)} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V D) (v : F) :
    (fun y => f (y * v) - f v) ∈ QuotientBidegreeFunctionals p ρ V D := by
  refine ⟨⟨(hf.1.1.comp (continuous_mul_const v)).sub continuous_const, by simp, fun y => ?_⟩, fun y r hr => ?_⟩
  · convert (BidegreeSpan p ρ V D).sub_mem (hf.1.2.2 (y * v)) (hf.1.2.2 v) using 1
    funext u
    simp only [dy, Pi.sub_apply, mul_assoc]
    ring
  · have := hf.2 (y * v) (v⁻¹ * r * v) (by simpa using ClosedNormalSubgroupData.nrm.conj_mem r hr v⁻¹)
    simp only [mul_assoc, mul_inv_cancel_left] at this
    simp only [mul_assoc, this]

theorem sub_mul_eq_leftAction_sub_rightDefectOperator [IsTopologicalGroup F] {T : Module.End ℂ_[p] (F → ℂ_[p])} (h : TlA p ρ T V) (ho : IsOpenNormalOverN V) (lV : V →₀ ℂ_[p])
    (hI : IsInnerNilpotentPart p ρ T V lV) (l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (hl : SupportedInBidegrees p ρ V {(1, 0)} l)
    (hv : ∀ φ ∈ HomsKillingCusps p V, ∀ m : F → ℂ_[p], (∀ v : V, m v = φ v) → l m = pv p lV φ)
    (k : ℕ) (f : F → ℂ_[p]) (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 2 2)) (hk : f ∈ T.maxGenEigenspace (k : ℂ_[p])) (z : F) (hz : z ∈ V) :
    T f z - k * f z = DifferenceContractionEnd l f z - RightDefectOperator l f z := by
  obtain ⟨H, R, x, w, hF, κ, hκ, hc⟩ := h.coef
  obtain ⟨S, -, hS⟩ := h.sub 2 2
  have mS : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 2 2) := fun g => by rw [← hS]; rfl
  let Z : Submodule ℂ_[p] (F → ℂ_[p]) :=
    { carrier := {g | ∀ v ∈ V, g v = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun a b v hv => by rw [Pi.add_apply, a v hv, b v hv, add_zero]
      smul_mem' := fun a _ b v hv => by rw [Pi.smul_apply, b v hv, smul_zero] }
  set A := adjointDualOperator p (lV.mapDomain (Subtype.val : V → F)) with hA
  let C : Fin R → Module.End ℂ_[p] (F → ℂ_[p]) := fun i => DifferenceContractionEnd (κ (Finsupp.single i 1))
  have hw : ∀ i, w i = 0 ∨ w i = 1 := fun i => by have := (hF.2.2.2.1 i).1; omega
  have hTZ : ∀ g ∈ S, g ∈ Z → T g ∈ Z := fun g hg hz =>
    (h.loc 3 g (h.st 2 2 g ((mS g).1 hg)).2.1 V ho.2.1 ho.2.2).1 hz
  have hTS : ∀ g ∈ S, T g ∈ S := fun g hg => (mS _).2 (h.st 2 2 g ((mS g).1 hg)).1
  have h12 : QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 2) ⊆ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 2 2) := quotientBidegreeFunctionals_mono p ρ V fun d hd => ⟨lt_trans hd.1 one_lt_two, hd.2⟩
  have hC1 : ∀ g ∈ S, ∀ i, C i g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 2) := fun g hg i =>
    ((h.st 2 2 g ((mS g).1 hg)).2.2.2 1 _ (supportedInBidegrees_mono p ρ (hκ _) (by
      rintro _ rfl; rw [bdeg_single_one]; split_ifs <;> simp))).1
  have hL1 : ∀ g ∈ S, DifferenceContractionEnd l g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 2) := fun g hg =>
    ((h.st 2 2 g ((mS g).1 hg)).2.2.2 1 _ (supportedInBidegrees_mono p ρ hl (by rintro _ rfl; simp))).1
  have hb : ∀ g ∈ S, ∀ y : F, (fun v : V => g (v * y) - g v - g y) ∈ HomsKillingCusps p V := fun g hg y => by
    have := sub_apply_one_mem_continuousHomSubmodule (((mS g).1 hg).1.2.2 y)
    simp only [dy, OneMemClass.coe_one, one_mul, ((mS g).1 hg).1.2.1, sub_zero] at this
    exact this
  have hx : ∀ g ∈ S, ∀ (v : V) (y : F), g (v * y) - g v - g y = ∑ i, x i v * C i g y := fun g hg v y => by
    obtain ⟨c, hc2⟩ := exists_hom_eq_sum_frame hF (hb g hg y)
    rw [hc2 v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← coeffForm_single_affine_eq_coeff hc (g y) c (fun u => g (u * y) - g u) (fun u => by rw [← hc2 u]; ring) i]
    rfl
  have hR : ∀ g ∈ S, ∀ v : V, RightDefectOperator l g v = ∑ i, x i v * l (C i g) := fun g hg v => by
    show l (fun u => g (v * u) - g v - g u) = _
    rw [show (fun u => g (v * u) - g v - g u) = ∑ i, x i v • C i g from funext fun u => by
      rw [hx g hg]; simp, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hAv : ∀ g ∈ S, ∀ v : V, A g v = DifferenceContractionEnd l g v - RightDefectOperator l g v := fun g hg v => by
    have a1 : DifferenceContractionEnd l g v = pv p lV fun u => g (u * v) - g u - g v := by
      rw [← hv _ (hb g hg v) (fun u => g (u * v) - g u - g v) fun _ => rfl]
      have : l (fun u => g (u * v) - g u - g v) = l (fun u => g (u * v) - g u) - g v • l 1 := by
        rw [← map_smul, ← map_sub]; congr 1; funext u; simp
      rw [this, hl.2 (0, 0) (by simp) 1 (mem_monomials_zero_zero_iff.2 rfl), smul_zero, sub_zero]
      rfl
    have a2 : RightDefectOperator l g v = pv p lV fun u => g (v * u) - g v - g u := by
      refine hv _ ?_ (fun u => g (v * u) - g v - g u) fun _ => rfl
      rw [show (fun u : V => g (v * u) - g v - g u) = ∑ i, x i v • fun u : V => C i g u from funext fun u => by
        rw [hx g hg]; simp]
      exact (continuousHomSubmodule₃ p V).sum_mem fun i _ => (continuousHomSubmodule₃ p V).smul_mem _ (restrict_mem_homs_of_quotientBidegreeFunctionals (hC1 g hg i))
    rw [a1, a2, hA, adl_mapDomain_val_apply]
    simp only [pv, Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hAS : ∀ g ∈ S, A g ∈ S := fun g hg => by
    rw [show A g = ∑ v ∈ lV.support, lV v • (tr (v : F) g - fun y => g (y * v) - g v) from funext fun y => by
      rw [hA, adl_mapDomain_val_apply]; simp [pv, Finsupp.sum, tr]]
    exact S.sum_mem fun v _ => S.smul_mem _ (S.sub_mem ((mS _).2 ((h.st 2 2 g ((mS g).1 hg)).2.2.1 v v.2).1)
      ((mS _).2 (translate_sub_mem_SK ((mS g).1 hg) v)))
  have he : ∀ i, ∃ e ∈ S, (∀ v : V, e v = x i v) ∧ (∀ v : V, T e v = w i * x i v) ∧ (w i : ℂ_[p]) * l e = 0 := by
    intro i
    have hxw := frame_mem_hw hF i
    have hx1 := padicHom_map_one₂ p (mem_hm_of_mem_hw p ρ hxw)
    rcases hw i with e | e <;> rw [e] at hxw ⊢
    · obtain ⟨g, hg, h1, h2⟩ := h.mon (1, 0) _ (mem_monomials_one_zero_iff.2 hxw)
      simp only [hx1, sub_zero] at h1
      refine ⟨g, (mS g).2 (quotientBidegreeFunctionals_mono p ρ V (fun d hd => ?_) hg), h1, fun v => by rw [h2, h1], by simp⟩
      obtain ⟨a1, a2⟩ := Prod.le_def.1 (le_of_lt (show d < (1, 0) from hd))
      exact ⟨by simp only at a1 a2; omega, by simp only at a1 a2; omega⟩
    · obtain ⟨g, hg, h1, h2⟩ := h.mon (0, 1) _ (mem_monomials_zero_one_iff.2 hxw)
      simp only [hx1, sub_zero] at h1
      refine ⟨g, (mS g).2 (quotientBidegreeFunctionals_mono p ρ V (fun d hd => ?_) hg), h1, fun v => by rw [h2, h1], ?_⟩
      · obtain ⟨a1, a2⟩ := Prod.le_def.1 (le_of_lt (show d < (0, 1) from hd))
        exact ⟨by simp only at a1 a2; omega, by simp only at a1 a2; omega⟩
      · rw [hl.2 (0, 1) (by simp) g (by rw [funext h1]; exact mem_monomials_zero_one_iff.2 hxw), mul_zero]
  choose e heS hex heT hel using he
  have hTh : ∀ g ∈ S, ∀ c : Fin R → ℂ_[p], (∀ v : V, g v = ∑ i, c i * x i v) →
      ∀ v : V, T g v = ∑ i, c i * (w i * x i v) := fun g hg c hgc v => by
    have := hTZ (g - ∑ i, c i • e i) (S.sub_mem hg (S.sum_mem fun i _ => S.smul_mem _ (heS i))) (fun u hu => by
      simp [hgc ⟨u, hu⟩, hex _ ⟨u, hu⟩]) v v.2
    simpa [heT, sub_eq_zero] using this
  have hlT : ∀ g ∈ S, ∀ i, l (T (C i g)) = 0 := fun g hg i => by
    obtain ⟨c, hc2⟩ := exists_hom_eq_sum_frame hF (restrict_mem_homs_of_quotientBidegreeFunctionals (hC1 g hg i))
    rw [form_congr_of_supported_of_eqOn hl.1 (m2 := ∑ j, c j • (w j : ℂ_[p]) • e j) fun v hv => by
      rw [hTh _ ((mS _).2 (h12 (hC1 g hg i))) c hc2 ⟨v, hv⟩]; simp [hex _ ⟨v, hv⟩]]
    simp only [map_sum, map_smul, smul_eq_mul, hel, mul_zero, Finset.sum_const_zero]
  have hD : ∀ g ∈ S, g ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow 2) := fun g hg => dg_self_eq_dj 2 ▸ ((mS g).1 hg).1
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hk
  have key := sub_smul_sub_mem_of_fallingFactorial_mem T A S Z hTS hAS hTZ (fun g _ hg v hv => by
      rw [hA, adl_mapDomain_val_apply]
      simp [pv, Finsupp.sum, fun u : V => hg _ (V.mul_mem u.2 hv), fun u : V => hg _ (V.mul_mem hv u.2)])
    (fun g hg v hv => by
      have a1 : (fun u : V => A g u) ∈ continuousHomSubmodule₃ p V := by
        rw [show (fun u : V => A g u) = (fun u : V => DifferenceContractionEnd l g u) - ∑ i, l (C i g) • x i from funext fun u => by
          rw [hAv g hg, hR g hg]; simp [mul_comm]]
        exact (continuousHomSubmodule₃ p V).sub_mem (restrict_mem_homs_of_quotientBidegreeFunctionals (hL1 g hg))
          ((continuousHomSubmodule₃ p V).sum_mem fun i _ => (continuousHomSubmodule₃ p V).smul_mem _ (mem_hm_of_mem_hw p ρ (frame_mem_hw hF i)))
      rw [hA, adl_mapDomain_val_apply, ← hA]
      refine Finset.sum_eq_zero fun u _ => ?_
      have a2 := a1.1.2 u ⟨v, hv⟩
      have a3 := a1.1.2 ⟨v, hv⟩ u
      push_cast at a2 a3
      linear_combination lV u * (a2 - a3))
    (fun g hg v hv => by
      have a1 := hTh (DifferenceContractionEnd l g - A g) (S.sub_mem ((mS _).2 (h12 (hL1 g hg))) (hAS g hg)) (fun i => l (C i g))
        (fun u => by rw [Pi.sub_apply, hAv g hg, hR g hg]; simp [mul_comm]) ⟨v, hv⟩
      have a2 := hAv _ (hTS g hg) ⟨v, hv⟩
      have a3 := (h.functionalCondition 2 g (hD g hg) l hl.1).2 0 (supportedInBidegrees_mono p ρ hl (by rintro _ rfl; simp))
      have a4 : ∀ i, l (C i (T g)) = w i * l (C i g) := fun i => by
        have := (h.functionalCondition 2 g (hD g hg) _ (hκ (Finsupp.single i 1)).1).2 (w i) (supportedInBidegrees_mono p ρ (hκ _) (by
          rintro _ rfl; rw [bdeg_single_one]; rcases hw i with e | e <;> simp [e]))
        rw [show C i (T g) = _ from this, map_add, map_smul, smul_eq_mul, show l (T (DifferenceContractionEnd _ g)) = 0 from hlT g hg i,
          zero_add]
      rw [hR _ (hTS g hg), a3, Nat.cast_zero, zero_smul, add_zero] at a2
      simp only [a4] at a2
      rw [map_sub, Pi.sub_apply] at a1
      rw [Pi.sub_apply, a2, Finset.sum_congr rfl fun i _ => show x i ⟨v, hv⟩ * (w i * l (C i g)) =
        l (C i g) * (w i * x i ⟨v, hv⟩) by ring, ← a1]
      ring) 3
    (fun g hg v hv => hI.2 g (h.st 2 2 g ((mS g).1 hg)).2.1 ((mS g).1 hg).2 ⟨v, hv⟩) k m f ((mS f).2 hf) hm z hz
  rw [← hAv f ((mS f).2 hf) ⟨z, hz⟩]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at key
  linear_combination key
end
end AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
