import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.WeightEigenfunctions

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Topology

section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

def zeroExtendedHomsPadicComplex (U : Subgroup X.Q) : Submodule ℂ_[p] X.F where
  carrier := {f | IsZeroExtendedHom U f}
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ => by simp⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun x hx => by simp [ha.2.1 x hx, hb.2.1 x hx],
    fun x hx y hy => by simp only [Pi.add_apply, ha.2.2 x hx y hy, hb.2.2 x hx y hy]; ring⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c, fun x hx => by simp [hf.2.1 x hx],
    fun x hx y hy => by simp only [Pi.smul_apply, smul_eq_mul, hf.2.2 x hx y hy]; ring⟩

theorem polynomial_two_of_isZeroExtendedHom (U : Subgroup X.Q) (f : X.F) (hf : IsZeroExtendedHom U f) : IsKilledByAugmentationPower U 2 f := by
  refine ⟨hf.1, fun l hl hlU => ?_⟩
  obtain ⟨x1, x2, rfl⟩ := List.length_eq_two.1 hl
  have h1 : x1 ∈ U := hlU x1 (by simp)
  have h2 : x2 ∈ U := hlU x2 (by simp)
  funext y
  simp only [IteratedDifference₂, Pi.zero_apply]
  by_cases hy : y ∈ U
  · rw [hf.2.2 _ h2 _ (U.mul_mem h1 hy), hf.2.2 _ h1 _ hy, hf.2.2 _ h2 _ hy]; ring
  · have a1 : x1 * y ∉ U := fun h => hy ((U.mul_mem_cancel_left h1).1 h)
    have a2 : x2 * (x1 * y) ∉ U := fun h => a1 ((U.mul_mem_cancel_left h2).1 h)
    have a3 : x2 * y ∉ U := fun h => hy ((U.mul_mem_cancel_left h2).1 h)
    rw [hf.2.1 _ a1, hf.2.1 _ a2, hf.2.1 _ a3, hf.2.1 _ hy]; ring

theorem indicator_polynomial_and_isLocallyConstant (U : Subgroup X.Q) (hU : IsOpen (U : Set X.Q)) :
    IsKilledByAugmentationPower U 2 (Set.indicator (U : Set X.Q) 1 : X.F) ∧ IsLocallyConstant (Set.indicator (U : Set X.Q) 1 : X.F) := by
  have hcl : IsClopen (U : Set X.Q) := ⟨U.isClosed_of_isOpen hU, hU⟩
  have hlc : IsLocallyConstant (Set.indicator (U : Set X.Q) 1 : X.F) := by
    rw [← LocallyConstant.coe_charFn ℂ_[p] hcl]; exact LocallyConstant.isLocallyConstant _
  refine ⟨⟨hlc.continuous, fun l hl hlU => ?_⟩, hlc⟩
  obtain ⟨x1, x2, rfl⟩ := List.length_eq_two.1 hl
  have h1 : x1 ∈ U := hlU x1 (by simp)
  have h2 : x2 ∈ U := hlU x2 (by simp)
  funext y
  simp only [IteratedDifference₂, Pi.zero_apply]
  have e : ∀ x ∈ U, ∀ z, (Set.indicator (U : Set X.Q) 1 : X.F) (x * z) = (Set.indicator (U : Set X.Q) 1 : X.F) z := by
    intro x hx z
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem (show x * z ∈ (U : Set X.Q) from U.mul_mem hx hz), Set.indicator_of_mem (show z ∈ (U : Set X.Q) from hz)]
      rfl
    · rw [Set.indicator_of_notMem (show x * z ∉ (U : Set X.Q) from fun h => hz ((U.mul_mem_cancel_left hx).1 h)),
        Set.indicator_of_notMem (show z ∉ (U : Set X.Q) from hz)]
  rw [e _ h2, e _ h1, e _ h2]; ring

open Classical in
theorem isZeroExtendedHom_dite_of_isHom (U : Subgroup X.Q) (hU : IsOpen (U : Set X.Q)) (φ : U → ℂ_[p]) (hφ : FreeProPHodgeTateWeights.isContinuousHomToCp p U φ) :
    IsZeroExtendedHom U (fun q => if hq : q ∈ U then φ ⟨q, hq⟩ else 0) := by
  have hcl : IsClosed (U : Set X.Q) := U.isClosed_of_isOpen hU
  refine ⟨?_, fun x hx => dif_neg hx, fun x hx y hy => ?_⟩
  · have c1 : ContinuousOn (fun q => if hq : q ∈ U then φ ⟨q, hq⟩ else 0) (U : Set X.Q) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr hφ.1 fun v => ?_
      simp
    have c2 : ContinuousOn (fun q => if hq : q ∈ U then φ ⟨q, hq⟩ else 0) (U : Set X.Q)ᶜ :=
      (continuousOn_const (c := (0 : ℂ_[p]))).congr fun q hq => dif_neg hq
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q ∈ U
    · exact (hU.continuousOn_iff.1 c1) hq
    · exact (hcl.isOpen_compl.continuousOn_iff.1 c2) hq
  · simp only []
    rw [dif_pos hx, dif_pos hy, dif_pos (U.mul_mem hx hy)]
    exact hφ.2 ⟨x, hx⟩ ⟨y, hy⟩

theorem isZeroExtendedHom_sa_of_stable {H : Subgroup (padicInertiaSubgroup p)} (s : H →* X.E) (U : Subgroup X.Q) (t : H)
    (hK : ∀ q, X.κ (s t) q ∈ U ↔ q ∈ U) (f : X.F) (hf : IsZeroExtendedHom U f) : IsZeroExtendedHom U (sa s t f) := by
  have hK' : ∀ q, X.κ (s t)⁻¹ q ∈ U ↔ q ∈ U := fun q => by
    have := hK (X.κ (s t)⁻¹ q); rw [action_apply_action_inv] at this; exact this.symm
  have hce : Continuous fun q => X.κ (s t)⁻¹ q := X.con.2.2.comp (continuous_const.prodMk continuous_id)
  have hcs : Continuous fun z : ℂ_[p] => (t : padicInertiaSubgroup p) • z := continuous_const_smul _
  refine ⟨hcs.comp (hf.1.comp hce), fun x hx => ?_, fun x hx y hy => ?_⟩
  · show (t : padicInertiaSubgroup p) • f (X.κ (s t)⁻¹ x) = 0
    rw [hf.2.1 _ (fun h => hx ((hK' x).1 h))]; exact smul_zero _
  · show (t : padicInertiaSubgroup p) • f (X.κ (s t)⁻¹ (x * y)) = (t : padicInertiaSubgroup p) • f (X.κ (s t)⁻¹ x) + (t : padicInertiaSubgroup p) • f (X.κ (s t)⁻¹ y)
    rw [map_mul, hf.2.2 _ ((hK' x).2 hx) _ ((hK' y).2 hy)]; exact smul_add _ _ _

end

theorem g1_of : LogarithmConvergenceBounds → InducedOperatorExists → StableFunctionSpaceDescent₂ → InducedOperatorGroupLaw → IntegralWeightsOnJets₂ → G1 := by
  intro _ hOP hSF hCM hZW p _ X H s Θ hPt ν T hNp hNt0 hOpT hMb hIw U hU
  classical
  have hNt1 := hPt.2.2.2.1
  obtain ⟨T1, hOp1, hL1, -⟩ := hOP p X 1 Θ hNt1
  have hind := indicator_polynomial_and_isLocallyConstant U hU
  have h0 : T1 (Set.indicator (U : Set X.Q) 1) = 0 := (hL1 U 2 _ _ hU hind.1 hind.1).2.2 hind.2
  have hTW : ∀ f ∈ zeroExtendedHomsPadicComplex U, IsKilledByAugmentationPower U 2 f ∧ T1 f ∈ zeroExtendedHomsPadicComplex U := by
    intro f hf
    have hf' : IsZeroExtendedHom U f := hf
    have hpl := polynomial_two_of_isZeroExtendedHom U f hf'
    refine ⟨hpl, ?_⟩
    have hL := hL1 U 2 f _ hU hpl hind.1
    have hfi : f * Set.indicator (U : Set X.Q) 1 = f := by
      funext q
      by_cases hq : q ∈ U
      · simp [Set.indicator_of_mem (show q ∈ (U : Set X.Q) from hq)]
      · simp [Set.indicator_of_notMem (show q ∉ (U : Set X.Q) from hq), hf'.2.1 q hq]
    have hsh : ∀ a ∈ U, (fun v => f (v * a)) = f + f a • Set.indicator (U : Set X.Q) 1 ∧
        (fun v => f (a * v)) = f + f a • Set.indicator (U : Set X.Q) 1 := by
      intro a ha
      constructor <;> funext v <;> by_cases hv : v ∈ U
      · simp [Set.indicator_of_mem (show v ∈ (U : Set X.Q) from hv), hf'.2.2 v hv a ha]
      · simp [Set.indicator_of_notMem (show v ∉ (U : Set X.Q) from hv), hf'.2.1 v hv,
          hf'.2.1 _ (fun h => hv ((U.mul_mem_cancel_right ha).1 h))]
      · simp [Set.indicator_of_mem (show v ∈ (U : Set X.Q) from hv), hf'.2.2 a ha v hv, add_comm]
      · simp [Set.indicator_of_notMem (show v ∉ (U : Set X.Q) from hv), hf'.2.1 v hv,
          hf'.2.1 _ (fun h => hv ((U.mul_mem_cancel_left ha).1 h))]
    refine ⟨hL.1.1, fun x hx => ?_, fun x hx y hy => ?_⟩
    · have e := congrFun hL.2.1 x
      rw [hfi, h0, mul_zero, add_zero, Pi.mul_apply, Set.indicator_of_notMem (show x ∉ (U : Set X.Q) from hx), mul_zero] at e
      exact e
    · have e := (hCM p X 1 Θ T1 U 2 f hNt1 hOp1 hU hpl).2 x y
      rw [(hsh y hy).1, (hsh x hx).2, map_add, map_add, map_smul, map_smul, h0] at e
      simpa using e
  obtain ⟨K, hK⟩ := exists_openSubgroup_section_stabilizing s hPt.2.1 U hU
  have hsaW : ∀ t ∈ K, ∀ f ∈ zeroExtendedHomsPadicComplex U, sa s t f ∈ zeroExtendedHomsPadicComplex U := fun t ht f hf => isZeroExtendedHom_sa_of_stable s U t (hK t ht) f hf
  have hWsa : ∀ᶠ t in 𝓝 (1 : H), ∀ f ∈ zeroExtendedHomsPadicComplex U, sa s t f ∈ zeroExtendedHomsPadicComplex U := by
    filter_upwards [K.mem_nhds_one] with t ht using hsaW t ht
  have hZ : ∀ f ∈ zeroExtendedHomsPadicComplex U, f ≠ 0 → ∀ z : ℂ_[p], T1 f = z • f → ∃ k : ℤ, z = k :=
    fun f hf hne z hz => hZW p X Θ T1 U 2 f z hNt1 hIw hOp1 hU (polynomial_two_of_isZeroExtendedHom U f hf) hf.2.1 hne hz
  obtain ⟨U1, hU1⟩ := (hSF p X H s Θ hPt T1 U 2 hOp1 hU).2 ν T (zeroExtendedHomsPadicComplex U) hNp hOpT hTW hWsa hZ
  obtain ⟨l, w, -, -, hMbU⟩ := hMb U 2 hU
  have hTz : ∀ h ∈ zeroExtendedHomsPadicComplex U, ∀ v ∈ U, T h v = 0 := fun h hh =>
    (hMbU h (polynomial_two_of_isZeroExtendedHom U h hh) hh.2.1).1
      (Algebra.subset_adjoin ⟨hh.1.comp continuous_subtype_val, fun u v => hh.2.2 _ u.2 _ v.2⟩)
  let Ut : Subgroup H := (U1 : Subgroup H) ⊓ (K : Subgroup H)
  have hmem : ∀ σ : H, (σ : padicInertiaSubgroup p) ∈ Ut.map H.subtype → σ ∈ U1 ∧ σ ∈ K := fun σ h =>
    Subgroup.mem_inf.1 ((Subgroup.mem_map_iff_mem H.subtype_injective).1 h)
  have hkeep : FreeProPHodgeTateWeights.actionPreservesSubgroup p (X.κ.comp s) (Ut.map H.subtype) U := fun σ hσ u => by
    rw [MonoidHom.comp_apply]; exact hK σ (hmem σ hσ).2 u
  refine ⟨Ut.map H.subtype, ?_, Subgroup.map_subtype_le _, hkeep, fun φ hφ => ?_⟩
  · rw [Subgroup.coe_map, Subgroup.coe_subtype]
    exact hPt.1.isOpenMap_subtype_val _ (U1.isOpen.inter K.isOpen)
  · obtain ⟨f, hfdef⟩ : ∃ f : X.F, f = fun q => if hq : q ∈ U then φ ⟨q, hq⟩ else 0 := ⟨_, rfl⟩
    have hf : IsZeroExtendedHom U f := hfdef ▸ isZeroExtendedHom_dite_of_isHom U hU φ hφ
    obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.1 (hU1 hf)
    choose k hk using fun i => (g i).2.2
    refine ⟨n, c, fun i v => (g i : X.F) v, fun i => -k i, fun i => ?_, ?_⟩
    · refine (weight_eigenfunction_eq_character_zpow_smul s U _ (-k i) (g i) (g i).2.1 hkeep).2 fun t ht => ?_
      funext q
      rw [neg_neg]
      obtain ⟨h, hh, he⟩ := hk i t (hmem t ht).1
      by_cases hq : q ∈ U
      · have e := congrFun he q
        rw [Pi.sub_apply, hTz h hh q hq, sub_eq_zero] at e
        exact e
      · rw [(hsaW t (hmem t ht).2 _ (g i).2.1).2.1 q hq, Pi.smul_apply, (g i).2.1.2.1 q hq, smul_zero]
    · funext u
      have e := congrFun hsum u
      rw [Finset.sum_apply] at e
      simp only [Pi.smul_apply, smul_eq_mul] at e
      show φ u = ∑ i, c i * (g i : X.F) u
      rw [e, hfdef]
      show φ u = (if hq : (u : X.Q) ∈ U then φ ⟨u, hq⟩ else 0)
      rw [dif_pos u.2]

end ProPGrothendieck.SurfaceGroupOuterActions.C
