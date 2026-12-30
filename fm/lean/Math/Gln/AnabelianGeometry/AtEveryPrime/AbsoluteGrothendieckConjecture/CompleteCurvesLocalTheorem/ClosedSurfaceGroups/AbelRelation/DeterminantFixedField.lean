import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.DeterminantFixedField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.DeterminantDefs

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem PowerSeries Filter Topology Matrix AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms (InCAtEveryPrime)
open AbsoluteGrothendieck.PointsSpecialisationsForms (GaussFieldCocycleHypothesesAtEveryPrime IsEulerPrimitiveFamily DerivationAgreementNormBound)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Xc : CtxAtEveryPrime p} {M : ModAtEveryPrime Xc} {z : PtAtEveryPrime M}

theorem eqv_refl_of_sum_formula_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) (y : z.G.CC) :
    Eqv z.β y y := ⟨0, by rw [beta_zero_of_sum_formula_atEveryPrime hβ, add_zero]⟩

theorem beta_neg_of_sum_formula_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) (a : M.B) :
    z.β (-a) = -z.β a := by
  have h := beta_add_of_sum_formula_atEveryPrime hβ a (-a)
  rw [add_neg_cancel, beta_zero_of_sum_formula_atEveryPrime hβ] at h
  linear_combination -h

def classPointStabiliserAtEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1))
    (x : Fin M.R → z.G.CC) (xh : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | (∀ i, Eqv z.β (x i) (σ.1 (x i))) ∧ σ.1 xh = xh}
  mul_mem' := by
    rintro σ τ ⟨hσ, hσx⟩ ⟨hτ, hτx⟩
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hτ i
      obtain ⟨b, hb⟩ := hσ i
      refine ⟨a + b, ?_⟩
      change σ.1 (τ.1 (x i)) = _
      rw [ha, map_add, hb, σ.2.2 _ (block_beta_mem_FF_atEveryPrime z a), beta_add_of_sum_formula_atEveryPrime hβ]
      ring
    · change σ.1 (τ.1 xh) = xh
      rw [hτx, hσx]
  one_mem' := ⟨fun i => eqv_refl_of_sum_formula_atEveryPrime hβ _, rfl⟩
  inv_mem' := by
    rintro σ ⟨hσ, hσx⟩
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hσ i
      refine ⟨-a, ?_⟩
      change σ.1.symm (x i) = _
      have h1 : σ.1.symm (σ.1 (x i)) = x i := σ.1.symm_apply_apply _
      have h2 : σ.1.symm (z.β a) = z.β a := by
        rw [RingEquiv.symm_apply_eq]; exact (σ.2.2 _ (block_beta_mem_FF_atEveryPrime z a)).symm
      rw [ha, map_add, h2] at h1
      rw [beta_neg_of_sum_formula_atEveryPrime hβ]
      linear_combination h1
    · change σ.1.symm xh = xh
      rw [RingEquiv.symm_apply_eq]; exact hσx.symm

end

section
variable {Xc : CtxAtEveryPrime p} {M : ModAtEveryPrime Xc} {z : PtAtEveryPrime M}

theorem isClass_of_eigBasis_ne_atEveryPrime (hC : InCAtEveryPrime p) {x : Fin M.R → z.G.CC} {w : Fin M.R → Fin M.R → PowerSeries z.G.CC}
    {i0 : Fin M.R} (hE : EigBasis p z.β z.T x w) (h0 : x i0 = 0) {i : Fin M.R} (hi : i ≠ i0) :
    z.RepresentsMarkedClass₂ (x i) := by
  classical
  have hβ := (hC.cl1 Xc M z).2.2.1
  have h1 := ((hC.cl1 Xc M z).2.2.2.2.2.2.1 (x i)).2.2.1
  rw [(hE.2.2.2.2 (x i)).2.2.2] at h1
  unfold AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.PtAtEveryPrime.RepresentsMarkedClass₂
  have hmem : i ∈ Finset.univ.filter (fun j => Eqv z.β (x j) (x i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eqv_refl_of_sum_formula_atEveryPrime hβ _
  split_ifs at h1 with hq
  · have hi0 : i0 ∈ Finset.univ.filter (fun j => Eqv z.β (x j) (x i)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [h0]; exact hq
    have h2 := Finset.card_le_card (Finset.insert_subset hmem (Finset.singleton_subset_iff.2 hi0))
    rw [Finset.card_pair hi] at h2
    omega
  · have h2 : 0 < (Finset.univ.filter (fun j => Eqv z.β (x j) (x i))).card := Finset.card_pos.2 ⟨i, hmem⟩
    omega

theorem exists_fixedField_classPointStabiliser_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) {x : Fin M.R → z.G.CC}
    {w : Fin M.R → Fin M.R → PowerSeries z.G.CC} {i0 : Fin M.R} (hE : EigBasis p z.β z.T x w) (h0 : x i0 = 0)
    (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) {xh : z.G.CC}
    (hxh : isAlgebraicOverSubfield z.G.FF xh) :
    ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
      (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D ∧
      (∃ K : ℝ, ∀ kk, ∀ a ∈ L, ‖D kk a‖ ≤ K * ‖a‖) ∧
      (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) → σ ∈ classPointStabiliserAtEveryPrime hβ x xh) ∧
      ∀ c, (∀ σ ∈ classPointStabiliserAtEveryPrime hβ x xh, σ.1 c = c) → c ∈ L := by
  classical
  have hcl := (hC.cl1 Xc M z).2.2.2.2.2.2.2.2
  have hex : ∀ i, ∃ y : z.G.CC, isAlgebraicOverSubfield z.G.FF y ∧ ∀ σ : z.G.De, σ.1 y = y → Eqv z.β (x i) (σ.1 (x i)) := by
    intro i
    by_cases hi : i = i0
    · refine ⟨0, isAlgebraicOverSubfield_zero _ z.G, fun σ _ => ?_⟩
      rw [hi, h0, map_zero]; exact eqv_refl_of_sum_formula_atEveryPrime hβ 0
    · obtain ⟨_, _, _, _, L, y, F, hLF, _, hfix, _⟩ := hcl (x i) (isClass_of_eigBasis_ne_atEveryPrime hC hE h0 hi)
      refine ⟨y, ⟨F, hLF.1.ne_zero, fun n => (hLF.2.1 n).1, hLF.2.2.1⟩, fun σ hσ => (hfix σ).1 ?_⟩
      intro a ha
      rw [hLF.2.2.2.2] at ha
      exact RingHom.eqOn_field_closure (f := (σ.1 : z.G.CC ≃+* z.G.CC).toRingHom) (g := RingHom.id _)
        (by
          rintro b (hb | hb)
          · exact σ.2.2 b hb
          · rw [Set.mem_singleton_iff.1 hb]; exact hσ) ha
  choose ys hys using hex
  have hEv : z.G.HoldsOnOpenGaussSubgroup (· ∈ classPointStabiliserAtEveryPrime hβ x xh) := by
    refine ⟨insert xh (Finset.univ.image ys), fun s hs => ?_, fun σ hσ => ⟨fun i => (hys i).2 σ ?_, ?_⟩⟩
    · rcases Finset.mem_insert.1 hs with h | h
      · rw [h]; exact hxh
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
        exact (hys i).1
    · exact hσ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact hσ _ (Finset.mem_insert_self _ _)
  obtain ⟨_, L, x0, F, hL, _, hfix⟩ := hC.fld.1 (M.d + 1) z.G (classPointStabiliserAtEveryPrime hβ x xh) hEv
  obtain ⟨D, hD⟩ := ((hC.hy (M.d + 1) M.h z.G).2.2 L x0 F hL).1
  refine ⟨L, x0, F, hL, D, hD, ⟨_, fun kk a ha => AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound.et_D_bound hG.d (z.G.ext hL) hD kk ha⟩,
    fun σ hσ => (hfix σ).1 hσ, fun c hc => ?_⟩
  refine AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.mem_of_forall_isometricAutFixing_fixed (z.G.ext hL) c fun τ => ?_
  have hle : ∀ a ∈ z.G.FF, a ∈ L := fun a ha => coe_FF0_subset_FF (z.G.ext hL) ha
  let σ : z.G.De := ⟨τ.1, τ.2.1, fun a ha => τ.2.2 a (hle a ha)⟩
  exact hc σ ((hfix σ).1 fun a ha => τ.2.2 a ha)

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
