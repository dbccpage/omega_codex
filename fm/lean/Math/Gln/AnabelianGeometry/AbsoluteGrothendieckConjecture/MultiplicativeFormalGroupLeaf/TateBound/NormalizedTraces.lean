import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.SingleRepresentationInvariance.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.RankOneBase

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def characterValueInt (P : discreteValuedGaloisData p Cp G) (σ : G) : ℤ_[p] := ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p])

def isFixedByCharacterKernel (P : discreteValuedGaloisData p Cp G) (H : Subgroup G) (x : Cp) : Prop :=
  ∀ σ ∈ H, P.chi σ = 1 → σ • x = x

structure AxAndTateNormalizedTraces (P : discreteValuedGaloisData p Cp G) : Prop where
  ax : ∀ H : Subgroup G, IsOpen (H : Set G) → ∃ cA : ℝ, 0 ≤ cA ∧ ∀ (o : Cp) (ε : ℝ),
    (∀ σ ∈ H, P.chi σ = 1 → ‖σ • o - o‖ ≤ ε) →
    ∃ o' : Cp, isFixedByCharacterKernel P H o' ∧ ‖o - o'‖ ≤ (p : ℝ) ^ cA * ε
  tr : ∀ H : Subgroup G, IsOpen (H : Set G) → ∃ (n0 : ℕ) (cR cK : ℝ) (R : ℕ → Cp → Cp),
    0 ≤ cR ∧ 0 ≤ cK ∧ cK < n0 ∧ ∀ n : ℕ, n0 ≤ n →
      (∃ γ ∈ H, ‖characterValueInt P γ - 1‖ = (p : ℝ) ^ (-(n : ℤ))) ∧
      (∀ x y, isFixedByCharacterKernel P H x → isFixedByCharacterKernel P H y → R n (x - y) = R n x - R n y) ∧
      (∀ (a : ℚ_[p]) x, isFixedByCharacterKernel P H x → R n (P.ιq a * x) = P.ιq a * R n x) ∧
      (∀ σ ∈ H, ∀ x, isFixedByCharacterKernel P H x → R n (σ • x) = σ • R n x) ∧
      (∀ x, isFixedByCharacterKernel P H x → R n (R n x) = R n x) ∧
      (∀ x, isFixedByCharacterKernel P H x → ‖R n x‖ ≤ (p : ℝ) ^ cR * ‖x‖) ∧
      (∀ x, isFixedByCharacterKernel P H x → ∀ σ ∈ H, ‖characterValueInt P σ - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) →
        σ • R n x = R n x) ∧
      (∀ x, isFixedByCharacterKernel P H x → R n x = 0 → ∀ σ ∈ H,
        ‖characterValueInt P σ - 1‖ = (p : ℝ) ^ (-(n : ℤ)) → ‖x‖ ≤ (p : ℝ) ^ cK * ‖σ • x - x‖)

theorem ultrametric_norm_sub_le_max₇ (x y : Cp) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max x (-y)

theorem ultrametric_norm_add_le_max (x y : Cp) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_le_max x y

theorem isFixedByCharacterKernel_sub {P : discreteValuedGaloisData p Cp G} {H : Subgroup G} {x y : Cp}
    (hx : isFixedByCharacterKernel P H x) (hy : isFixedByCharacterKernel P H y) : isFixedByCharacterKernel P H (x - y) := by
  intro σ hσ h1; rw [smul_sub, hx σ hσ h1, hy σ hσ h1]

theorem isFixedByCharacterKernel_mul {P : discreteValuedGaloisData p Cp G} {H : Subgroup G} (a : ℚ_[p]) {x : Cp}
    (hx : isFixedByCharacterKernel P H x) : isFixedByCharacterKernel P H (P.ιq a * x) := by
  intro σ hσ h1; rw [smul_mul', P.ιq_fix, hx σ hσ h1]

theorem isFixedByCharacterKernel_smul {P : discreteValuedGaloisData p Cp G} {H : Subgroup G} {σ : G} (hσ : σ ∈ H) {x : Cp}
    (hx : isFixedByCharacterKernel P H x) : isFixedByCharacterKernel P H (σ • x) := by
  intro τ hτ h1
  have hm : σ⁻¹ * τ * σ ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hσ) hτ) hσ
  have hc : P.chi (σ⁻¹ * τ * σ) = 1 := by
    rw [map_mul, map_mul, h1, mul_one, map_inv, inv_mul_cancel]
  have : τ • σ • x = σ • ((σ⁻¹ * τ * σ) • x) := by
    rw [smul_smul, smul_smul]; congr 1; group
  rw [this, hx _ hm hc]

theorem rankOneBase_representation_sub_apply (P : discreteValuedGaloisData p Cp G) (σ : G) (v : Fin (rankOneBase P).h → ℤ_[p])
    (i : Fin (rankOneBase P).h) :
    (latticeRepresentation (rankOneBase P) σ v - v) i = characterValueInt P σ * v i - v i := by
  apply Subtype.ext
  show ((rankOneBase P).act σ (latticeInclusion (rankOneBase P) v) i : ℚ_[p]) - (v i : ℚ_[p]) = _
  have h : (rankOneBase P).act σ (latticeInclusion (rankOneBase P) v) i
      = (characterValueInt P σ : ℚ_[p]) * (v i : ℚ_[p]) := rfl
  rw [h]; push_cast; ring

theorem norm_le_of_twisted_difference_le (P : discreteValuedGaloisData p Cp G) {n : ℕ} {cR cK ε : ℝ} (hcR : 0 ≤ cR) (hcK : 0 ≤ cK)
    (hKn : cK < n)
    (γ : G) (c : Cp) (hc : ‖c - 1‖ = (p : ℝ) ^ (-(n : ℤ))) (o y : Cp) (hγy : γ • y = y)
    (hD : ‖c * γ • o - o‖ ≤ ε) (hDy : ‖c * γ • y - y‖ ≤ (p : ℝ) ^ cR * ε)
    (hx : ‖o - y‖ ≤ (p : ℝ) ^ cK * ‖γ • (o - y) - (o - y)‖) :
    ‖o‖ ≤ (p : ℝ) ^ ((n : ℝ) + cR + cK) * ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans hD
  have hq : (p : ℝ) ^ (-(n : ℤ)) = (p : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  have hpn : (p : ℝ) ^ (-(n : ℝ)) * (p : ℝ) ^ (n : ℝ) = 1 := by
    rw [← Real.rpow_add hp0]; simp
  have hpcR : 1 ≤ (p : ℝ) ^ cR := Real.one_le_rpow hp1.le hcR
  have hy : ‖y‖ ≤ (p : ℝ) ^ ((n : ℝ) + cR) * ε := by
    have h1 : c * γ • y - y = (c - 1) * y := by rw [hγy]; ring
    rw [h1, norm_mul, hc, hq] at hDy
    have h2 : ‖y‖ = (p : ℝ) ^ (n : ℝ) * ((p : ℝ) ^ (-(n : ℝ)) * ‖y‖) := by
      rw [← mul_assoc, mul_comm ((p : ℝ) ^ (n : ℝ)), hpn, one_mul]
    rw [h2, Real.rpow_add hp0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hDy (Real.rpow_nonneg hp0.le _)
  set x := o - y with hxdef
  have hDx : ‖c * γ • x - x‖ ≤ (p : ℝ) ^ cR * ε := by
    have h1 : c * γ • x - x = (c * γ • o - o) - (c * γ • y - y) := by
      rw [hxdef, smul_sub]; ring
    rw [h1]
    refine (ultrametric_norm_sub_le_max₇ _ _).trans (max_le ?_ hDy)
    exact hD.trans (le_mul_of_one_le_left hε hpcR)
  have hγx : ‖γ • x - x‖ ≤ max ((p : ℝ) ^ cR * ε) ((p : ℝ) ^ (-(n : ℝ)) * ‖x‖) := by
    have h1 : γ • x - x = (c * γ • x - x) - (c - 1) * γ • x := by ring
    rw [h1]
    refine (ultrametric_norm_sub_le_max₇ _ _).trans (max_le_max hDx (le_of_eq ?_))
    rw [norm_mul, hc, hq, P.isom]
  have hxb : ‖x‖ ≤ (p : ℝ) ^ (cR + cK) * ε := by
    rcases le_total ((p : ℝ) ^ (-(n : ℝ)) * ‖x‖) ((p : ℝ) ^ cR * ε) with h | h
    · rw [max_eq_left h] at hγx
      calc ‖x‖ ≤ (p : ℝ) ^ cK * ‖γ • x - x‖ := hx
        _ ≤ (p : ℝ) ^ cK * ((p : ℝ) ^ cR * ε) :=
          mul_le_mul_of_nonneg_left hγx (Real.rpow_nonneg hp0.le _)
        _ = (p : ℝ) ^ (cR + cK) * ε := by rw [Real.rpow_add hp0]; ring
    · rw [max_eq_right h] at hγx
      have h3 : ‖x‖ ≤ (p : ℝ) ^ cK * ((p : ℝ) ^ (-(n : ℝ)) * ‖x‖) :=
        hx.trans (mul_le_mul_of_nonneg_left hγx (Real.rpow_nonneg hp0.le _))
      have h4 : (p : ℝ) ^ cK * (p : ℝ) ^ (-(n : ℝ)) < 1 := by
        rw [← Real.rpow_add hp0]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have h5 : ‖x‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have : ‖x‖ < ‖x‖ := by
          calc ‖x‖ ≤ (p : ℝ) ^ cK * ((p : ℝ) ^ (-(n : ℝ)) * ‖x‖) := h3
            _ = ((p : ℝ) ^ cK * (p : ℝ) ^ (-(n : ℝ))) * ‖x‖ := by ring
            _ < 1 * ‖x‖ := mul_lt_mul_of_pos_right h4 hpos
            _ = ‖x‖ := one_mul _
        exact lt_irrefl _ this
      rw [h5]; exact mul_nonneg (Real.rpow_nonneg hp0.le _) hε
  have ho : o = y + x := by rw [hxdef]; ring
  rw [ho]
  refine (ultrametric_norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact hy.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)) hε)
  · refine hxb.trans (mul_le_mul_of_nonneg_right ?_ hε)
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)

theorem ker_of_pieces (γ : G) (s : Finset ℕ) (x : ℕ → Cp) (cK cP : ℝ)
    (exists_opens_agree_mem : ∀ j ∈ s, ‖x j‖ ≤ (p : ℝ) ^ cK * ‖γ • x j - x j‖)
    (hproj : ∀ j ∈ s, ‖γ • x j - x j‖ ≤
      (p : ℝ) ^ cP * ‖γ • (∑ i ∈ s, x i) - ∑ i ∈ s, x i‖) :
    ‖∑ j ∈ s, x j‖ ≤ (p : ℝ) ^ (cK + cP) * ‖γ • (∑ i ∈ s, x i) - ∑ i ∈ s, x i‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hp0.le _) (norm_nonneg _)) fun j hj => ?_
  calc ‖x j‖ ≤ (p : ℝ) ^ cK * ‖γ • x j - x j‖ := exists_opens_agree_mem j hj
    _ ≤ (p : ℝ) ^ cK * ((p : ℝ) ^ cP * ‖γ • (∑ i ∈ s, x i) - ∑ i ∈ s, x i‖) :=
        mul_le_mul_of_nonneg_left (hproj j hj) (Real.rpow_nonneg hp0.le _)
    _ = _ := by rw [Real.rpow_add hp0]; ring

theorem latticeTateCondition_of_axAndNormalizedTraces (P : discreteValuedGaloisData p Cp G) (hD : AxAndTateNormalizedTraces P) : latticeTateCondition (rankOneBase P) := by
  intro H hH
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨cA, hcA, hax⟩ := hD.ax H hH
  obtain ⟨n0, cR, cK, R, hcR, hcK, hlt, htr⟩ := hD.tr H hH
  refine ⟨(n0 : ℝ) + cR + cK + cA, fun ν o _ ε hε => ?_⟩
  have hε' : ∀ σ ∈ H, ‖characterValueInt P σ - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ‖P.ιq (characterValueInt P σ : ℚ_[p]) * σ • o - o‖ ≤ ε := by
    intro σ hσ h
    refine hε ⟨σ, hσ⟩ (fun v i => ?_) h
    show ‖(latticeRepresentation (rankOneBase P) σ v - v) i‖ ≤ _
    rw [rankOneBase_representation_sub_apply]
    calc ‖characterValueInt P σ * v i - v i‖ = ‖characterValueInt P σ - 1‖ * ‖v i‖ := by
          rw [← norm_mul, sub_mul, one_mul]
      _ ≤ ‖characterValueInt P σ - 1‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact h
  have hone : ∀ σ, P.chi σ = 1 → characterValueInt P σ = 1 := fun σ h1 => by simp [characterValueInt, h1]
  have hle0 : ∀ σ, P.chi σ = 1 → ∀ m : ℤ, ‖characterValueInt P σ - 1‖ ≤ (p : ℝ) ^ m := fun σ h1 m => by
    rw [hone σ h1, sub_self, norm_zero]; positivity
  have hε0 : 0 ≤ ε := by
    have := hε' 1 H.one_mem (hle0 1 (map_one _) _)
    rw [hone 1 (map_one _), PadicInt.coe_one, map_one, one_mul, one_smul, sub_self,
      norm_zero] at this
    exact this
  obtain ⟨o', ho'F, hoo'⟩ := hax o ε (fun σ hσ h1 => by
    have := hε' σ hσ (hle0 σ h1 _)
    rwa [hone σ h1, PadicInt.coe_one, map_one, one_mul] at this)
  obtain ⟨⟨γ, hγH, hγ⟩, hRsub, hRmul, hReq, hRid, hRb, hFixedDataRelation, hRker⟩ :=
    htr (max ν n0) (le_max_right _ _)
  have hc1 : ‖P.ιq (characterValueInt P γ : ℚ_[p]) - 1‖ = (p : ℝ) ^ (-((max ν n0 : ℕ) : ℤ)) := by
    have h : P.ιq (characterValueInt P γ : ℚ_[p]) - 1 = P.ιq ((characterValueInt P γ - 1 : ℤ_[p]) : ℚ_[p]) := by
      push_cast; rw [map_sub, map_one]
    rw [h, P.ιq_norm, ← PadicInt.norm_def, hγ]
  have hcn : ‖P.ιq (characterValueInt P γ : ℚ_[p])‖ = 1 := by
    rw [P.ιq_norm, ← PadicInt.norm_def]; exact PadicInt.norm_units _
  have hγν : ‖characterValueInt P γ - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
    rw [hγ]
    exact zpow_le_zpow_right₀ hp1.le (by have : ν ≤ max ν n0 := le_max_left _ _; omega)
  have hpA : 1 ≤ (p : ℝ) ^ cA := Real.one_le_rpow hp1.le hcA
  have hD1 : ‖P.ιq (characterValueInt P γ : ℚ_[p]) * γ • o' - o'‖ ≤ (p : ℝ) ^ cA * ε := by
    have h1 : P.ιq (characterValueInt P γ : ℚ_[p]) * γ • o' - o'
        = P.ιq (characterValueInt P γ : ℚ_[p]) * γ • (o' - o)
          + (P.ιq (characterValueInt P γ : ℚ_[p]) * γ • o - o) + (o - o') := by
      rw [smul_sub]; ring
    rw [h1]
    refine (ultrametric_norm_add_le_max _ _).trans (max_le ((ultrametric_norm_add_le_max _ _).trans (max_le ?_ ?_)) hoo')
    · rw [norm_mul, hcn, one_mul, P.isom, norm_sub_rev]; exact hoo'
    · exact (hε' γ hγH hγν).trans (le_mul_of_one_le_left hε0 hpA)
  have hyF : isFixedByCharacterKernel P H (R (max ν n0) o') := fun σ hσ h1 =>
    hFixedDataRelation o' ho'F σ hσ (hle0 σ h1 _)
  have hγy : γ • R (max ν n0) o' = R (max ν n0) o' := hFixedDataRelation o' ho'F γ hγH hγ.le
  have hsF : isFixedByCharacterKernel P H (γ • o') := isFixedByCharacterKernel_smul hγH ho'F
  have hDF : isFixedByCharacterKernel P H (P.ιq (characterValueInt P γ : ℚ_[p]) * γ • o' - o') :=
    isFixedByCharacterKernel_sub (isFixedByCharacterKernel_mul _ hsF) ho'F
  have hRD : R (max ν n0) (P.ιq (characterValueInt P γ : ℚ_[p]) * γ • o' - o')
      = P.ιq (characterValueInt P γ : ℚ_[p]) * γ • R (max ν n0) o' - R (max ν n0) o' := by
    rw [hRsub _ _ (isFixedByCharacterKernel_mul _ hsF) ho'F, hRmul _ _ hsF, hReq γ hγH o' ho'F]
  have hDy : ‖P.ιq (characterValueInt P γ : ℚ_[p]) * γ • R (max ν n0) o' - R (max ν n0) o'‖
      ≤ (p : ℝ) ^ cR * ((p : ℝ) ^ cA * ε) := by
    rw [← hRD]
    exact (hRb _ hDF).trans (mul_le_mul_of_nonneg_left hD1 (Real.rpow_nonneg hp0.le _))
  have hx0 : R (max ν n0) (o' - R (max ν n0) o') = 0 := by
    rw [hRsub _ _ ho'F hyF, hRid _ ho'F, sub_self]
  have hxb := hRker _ (isFixedByCharacterKernel_sub ho'F hyF) hx0 γ hγH hγ
  have hKn : cK < ((max ν n0 : ℕ) : ℝ) :=
    lt_of_lt_of_le hlt (by exact_mod_cast le_max_right ν n0)
  have key := norm_le_of_twisted_difference_le P hcR hcK hKn γ _ hc1 o' _ hγy hD1 hDy hxb
  have hexp : ((max ν n0 : ℕ) : ℝ) ≤ (ν : ℝ) + n0 := by
    have : max ν n0 ≤ ν + n0 := max_le (by omega) (by omega)
    exact_mod_cast this
  have norms_le_uniformBound : (p : ℝ) ^ (((max ν n0 : ℕ) : ℝ) + cR + cK) * ((p : ℝ) ^ cA * ε)
      ≤ (p : ℝ) ^ ((ν : ℝ) + ((n0 : ℝ) + cR + cK + cA)) * ε := by
    rw [← mul_assoc, ← Real.rpow_add hp0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)) hε0
  have ho : o = o' + (o - o') := by ring
  rw [ho]
  refine (ultrametric_norm_add_le_max _ _).trans (max_le (key.trans norms_le_uniformBound) (hoo'.trans ?_))
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1.le ?_) hε0
  have : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  linarith

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate
