import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)

def isogenyRecombine (j : ℕ) (h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) : MvPowerSeries (Fin S.g) Cp :=
  ∑ κ, Y.ua (latticeModPowRep S.h j κ) * subst (S.powerSeriesFamilyIterate L.pp j) (h κ)

open Classical in
def isogenyComponents (j : ℕ) (g : MvPowerSeries (Fin S.g) Cp) : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp :=
  if hg : ∃ h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp,
      (∀ κ, h κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) ∧ g = isogenyRecombine Y j h then Classical.choose hg else 0

variable {Y}

theorem isogenyRecombine_sub (j : ℕ) (h h' : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    isogenyRecombine Y j h - isogenyRecombine Y j h' = isogenyRecombine Y j (h - h') := by
  simp only [isogenyRecombine, ← Finset.sum_sub_distrib, Pi.sub_apply, subst_sub (hasSubst_powerSeriesFamilyIterate₂ j), mul_sub]

theorem isogenyRecombine_add (j : ℕ) (h h' : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    isogenyRecombine Y j h + isogenyRecombine Y j h' = isogenyRecombine Y j (h + h') := by
  simp only [isogenyRecombine, ← Finset.sum_add_distrib, Pi.add_apply, subst_isogenyIterate_add, mul_add]

theorem isogenyRecombine_inj (hW : W4Norm S) (j : ℕ) {h h' : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hh : ∀ κ, h κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) (hh' : ∀ κ, h' κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0))
    (he : isogenyRecombine Y j h = isogenyRecombine Y j h') : h = h' := by
  have h0 : isogenyRecombine Y j (h - h') = 0 := by rw [← isogenyRecombine_sub, he, sub_self]
  funext κ
  exact sub_eq_zero.1 (isogenyComponentsUnique_thm hW j (h - h') (fun κ => sub_mem (hh κ) (hh' κ)) h0 κ)

theorem isogenyComponents_dec (hW : W4Norm S) (j : ℕ) (h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (hh : ∀ κ, h κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) : isogenyComponents Y j (isogenyRecombine Y j h) = h := by
  have hex : ∃ h' : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp,
      (∀ κ, h' κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) ∧ isogenyRecombine Y j h = isogenyRecombine Y j h' := ⟨h, hh, rfl⟩
  unfold isogenyComponents
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  exact (isogenyRecombine_inj hW j hh hs.1 hs.2).symm

theorem mem_tateAlgebraEqualRadius_of_radius_le {r r' : ℝ} (h0 : 0 < r') (hle : r' ≤ r) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) : f ∈ tateAlgebraEqualRadius Cp S.g r' :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := Cp) (g := S.g) (fun _ => r) (fun _ => r') (fun _ => h0) (fun _ => hle)).1 hf

theorem isogenyComponents_exists (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n) (hr : Y.rho L.n0 ≤ Y.rk (n - j)) :
    ∃ C : ℝ, ∀ g ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n),
      (∀ κ, isogenyComponents Y j g κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rk (n - j))) ∧
      (∀ κ, polyradiusGaussNorm (fun _ : Fin S.g => Y.rk (n - j)) (isogenyComponents Y j g κ) ≤
        C * polyradiusGaussNorm (fun _ : Fin S.g => Y.rho n) g) ∧
      g = isogenyRecombine Y j (isogenyComponents Y j g) := by
  obtain ⟨C, hC⟩ := isogenyComponentsExist_thm hW j n hjn
  refine ⟨C, fun g hg => ?_⟩
  obtain ⟨h, hmem, hbd, hg⟩ := hC g hg
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  have hh : ∀ κ, h κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) := fun κ => mem_tateAlgebraEqualRadius_of_radius_le h0 hr (hmem κ)
  have hc : isogenyComponents Y j g = h := by
    have : g = isogenyRecombine Y j h := hg
    rw [this, isogenyComponents_dec hW j h hh]
  rw [hc]
  exact ⟨hmem, hbd, hg⟩

theorem subst_iterate_mul_isogenyRecombine (j : ℕ) (c : MvPowerSeries (Fin S.g) Cp)
    (h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    subst (S.powerSeriesFamilyIterate L.pp j) c * isogenyRecombine Y j h = isogenyRecombine Y j (fun κ => c * h κ) := by
  simp only [isogenyRecombine, Finset.mul_sum, subst_isogenyIterate_mul]
  exact Finset.sum_congr rfl fun κ _ => by ring

theorem isogenyComponents_subst_iterate_mul (hW : W4Norm S) (j : ℕ) {c : MvPowerSeries (Fin S.g) Cp}
    (hc : c ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) (h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (hh : ∀ κ, h κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) :
    isogenyComponents Y j (subst (S.powerSeriesFamilyIterate L.pp j) c * isogenyRecombine Y j h) = fun κ => c * h κ := by
  rw [subst_iterate_mul_isogenyRecombine, isogenyComponents_dec hW j _ fun κ => Subring.mul_mem _ hc (hh κ)]

theorem latticeModPowRep_add (j : ℕ) (κ ν : Fin S.h → Fin (p ^ j)) :
    latticeModPowRep S.h j κ + latticeModPowRep S.h j ν =
      latticeModPowRep S.h j (κ + ν) + ((p : ℚ_[p]) ^ j) • representativeCarry S.h j κ ν := by
  funext i
  simp only [latticeModPowRep, representativeCarry, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_add]
  have h := Nat.mod_add_div ((κ i : ℕ) + (ν i : ℕ)) (p ^ j)
  have h' : (((κ i : ℕ) + (ν i : ℕ) : ℕ) : ℚ_[p]) =
      ((((κ i : ℕ) + (ν i : ℕ)) % p ^ j : ℕ) : ℚ_[p]) + ((p ^ j : ℕ) : ℚ_[p]) * ((((κ i : ℕ) + (ν i : ℕ)) / p ^ j : ℕ) : ℚ_[p]) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, h]
  push_cast at h' ⊢
  exact h'

theorem ua_rep_mul_ua_rep_eq_carry (j : ℕ) (κ ν : Fin S.h → Fin (p ^ j)) :
    Y.ua (latticeModPowRep S.h j κ) * Y.ua (latticeModPowRep S.h j ν) =
      Y.ua (latticeModPowRep S.h j (κ + ν)) * subst (S.powerSeriesFamilyIterate L.pp j) (Y.ua (representativeCarry S.h j κ ν)) := by
  have hr : ∀ μ, latticeModPowRep S.h j μ ∈ S.lat 0 := fun μ => natCast_vector_mem_lat_zero (S := S) _
  have hc : representativeCarry S.h j κ ν ∈ S.lat 0 := natCast_vector_mem_lat_zero (S := S) _
  rw [← Y.unit_add₂ _ (hr κ) _ (hr ν), latticeModPowRep_add, Y.unit_add₂ _ (hr _) _ (lat0_smul j hc), subst_isogenyIterate_ua j _ hc]

theorem isogenyRecombine_mul_ua (j : ℕ) (h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (ν : Fin S.h → Fin (p ^ j)) :
    isogenyRecombine Y j h * Y.ua (latticeModPowRep S.h j ν) =
      isogenyRecombine Y j (fun κ => Y.ua (representativeCarry S.h j (κ - ν) ν) * h (κ - ν)) := by
  simp only [isogenyRecombine, Finset.sum_mul]
  symm
  rw [← Equiv.sum_comp (Equiv.addRight ν)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [mul_right_comm, ua_rep_mul_ua_rep_eq_carry, mul_assoc, ← subst_isogenyIterate_mul]

theorem ua_mem_tateAlgebraEqualRadius {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) :
    Y.ua a ∈ tateAlgebraEqualRadius Cp S.g r :=
  mem_tateAlgebraEqualRadius_of_integralPowerSeries hr (Y.unit_integral a ha)

theorem isogenyComponents_recombine_mul_ua (hW : W4Norm S) (j : ℕ) (h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (hh : ∀ κ, h κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) (ν : Fin S.h → Fin (p ^ j)) :
    isogenyComponents Y j (isogenyRecombine Y j h * Y.ua (latticeModPowRep S.h j ν)) =
      fun κ => Y.ua (representativeCarry S.h j (κ - ν) ν) * h (κ - ν) := by
  have hm : ∀ κ, Y.ua (representativeCarry S.h j (κ - ν) ν) * h (κ - ν) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) :=
    fun κ => Subring.mul_mem _ (ua_mem_tateAlgebraEqualRadius (Y.rho_mem _)
      (show representativeCarry S.h j (κ - ν) ν ∈ S.lat 0 from natCast_vector_mem_lat_zero (S := S) _)) (hh _)
  rw [isogenyRecombine_mul_ua]
  exact isogenyComponents_dec hW j _ hm

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
