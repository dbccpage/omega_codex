import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.GaussNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.GaussNormMultiplicative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.QuotientNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Norm

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA Finset

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

def classComponent₂ (s : Finset (padicRationalSpace p (rankOneBase P).h))
    (f : padicRationalSpace p (rankOneBase P).h → (rankOneBase P).PS) (β : padicRationalSpace p (rankOneBase P).h) :
    (rankOneBase P).PS :=
  ∑ b ∈ s with classRepresentative (rankOneBase P) s b = β,
    f b * (rankOneBase P).expLin ((rankOneBase P).lin (b - β))

theorem rankOneBase_sum_mono_eq_sum_classRepresentative (s : Finset (padicRationalSpace p (rankOneBase P).h))
    (f : padicRationalSpace p (rankOneBase P).h → (rankOneBase P).PS) :
    ∑ b ∈ s, (rankOneBase P).mono b (f b) =
      ∑ β ∈ s.image (classRepresentative (rankOneBase P) s), (rankOneBase P).mono β (classComponent₂ P s f β) := by
  unfold classComponent₂
  simp_rw [groupRingMonomial_sum]
  rw [← sum_fiberwise_of_maps_to (fun b hb => mem_image_of_mem (classRepresentative (rankOneBase P) s) hb)
    (fun b => (rankOneBase P).mono b (f b))]
  refine sum_congr rfl fun β _ => sum_congr rfl fun b hb => ?_
  rw [mem_filter] at hb
  obtain ⟨hbs, hrep⟩ := hb
  have hu := (classRepresentative_spec (rankOneBase P) hbs).2
  rw [hrep] at hu
  rw [← groupRingMonomial_add_eq_mul_expLin (rankOneBase P) ((mem_smallExponents_iff (rankOneBase P)).2 hu) β, add_sub_cancel]

theorem classComponent₂_mem (s : Finset (padicRationalSpace p (rankOneBase P).h))
    (f : padicRationalSpace p (rankOneBase P).h → (rankOneBase P).PS) (hf : ∀ b, f b ∈ (rankOneBase P).PolydiscTateAlgebra ⊤)
    (β : padicRationalSpace p (rankOneBase P).h) : classComponent₂ P s f β ∈ (rankOneBase P).PolydiscTateAlgebra ⊤ := by
  refine sum_mem fun b hb => mul_mem (hf b) ?_
  rw [mem_filter] at hb
  have hu := (classRepresentative_spec (rankOneBase P) hb.1).2
  rw [hb.2] at hu
  exact Subring.mem_inf.2 ⟨isRestricted_expLin_of_small (rankOneBase P) hu, fun _ => Subfield.mem_top _⟩

theorem levelRestriction_qnorm_le (hp3 : 3 ≤ p) (n : ℕ) (x : (rankOneBase P).Ainf)
    (hx : x ∈ (rankOneBase P).A n ⊤) :
    polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x) ≤ (rankOneBase P).qnorm x := by
  obtain ⟨y0, h0, s0, e0⟩ := rankOneBase_exists_representative_lat P n x hx
  set s := y0.coeff.support with hsdef
  have hx' : x = ∑ β ∈ s.image (classRepresentative (rankOneBase P) s),
      (rankOneBase P).mono β (classComponent₂ P s y0.coeff β) := by
    rw [← rankOneBase_sum_mono_eq_sum_classRepresentative, ← e0]
    conv_lhs => rw [(AddMonoidAlgebra.sum_coeff_single y0).symm]
    rw [Finsupp.sum, map_sum]
    rfl
  have hW := rankOneBase_normHypotheses P (by omega : p ≠ 2)
  have hA := aedeca_partA'_thm (rankOneBase P) hW (s.image (classRepresentative (rankOneBase P) s))
    (classComponent₂ P s y0.coeff) (classRepresentative_dist (rankOneBase P) s)
    (fun β _ => classComponent₂_mem P s y0.coeff h0 β)
  rw [← hx'] at hA
  have hq0 : 0 ≤ (rankOneBase P).qnorm x := Real.iInf_nonneg fun _ =>
    Real.iSup_nonneg fun _ => MvPowerSeries.gaussNorm_nonneg _ _ _ fun z => norm_nonneg z
  have hlat : ∀ β ∈ s.image (classRepresentative (rankOneBase P) s), β ∈ (rankOneBase P).lat n := by
    intro β hβ
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hβ
    exact s0 _ (classRepresentative_spec (rankOneBase P) hb).1
  conv_lhs => rw [hx', map_sum]
  exact (sum_mem_tateAlgebra_and_gaussNorm_le₂ (r_bounds (p := p) n).1 _ _
    (fun β hβ => (levelRestriction_mono_tate P hp3 n β (hlat β hβ) _ (classComponent₂_mem P s _ h0 β)).1) hq0
    (fun β hβ => (levelRestriction_mono_tate P hp3 n β (hlat β hβ) _
      (classComponent₂_mem P s _ h0 β)).2.trans (hA β hβ))).2

theorem levelRestriction_snorm_le (hp3 : 3 ≤ p) (n : ℕ) (x : (rankOneBase P).Ainf)
    (hx : x ∈ (rankOneBase P).A n ⊤) :
    polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x) ≤ (rankOneBase P).snorm x := by
  have hr : 0 < levelRadius p n :=
    Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hkx := levelRestriction_mem P hp3 n x hx
  have hg0 : 0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x) :=
    MvPowerSeries.gaussNorm_nonneg _ _ _ fun x => norm_nonneg x
  unfold W4Base.snorm
  apply le_ciInf
  intro k
  have h1 : polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n (x ^ (k + 1))) =
      polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x) ^ (k + 1) := by
    rw [map_pow]
    exact oneVarGaussNorm_pow hr hkx (k + 1)
  have h2 := levelRestriction_qnorm_le P hp3 n (x ^ (k + 1)) (pow_mem hx _)
  rw [h1] at h2
  have he : (1 : ℝ) / ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℝ))⁻¹ := by push_cast; rw [one_div]
  calc polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x)
      = (polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x) ^ (k + 1)) ^
          (((k + 1 : ℕ) : ℝ))⁻¹ := (Real.pow_rpow_inv_natCast hg0 (Nat.succ_ne_zero k)).symm
    _ ≤ (rankOneBase P).qnorm (x ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ))⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg hg0 _) h2 (by positivity)
    _ = (rankOneBase P).qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) := by rw [he]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps
