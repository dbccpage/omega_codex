import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.Defs

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy MvPowerSeries Filter Topology

noncomputable section

theorem subring_finsum_mem {α R : Type*} [Ring R] (S : Subring R) (f : α → R) (h : ∀ d, f d ∈ S) :
    finsum f ∈ S := by
  by_cases hf : (Function.support f).Finite
  · rw [finsum_eq_sum f hf]
    exact sum_mem fun d _ => h d
  · rw [finsum_of_infinite_support hf]
    exact zero_mem S

def coeffsInSubring {R : Type*} [CommRing R] (A : Subring R) : Subring (MvPowerSeries (Fin 1) R) where
  carrier := {f | ∀ t, coeff t f ∈ A}
  zero_mem' := by
    intro t
    simp
  one_mem' := by
    intro t
    rw [coeff_one]
    split_ifs
    · exact one_mem A
    · exact zero_mem A
  add_mem' := by
    intro a b ha hb t
    rw [map_add]
    exact add_mem (ha t) (hb t)
  neg_mem' := by
    intro a ha t
    rw [map_neg]
    exact neg_mem (ha t)
  mul_mem' := by
    intro a b ha hb t
    rw [coeff_mul]
    exact sum_mem fun x _ => mul_mem (ha _) (hb _)

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem hasse_tendsto (m : ℕ) (f : MvPowerSeries (Fin 1) Cp)
    (hf : Tendsto (fun t => ‖coeff t f‖) cofinite (𝓝 0)) :
    Tendsto (fun t => ‖coeff t (seriesHasseDeriv m f)‖) cofinite (𝓝 0) := by
  have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ => t + oneVarExponent m) := add_left_injective _
  have h2 := hf.comp hinj.tendsto_cofinite
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h2
  rw [seriesHasseDeriv_coeff, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance _)

theorem rankOneBase_prod_rad_pow (t : Fin (rankOneBase P).g →₀ ℕ) :
    t.prod (fun i k => (rankOneBase P).rad i ^ k) = 1 := by
  unfold Finsupp.prod
  refine Finset.prod_eq_one fun i _ => ?_
  have h1 : (rankOneBase P).rad i = 1 := by
    match i with
    | ⟨0, _⟩ => exact norm_one
  show (rankOneBase P).rad i ^ t i = 1
  rw [h1, one_pow]

theorem rankOneBase_isRestricted_iff_tendsto (f : (rankOneBase P).PS) :
    IsRestricted (rankOneBase P).rad f ↔ Tendsto (fun t => ‖coeff t f‖) cofinite (𝓝 0) := by
  unfold IsRestricted
  simp only [rankOneBase_prod_rad_pow P, mul_one]

theorem seriesToAinfHom_mem (n : ℕ) (f : (rankOneBase P).PS) (hf : IsRestricted (rankOneBase P).rad f) :
    seriesToAinfHom P f ∈ (rankOneBase P).A n ⊤ :=
  Subring.subset_closure ⟨0, zero_mem _, f, Subring.mem_inf.mpr ⟨hf, fun _ => Subfield.mem_top _⟩,
    rfl⟩

theorem muC_mem (n : ℕ) (c : Cp) : seriesToAinfHom P (C c) ∈ (rankOneBase P).A n ⊤ :=
  seriesToAinfHom_mem P n (C c) (isRestricted_C _ _)

theorem levelTaylorMap_mem (n : ℕ) (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤)
    (t : Fin 1 →₀ ℕ) : coeff t (levelTaylorMap P n x) ∈ (rankOneBase P).A n ⊤ := by
  have hZ : ∀ s, ainfScaledLog P n s ∈ coeffsInSubring ((rankOneBase P).A n ⊤) := fun s u => by
    rw [ainfScaledLog, coeff_map, RingHom.comp_apply]
    exact muC_mem P n _
  have key : (rankOneBase P).A n ⊤ ≤ (coeffsInSubring ((rankOneBase P).A n ⊤)).comap (levelTaylorMap P n) := by
    refine Subring.closure_le.mpr ?_
    rintro _ ⟨a, ha, f, hf, rfl⟩
    show levelTaylorMap P n ((rankOneBase P).mono a f) ∈ coeffsInSubring _
    rw [levelTaylorMap_mono]
    refine mul_mem (mul_mem ?_ ?_) ?_
    · intro u
      rw [coeff_C]
      split_ifs
      · exact Subring.subset_closure ⟨a, ha, 1, one_mem _, rfl⟩
      · exact zero_mem _
    · intro u
      rw [coeff_map, RingHom.comp_apply]
      exact muC_mem P n _
    · intro u
      rw [coeff_subst (hasSubst_Z P n)]
      refine subring_finsum_mem _ _ fun d => ?_
      rw [smul_eq_mul, coeff_map]
      refine mul_mem ?_ ?_
      · have hr : IsRestricted (rankOneBase P).rad f := (Subring.mem_inf.mp hf).1
        have h3 : Tendsto (fun t => ‖coeff t (seriesHasseDeriv (d 0) f)‖) cofinite (𝓝 0) :=
          hasse_tendsto (d 0) f ((rankOneBase_isRestricted_iff_tendsto P f).mp hr)
        exact seriesToAinfHom_mem P n _ ((rankOneBase_isRestricted_iff_tendsto P _).mpr h3)
      · have hp : d.prod (fun s e => ainfScaledLog P n s ^ e) ∈ coeffsInSubring ((rankOneBase P).A n ⊤) := by
          unfold Finsupp.prod
          exact prod_mem fun s _ => pow_mem (hZ s) _
        exact hp u
  exact key hx t

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps
