import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneDecomposition.Decomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.Isometry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.ADec

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

def seriesToAinf : (rankOneBase P).PS →+* (rankOneBase P).Ainf :=
  (Ideal.Quotient.mk _).comp AddMonoidAlgebra.singleZeroRingHom

theorem seriesToAinf_apply (f : (rankOneBase P).PS) : seriesToAinf P f = (rankOneBase P).mono 0 f := rfl

def levelGenerator (n : ℕ) : (rankOneBase P).Ainf := (rankOneBase P).mono (scaledLatticePoint P n 1) 1

theorem scaledLatticePoint_succ (n i : ℕ) : scaledLatticePoint P n (i + 1) = scaledLatticePoint P n i + scaledLatticePoint P n 1 := by
  funext j
  simp only [scaledLatticePoint, Pi.add_apply]
  push_cast
  ring

theorem scaledLatticePoint_zero (n : ℕ) : scaledLatticePoint P n 0 = 0 := by
  funext j
  simp [scaledLatticePoint]

theorem rankOneBase_mono_zero_one : (rankOneBase P).mono 0 (1 : (rankOneBase P).PS) = 1 := by
  show Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 1) = 1
  rw [← AddMonoidAlgebra.one_def, map_one]

theorem mono_pt_one (n i : ℕ) :
    (rankOneBase P).mono (scaledLatticePoint P n i) 1 = levelGenerator P n ^ i := by
  induction i with
  | zero => rw [scaledLatticePoint_zero, pow_zero, rankOneBase_mono_zero_one]
  | succ i ih =>
    rw [pow_succ, ← ih, levelGenerator, rankOneBase_mono_mul_mono, mul_one, scaledLatticePoint_succ]

theorem mono_scaledLatticePoint (n i : ℕ) (f : (rankOneBase P).PS) :
    (rankOneBase P).mono (scaledLatticePoint P n i) f = levelGenerator P n ^ i * seriesToAinf P f := by
  rw [← mono_pt_one, seriesToAinf_apply, rankOneBase_mono_mul_mono, add_zero, one_mul]

theorem levelGenerator_pow (n : ℕ) (i : Fin (p ^ (n + 1))) :
    levelGenerator P n ^ (i : ℕ) = ∑ j : Fin (p ^ (n + 1)),
      (levelGenerator P n - 1) ^ (j : ℕ) * (((i : ℕ).choose j : ℕ) : (rankOneBase P).Ainf) := by
  have h := add_pow (levelGenerator P n - 1) 1 (i : ℕ)
  rw [sub_add_cancel] at h
  simp only [one_pow, mul_one] at h
  rw [h, Fin.sum_univ_eq_sum_range
    (fun j => (levelGenerator P n - 1) ^ j * (((i : ℕ).choose j : ℕ) : (rankOneBase P).Ainf))]
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j _ hj
    simp only [Finset.mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

theorem decomp_z (hp3 : 3 ≤ p) (n : ℕ) (x : (rankOneBase P).Ainf)
    (hx : x ∈ (rankOneBase P).A n ⊤) :
    ∃ g : Fin (p ^ (n + 1)) → (rankOneBase P).PS, (∀ j, g j ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) ∧
      x = ∑ j : Fin (p ^ (n + 1)), (levelGenerator P n - 1) ^ (j : ℕ) * seriesToAinf P (g j) := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_sum_mono_scaledLatticePoint P hp3 n x hx
  refine ⟨fun j => ∑ i : Fin (p ^ (n + 1)),
    (((i : ℕ).choose j : ℕ) : (rankOneBase P).PS) * f i, fun j => ?_, ?_⟩
  · exact Subring.sum_mem _ fun i _ => mul_mem (natCast_mem _ _) (hf i)
  · simp_rw [mono_scaledLatticePoint, levelGenerator_pow, Finset.sum_mul, map_sum, Finset.mul_sum, map_mul,
      map_natCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

theorem levelRestriction_seriesToAinf (n : ℕ) (g : (rankOneBase P).PS) :
    levelRestriction P n (seriesToAinf P g) = MvPowerSeries.subst (fun _ : Fin 1 => scaledLogSeries Cp p n) g := by
  rw [seriesToAinf_apply, levelRestriction_mono₂]
  have h0 : (0 : padicRationalSpace p (rankOneBase P).h) ⟨0, Nat.zero_lt_one⟩ = 0 := rfl
  rw [h0, map_zero, mul_zero, expMulLog_zero, one_mul]
  simp only [C_p_pow_mul_logOneAddSeries_eq_scaledLogSeries]
  rfl

theorem levelRestriction_levelGenerator (n : ℕ) : levelRestriction P n (levelGenerator P n) = 1 + MvPowerSeries.X 0 := by
  rw [levelGenerator, levelRestriction_mono₂, rankOneBase_subst_scaledLog_one, mul_one]
  have hp0 : (p : Cp) ^ n ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h1 : (p : Cp) ^ n * P.ιq (scaledLatticePoint P n 1 ⟨0, Nat.zero_lt_one⟩) = (rankOneBase P).ι 1 := by
    show (p : Cp) ^ n * P.ιq (((p : ℚ_[p]) ^ n)⁻¹ * ((1 : ℕ) : ℚ_[p])) = P.ιq ((1 : ℤ_[p]) : ℚ_[p])
    rw [map_mul, map_inv₀, map_pow, map_natCast, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul,
      Nat.cast_one, PadicInt.coe_one]
  rw [h1, expMulLog_int]
  ext I
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.coeff_padicBinomialSeries, map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X,
    ← Nat.cast_one (R := ℤ_[p]), Ring.choose_natCast, map_natCast, finsupp_fin_one_eq_single_zero I]
  rcases I 0 with _ | _ | m
  · simp [eq_comm (a := (0 : Fin 1 →₀ ℕ))]
  · simp
  · simp [Nat.choose_eq_zero_of_lt]

theorem levelRestriction_levelGenerator_sub_one_pow_mul (n j : ℕ) (g : (rankOneBase P).PS) :
    levelRestriction P n ((levelGenerator P n - 1) ^ j * seriesToAinf P g) =
      MvPowerSeries.X 0 ^ j * MvPowerSeries.subst (fun _ : Fin 1 => scaledLogSeries Cp p n) g := by
  rw [map_mul, map_pow, map_sub, map_one, levelRestriction_levelGenerator, add_sub_cancel_left, levelRestriction_seriesToAinf]

theorem tate_C_mul (c : Cp) {g : MvPowerSeries (Fin 1) Cp} (hg : g ∈ tateAlgebraEqualRadius Cp 1 1) :
    MvPowerSeries.C c * g ∈ tateAlgebraEqualRadius Cp 1 1 := by
  have h : MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) g := hg
  show MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (MvPowerSeries.C c * g)
  unfold MvPowerSeries.IsRestricted at h ⊢
  have h2 := h.const_mul ‖c‖
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  rw [MvPowerSeries.coeff_C_mul, norm_mul, mul_assoc]

theorem OP_tate (g : (rankOneBase P).PS) (hg : g ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) :
    g ∈ tateAlgebraEqualRadius Cp 1 1 := by
  have hrad : (rankOneBase P).rad = fun _ => (1 : ℝ) := funext (rankOneBase_rad_eq_one P)
  have h := hg.1
  rw [hrad] at h
  exact h

theorem eq_sum_X_pow_mul_subst_scaledLogSeries (n : ℕ) {π : Cp} (hπ0 : π ≠ 0)
    (g : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) Cp) :
    scaledMonomialSubstSum (scaledLogSeries Cp p n) π (p ^ (n + 1)) (fun j => MvPowerSeries.C (π ^ (j : ℕ)) * g j) =
      ∑ j : Fin (p ^ (n + 1)),
        MvPowerSeries.X 0 ^ (j : ℕ) * MvPowerSeries.subst (fun _ : Fin 1 => scaledLogSeries Cp p n) (g j) := by
  unfold scaledMonomialSubstSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPowerSeries.subst_mul (hasSubst_fin_one_of_constantCoeff_zero (scaledLogSeries_const (K := Cp) p n)),
    MvPowerSeries.subst_C, ← mul_assoc, ← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial, add_zero, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hπ0), MvPowerSeries.X_pow_eq]

theorem eq_zero_of_sum_X_pow_mul_subst_scaledLogSeries (hp3 : 3 ≤ p) (hpK : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (n : ℕ) (g : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) Cp)
    (hg : ∀ j, g j ∈ tateAlgebraEqualRadius Cp 1 1)
    (h0 : ∑ j : Fin (p ^ (n + 1)),
        MvPowerSeries.X 0 ^ (j : ℕ) * MvPowerSeries.subst (fun _ : Fin 1 => scaledLogSeries Cp p n) (g j) = 0) :
    ∀ j, g j = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨π, hπ⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.exists_norm_eq_levelRadius₂ (Cp := Cp) p hpK n
  have hπ0 : π ≠ 0 := by
    rw [← norm_ne_zero_iff, hπ]
    exact (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.levelRadius_pos₄ p n).ne'
  have hz : scaledMonomialSubstSum (scaledLogSeries Cp p n) π (p ^ (n + 1))
      (0 : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) Cp) = 0 := by
    have := scaledMonomialSubstSum_sub (scaledLogSeries_const (K := Cp) p n) π (p ^ (n + 1))
      (0 : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) Cp) 0
    rwa [sub_self, sub_self] at this
  have hF0 := scaledLog_substSum_injective hp hp3 hpK n hπ (fun j => MvPowerSeries.C (π ^ (j : ℕ)) * g j) 0
    (fun j => tate_C_mul _ (hg j)) (fun _ => zero_mem _)
    (by rw [eq_sum_X_pow_mul_subst_scaledLogSeries n hπ0, h0, hz])
  intro j
  have h1 := congrFun hF0 j
  ext I
  have h2 := congrArg (MvPowerSeries.coeff I) h1
  rw [MvPowerSeries.coeff_C_mul, Pi.zero_apply, map_zero] at h2
  rw [map_zero]
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hπ0)

theorem eq_zero_of_levelRestriction_eq_zero (hp3 : 3 ≤ p) (n : ℕ) (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤)
    (h0 : levelRestriction P n x = 0) : x = 0 := by
  obtain ⟨g, hg, rfl⟩ := decomp_z P hp3 n x hx
  rw [map_sum] at h0
  simp only [levelRestriction_levelGenerator_sub_one_pow_mul] at h0
  have hg0 := eq_zero_of_sum_X_pow_mul_subst_scaledLogSeries hp3 P.norm_p n g (fun j => OP_tate P _ (hg j)) h0
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hg0 j]
  exact mul_eq_zero_of_right _ (map_zero (seriesToAinf P))

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.ADec
