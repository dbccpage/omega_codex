import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Assembly.LeafData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Main

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {D : FormalLogarithmData S}

theorem as_k_zero (hk : D.RestrictionMapIdentities₂) (n : ℕ) : D.k n 0 = 0 := by
  have h := (hk n).1 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem as_k_sub (hk : D.RestrictionMapIdentities₂) (n : ℕ) (x y : S.Ainf) : D.k n (x - y) = D.k n x - D.k n y := by
  have h := (hk n).1 (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem as_k_inj (hk : D.RestrictionMapIdentities₂) (hd : DiscAll S) {n : ℕ}
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {x : S.Ainf} (hx : x ∈ S.A n ⊤)
    (h : D.k n x = 0) : x = 0 :=
  (hd n hT).1 x hx ((hk n).2.2.2.2.2.2.2.2 x h)

theorem as_eq_of_k (hk : D.RestrictionMapIdentities₂) (hd : DiscAll S) {n : ℕ}
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {x y : S.Ainf} (hx : x ∈ S.A n ⊤)
    (hy : y ∈ S.A n ⊤) (h : D.k n x = D.k n y) : x = y :=
  sub_eq_zero.mp (as_k_inj hk hd hT (Subring.sub_mem _ hx hy) (by rw [as_k_sub hk, h, sub_self]))

def restrictionPreimage (D : FormalLogarithmData S) (n : ℕ) (f : S.PS) : S.Ainf :=
  haveI := Classical.propDecidable
  if h : ∃ x ∈ S.A n ⊤, D.k n x = f then h.choose else 0

theorem restrictionPreimage_eq (hk : D.RestrictionMapIdentities₂) (hd : DiscAll S) {n : ℕ}
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {x : S.Ainf} (hx : x ∈ S.A n ⊤) (f : S.PS)
    (hf : D.k n x = f) : restrictionPreimage D n f = x := by
  have hex : ∃ x ∈ S.A n ⊤, D.k n x = f := ⟨x, hx, hf⟩
  rw [restrictionPreimage, dif_pos hex]
  exact as_eq_of_k hk hd hT hex.choose_spec.1 hx (hex.choose_spec.2.trans hf.symm)

theorem as_rk (h : D.RestrictionNormBounded) : ∃ (n1 : ℕ) (rk : ℕ → ℝ), (∀ n : ℕ, rk n ∈ admissibleNormRadii Cp p) ∧
    Tendsto rk atTop (𝓝 1) ∧ ∀ n : ℕ, n1 ≤ n → D.KAt n (rk n) := by
  classical
  choose N hN using fun m : ℕ => h (levelRadius p m) (levelRadius_pos₄ p m) (levelRadius_bounds Fact.out m).2
  refine ⟨N 0, fun n => levelRadius p (Nat.findGreatest (fun m => N m ≤ n) n),
    fun n => levelRadius_mem_admissibleNormRadii p S.norm_p _, (tendsto_levelRadius_one p).comp ?_, fun n hn => hN _ n ?_⟩
  · refine tendsto_atTop_atTop.2 fun M => ⟨max M (N M), fun n hn => ?_⟩
    exact Nat.le_findGreatest (P := fun m => N m ≤ n) ((le_max_left _ _).trans hn)
      ((le_max_right _ _).trans hn)
  · exact Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) hn

theorem as_rho (h : D.Pjt) : ∃ rho : ℕ → ℝ, (∀ n : ℕ, rho n ∈ admissibleNormRadii Cp p) ∧
    ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n),
      ∃ x ∈ S.A n ⊤, D.k n x = f ∧ S.snorm x ≤ polyradiusGaussNorm (fun _ : Fin S.g => rho n) f := by
  have : ∀ n : ℕ, ∃ ρ ∈ admissibleNormRadii Cp p, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
      ∀ f ∈ tateAlgebraEqualRadius Cp S.g ρ,
        ∃ x ∈ S.A n ⊤, D.k n x = f ∧ S.snorm x ≤ polyradiusGaussNorm (fun _ : Fin S.g => ρ) f := by
    intro n
    by_cases hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))
    · obtain ⟨ρ, h1, h2⟩ := h n hT
      exact ⟨ρ, h1, fun _ => h2⟩
    · exact ⟨_, levelRadius_mem_admissibleNormRadii p S.norm_p 0, fun h => absurd h hT⟩
  choose rho h1 h2 using this
  exact ⟨rho, h1, h2⟩

theorem as_rad_pos {r : ℝ} (h : r ∈ admissibleNormRadii Cp p) : 0 < r :=
  (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).trans_le h.1

theorem formalLogarithm_ds_X (D : FormalLogarithmData S) (i : Fin S.g) : D.ds (X i) = D.dX i := by
  classical
  rw [FormalLogarithmData.ds, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.dprime_apply, Finset.sum_eq_single i]
  · simp [powerSeriesPartialDeriv]
  · intro j _ hj
    simp [powerSeriesPartialDeriv, pderiv_X_of_ne hj.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem as_dprime_C (D : FormalLogarithmData S) (c : Cp) (f : S.PS) :
    vectorFieldDerivation (fun i : Fin S.g => (C c * D.dX i : S.PS)) f = C c * D.ds f := by
  rw [FormalLogarithmData.ds, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.dprime_apply, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.dprime_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

theorem as_cs (h : D.PDe) : ∃ cs : Cp, cs ≠ 0 ∧
    ∀ (i : Fin S.g) (I : Fin S.g →₀ ℕ), ‖coeff I (C cs⁻¹ * D.dX i : S.PS)‖ ≤ 1 := by
  obtain ⟨-, -, ⟨De, -, hDe⟩, -, -, -, -, w, hw⟩ := h
  obtain ⟨cs, hcs⟩ := NormedField.exists_lt_norm Cp (∑ i, ‖w i‖)
  have h0 : 0 < ‖cs‖ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans_lt hcs
  refine ⟨cs, norm_pos_iff.1 h0, fun i => ?_⟩
  have hX : (X i : S.PS) ∈ S.integralPowerSeries := by
    classical
    intro I
    rw [coeff_X]
    split_ifs <;> simp
  show (C cs⁻¹ * D.dX i : S.PS) ∈ S.integralPowerSeries
  rw [← formalLogarithm_ds_X, hw, Finset.mul_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [← mul_assoc, ← map_mul]
  refine Subring.mul_mem _ ?_ ?_
  · classical
    intro I
    rw [coeff_C]
    split_ifs
    · rw [norm_mul, norm_inv, inv_mul_le_iff₀ h0, mul_one]
      exact (Finset.single_le_sum (f := fun j => ‖w j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)).trans hcs.le
    · simp
  · rw [← hDe ⟨X i, hX⟩]
    exact (coeff (Finsupp.single j 1) (De ⟨X i, hX⟩)).2

end

end AbsoluteGrothendieck.TiltCurvesLeaf
