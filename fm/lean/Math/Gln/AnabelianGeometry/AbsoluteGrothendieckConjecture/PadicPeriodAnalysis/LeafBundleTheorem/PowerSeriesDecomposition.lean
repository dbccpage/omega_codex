import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.FreeDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem radii_pos' {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) : 0 < r ∧ r < 1 :=
  ⟨lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1, hr.2.1⟩

theorem mem_tateAlgebraEqualRadius_of_integralPowerSeries {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ S.integralPowerSeries) : f ∈ tateAlgebraEqualRadius Cp S.g r :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.bounded_mem (fun _ => radii_pos' hr) hf).1

theorem k_add_eq_subst_isogenyIterate (j : ℕ) : ∀ m, L.n0 ≤ m → ∀ x ∈ S.A m ⊤,
    Y.k (m + j) x = subst (S.powerSeriesFamilyIterate L.pp j) (Y.k m x) := by
  induction j with
  | zero => intro m _ x _; rw [subst_isogenyIterate_zero]; rfl
  | succ j ih =>
    intro m hm x hx
    have h1 := ih (m + 1) (le_trans hm (Nat.le_succ m)) x (S.A_mono (Nat.le_succ m) ⊤ hx)
    rw [show m + (j + 1) = m + 1 + j by omega, h1, Y.k_succ_eq_subst_mulP m hm x hx, subst_isogenyIterate_succ]

theorem isogenyComponentsUnique_thm : isogenyComponentsUnique S L Y := by
  intro hW j hκ hmem hsum κ0
  set n0 := L.n0
  have hρ := Y.rho_mem n0
  have hT : S.T ⊆ (S.lat n0 : Set (padicRationalSpace p S.h)) := L.n0_T
  have hrep : ∀ κ, latticeModPowRep S.h j κ ∈ S.lat 0 := fun κ => natCast_vector_mem_lat_zero (S := S) _
  have hjt : ∀ κ, Y.jt n0 (hκ κ) ∈ S.A n0 ⊤ := fun κ => Y.levelRestriction_mem₂ n0 le_rfl _ (hmem κ)
  set x := ∑ κ, S.mono (((p : ℚ_[p]) ^ (n0 + j))⁻¹ • latticeModPowRep S.h j κ) 1 * Y.jt n0 (hκ κ) with hx
  have hmono : ∀ κ, S.mono (((p : ℚ_[p]) ^ (n0 + j))⁻¹ • latticeModPowRep S.h j κ) 1 ∈ S.A (n0 + j) ⊤ :=
    fun κ => mono_mem_A_of_mem_lat_of_mem_OP (lat_inv_smul S (hrep κ)) (Subring.one_mem _)
  have hterm : ∀ κ, S.mono (((p : ℚ_[p]) ^ (n0 + j))⁻¹ • latticeModPowRep S.h j κ) 1 * Y.jt n0 (hκ κ) ∈
      S.A (n0 + j) ⊤ := fun κ => Subring.mul_mem _ (hmono κ) (S.A_mono (Nat.le_add_right _ _) ⊤ (hjt κ))
  have hn0j : L.n0 ≤ n0 + j := Nat.le_add_right _ _
  have hkx : Y.k (n0 + j) x = 0 := by
    rw [← hsum, hx]
    have hksum : ∀ (s : Finset (Fin S.h → Fin (p ^ j))),
        Y.k (n0 + j) (∑ κ ∈ s, S.mono (((p : ℚ_[p]) ^ (n0 + j))⁻¹ • latticeModPowRep S.h j κ) 1 * Y.jt n0 (hκ κ)) =
          ∑ κ ∈ s, Y.k (n0 + j) (S.mono (((p : ℚ_[p]) ^ (n0 + j))⁻¹ • latticeModPowRep S.h j κ) 1 * Y.jt n0 (hκ κ)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 := Y.k_add (n0 + j) hn0j 0 (zero_mem _) 0 (zero_mem _)
        rw [add_zero] at h0
        linear_combination -h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Y.k_add (n0 + j) hn0j _ (hterm a) _ (Subring.sum_mem _ fun κ _ => hterm κ), ih]
    rw [hksum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Y.k_mul (n0 + j) hn0j _ (hmono κ) _ (S.A_mono (Nat.le_add_right _ _) ⊤ (hjt κ)),
      ← Y.levelRestriction_unit (n0 + j) hn0j _ (hrep κ), Y.k_levelRestriction (n0 + j) hn0j _ (mem_tateAlgebraEqualRadius_of_integralPowerSeries (Y.rho_mem _) (Y.unit_integral _ (hrep κ))),
      k_add_eq_subst_isogenyIterate j n0 le_rfl _ (hjt κ), Y.k_levelRestriction n0 le_rfl _ (hmem κ)]
  have hx0 : x = 0 := Y.k_inj (n0 + j) hn0j x (Subring.sum_mem _ fun κ _ => hterm κ) hkx
  obtain ⟨C, hC⟩ := snorm_le_mul_snorm_sum_latticeModPowRep S hW n0 j hT
  have hs := hC (fun κ => Y.jt n0 (hκ κ)) hjt κ0
  rw [← hx, hx0, snorm_zero S, mul_zero] at hs
  have hs0 : S.snorm (Y.jt n0 (hκ κ0)) = 0 := le_antisymm hs (snorm_nonneg₂ S _)
  have hg := Y.k_norm n0 le_rfl _ (hjt κ0)
  rw [hs0, Y.k_levelRestriction n0 le_rfl _ (hmem κ0)] at hg
  have hrk := radii_pos' (Y.rk_mem n0)
  have hmemk : hκ κ0 ∈ tateAlgebraEqualRadius Cp S.g (Y.rk n0) := by
    rw [← Y.k_levelRestriction n0 le_rfl _ (hmem κ0)]
    exact Y.k_mem n0 le_rfl _ (hjt κ0)
  exact (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_eq_zero_iff (fun _ => hrk.1) hmemk).1
    (le_antisymm hg (MvPowerSeries.gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)))

theorem k_finset_sum_of_mem_A (n : ℕ) (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι) (f : ι → S.Ainf)
    (hf : ∀ i ∈ s, f i ∈ S.A n ⊤) : Y.k n (∑ i ∈ s, f i) = ∑ i ∈ s, Y.k n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := Y.k_add n hn 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h0
    linear_combination -h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Y.k_add n hn _ (hf a (Finset.mem_insert_self _ _)) _
        (Subring.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem isogenyComponentsExist_thm : isogenyComponentsExist S L Y := by
  intro hW j n hjn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + j := ⟨n - j, by omega⟩
  have hm : L.n0 ≤ m := by omega
  have hn : L.n0 ≤ m + j := by omega
  have hT : S.T ⊆ (S.lat m : Set (padicRationalSpace p S.h)) := fun t ht => S.lat_mono hm (L.n0_T ht)
  obtain ⟨C, hC⟩ := snorm_le_mul_snorm_sum_latticeModPowRep S hW m j hT
  refine ⟨max C 0, fun g hg => ?_⟩
  have hy : Y.jt (m + j) g ∈ S.A (m + j) ⊤ := Y.levelRestriction_mem₂ _ hn _ hg
  obtain ⟨c, hc, hceq⟩ := exists_eq_sum_mono_latticeModPowRep_mul S m j hy
  have hrep : ∀ κ, latticeModPowRep S.h j κ ∈ S.lat 0 := fun κ => natCast_vector_mem_lat_zero (S := S) _
  have hmono : ∀ κ, S.mono (((p : ℚ_[p]) ^ (m + j))⁻¹ • latticeModPowRep S.h j κ) 1 ∈ S.A (m + j) ⊤ :=
    fun κ => mono_mem_A_of_mem_lat_of_mem_OP (lat_inv_smul S (hrep κ)) (Subring.one_mem _)
  have hcn : ∀ κ, c κ ∈ S.A (m + j) ⊤ := fun κ => S.A_mono (Nat.le_add_right _ _) ⊤ (hc κ)
  refine ⟨fun κ => Y.k m (c κ), fun κ => ?_, fun κ => ?_, ?_⟩
  · rw [Nat.add_sub_cancel]; exact Y.k_mem m hm _ (hc κ)
  · rw [Nat.add_sub_cancel]
    refine (Y.k_norm m hm _ (hc κ)).trans ((hC c hc κ).trans ?_)
    rw [← hceq]
    calc C * S.snorm (Y.jt (m + j) g) ≤ max C 0 * S.snorm (Y.jt (m + j) g) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (snorm_nonneg₂ S _)
      _ ≤ max C 0 * polyradiusGaussNorm (fun _ : Fin S.g => Y.rho (m + j)) g :=
          mul_le_mul_of_nonneg_left (Y.levelRestriction_norm _ hn _ hg) (le_max_right _ _)
  · conv_lhs => rw [← Y.k_levelRestriction (m + j) hn g hg, hceq]
    rw [k_finset_sum_of_mem_A (m + j) hn _ _ fun κ _ => Subring.mul_mem _ (hmono κ) (hcn κ)]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Y.k_mul (m + j) hn _ (hmono κ) _ (hcn κ), ← Y.levelRestriction_unit (m + j) hn _ (hrep κ),
      Y.k_levelRestriction (m + j) hn _ (mem_tateAlgebraEqualRadius_of_integralPowerSeries (Y.rho_mem _) (Y.unit_integral _ (hrep κ))),
      k_add_eq_subst_isogenyIterate j m hm _ (hc κ)]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
