import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.InvariantBasis.TriangularBases
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem noZeroDivisors_level_ring (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) :
    NoZeroDivisors (S.A n S.F') := ⟨fun {x y} h => by
  have h1 := congrArg (fun z : S.A n S.F' => S.snorm (z : S.Ainf)) h
  simp only [Subring.coe_mul, ZeroMemClass.coe_zero] at h1
  rw [snorm_mul_of_mem S hW hT x.2 y.2, spectral_snorm_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · left; exact Subtype.ext (eq_zero_of_snorm_eq_zero_of_mem S hW hT x.2 h2)
  · right; exact Subtype.ext (eq_zero_of_snorm_eq_zero_of_mem S hW hT y.2 h2)⟩

theorem ainf_one_ne_zero (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) :
    (1 : S.Ainf) ≠ 0 := by
  intro h
  have h1 : S.snorm (S.mono 0 1) = S.gauss 1 := snorm_mono_zero_eq_gauss S hW hT (one_mem _)
  rw [mono0_one, h, spectral_snorm_zero] at h1
  exact (gauss_pos_of_mem_OP S (one_mem (S.PolydiscTateAlgebra S.F')) one_ne_zero).ne h1

theorem nontrivial_A_of_T_subset_lat (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) :
    Nontrivial (S.A n S.F') :=
  ⟨⟨1, 0, fun h => ainf_one_ne_zero S hW hT (congrArg Subtype.val h)⟩⟩

theorem snorm_sum_le_of_mem {n : ℕ} {ι : Type*} (s : Finset ι) {x : ι → S.Ainf}
    (hx : ∀ j ∈ s, x j ∈ S.A n S.F') {M : ℝ} (hM : 0 ≤ M) (hb : ∀ j ∈ s, S.snorm (x j) ≤ M) :
    S.snorm (∑ j ∈ s, x j) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, spectral_snorm_zero]; exact hM
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (snorm_add_le_max_of_mem S (hx j (Finset.mem_insert_self j s))
      (Subring.sum_mem _ fun k hk => hx k (Finset.mem_insert_of_mem hk))).trans
      (max_le (hb j (Finset.mem_insert_self j s))
        (ih (fun k hk => hx k (Finset.mem_insert_of_mem hk))
          fun k hk => hb k (Finset.mem_insert_of_mem hk)))

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_pos_le_vectorSpectralNorm_smul_sub (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {m Q : ℕ} (e : Fin m → Fin Q → S.Ainf) (he : ∀ k i, e k i ∈ S.A n S.F')
    (hind : ∀ la : Fin m → S.Ainf, (∀ k, la k ∈ S.A n S.F') → ∑ k, la k • e k = 0 → la = 0)
    (kk : Fin m) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S.A n S.F', ∀ cf : Fin m → S.Ainf, (∀ j, cf j ∈ S.A n S.F') →
      c * S.snorm y ≤ vectorSpectralNorm S (y • e kk - initialCombination S e kk.val cf) := by
  classical
  haveI : NoZeroDivisors (S.A n S.F') := noZeroDivisors_level_ring S hW hT
  haveI : Nontrivial (S.A n S.F') := nontrivial_A_of_T_subset_lat S hW hT
  haveI : IsDomain (S.A n S.F') := NoZeroDivisors.to_isDomain _
  let ê : Fin m → Fin Q → FractionRing (S.A n S.F') := fun j r =>
    algebraMap (S.A n S.F') (FractionRing (S.A n S.F')) ⟨e j r, he j r⟩
  have hliR : LinearIndependent (S.A n S.F') ê := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 : ∑ k, (fun k => (g k : S.Ainf)) k • e k = 0 := by
      funext r
      have h2 : (∑ k, g k • ê k) r = 0 := by rw [hg]; rfl
      rw [Finset.sum_apply] at h2
      have h2' : algebraMap (S.A n S.F') (FractionRing (S.A n S.F'))
          (∑ k, g k * ⟨e k r, he k r⟩) = 0 := by
        rw [map_sum]
        refine (Finset.sum_congr rfl fun k _ => ?_).trans h2
        rw [Pi.smul_apply, Algebra.smul_def, map_mul]
      have h3 := IsFractionRing.injective (S.A n S.F') (FractionRing (S.A n S.F'))
        (h2'.trans (map_zero _).symm)
      have h4 := congrArg Subtype.val h3
      rw [Finset.sum_apply]
      simpa [Pi.smul_apply, smul_eq_mul] using h4
    exact Subtype.ext (congrFun (hind _ (fun k => (g k).2) h1) j)
  have hliK : LinearIndependent (FractionRing (S.A n S.F')) ê :=
    (LinearIndependent.iff_fractionRing (S.A n S.F') (FractionRing (S.A n S.F'))).1 hliR
  have hnot := hliK.notMem_span_image (s := {j : Fin m | j.val < kk.val}) (x := kk) (by simp)
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hf0 : ∀ j : Fin m, j.val < kk.val → f (ê j) = 0 := by
    intro j hj
    have h1 : f (ê j) ∈ (Submodule.span (FractionRing (S.A n S.F'))
        (ê '' {j : Fin m | j.val < kk.val})).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, hj, rfl⟩)
    rw [hf2] at h1
    exact (Submodule.mem_bot _).1 h1
  let φ : Fin Q → FractionRing (S.A n S.F') := fun r => f fun j => if r = j then 1 else 0
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (S.A n S.F'))
    Finset.univ φ
  choose ℓ hℓ using fun r => hD r (Finset.mem_univ r)
  let Lf : (Fin Q → S.Ainf) → S.Ainf := fun v => ∑ r, (ℓ r : S.Ainf) * v r
  have hLmem : ∀ v : Fin Q → S.Ainf, (∀ r, v r ∈ S.A n S.F') → Lf v ∈ S.A n S.F' := fun v hv =>
    Subring.sum_mem _ fun r _ => mul_mem (ℓ r).2 (hv r)
  have hL : ∀ v : Fin Q → S.Ainf, ∀ hv : ∀ r, v r ∈ S.A n S.F',
      algebraMap (S.A n S.F') (FractionRing (S.A n S.F')) ⟨Lf v, hLmem v hv⟩ =
        (D : S.A n S.F') • f (fun r => algebraMap (S.A n S.F') (FractionRing (S.A n S.F'))
          ⟨v r, hv r⟩) := by
    intro v hv
    have e1 : (⟨Lf v, hLmem v hv⟩ : S.A n S.F') = ∑ r, ℓ r * ⟨v r, hv r⟩ := by
      apply Subtype.ext
      simp [Lf]
    rw [e1, map_sum, LinearMap.pi_apply_eq_sum_univ f, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, hℓ r, smul_comm, smul_eq_mul, mul_comm]
  have hLe0 : ∀ j : Fin m, j.val < kk.val → Lf (e j) = 0 := by
    intro j hj
    have h1 := hL (e j) (he j)
    have h2 : (fun r => algebraMap (S.A n S.F') (FractionRing (S.A n S.F')) ⟨e j r, he j r⟩) =
        ê j := rfl
    rw [h2, hf0 j hj, smul_zero] at h1
    have h3 := IsFractionRing.injective (S.A n S.F') (FractionRing (S.A n S.F'))
      (h1.trans (map_zero _).symm)
    exact congrArg Subtype.val h3
  have hLk : Lf (e kk) ≠ 0 := by
    intro h0
    have h1 := hL (e kk) (he kk)
    have h2 : (⟨Lf (e kk), hLmem (e kk) (he kk)⟩ : S.A n S.F') = 0 := Subtype.ext h0
    rw [h2, map_zero, Algebra.smul_def] at h1
    have h3 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (K := FractionRing (S.A n S.F')) D.2
    exact (mul_ne_zero h3 hf1) h1.symm
  have hlin : ∀ y : S.Ainf, ∀ cf : Fin m → S.Ainf,
      Lf (y • e kk - initialCombination S e kk.val cf) = y * Lf (e kk) := by
    intro y cf
    have h1 : Lf (y • e kk - initialCombination S e kk.val cf) =
        y * Lf (e kk) - ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < kk.val),
          cf j * Lf (e j) := by
      simp only [Lf, initialCombination, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun r _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
    rw [h1, Finset.sum_eq_zero (fun j hj => by
      rw [hLe0 j (Finset.mem_filter.1 hj).2, mul_zero]), sub_zero]
  set Lmax := ⨆ r, S.snorm (ℓ r : S.Ainf) with hLmax
  have hLmax0 : 0 ≤ Lmax := Real.iSup_nonneg fun r => spectral_snorm_nonneg S _
  have hbound : ∀ w : Fin Q → S.Ainf, entriesMem S n w → S.snorm (Lf w) ≤ Lmax * vectorSpectralNorm S w := by
    intro w hw
    refine snorm_sum_le_of_mem S Finset.univ (fun r _ => mul_mem (ℓ r).2 (hw r))
      (mul_nonneg hLmax0 (vectorSpectralNorm_nonneg S w)) fun r _ => ?_
    rw [snorm_mul_of_mem S hW hT (ℓ r).2 (hw r)]
    exact mul_le_mul (le_ciSup (f := fun r => S.snorm (ℓ r : S.Ainf)) (Set.finite_range _).bddAbove r)
      (snorm_le_vectorSpectralNorm S w r) (spectral_snorm_nonneg S _) hLmax0
  have hc0 : 0 < S.snorm (Lf (e kk)) := snorm_pos_of_ne_zero_of_mem S hW hT (hLmem _ (he kk)) hLk
  have hmain : ∀ y ∈ S.A n S.F', ∀ cf : Fin m → S.Ainf, (∀ j, cf j ∈ S.A n S.F') →
      S.snorm y * S.snorm (Lf (e kk)) ≤ Lmax * vectorSpectralNorm S (y • e kk - initialCombination S e kk.val cf) := by
    intro y hy cf hcf
    have hwv : entriesMem S n (y • e kk - initialCombination S e kk.val cf) :=
      entriesMem_sub (entriesMem_smul hy (he kk)) (entriesMem_initialCombination e he hcf)
    have := hbound _ hwv
    rwa [hlin, snorm_mul_of_mem S hW hT hy (hLmem _ (he kk))] at this
  have hLpos : 0 < Lmax := by
    rcases eq_or_lt_of_le hLmax0 with h | h
    · exfalso
      have := hmain 1 (one_mem _) 0 (fun _ => zero_mem _)
      rw [← h, zero_mul] at this
      have h1 : S.snorm (1 : S.Ainf) = 1 := by
        have h0 : 0 < S.snorm (1 : S.Ainf) := by
          have h5 := snorm_mono_zero_eq_gauss S hW hT (n := n) (one_mem (S.PolydiscTateAlgebra S.F'))
          rw [mono0_one] at h5
          rw [h5]
          exact gauss_pos_of_mem_OP S (one_mem (S.PolydiscTateAlgebra S.F')) one_ne_zero
        have h2 := snorm_mul_of_mem S hW hT (n := n) (one_mem (S.A n S.F')) (one_mem (S.A n S.F'))
        rw [mul_one] at h2
        exact mul_left_cancel₀ h0.ne' (h2.symm.trans (mul_one _).symm)
      rw [h1, one_mul] at this
      linarith
    · exact h
  refine ⟨S.snorm (Lf (e kk)) / Lmax, div_pos hc0 hLpos, fun y hy cf hcf => ?_⟩
  have := hmain y hy cf hcf
  rw [div_mul_eq_mul_div, div_le_iff₀ hLpos]
  linarith

end

end AbsoluteGrothendieck.UniformSenBounds.Core
