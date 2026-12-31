import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.RegularRepresentation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.ClassSeparation

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

def levelZeroFunctionsAtEveryPrime : Subring (PS m Z.G.CC) := genericCharacterSumSubring Z.β Set.univ (m1_add_atEveryPrime Z) trivial fun _ _ _ _ => trivial

def levelJFunctionsAtEveryPrime : Subring (PS m Z.G.CC) := genericCharacterSumSubring Z.β (PowerDivisibleExponents Z.j Z.β) (m1_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) (add_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _)

def basisBracketSeriesAtEveryPrime (i : Fin Z.Nx) : PS m Z.G.CC := br Z.β (Z.ξ i)

theorem m1_X_mem_atEveryPrime (i : Fin Z.Nx) : basisBracketSeriesAtEveryPrime Z i ∈ levelZeroFunctionsAtEveryPrime Z := character_mem_genericCharacterSums (Set.mem_univ _)

theorem basisBracketSeries_components_eq_zero_atEveryPrime (F : Fin Z.Nx → PS m Z.G.CC) (hF : ∀ k, F k ∈ CharacterSumFunctions Z.β (PowerDivisibleExponents Z.j Z.β) (rd p Z.R Z.δ 0 0))
    (h0 : ∑ k, basisBracketSeriesAtEveryPrime Z k * F k = 0) (k : Fin Z.Nx) : F k = 0 := by
  choose K T g hT e hg using hF
  have e2 : ∀ k, basisBracketSeriesAtEveryPrime Z k * F k = ∑ d ∈ T k, ex (fun i => Z.β i (Z.ξ k + d)) * g k d := fun k => by
    rw [e k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, basisBracketSeriesAtEveryPrime, ← character_add₂ (m1_add_atEveryPrime Z)]
    rfl
  have := m1_uniq_atEveryPrime Z 0 0 T (fun k d _ => Z.ξ k + d) g (fun k t ht => (hg k t ht).1)
    (fun k t ht => by simpa only [add_sub_cancel_left] using hT k t ht) (by simp only [← e2]; exact h0) k
  rw [← e2] at this
  exact (mul_eq_zero.mp this).resolve_left (expSeries_ne_zero₂ _)

theorem m1_D_uniq_atEveryPrime (F : Fin Z.Nx → PS m Z.G.CC) (hF : ∀ k, F k ∈ levelJFunctionsAtEveryPrime Z) (h0 : ∑ k, basisBracketSeriesAtEveryPrime Z k * F k = 0)
    (k : Fin Z.Nx) : F k = 0 := basisBracketSeries_components_eq_zero_atEveryPrime Z F (fun k => hF k _ (m1_gen_atEveryPrime Z 0 0)) h0 k

theorem exists_basisBracketSeries_components_atEveryPrime {r : Fin (m + 1) → ℝ} (hG : Gen Z.β r) {f : PS m Z.G.CC} (hf : f ∈ CharacterSumFunctions Z.β Set.univ r) :
    ∃ F : Fin Z.Nx → PS m Z.G.CC, (∀ k, F k ∈ CharacterSumFunctions Z.β (PowerDivisibleExponents Z.j Z.β) r) ∧ f = ∑ k, basisBracketSeriesAtEveryPrime Z k * F k := by
  classical
  obtain ⟨K, hK, T, g, -, e, hg⟩ := exists_nonneg_characterSumBound (m0_Gen_nn hG) hf.choose_spec
  choose k hk _ using Z.reps
  refine ⟨fun l => ∑ c ∈ T.filter (fun c => k c = l), br Z.β (c - Z.ξ (k c)) * g c, fun l => ⟨K, ?_⟩, ?_⟩
  · exact characterSumBound_sum (m0_Gen_nn hG) _ _ _ hK (fun c _ => hk c) fun c hc => hg c (Finset.mem_filter.mp hc).1
  · rw [e, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := k) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← mul_assoc, basisBracketSeriesAtEveryPrime, ← character_add₂ (m1_add_atEveryPrime Z), (Finset.mem_filter.mp hc).2, add_sub_cancel]

theorem characterSumFunctions_mono_radius_atEveryPrime {A' : Set (Fin Z.M.h → ℤ_[p])} {r r' : Fin (m + 1) → ℝ} (hr' : ∀ i, 0 ≤ r' i) (hrr : ∀ i, r' i ≤ r i)
    {f : PS m Z.G.CC} (hf : f ∈ CharacterSumFunctions Z.β A' r) : f ∈ CharacterSumFunctions Z.β A' r' := by
  obtain ⟨K, T, g, hT, e, hg⟩ := hf
  exact ⟨K, T, g, hT, e, fun a ha => Le_mono_r hr' hrr (hg a ha)⟩

theorem m1_D_ex_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ levelZeroFunctionsAtEveryPrime Z) :
    ∃ F : Fin Z.Nx → PS m Z.G.CC, (∀ k, F k ∈ levelJFunctionsAtEveryPrime Z) ∧ f = ∑ k, basisBracketSeriesAtEveryPrime Z k * F k := by
  have h0 := m1_gen_atEveryPrime Z 0 0
  obtain ⟨F, hF, e⟩ := exists_basisBracketSeries_components_atEveryPrime Z h0 (hf _ h0)
  refine ⟨F, fun k r hG => ?_, e⟩
  have hM : Gen Z.β fun i => max (r i) (rd p Z.R Z.δ 0 0 i) := fun i => by
    rcases max_choice (r i) (rd p Z.R Z.δ 0 0 i) with h | h <;> simp only [h]
    exacts [hG i, h0 i]
  obtain ⟨F', hF', e'⟩ := exists_basisBracketSeries_components_atEveryPrime Z hM (hf _ hM)
  have : F k - F' k = 0 := basisBracketSeries_components_eq_zero_atEveryPrime Z (fun k => F k - F' k) (fun k => by
    rw [sub_eq_add_neg]
    exact add_mem_characterSumFunctions (m0_Gen_nn h0) (hF k) (neg_mem_characterSumFunctions (characterSumFunctions_mono_radius_atEveryPrime Z (m0_Gen_nn h0) (fun i => le_max_right _ _) (hF' k))))
    (by simp only [mul_sub, Finset.sum_sub_distrib, ← e, ← e', sub_self]) k
  rw [sub_eq_zero.mp this]
  exact characterSumFunctions_mono_radius_atEveryPrime Z (m0_Gen_nn hG) (fun i => le_max_left _ _) (hF' k)

open Classical in
def levelComponentsAtEveryPrime (f : PS m Z.G.CC) : Fin Z.Nx → PS m Z.G.CC := if hf : f ∈ levelZeroFunctionsAtEveryPrime Z then (m1_D_ex_atEveryPrime Z hf).choose else 0

theorem m1_C_spec_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ levelZeroFunctionsAtEveryPrime Z) :
    (∀ k, levelComponentsAtEveryPrime Z f k ∈ levelJFunctionsAtEveryPrime Z) ∧ f = ∑ k, basisBracketSeriesAtEveryPrime Z k * levelComponentsAtEveryPrime Z f k := by
  rw [levelComponentsAtEveryPrime, dif_pos hf]; exact (m1_D_ex_atEveryPrime Z hf).choose_spec
variable {R : ℕ}

def regularRepresentationMatrixAtEveryPrime (M : Matrix (Fin R) (Fin R) (PS m Z.G.CC)) (Y : Fin Z.Nx → PS m Z.G.CC) :
    Matrix (Fin (R * Z.Nx)) (Fin (R * Z.Nx)) (PS m Z.G.CC) := fun I K =>
  levelComponentsAtEveryPrime Z (M (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm K).1 * Y (finProdFinEquiv.symm K).2)
    (finProdFinEquiv.symm I).2

theorem m1_U_mem_atEveryPrime {M : Matrix (Fin R) (Fin R) (PS m Z.G.CC)} {Y : Fin Z.Nx → PS m Z.G.CC} (hM : entriesInSubring (levelZeroFunctionsAtEveryPrime Z) M)
    (hY : ∀ i, Y i ∈ levelZeroFunctionsAtEveryPrime Z) : entriesInSubring (levelJFunctionsAtEveryPrime Z) (regularRepresentationMatrixAtEveryPrime Z M Y) := fun _ _ =>
  (m1_C_spec_atEveryPrime Z ((levelZeroFunctionsAtEveryPrime Z).mul_mem (hM _ _) (hY _))).1 _

theorem m1_S_U_atEveryPrime {M : Matrix (Fin R) (Fin R) (PS m Z.G.CC)} {Y : Fin Z.Nx → PS m Z.G.CC} (hM : entriesInSubring (levelZeroFunctionsAtEveryPrime Z) M)
    (hY : ∀ i, Y i ∈ levelZeroFunctionsAtEveryPrime Z) : blockCombinationMatrix R (basisBracketSeriesAtEveryPrime Z) * regularRepresentationMatrixAtEveryPrime Z M Y = M * blockCombinationMatrix R Y := by
  refine Matrix.ext fun l K => ?_
  rw [m1_S_mul, m1_mul_S, (m1_C_spec_atEveryPrime Z ((levelZeroFunctionsAtEveryPrime Z).mul_mem (hM l _) (hY _))).2]
  simp only [regularRepresentationMatrixAtEveryPrime, Equiv.symm_apply_apply]

theorem m1_S_inj_atEveryPrime {κ : Type} {M M' : Matrix (Fin (R * Z.Nx)) κ (PS m Z.G.CC)} (hM : entriesInSubring (levelJFunctionsAtEveryPrime Z) M)
    (hM' : entriesInSubring (levelJFunctionsAtEveryPrime Z) M') (e : blockCombinationMatrix R (basisBracketSeriesAtEveryPrime Z) * M = blockCombinationMatrix R (basisBracketSeriesAtEveryPrime Z) * M') : M = M' := by
  refine Matrix.ext fun I K => ?_
  obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective I
  refine sub_eq_zero.mp (m1_D_uniq_atEveryPrime Z (fun i => M (finProdFinEquiv (l, i)) K - M' (finProdFinEquiv (l, i)) K)
    (fun k => (levelJFunctionsAtEveryPrime Z).sub_mem (hM _ _) (hM' _ _)) ?_ i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← m1_S_mul, e, sub_self]

theorem m1_U_trace_atEveryPrime {M : Matrix (Fin R) (Fin R) (PS m Z.G.CC)} (hM : entriesInSubring (levelZeroFunctionsAtEveryPrime Z) M) (ht : M.trace ∈ levelJFunctionsAtEveryPrime Z) :
    (regularRepresentationMatrixAtEveryPrime Z M (basisBracketSeriesAtEveryPrime Z)).trace = Z.Nx * M.trace := by
  classical
  have h1 : ∀ i, ∑ l, levelComponentsAtEveryPrime Z (M l l * basisBracketSeriesAtEveryPrime Z i) i = M.trace := fun i => by
    have := m1_D_uniq_atEveryPrime Z (fun k => ∑ l, levelComponentsAtEveryPrime Z (M l l * basisBracketSeriesAtEveryPrime Z i) k - if k = i then M.trace else 0)
      (fun k => (levelJFunctionsAtEveryPrime Z).sub_mem ((levelJFunctionsAtEveryPrime Z).sum_mem fun l _ =>
        (m1_C_spec_atEveryPrime Z ((levelZeroFunctionsAtEveryPrime Z).mul_mem (hM l l) (m1_X_mem_atEveryPrime Z i))).1 k) (by split_ifs; exacts [ht, (levelJFunctionsAtEveryPrime Z).zero_mem]))
      (by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [← fun l => (m1_C_spec_atEveryPrime Z ((levelZeroFunctionsAtEveryPrime Z).mul_mem (hM l l) (m1_X_mem_atEveryPrime Z i))).2]
        simp [Matrix.trace, Finset.mul_sum, mul_comm]) i
    simpa [sub_eq_zero] using this
  rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp [regularRepresentationMatrixAtEveryPrime, h1]

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
