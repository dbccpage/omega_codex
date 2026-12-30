import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.ClassSeparation

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m)

def levelZeroFunctions : Subring (PS m Z.G.CC) := genericCharacterSumSubring Z.β Set.univ (m1_add Z) trivial fun _ _ _ _ => trivial
def levelJFunctions : Subring (PS m Z.G.CC) := genericCharacterSumSubring Z.β (PowerDivisibleExponents Z.j Z.β) (m1_add Z) (zero_mem_powerDivisibleExponents (m1_add Z) _) (add_mem_powerDivisibleExponents (m1_add Z) _)
def basisBracketSeries (i : Fin Z.Nx) : PS m Z.G.CC := br Z.β (Z.ξ i)

theorem m1_X_mem (i : Fin Z.Nx) : basisBracketSeries Z i ∈ levelZeroFunctions Z := character_mem_genericCharacterSums (Set.mem_univ _)

theorem basisBracketSeries_components_eq_zero (F : Fin Z.Nx → PS m Z.G.CC) (hF : ∀ k, F k ∈ CharacterSumFunctions Z.β (PowerDivisibleExponents Z.j Z.β) (rd p Z.R Z.δ 0 0))
    (h0 : ∑ k, basisBracketSeries Z k * F k = 0) (k : Fin Z.Nx) : F k = 0 := by
  choose K T g hT e hg using hF
  have e2 : ∀ k, basisBracketSeries Z k * F k = ∑ d ∈ T k, ex (fun i => Z.β i (Z.ξ k + d)) * g k d := fun k => by
    rw [e k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, basisBracketSeries, ← character_add₂ (m1_add Z)]
    rfl
  have := m1_uniq Z 0 0 T (fun k d _ => Z.ξ k + d) g (fun k t ht => (hg k t ht).1)
    (fun k t ht => by simpa only [add_sub_cancel_left] using hT k t ht) (by simp only [← e2]; exact h0) k
  rw [← e2] at this
  exact (mul_eq_zero.mp this).resolve_left (expSeries_ne_zero₂ _)

theorem m1_D_uniq (F : Fin Z.Nx → PS m Z.G.CC) (hF : ∀ k, F k ∈ levelJFunctions Z) (h0 : ∑ k, basisBracketSeries Z k * F k = 0)
    (k : Fin Z.Nx) : F k = 0 := basisBracketSeries_components_eq_zero Z F (fun k => hF k _ (m1_gen Z 0 0)) h0 k

theorem exists_basisBracketSeries_components {r : Fin (m + 1) → ℝ} (hG : Gen Z.β r) {f : PS m Z.G.CC} (hf : f ∈ CharacterSumFunctions Z.β Set.univ r) :
    ∃ F : Fin Z.Nx → PS m Z.G.CC, (∀ k, F k ∈ CharacterSumFunctions Z.β (PowerDivisibleExponents Z.j Z.β) r) ∧ f = ∑ k, basisBracketSeries Z k * F k := by
  classical
  obtain ⟨K, hK, T, g, -, e, hg⟩ := exists_nonneg_characterSumBound (m0_Gen_nn hG) hf.choose_spec
  choose k hk _ using Z.reps
  refine ⟨fun l => ∑ c ∈ T.filter (fun c => k c = l), br Z.β (c - Z.ξ (k c)) * g c, fun l => ⟨K, ?_⟩, ?_⟩
  · exact characterSumBound_sum (m0_Gen_nn hG) _ _ _ hK (fun c _ => hk c) fun c hc => hg c (Finset.mem_filter.mp hc).1
  · rw [e, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := k) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← mul_assoc, basisBracketSeries, ← character_add₂ (m1_add Z), (Finset.mem_filter.mp hc).2, add_sub_cancel]

theorem characterSumFunctions_mono_radius {A' : Set (Fin Z.M.h → ℤ_[p])} {r r' : Fin (m + 1) → ℝ} (hr' : ∀ i, 0 ≤ r' i) (hrr : ∀ i, r' i ≤ r i)
    {f : PS m Z.G.CC} (hf : f ∈ CharacterSumFunctions Z.β A' r) : f ∈ CharacterSumFunctions Z.β A' r' := by
  obtain ⟨K, T, g, hT, e, hg⟩ := hf
  exact ⟨K, T, g, hT, e, fun a ha => Le_mono_r hr' hrr (hg a ha)⟩

theorem m1_D_ex {f : PS m Z.G.CC} (hf : f ∈ levelZeroFunctions Z) :
    ∃ F : Fin Z.Nx → PS m Z.G.CC, (∀ k, F k ∈ levelJFunctions Z) ∧ f = ∑ k, basisBracketSeries Z k * F k := by
  have h0 := m1_gen Z 0 0
  obtain ⟨F, hF, e⟩ := exists_basisBracketSeries_components Z h0 (hf _ h0)
  refine ⟨F, fun k r hG => ?_, e⟩
  have hM : Gen Z.β fun i => max (r i) (rd p Z.R Z.δ 0 0 i) := fun i => by
    rcases max_choice (r i) (rd p Z.R Z.δ 0 0 i) with h | h <;> simp only [h]
    exacts [hG i, h0 i]
  obtain ⟨F', hF', e'⟩ := exists_basisBracketSeries_components Z hM (hf _ hM)
  have : F k - F' k = 0 := basisBracketSeries_components_eq_zero Z (fun k => F k - F' k) (fun k => by
    rw [sub_eq_add_neg]
    exact add_mem_characterSumFunctions (m0_Gen_nn h0) (hF k) (neg_mem_characterSumFunctions (characterSumFunctions_mono_radius Z (m0_Gen_nn h0) (fun i => le_max_right _ _) (hF' k))))
    (by simp only [mul_sub, Finset.sum_sub_distrib, ← e, ← e', sub_self]) k
  rw [sub_eq_zero.mp this]
  exact characterSumFunctions_mono_radius Z (m0_Gen_nn hG) (fun i => le_max_left _ _) (hF' k)

open Classical in
def levelComponents (f : PS m Z.G.CC) : Fin Z.Nx → PS m Z.G.CC := if hf : f ∈ levelZeroFunctions Z then (m1_D_ex Z hf).choose else 0

theorem m1_C_spec {f : PS m Z.G.CC} (hf : f ∈ levelZeroFunctions Z) :
    (∀ k, levelComponents Z f k ∈ levelJFunctions Z) ∧ f = ∑ k, basisBracketSeries Z k * levelComponents Z f k := by
  rw [levelComponents, dif_pos hf]; exact (m1_D_ex Z hf).choose_spec

section Mat
variable {A : Type} [CommRing A] {R N : ℕ}
def blockCombinationMatrix (R : ℕ) (Y : Fin N → A) : Matrix (Fin R) (Fin (R * N)) A :=
  fun l K => if l = (finProdFinEquiv.symm K).1 then Y (finProdFinEquiv.symm K).2 else 0

theorem m1_S_vec (Y : Fin N → A) (x : Fin (R * N) → A) (l : Fin R) :
    (blockCombinationMatrix R Y).mulVec x l = ∑ i, Y i * x (finProdFinEquiv (l, i)) := by
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun b _ hb => by simp [blockCombinationMatrix, hb.symm]) (by simp)]
  simp [blockCombinationMatrix]

theorem m1_S_mul {κ : Type} (Y : Fin N → A) (M : Matrix (Fin (R * N)) κ A) (l : Fin R) (K : κ) :
    (blockCombinationMatrix R Y * M) l K = ∑ i, Y i * M (finProdFinEquiv (l, i)) K := m1_S_vec Y (fun I => M I K) l

theorem m1_mul_S {κ : Type} (Y : Fin N → A) (M : Matrix κ (Fin R) A) (l : κ) (K : Fin (R * N)) :
    (M * blockCombinationMatrix R Y) l K = M l (finProdFinEquiv.symm K).1 * Y (finProdFinEquiv.symm K).2 := by
  simp [Matrix.mul_apply, blockCombinationMatrix]

theorem m1_S_map {B : Type} [CommRing B] (φ : A →+* B) (Y : Fin N → A) :
    (blockCombinationMatrix R Y).map φ = blockCombinationMatrix R fun i => φ (Y i) := by
  ext l K
  simp only [Matrix.map_apply, blockCombinationMatrix]
  split_ifs <;> simp
end Mat

variable {R : ℕ}
def entriesInSubring {A κ κ' : Type} [CommRing A] (D : Subring A) (M : Matrix κ κ' A) : Prop := ∀ i j, M i j ∈ D

theorem m1_In_mul {A κ κ' κ'' : Type} [CommRing A] [Fintype κ'] {D : Subring A} {M : Matrix κ κ' A}
    {M' : Matrix κ' κ'' A} (h : entriesInSubring D M) (h' : entriesInSubring D M') : entriesInSubring D (M * M') := fun i j => by
  rw [Matrix.mul_apply]; exact D.sum_mem fun k _ => D.mul_mem (h i k) (h' k j)

theorem m1_In_smul {A κ κ' : Type} [CommRing A] {D : Subring A} {M : Matrix κ κ' A} {c : A}
    (hc : c ∈ D) (h : entriesInSubring D M) : entriesInSubring D (c • M) := fun i j => D.mul_mem hc (h i j)

theorem m1_In_one {A κ : Type} [CommRing A] [DecidableEq κ] {D : Subring A} : entriesInSubring D (1 : Matrix κ κ A) :=
  fun i j => by rw [Matrix.one_apply]; split_ifs; exacts [D.one_mem, D.zero_mem]

def regularRepresentationMatrix (M : Matrix (Fin R) (Fin R) (PS m Z.G.CC)) (Y : Fin Z.Nx → PS m Z.G.CC) :
    Matrix (Fin (R * Z.Nx)) (Fin (R * Z.Nx)) (PS m Z.G.CC) := fun I K =>
  levelComponents Z (M (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm K).1 * Y (finProdFinEquiv.symm K).2)
    (finProdFinEquiv.symm I).2

theorem m1_U_mem {M : Matrix (Fin R) (Fin R) (PS m Z.G.CC)} {Y : Fin Z.Nx → PS m Z.G.CC} (hM : entriesInSubring (levelZeroFunctions Z) M)
    (hY : ∀ i, Y i ∈ levelZeroFunctions Z) : entriesInSubring (levelJFunctions Z) (regularRepresentationMatrix Z M Y) := fun _ _ =>
  (m1_C_spec Z ((levelZeroFunctions Z).mul_mem (hM _ _) (hY _))).1 _

theorem m1_S_U {M : Matrix (Fin R) (Fin R) (PS m Z.G.CC)} {Y : Fin Z.Nx → PS m Z.G.CC} (hM : entriesInSubring (levelZeroFunctions Z) M)
    (hY : ∀ i, Y i ∈ levelZeroFunctions Z) : blockCombinationMatrix R (basisBracketSeries Z) * regularRepresentationMatrix Z M Y = M * blockCombinationMatrix R Y := by
  refine Matrix.ext fun l K => ?_
  rw [m1_S_mul, m1_mul_S, (m1_C_spec Z ((levelZeroFunctions Z).mul_mem (hM l _) (hY _))).2]
  simp only [regularRepresentationMatrix, Equiv.symm_apply_apply]

theorem m1_S_inj {κ : Type} {M M' : Matrix (Fin (R * Z.Nx)) κ (PS m Z.G.CC)} (hM : entriesInSubring (levelJFunctions Z) M)
    (hM' : entriesInSubring (levelJFunctions Z) M') (e : blockCombinationMatrix R (basisBracketSeries Z) * M = blockCombinationMatrix R (basisBracketSeries Z) * M') : M = M' := by
  refine Matrix.ext fun I K => ?_
  obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective I
  refine sub_eq_zero.mp (m1_D_uniq Z (fun i => M (finProdFinEquiv (l, i)) K - M' (finProdFinEquiv (l, i)) K)
    (fun k => (levelJFunctions Z).sub_mem (hM _ _) (hM' _ _)) ?_ i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← m1_S_mul, e, sub_self]

theorem m1_U_trace {M : Matrix (Fin R) (Fin R) (PS m Z.G.CC)} (hM : entriesInSubring (levelZeroFunctions Z) M) (ht : M.trace ∈ levelJFunctions Z) :
    (regularRepresentationMatrix Z M (basisBracketSeries Z)).trace = Z.Nx * M.trace := by
  classical
  have h1 : ∀ i, ∑ l, levelComponents Z (M l l * basisBracketSeries Z i) i = M.trace := fun i => by
    have := m1_D_uniq Z (fun k => ∑ l, levelComponents Z (M l l * basisBracketSeries Z i) k - if k = i then M.trace else 0)
      (fun k => (levelJFunctions Z).sub_mem ((levelJFunctions Z).sum_mem fun l _ =>
        (m1_C_spec Z ((levelZeroFunctions Z).mul_mem (hM l l) (m1_X_mem Z i))).1 k) (by split_ifs; exacts [ht, (levelJFunctions Z).zero_mem]))
      (by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [← fun l => (m1_C_spec Z ((levelZeroFunctions Z).mul_mem (hM l l) (m1_X_mem Z i))).2]
        simp [Matrix.trace, Finset.mul_sum, mul_comm]) i
    simpa [sub_eq_zero] using this
  rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp [regularRepresentationMatrix, h1]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
