import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularOffDiagonal.InductionStep
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open PowerSeries IsLocalRing
namespace ArtinAllFieldsProofs.TriangularFamilyFilling
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O]
variable {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}

namespace Data
variable {P : Data O G n}

theorem step (ok : P.Ok) {m : ℕ} {H : G → SquareMatrixSucc n (PowerSeries O)} (L : P.Lvl m H) : ∃ H', P.Lvl (m + 1) H' := by
  classical
  have hB : ∀ i k, ∃ B : G → PowerSeries O, dst i k = m + 1 → OrientedLe P.b i k →
      ArtinSoluble.IsCont (PowerSeries O) B ∧ (∀ g, B g ∈ maximalIdeal (PowerSeries O)) ∧
      (∀ g h, B (g * h) = P.d i g * B h + B g * P.d k h + mid (scale P.κ (H g)) (scale P.κ (H h)) i k) ∧
      ∀ t g, P.e t (B g) = P.e t (P.κ ^ (m + 1)) ^ (m + 1) * P.r t g i k := by
    intro i k
    by_cases h : dst i k = m + 1 ∧ OrientedLe P.b i k
    · obtain ⟨B, hB⟩ := entry ok L h.1 h.2
      exact ⟨B, fun _ _ => hB⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B hB using hB
  obtain ⟨H1, hH1⟩ : ∃ H1 : G → SquareMatrixSucc n (PowerSeries O), ∀ g, H1 g = scale P.κ (H g) := ⟨_, fun _ => rfl⟩
  have t1 : ∀ g, IsTriangularOriented P.b (H1 g) := fun g => by rw [hH1]; exact (L.tri g).scale _
  have d1 : ∀ g i, H1 g i i = P.d i g := by
    intro g i; rw [hH1, scale_apply, indexDist_self, pow_zero, one_mul, L.diag]
  have m1 : ∀ g h i k, dst i k ≤ m → H1 (g * h) i k = (H1 g * H1 h) i k := by
    intro g h i k hd
    rw [hH1, hH1, hH1, scale_mul (L.tri g) (L.tri h), scale_apply, scale_apply, L.mul g h i k hd]
  have e1 : ∀ t g i k, dst i k ≤ m → P.e t (H1 g i k) = P.e t (P.κ ^ (m + 1)) ^ dst i k * P.r t g i k := by
    intro t g i k hd
    rw [hH1, scale_apply, map_mul, L.ends t g i k hd]; simp only [map_pow]; ring
  obtain ⟨H', hH'⟩ : ∃ H' : G → SquareMatrixSucc n (PowerSeries O), ∀ g i k,
      H' g i k = if dst i k = m + 1 ∧ OrientedLe P.b i k then B i k g else H1 g i k := ⟨fun g => Matrix.of fun i k =>
        if dst i k = m + 1 ∧ OrientedLe P.b i k then B i k g else H1 g i k, fun _ _ _ => rfl⟩
  have hnew : ∀ g i k, dst i k = m + 1 → OrientedLe P.b i k → H' g i k = B i k g := by
    intro g i k h1 h2; rw [hH', if_pos ⟨h1, h2⟩]
  have hold : ∀ g i k, ¬ (dst i k = m + 1 ∧ OrientedLe P.b i k) → H' g i k = H1 g i k := by
    intro g i k h; rw [hH', if_neg h]
  have t' : ∀ g, IsTriangularOriented P.b (H' g) := by
    intro g i k hik
    rw [hold g i k (fun h => hik h.2)]; exact t1 g i k hik
  have agree : ∀ g j l, dst j l ≤ m → H' g j l = H1 g j l := fun g j l h => hold g j l (fun h' => by omega)
  refine ⟨H', ⟨t', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro g i k h
    rw [hold g i k (fun h' => by omega), hH1, scale_apply, L.far g i k (by omega), mul_zero]
  · intro g i
    rw [agree g i i (by simp), d1]
  · intro g h i k hd
    by_cases hm : dst i k ≤ m
    · rw [agree _ i k hm, m1 g h i k hm]
      exact mul_congr_entry (t1 g) (t1 h) (t' g) (t' h) hm (fun j l hjl => (agree g j l hjl).symm)
        (fun j l hjl => (agree h j l hjl).symm)
    · have hd' : dst i k = m + 1 := by omega
      by_cases hle : OrientedLe P.b i k
      · have hik : i ≠ k := ne_of_indexDist_pos (by omega)
        rw [hnew (g * h) i k hd' hle, (hB i k hd' hle).2.2.1 g h, mul_apply_split _ _ hik, hnew g i k hd' hle,
          hnew h i k hd' hle, agree g i i (by simp), agree h k k (by simp), d1, d1, ← hH1 g, ← hH1 h,
          mid_congr (t1 g) (t1 h) (t' g) (t' h) (fun j l hjl => (agree g j l (by omega)).symm)
            (fun j l hjl => (agree h j l (by omega)).symm)]
      · rw [t' _ i k hle, (IsTriangularOriented.mul (t' g) (t' h)) i k hle]
  · intro i k
    by_cases h : dst i k = m + 1 ∧ OrientedLe P.b i k
    · have : (fun g => H' g i k) = B i k := funext fun g => hnew g i k h.1 h.2
      rw [this]; exact (hB i k h.1 h.2).1
    · have : (fun g => H' g i k) = fun g => P.κ ^ dst i k * H g i k := funext fun g => by
        rw [hold g i k h, hH1, scale_apply]
      rw [this]; exact isCont_const_mul _ (L.cont i k)
  · intro g i k hik
    by_cases h : dst i k = m + 1 ∧ OrientedLe P.b i k
    · rw [hnew g i k h.1 h.2]; exact (hB i k h.1 h.2).2.1 g
    · rw [hold g i k h, hH1, scale_apply]; exact Ideal.mul_mem_left _ _ (L.res g i k hik)
  · intro t g i k hd
    by_cases h : dst i k = m + 1 ∧ OrientedLe P.b i k
    · rw [hnew g i k h.1 h.2, (hB i k h.1 h.2).2.2.2 t g, h.1]
    · rw [hold g i k h]
      by_cases hm : dst i k ≤ m
      · exact e1 t g i k hm
      · have hle : ¬ OrientedLe P.b i k := fun hl => h ⟨by omega, hl⟩
        rw [t1 g i k hle, ok.rep_isTriangular t g i k hle, map_zero, mul_zero]

theorem exists_lvl (ok : P.Ok) : ∀ m, ∃ H, P.Lvl m H
  | 0 => ⟨_, lvl_zero ok⟩
  | m + 1 => by obtain ⟨_, L⟩ := exists_lvl ok m; exact step ok L

theorem famFill (ok : P.Ok) : ∃ H : G → SquareMatrixSucc n (PowerSeries O), (∀ g h, H (g * h) = H g * H h) ∧
    (∀ g, IsTriangularOriented P.b (H g)) ∧ (∀ g i, H g i i = P.d i g) ∧ (∀ i k, ArtinSoluble.IsCont (PowerSeries O) (fun g => H g i k)) ∧
    (∀ g i k, i ≠ k → H g i k ∈ maximalIdeal (PowerSeries O)) ∧
    ∀ t g i k, P.e t (H g i k) = P.e t (P.κ ^ n) ^ dst i k * P.r t g i k := by
  obtain ⟨H, L⟩ := exists_lvl ok n
  exact ⟨H, fun g h => Matrix.ext fun i k => L.mul g h i k (indexDist_le i k), L.tri, L.diag, L.cont, L.res,
    fun t g i k => L.ends t g i k (indexDist_le i k)⟩

end Data
end ArtinAllFieldsProofs.TriangularFamilyFilling
