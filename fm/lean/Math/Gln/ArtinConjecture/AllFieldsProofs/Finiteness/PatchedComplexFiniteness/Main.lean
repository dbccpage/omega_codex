import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.OrdinaryStages
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockStages
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.KoszulStages
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.PatchedComplexPerfect
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

section
variable {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem rankAt_patched_complex (x : StageRingProduct R →+* A) (ae : FactorsThroughGerm x) (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (u k : ℕ) (r : ℤ → ℕ)
    (h : ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1)) (((u : R i.1) ^ k) • 𝟙 (Y i)) n (r n)) (n : ℤ) :
    ArtinAllFields.OperatorCalculus.RankAt (.id A) (((u : A) ^ k) • 𝟙 ((patchingFunctor x).obj Y)) n (r n) := by
  have := ae.map_rankAt (f := fun i => ((u : StageRingProduct R) ^ k) i • 𝟙 (Y i)) (h.mono fun i hi => by simpa using hi n)
  rwa [patF_map_scalar x ((u : StageRingProduct R) ^ k), map_pow, map_natCast] at this

end

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {u : ℕ} {V : Tower N D.K R} {𝒜 : ℕ → Set (Pos D.K)}

theorem stage_ord_pow (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) : ∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      ((((1 : ℕ) : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj (D.ordWild y) i))) n (r n) := by
  obtain ⟨r, hr⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_ord D ok h𝒜
  exact ⟨0, r, hr.mono fun i hi n => by simpa using hi n⟩

theorem betti_stage_join (hs : (∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n))) :
    ∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.sharp y).obj V i))) n (r n) := by
  obtain ⟨k, r, hr⟩ := hs
  obtain ⟨k', c, m, h'⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_sharp_of_charted D (y := y) (𝒜 := 𝒜) (V := V) (fun i => (u : R i.1)) k r hr
  exact ⟨k', _, h'⟩

variable {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x)
include ae

theorem betti_charted_join (hs : (∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n))) :
    ∃ r, Betti (u : A) ((D.cx S x 𝒜).obj ((D.charted y).obj V)) r := by
  obtain ⟨k, r, hr⟩ := hs
  exact ⟨r, fun n => ⟨k, rankAt_patched_complex x ae _ u k r hr n⟩⟩

theorem betti_join (hs : (∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n))) :
    ∃ r, Betti (u : A) ((D.cx S x 𝒜).obj ((D.sharp y).obj V)) r := by
  obtain ⟨k, r, hr⟩ := betti_stage_join D hs
  exact ⟨r, fun n => ⟨k, rankAt_patched_complex x ae _ u k r hr n⟩⟩

omit ae in
theorem stage_window (hu : ∃ e : ℕ, u = p ^ e) (hs : (∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n))) (hb : (∃ b k : ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n : ℤ, (b : ℤ) < |n| → ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((p : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n 0)) :
    ∃ (K : ℕ) (r : ℤ →₀ ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((p : R i.1) ^ K) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n) := by
  obtain ⟨e, rfl⟩ := hu
  obtain ⟨k, r, hr⟩ := hs
  obtain ⟨b, k₂, hb⟩ := hb
  refine ⟨e * k + k₂, Finsupp.onFinset (Finset.Icc (-(b : ℤ)) b) (fun n => if (b : ℤ) < |n| then 0 else r n)
    (fun n hn => ?_), (hr.and hb).mono fun i hi n => ?_⟩
  · split_ifs at hn with h
    · exact absurd rfl hn
    · exact Finset.mem_Icc.2 (abs_le.1 (not_lt.1 h))
  · rw [Finsupp.onFinset_apply]
    split_ifs with hn
    · have := (hi.2 n hn).smul ((p : R i.1) ^ (e * k))
      rwa [smul_smul, ← pow_add] at this
    · have := (hi.1 n).smul ((p : R i.1) ^ k₂)
      rwa [smul_smul, Nat.cast_pow, ← pow_mul, ← pow_add, add_comm] at this

theorem perf_unif_charted (hu : ∃ e : ℕ, u = p ^ e) (hs : (∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n))) (hb : (∃ b k : ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n : ℤ, (b : ℤ) < |n| → ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((p : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n 0)) :
    ∃ (k : ℕ) (r : ℤ →₀ ℕ), ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id A) ((p : A) ^ k • 𝟙 ((D.cx S x 𝒜).obj ((D.charted y).obj V))) n (r n) := by
  obtain ⟨K, r, hr⟩ := stage_window D hu hs hb
  exact ⟨K, r, fun n => rankAt_patched_complex x ae _ p K r hr n⟩

theorem perf_unif (hu : ∃ e : ℕ, u = p ^ e) (hs : (∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n))) (hb : (∃ b k : ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n : ℤ, (b : ℤ) < |n| → ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((p : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n 0)) :
    ∃ (k : ℕ) (r : ℤ →₀ ℕ), ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id A) ((p : A) ^ k • 𝟙 ((D.cx S x 𝒜).obj ((D.sharp y).obj V))) n (r n) := by
  obtain ⟨K, r, hr⟩ := stage_window D hu hs hb
  obtain ⟨k', c, m, h'⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_sharp_of_charted D (y := y) (𝒜 := 𝒜) (V := V) (fun i => (p : R i.1)) K r hr
  refine ⟨k', Finsupp.onFinset (r.support.biUnion fun j => Finset.Icc (j - m) (j + m))
    (fun n => c * ∑ j ∈ Finset.Icc (n - m) (n + m), r j) (fun n hn => ?_), fun n => ?_⟩
  · obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
    simp only [Finset.mem_Icc] at hj
    exact Finset.mem_biUnion.2 ⟨j, Finsupp.mem_support_iff.2 hne, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  · rw [Finsupp.onFinset_apply]
    exact rankAt_patched_complex x ae _ p k' _ h' n

theorem perf_charted_join (hu : ∃ e : ℕ, u = p ^ e) (hs : (∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n))) (hb : (∃ b k : ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n : ℤ, (b : ℤ) < |n| → ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((p : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n 0)) :
    Perf (p : A) ((D.cx S x 𝒜).obj ((D.charted y).obj V)) :=
  let ⟨k, r, h⟩ := perf_unif_charted D ae hu hs hb
  ⟨r, fun n => ⟨k, h n⟩⟩

theorem perf_join (hu : ∃ e : ℕ, u = p ^ e) (hs : (∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n))) (hb : (∃ b k : ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n : ℤ, (b : ℤ) < |n| → ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((p : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n 0)) :
    Perf (p : A) ((D.cx S x 𝒜).obj ((D.sharp y).obj V)) :=
  let ⟨k, r, h⟩ := perf_unif D ae hu hs hb
  ⟨r, fun n => ⟨k, h n⟩⟩

end ArtinAllFieldsProofs.PatchedComplexPerfect
