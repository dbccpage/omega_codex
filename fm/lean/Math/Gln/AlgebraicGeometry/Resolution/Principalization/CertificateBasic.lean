import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Hironaka

theorem princCert_inversion {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : PrincCert W p I m Mem Z) :
    ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ coSupport N μ) ∧ OrderCert W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          PrincCert (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) := by
  cases h with
  | memory h => exact Or.inl h
  | large hm => exact Or.inr (Or.inl hm)
  | toOrder M N μ hI hM hmu hZ hcert =>
      exact Or.inr (Or.inr (Or.inl ⟨M, N, μ, hI, hM, hmu, hZ, hcert⟩))
  | localize U hU hcert => exact Or.inr (Or.inr (Or.inr ⟨U, hU, hcert⟩))

theorem princCert_of_cases {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ coSupport N μ) ∧ OrderCert W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          PrincCert (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :
    PrincCert W p I m Mem Z := by
  rcases h with h | h | ⟨M, N, μ, hI, hM, hmu, hZ, hcert⟩ | ⟨U, hU, hcert⟩
  · exact PrincCert.memory h
  · exact PrincCert.large h
  · exact PrincCert.toOrder M N μ hI hM hmu hZ hcert
  · exact PrincCert.localize U hU hcert

theorem princCert_iff {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} :
    PrincCert W p I m Mem Z ↔
      (((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
        (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
          ((Z.support : Set ↥W) ⊆ coSupport N μ) ∧ OrderCert W p N μ Mem Z) ∨
        (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
          (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
          ∀ (z : ↥W) (hz : z ∈ Z.support),
            PrincCert (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
              ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :=
  ⟨princCert_inversion, princCert_of_cases⟩

theorem princCert_of_empty_support_factor {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ)
    (hI : I = M * N) (hM : (M.support : Set ↥W) = ∅) (hmu : m ≤ μ)
    (hZ : (Z.support : Set ↥W) ⊆ coSupport N μ)
    (hcert : OrderCert W p N μ Mem Z) :
    PrincCert W p I m Mem Z := by
  refine PrincCert.toOrder M N μ hI ?_ hmu hZ hcert
  rw [hM]
  exact Set.empty_subset Mem

private theorem princCert_forall_mono_memory {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : PrincCert W p I m Mem Z) :
    ∀ Mem' : Set ↥W, Mem ⊆ Mem' → PrincCert W p I m Mem' Z := by
  refine PrincCert.rec
    (motive_1 := fun W p I m Mem Z _ =>
      ∀ Mem' : Set ↥W, Mem ⊆ Mem' → PrincCert W p I m Mem' Z)
    (motive_2 := fun W p N μ Mem Z _ =>
      ∀ Mem' : Set ↥W, Mem ⊆ Mem' → OrderCert W p N μ Mem' Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hmem Mem' hsub
    exact PrincCert.memory (Set.Subset.trans hmem hsub)
  · intro W p I m Mem Z hm Mem' _
    exact PrincCert.large hm
  · intro W p I m Mem Z M N μ hI hM hmu hZ _ ih Mem' hsub
    exact PrincCert.toOrder M N μ hI (Set.Subset.trans hM hsub) hmu hZ (ih Mem' hsub)
  · intro W p I m Mem Z U hU _ ih Mem' hsub
    refine PrincCert.localize U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' Mem') (Set.preimage_mono hsub)
  · intro W p N μ Mem Z hmem Mem' hsub
    exact OrderCert.memory (Set.Subset.trans hmem hsub)
  · intro W p N μ Mem Z hmu Mem' _
    exact OrderCert.large hmu
  · intro W p N μ Mem Z U hU _ ih Mem' hsub
    refine OrderCert.localize U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' Mem') (Set.preimage_mono hsub)
  · intro W p N μ Mem Z U hU H hH hNH hZH J hJnone hJcomp hLocalJacquetLanglandsExistence _ ih Mem' hsub
    refine OrderCert.descend U hU H hH hNH hZH J hJnone hJcomp ?_ ?_
    · intro z hz Jz hJz x hx
      exact hLocalJacquetLanglandsExistence z hz Jz hJz x fun hmem => hx (hsub hmem)
    · intro z hz Jz hJz
      exact ih z hz Jz hJz (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem')
        (Set.preimage_mono hsub)

theorem princCert_mono_memory {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem Mem' : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ Mem')
    (h : PrincCert W p I m Mem Z) :
    PrincCert W p I m Mem' Z := by
  exact princCert_forall_mono_memory h Mem' hsub

private theorem orderCert_forall_mono_memory {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : OrderCert W p N μ Mem Z) :
    ∀ Mem' : Set ↥W, Mem ⊆ Mem' → OrderCert W p N μ Mem' Z := by
  refine @OrderCert.rec k ‹Field k›
    (fun W p I m Mem Z _ => ∀ Mem' : Set ↥W, Mem ⊆ Mem' → PrincCert W p I m Mem' Z)
    (fun W p N μ Mem Z _ => ∀ Mem' : Set ↥W, Mem ⊆ Mem' → OrderCert W p N μ Mem' Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W p N μ Mem Z h
  · intro W p I m Mem Z hmem Mem' hs
    exact PrincCert.memory (Set.Subset.trans hmem hs)
  · intro W p I m Mem Z hm Mem' _
    exact PrincCert.large hm
  · intro W p I m Mem Z M N μ hI hM hmu hZ _ ih Mem' hs
    exact PrincCert.toOrder M N μ hI (Set.Subset.trans hM hs) hmu hZ (ih Mem' hs)
  · intro W p I m Mem Z U hU _ ih Mem' hs
    exact PrincCert.localize U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' Mem') (Set.preimage_mono hs)
  · intro W p N μ Mem Z hmem Mem' hs
    exact OrderCert.memory (Set.Subset.trans hmem hs)
  · intro W p N μ Mem Z hmu Mem' _
    exact OrderCert.large hmu
  · intro W p N μ Mem Z U hU _ ih Mem' hs
    exact OrderCert.localize U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' Mem') (Set.preimage_mono hs)
  · intro W p N μ Mem Z U hU H hH hNH hZH J hJnone hJcomp hLocalJacquetLanglandsExistence _ ih Mem' hs
    refine OrderCert.descend U hU H hH hNH hZH J hJnone hJcomp ?_ ?_
    · intro z hz Jz hJ x hx
      exact hLocalJacquetLanglandsExistence z hz Jz hJ x fun hm => hx (hs hm)
    · intro z hz Jz hJ
      exact ih z hz Jz hJ (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem')
        (Set.preimage_mono hs)

theorem orderCert_mono_memory {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem Mem' : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ Mem')
    (h : OrderCert W p N μ Mem Z) :
    OrderCert W p N μ Mem' Z := by
  exact orderCert_forall_mono_memory h Mem' hsub

end Hironaka
