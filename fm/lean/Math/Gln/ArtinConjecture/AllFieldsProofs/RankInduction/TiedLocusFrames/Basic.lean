import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LinkedSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.TiedLocalLift
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}

theorem std_tied₀ {b k : ℕ} (h : b + 2 * D.b ≤ k) : (tied₀ D b k).Std (k + k + 1) b where
  wt _ _ _ := rfl
  tie v hv := ⟨hv, ⟨k, by ring⟩, fun h => h, Or.inl (by omega)⟩

theorem tan_span {P : Ideal (𝒰 O D.K n)} {d : 𝒰 O D.K n →ₗ[O] 𝒰 O D.K n ⧸ P}
    (hd : ∀ a b, d (a * b) = mkₐ O P a * d b + mkₐ O P b * d a) {s : Set (𝒰 O D.K n)} (hs : s ⊆ P)
    (hk : ∀ x ∈ s, d x = 0) : ∀ x ∈ Ideal.span s, d x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hk x hx
  | zero => exact map_zero d
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul a x hx ih =>
    rw [smul_eq_mul, hd, ih, mul_zero, zero_add, mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.span_le.2 hs) hx), zero_mul]

theorem tan_locus {𝔶 : Ideal (𝒰 O D.K n)} {𝔠 : Cond D.K} (U : IsUnobstructed₃ 𝔶 S) (h : 𝔠.At 𝔶)
    {d : 𝒰 O D.K n →ₗ[O] 𝒰 O D.K n ⧸ 𝔠.locus 𝔶 S} (hd : d ∈ Tan (mkₐ O (𝔠.locus 𝔶 S)) (𝔠.all O n S)) :
    d ∈ Tan (mkₐ O (𝔠.locus 𝔶 S)) (𝔠.locus 𝔶 S) := by
  have N := U.nice h
  haveI := N.prime
  have e := U.sat_eq h ⟨N.prime, le_rfl, N.le, N.avoids⟩
  refine ⟨hd.1, fun a ha => ?_⟩
  rw [← e] at ha
  refine tan_span hd.1 (fun x hx => ?_) (fun x hx => ?_) a ha
  · rw [← e]; exact Ideal.subset_span hx
  · obtain ⟨u, hu, hux⟩ := hx
    have h1 := hd.2 _ hux
    rw [hd.1] at h1
    have hx0 : mkₐ O (𝔠.locus 𝔶 S) x = 0 := by
      rw [mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← e]; exact Ideal.subset_span ⟨u, hu, hux⟩
    rw [hx0, zero_mul, add_zero] at h1
    have hu0 : mkₐ O (𝔠.locus 𝔶 S) u ≠ 0 := by
      rw [mkₐ_eq_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hu
    exact (mul_eq_zero.1 h1).resolve_left hu0

theorem tan_all {P : Ideal (𝒰 O D.K n)} {𝔠 : Cond D.K} (hP : 𝔠.all O n S ≤ P) {d : 𝒰 O D.K n →ₗ[O] 𝒰 O D.K n ⧸ P}
    (hd : d ∈ Tan (mkₐ O P) (sols O n S ∪ Set.range (toLoc O D.K n))) : d ∈ Tan (mkₐ O P) (𝔠.all O n S) := by
  refine ⟨hd.1, fun a ha => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
  rw [map_add, hd.2 y (Or.inl hy), zero_add]
  have hI : 𝔠.ideal O (uS O D.K n).toLoc = (𝔠.ideal O (uL O D.K n)).map (toLoc O D.K n) := by
    rw [Cond.map_ideal, map_toLoc]
  rw [hI] at hz
  refine tan_span hd.1 (fun x hx => ?_) (fun x hx => ?_) z hz
  · obtain ⟨r, hr, rfl⟩ := hx
    exact hP (Submodule.mem_sup_right (hI ▸ Ideal.mem_map_of_mem _ hr))
  · obtain ⟨r, -, rfl⟩ := hx
    exact hd.2 _ (Or.inr ⟨r, rfl⟩)

theorem mk_other {P : Ideal (𝒰 O D.K n)} (C : Cut n) (hw : (uS O D.K n).w ∈ P) (r) :
    mkₐ O P (C.other O D.K r) = mkₐ O P (subMap O D.K n C.c' C.k' r) := by
  obtain ⟨q, hq⟩ := C.other_sub r
  rw [← sub_eq_zero, ← map_sub, hq, map_mul, mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hw, zero_mul]

theorem tan_other {P : Ideal (𝒰 O D.K n)} (C : Cut n) {d : 𝒰 O D.K n →ₗ[O] 𝒰 O D.K n ⧸ P}
    (hd : d ∈ Tan (mkₐ O P) (P : Set (𝒰 O D.K n))) (hw : (uS O D.K n).w ∈ P) (r) :
    d (C.other O D.K r) = d (subMap O D.K n C.c' C.k' r) := by
  obtain ⟨q, hq⟩ := C.other_sub r
  have := congrArg d hq
  rw [map_sub, hd.1, hd.2 _ hw, mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hw, zero_mul, mul_zero, add_zero] at this
  exact sub_eq_zero.1 this

end ArtinAllFieldsProofs.TiedLocalLift
