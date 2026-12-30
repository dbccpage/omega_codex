import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.InvertingUniformizer

theorem alg_id {R : Type} [CommRing R] (M u v S X : R) (hu : u * v = 1) (hs : S = v) (hsp : M * S = X) :
    M = u * X := by
  rw [← hsp, hs]; linear_combination (-M) * hu

theorem exists_ring_inverting_uniformizer {K L A P : Type} [Field K] [NormedField L] [CommRing A] [CommRing P] (OK : Subring K) (π : OK)
    [IsLocalization.Away π K] (a0 : OK →+* A) (ι : K →+* L) (pr : A →+* P) (te : P →* A) (θ : A →+* L)
    (hπ : ι (π : K) ≠ 0) (hmem : ∀ c : K, ‖ι c‖ ≤ 1 → c ∈ OK)
    (cst : ∀ c, θ (a0 c) = ι c) (str : ∀ b, pr (te b) = b)
    (nrm : ∀ a, ‖θ a‖ ≤ 1) (ker : ∀ a, pr a = 0 ↔ ∃ b, a = a0 π * b) (nzd : ∀ a, a0 π * a = 0 → a = 0)
    (sep : ∀ y, (∀ n, ∃ b, y = a0 π ^ n * b) → y = 0)
    (cpl : ∀ a : ℕ → A, ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, a0 π ^ n * a n + a0 π ^ N * b)
    (lft : ∀ g : P →+* P, (∀ c, g (pr (a0 c)) = pr (a0 c)) →
      ∃ G : A →+* A, (∀ c, G (a0 c) = a0 c) ∧ ∀ a, pr (G a) = g (pr a)) :
    ∃ (R : Type) (_ : CommRing R) (al : K →+* R) (A' : Subring R) (pr' : A' →+* P) (te' : P →* A') (θ' : R →+* L),
      ((∀ y, ∃ a ∈ A', ∃ c, y = al c * a) ∧ ∀ y, (∀ n, ∃ b ∈ A', y = al (π : K) ^ n * b) → y = 0) ∧
      (∀ c : K, θ' (al c) = ι c ∧ (‖ι c‖ ≤ 1 → al c ∈ A')) ∧
      ((∀ b, pr' (te' b) = b ∧ θ' (te' b) = θ (te b)) ∧ (∀ a : A', ‖θ' a‖ ≤ 1 ∧ (pr' a = 0 ↔ ∃ b ∈ A', a.1 = al (π : K) * b)) ∧
        ∀ a : ℕ → A', ∃ s : R, ∀ N, ∃ b ∈ A', s = ∑ n ∈ Finset.range N, al (π : K) ^ n * a n + al (π : K) ^ N * b) ∧
      ∀ g : P →+* P, (∀ (c : K) h, g (pr' ⟨al c, h⟩) = pr' ⟨al c, h⟩) → ∃ G : R →+* R, (∀ c, G (al c) = al c) ∧
        ∀ a : A', ∃ h : G a ∈ A', pr' ⟨_, h⟩ = g (pr' a) := by
  let R := Localization.Away (a0 π)
  let alg := algebraMap A R
  have hinj : Function.Injective alg := by
    apply IsLocalization.injective (M := Submonoid.powers (a0 π))
    apply Submonoid.powers_le.2
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun x hx => nzd x hx, fun x hx => nzd x (by rw [mul_comm]; exact hx)⟩
  let A' : Subring R := alg.range
  let e : A ≃+* A' := RingEquiv.ofBijective alg.rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), alg.rangeRestrict_surjective⟩
  have he : ∀ x, ((e x : A') : R) = alg x := fun x => rfl
  have hes : ∀ a : A', alg (e.symm a) = a := fun a => by rw [← he, e.apply_symm_apply]
  have hθu : ∀ y : Submonoid.powers (a0 π), IsUnit (θ y) := by
    rintro ⟨y, n, rfl⟩
    simp only [map_pow, cst]
    exact (IsUnit.mk0 _ hπ).pow n
  let θ' : R →+* L := IsLocalization.lift (M := Submonoid.powers (a0 π)) (g := θ) hθu
  have hθ' : ∀ x, θ' (alg x) = θ x := fun x => IsLocalization.lift_eq _ _
  have hau : ∀ y : Submonoid.powers π, IsUnit ((alg.comp a0) y) := by
    rintro ⟨y, n, rfl⟩
    simp only [RingHom.comp_apply, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (a0 π)).pow n
  let al : K →+* R := IsLocalization.lift (M := Submonoid.powers π) (g := alg.comp a0) hau
  have hal : ∀ c : OK, al (algebraMap OK K c) = alg (a0 c) := fun c => IsLocalization.lift_eq _ _
  have hϖ : al (π : K) = alg (a0 π) := hal π
  have hmA : ∀ x, alg x ∈ A' := fun x => ⟨x, rfl⟩
  have hπK : (π : K) ≠ 0 := fun h => hπ (by rw [h, map_zero])
  let pr' : A' →+* P := pr.comp e.symm.toRingHom
  let te' : P →* A' := e.toMonoidHom.comp te
  have hpr' : ∀ x, pr' (e x) = pr x := fun x => by simp [pr']
  refine ⟨R, inferInstance, al, A', pr', te', θ', ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (a0 π)) y
    obtain ⟨n, hn⟩ : ∃ n : ℕ, a0 π ^ n = (s : A) := s.2
    refine ⟨alg x, hmA x, ((π : K))⁻¹ ^ n, ?_⟩
    have hs : alg (s : A) = al ((π : K) ^ n) := by rw [← hn, map_pow, map_pow, hϖ]
    have hu : al ((π : K)⁻¹ ^ n) * al ((π : K) ^ n) = 1 := by
      rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hπK, one_pow, map_one]
    exact alg_id _ _ _ _ _ hu hs (IsLocalization.mk'_spec R x s)
  · intro y hy
    obtain ⟨b0, hb0, hy0⟩ := hy 0
    rw [pow_zero, one_mul] at hy0
    obtain ⟨y0, rfl⟩ := RingHom.mem_range.1 hb0
    subst hy0
    suffices y0 = 0 by rw [this, map_zero]
    apply sep
    intro n
    obtain ⟨b, hb, hyb⟩ := hy n
    obtain ⟨b1, rfl⟩ := RingHom.mem_range.1 hb
    refine ⟨b1, hinj ?_⟩
    rw [hyb, hϖ, map_mul, map_pow]
  · have e1 : θ'.comp al = ι := by
      apply IsLocalization.ringHom_ext (M := Submonoid.powers π) (S := K)
      ext c
      simp only [RingHom.comp_apply]
      rw [hal, hθ', cst]; rfl
    intro c
    refine ⟨congrArg (fun f => f c) e1, fun h => ?_⟩
    have : al c = alg (a0 ⟨c, hmem c h⟩) := by rw [← hal]; rfl
    rw [this]; exact hmA _
  · intro b
    refine ⟨?_, ?_⟩
    · show pr (e.symm (e (te b))) = b
      rw [e.symm_apply_apply]; exact str b
    · show θ' ((e (te b) : A') : R) = θ (te b)
      rw [he, hθ']
  · intro a
    refine ⟨?_, ?_⟩
    · rw [← hes a, hθ']; exact nrm _
    · show pr (e.symm a) = 0 ↔ _
      rw [ker]
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨alg b, hmA b, ?_⟩
        rw [← hes a, hb, map_mul, hϖ]
      · rintro ⟨b, hb, hab⟩
        obtain ⟨b1, rfl⟩ := RingHom.mem_range.1 hb
        refine ⟨b1, hinj ?_⟩
        rw [hes a, hab, hϖ, map_mul]
  · intro a
    obtain ⟨s0, hs0⟩ := cpl (fun n => e.symm (a n))
    refine ⟨alg s0, fun N => ?_⟩
    obtain ⟨b, hb⟩ := hs0 N
    refine ⟨alg b, hmA b, ?_⟩
    rw [hb, map_add, map_sum, map_mul, map_pow, hϖ]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, hes]
  · intro g hg
    have hg0 : ∀ c, g (pr (a0 c)) = pr (a0 c) := by
      intro c
      have h : al (algebraMap OK K c) ∈ A' := by rw [hal]; exact hmA _
      have := hg (algebraMap OK K c) h
      have hh : (⟨al (algebraMap OK K c), h⟩ : A') = e (a0 c) := Subtype.ext ((hal c).trans (he _).symm)
      rw [hh, hpr'] at this
      exact this
    obtain ⟨G0, hG0a, hG0p⟩ := lft g hg0
    have hGu : ∀ y : Submonoid.powers (a0 π), IsUnit ((alg.comp G0) y) := by
      rintro ⟨y, n, rfl⟩
      simp only [RingHom.comp_apply, map_pow, hG0a]
      exact (IsLocalization.Away.algebraMap_isUnit (a0 π)).pow n
    let G : R →+* R := IsLocalization.lift (M := Submonoid.powers (a0 π)) (g := alg.comp G0) hGu
    have hG : ∀ x, G (alg x) = alg (G0 x) := fun x => IsLocalization.lift_eq _ _
    refine ⟨G, ?_, ?_⟩
    · have : G.comp al = al := by
        apply IsLocalization.ringHom_ext (M := Submonoid.powers π) (S := K)
        ext c
        simp only [RingHom.comp_apply]
        rw [hal, hG, hG0a]
      intro c; exact congrArg (fun f => f c) this
    · intro a
      have hGa : G a = alg (G0 (e.symm a)) := by rw [← hes a, hG]
      refine ⟨by rw [hGa]; exact hmA _, ?_⟩
      have hh : (⟨G a, by rw [hGa]; exact hmA _⟩ : A') = e (G0 (e.symm a)) := Subtype.ext (hGa.trans (he _).symm)
      rw [hh, hpr']
      show pr (G0 (e.symm a)) = g (pr (e.symm a))
      rw [hG0p]
end PadicSections.G.InvertingUniformizer
