import Gln.AbelianVarieties.EllipticCurves.TateBadReductionPoints

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [HenselianLocalRing R] {K : Type*} [Field K] [Algebra R K]
  (V : WeierstrassCurve R) [(V.baseChange K).IsElliptic]

theorem exists_red {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    (hR : v.Integers R) [(V.baseChange K).IsIntegral v.integer] {κ : Type*} [Field κ]
    (ρ : R →+* κ) (hρ : Function.Surjective ρ) [IsLocalHom ρ] {W : WeierstrassCurve κ}
    (hW : V.map ρ = W) :
    ∃ red : E₀ (V.baseChange K) v →+ W.toAffine.Point, Function.Surjective red ∧
      (∀ P, red P = 0 ↔ P.1 ∈ E₁ _ v) ∧ ∀ P x y, red P ≠ 0 →
        xc P.1 = algebraMap R K x → yc P.1 = algebraMap R K y →
          xc (red P) = ρ x ∧ yc (red P) = ρ y := by
  subst hW
  have inj := hR.hom_inj
  have unit {r : R} : IsUnit r ↔ ρ r ≠ 0 := (isUnit_map_iff ρ r).symm.trans isUnit_iff_ne_zero
  have hρ0 {r : R} : v (algebraMap R K r) < 1 ↔ ρ r = 0 := by
    rw [(hR.map_le_one r).lt_iff_ne, ne_eq, ← hR.isUnit_iff_valuation_eq_one, unit, not_not]
  have hv {a b : R} : v (algebraMap R K a - algebraMap R K b) < 1 ↔ ρ a = ρ b := by
    rw [← map_sub, hρ0, map_sub, sub_eq_zero]
  have mem {x : K} : x ∈ v.integer ↔ ∃ r, x = algebraMap R K r :=
    ⟨fun h => (hR.exists_of_le_one h).imp fun _ => Eq.symm, fun ⟨r, h⟩ => h ▸ hR.map_le_one r⟩
  have sing {P : (V.baseChange K).toAffine.Point} {x y} (hx : xc P = algebraMap R K x)
      (hy : yc P = algebraMap R K y) : ¬(v (veluGx P) < 1 ∧ v (veluGy P) < 1) ↔
        ρ V.a₁ * ρ y ≠ 3 * ρ x ^ 2 + 2 * ρ V.a₂ * ρ x + ρ V.a₄ ∨
          ρ y ≠ -ρ y - ρ V.a₁ * ρ x - ρ V.a₃ := by
    rw [show veluGx P = algebraMap R K (3 * x ^ 2 + 2 * V.a₂ * x + V.a₄ - V.a₁ * y) by
      simp [veluGx, hx, hy, map_ofNat], show veluGy P = algebraMap R K
        (-y - V.a₁ * x - V.a₃ - y) by simp [veluGy, hx, hy]; ring, hρ0, hρ0]
    simp only [not_and_or, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, sub_eq_zero]
    exact or_congr ne_comm ne_comm
  have ex (P : E₀ (V.baseChange K) v) : ∃ p : (V.map ρ).toAffine.Point, (p = 0 ↔ P.1 ∈ E₁ _ v) ∧
      (p ≠ 0 → ∃ x y, xc P.1 = algebraMap R K x ∧ yc P.1 = algebraMap R K y ∧
        xc p = ρ x ∧ yc p = ρ y) := by
    by_cases h : P.1 ∈ E₁ _ v
    · exact ⟨0, by simp [h]⟩
    obtain ⟨h0, hx⟩ := (not_mem_E₁ _).1 h
    obtain ⟨y, hy⟩ := mem.1 (yCoord_mem_integer _ hx)
    obtain ⟨x, hx⟩ := mem.1 hx
    refine ⟨.some (ρ x) (ρ y) ((Affine.nonsingular_iff ..).2 ⟨(Affine.equation_iff ..).2 ?_,
      (sing hx hy).1 (P.2 h)⟩), iff_of_false nofun h, fun _ => ⟨x, y, hx, hy, rfl, rfl⟩⟩
    have e := equation h0
    simp only [hx, hy, baseChange_a, ← map_mul, ← map_add, ← map_pow] at e
    simpa using congrArg ρ (inj e)
  choose r r0 hr using ex
  have cong (P Q) : r P = r Q ↔ P.1 - Q ∈ E₁ _ v := by
    by_cases hQ : r Q = 0
    · rw [hQ, r0, sub_eq_add_neg, add_mem_cancel_right (neg_mem ((r0 Q).1 hQ))]
    by_cases hP : r P = 0
    · rw [hP, eq_comm, r0, sub_eq_add_neg, add_mem_cancel_left ((r0 P).1 hP), neg_mem_iff]
    obtain ⟨x₁, y₁, hx₁, hy₁, ex₁, ey₁⟩ := hr P hP
    obtain ⟨x₂, y₂, hx₂, hy₂, ex₂, ey₂⟩ := hr Q hQ
    refine ⟨fun h => sub_mem_E₁ _ (mt (r0 P).2 hP) (mt (r0 Q).2 hQ) Q.2 ?_ ?_, fun h => ?_⟩
    · rw [hx₁, hx₂, hv, ← ex₁, ← ex₂, h]
    · rw [hy₁, hy₂, hv, ← ey₁, ← ey₂, h]
    obtain ⟨h0, hx⟩ := (not_mem_E₁ _).1 (mt (r0 Q).2 hQ)
    obtain ⟨-, h₁, h₂⟩ := add_cong _ h h0 hx
    rw [sub_add_cancel] at h₁ h₂
    rw [hx₁, hx₂, hv] at h₁
    rw [hy₁, hy₂, hv] at h₂
    exact pt_ext hP hQ (by rw [ex₁, ex₂, h₁]) (by rw [ey₁, ey₂, h₂])
  have spec (P x y) (h : r P ≠ 0) (hx : xc P.1 = algebraMap R K x) (hy : yc P.1 = algebraMap R K y) :
      xc (r P) = ρ x ∧ yc (r P) = ρ y := by
    obtain ⟨x', y', hx', hy', h⟩ := hr P h
    rwa [inj (hx.symm.trans hx'), inj (hy.symm.trans hy')]
  have neg (P) : r (-P) = -r P := by
    by_cases hP : r P = 0
    · rw [hP, neg_zero, r0]
      exact neg_mem ((r0 P).1 hP)
    have hP' : r (-P) ≠ 0 := fun h => hP ((r0 P).2 (neg_mem_iff.1 ((r0 _).1 h)))
    obtain ⟨x, y, hx, hy, ex, ey⟩ := hr P hP
    obtain ⟨h₁, h₂⟩ := spec (-P) x (-y - V.a₁ * x - V.a₃) hP' (by simpa) (by
      simp [yCoord_neg ((not_mem_E₁ _).1 (mt (r0 P).2 hP)).1, hx, hy])
    exact pt_ext hP' (neg_ne_zero.2 hP) (by simp [h₁, ex]) (by simp [h₂, yCoord_neg hP, ex, ey])
  refine ⟨.mk' r fun P Q => ?_, fun p => ?_, r0, spec⟩
  · by_cases hP : r P = 0
    · simpa [hP, cong] using (r0 P).1 hP
    by_cases hQ : r Q = 0
    · simpa [hQ, cong] using (r0 Q).1 hQ
    have h0 : r P + r Q = 0 ↔ r (-(P + Q)) = 0 := by
      rw [add_eq_zero_iff_eq_neg, ← neg, cong, neg, neg_eq_zero, r0]
      simp
    by_cases hS : r (-(P + Q)) = 0
    · rw [h0.2 hS, ← neg_eq_zero, ← neg, hS]
    obtain ⟨x₁, y₁, hx₁, hy₁, ex₁, ey₁⟩ := hr P hP
    obtain ⟨x₂, y₂, hx₂, hy₂, ex₂, ey₂⟩ := hr Q hQ
    obtain ⟨x₃, y₃, hx₃, hy₃, ex₃, ey₃⟩ := hr _ hS
    have ne {P} (h : r P ≠ 0) := ((not_mem_E₁ _).1 (mt (r0 P).2 h)).1
    obtain ⟨l, n, h₁, h₂, h₃, h₄, h₅⟩ := chord (ne hP) (ne hQ) (ne hS) (by simp)
    simp only [hx₁, hx₂, hx₃, hy₁, hy₂, hy₃, baseChange_a] at h₁ h₂ h₃ h₄ h₅
    obtain ⟨l, rfl⟩ := mem.1 (mem_of_sq v (z := l) (mem.2 ⟨-V.a₁, rfl⟩)
      (mem.2 ⟨x₁ + x₂ + x₃ + V.a₂, rfl⟩) (by simp only [map_add, map_neg]; linear_combination -h₄))
    obtain ⟨n, rfl⟩ : ∃ m, n = algebraMap R K m := ⟨y₁ - l * x₁, by simp [h₁]⟩
    rw [← neg_inj, ← neg]
    refine add_eq_zero_of_chord hP hQ hS (mt h0.1 hS) (l := ρ l) (n := ρ n) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [ex₁, ex₂, ex₃, ey₁, ey₂, ey₃, map_a₁, map_a₂, map_a₃, map_a₄, ← map_ofNat ρ 2,
        ← map_mul, ← map_add, ← map_pow, ← map_sub] <;>
      refine congrArg ρ (inj ?_) <;> simpa [map_ofNat]
  · rcases p with _ | ⟨x, y, h⟩
    · exact ⟨0, (r0 0).2 (zero_mem _)⟩
    obtain ⟨x, rfl⟩ := hρ x
    obtain ⟨y, rfl⟩ := hρ y
    obtain ⟨he, hs⟩ := (Affine.nonsingular_iff ..).1 h
    rw [Affine.equation_iff] at he
    obtain ⟨x', y', hx, hy, e⟩ : ∃ x' y', ρ x' = ρ x ∧ ρ y' = ρ y ∧ y' ^ 2 + V.a₁ * x' * y' +
        V.a₃ * y' = x' ^ 3 + V.a₂ * x' ^ 2 + V.a₄ * x' + V.a₆ := by
      simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at he hs
      rcases hs with hs | hs
      · obtain ⟨z, hz, hz'⟩ := HenselianLocalRing.is_henselian (X ^ 3 + C V.a₂ * X ^ 2 +
          C (V.a₄ - V.a₁ * y) * X + C (V.a₆ - y ^ 2 - V.a₃ * y)) (by monicity!) x
          (by simp [unit]; linear_combination -he)
          (unit.2 fun h => hs (by simp [-map_pow, -map_add, -map_sub] at h; simp [map_ofNat] at h; linear_combination -h))
        exact ⟨z, y, by simpa [unit, sub_eq_zero] using hz', rfl, by
          simp at hz; linear_combination -hz⟩
      · obtain ⟨z, hz, hz'⟩ := HenselianLocalRing.is_henselian (X ^ 2 + C (V.a₁ * x + V.a₃) * X -
          C (x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆)) (by monicity!) y
          (by simp [unit]; linear_combination he)
          (unit.2 fun h => hs (by simp [-map_pow, -map_add, -map_sub] at h; simp at h; linear_combination h))
        exact ⟨x, z, rfl, by simpa [unit, sub_eq_zero] using hz', by
          simp at hz; linear_combination hz⟩
    let P : (V.baseChange K).toAffine.Point := .some (algebraMap R K x') (algebraMap R K y')
      (Affine.equation_iff_nonsingular.1 ((Affine.equation_iff ..).2 (by
        simpa using congrArg (algebraMap R K) e)))
    have hP : P ∈ E₀ _ v := fun _ => (sing rfl rfl).2 (hx ▸ hy ▸ hs)
    have h0 : r ⟨P, hP⟩ ≠ 0 := mt (r0 _).1 ((not_mem_E₁ _).2 ⟨nofun, mem.2 ⟨_, rfl⟩⟩)
    obtain ⟨h₁, h₂⟩ := spec _ _ _ h0 rfl rfl
    exact ⟨⟨P, hP⟩, pt_ext h0 nofun (h₁.trans hx) (h₂.trans hy)⟩

lemma integers_val {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] : (val R K).Integers R :=
  ⟨IsFractionRing.injective R K, fun r => mem_val.2 ⟨r, rfl⟩,
    fun _ h => (mem_val.1 h).imp fun _ => Eq.symm⟩

end Map
