import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros

def locMap {R : Type} [CommRing R] {𝔓 𝔭 : Ideal R} [𝔓.IsPrime] [𝔭.IsPrime] (le : 𝔓 ≤ 𝔭) :
    Localization.AtPrime 𝔭 →+* Localization.AtPrime 𝔓 :=
  IsLocalization.map (Localization.AtPrime 𝔓) (RingHom.id R) (show 𝔭.primeCompl ≤ 𝔓.primeCompl.comap (RingHom.id R) from
    fun x (hx : x ∉ 𝔭) => (fun h' => hx (le h') : x ∉ 𝔓))

theorem dvd_of_dvd_atPrime {R : Type} [CommRing R] [IsDomain R] {𝔓 𝔭 : Ideal R} [𝔓.IsPrime] [𝔭.IsPrime] (le : 𝔓 ≤ 𝔭) {h m : ℕ}
    (a : Matrix (Fin h) (Fin m) (Localization.AtPrime 𝔭)) (b : Matrix (Fin m) (Fin h) (Localization.AtPrime 𝔭)) (hba : b * a = 1)
    (M : Matrix (Fin h) (Fin h) (Localization.AtPrime 𝔭)) {L : R} (hL : Prime L) (L𝔓 : L ∈ 𝔓)
    (u : Fin m → Localization.AtPrime 𝔭) (hu : ∀ i, IsUnit (u i))
    (tri : ∀ i, ∀ i' ≤ i, (b * M * a) i i' = if i' = i then u i * algebraMap R _ L else 0)
    (hd : (a * b).map (locMap le) * M.map (locMap le) * (a * b).map (locMap le) ∣ (a * b).map (locMap le) * M.map (locMap le)) :
    a * b * M * (a * b) ∣ a * b * M := by
  have key : ∀ (y : Localization.AtPrime 𝔭) (w : Localization.AtPrime 𝔓),
      locMap le y = algebraMap R _ (L ^ m) * w → ∃ z, y = algebraMap R _ (L ^ m) * z := by
    intro y w hy
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj 𝔭.primeCompl y
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj 𝔓.primeCompl w
    simp only at hrs hpq
    have hmap : ∀ x : R, locMap le (algebraMap R _ x) = algebraMap R _ x := by
      intro x
      unfold locMap
      rw [IsLocalization.map_eq, RingHom.id_apply]
    have e : r * q = L ^ m * (p * s) := by
      apply IsLocalization.injective (Localization.AtPrime 𝔓) 𝔓.primeCompl_le_nonZeroDivisors
      rw [map_mul, map_mul, map_mul, ← hpq, ← hmap r, ← hrs, map_mul, hmap, hy]
      ring
    have hq : ¬ L ∣ (q : R) := fun hd' => q.2 (𝔓.mem_of_dvd hd' L𝔓)
    obtain ⟨r', hr'⟩ : L ^ m ∣ r := hL.pow_dvd_of_dvd_mul_right m hq ⟨p * s, e⟩
    refine ⟨IsLocalization.mk' _ r' s, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq.mpr hrs, IsLocalization.mul_mk'_eq_mk'_of_mul, ← hr']
  obtain ⟨X, hX⟩ := hd
  set D := b * M * a with hD
  have hba' : b.map (locMap le) * a.map (locMap le) = 1 := by
    rw [← Matrix.map_mul, hba, Matrix.map_one _ (map_zero _) (map_one _)]
  have hC : (b * M).map (locMap le) = D.map (locMap le) * (b.map (locMap le) * X) := by
    have h2 := congrArg (fun Y => b.map (locMap le) * Y) hX
    simp only [Matrix.map_mul, ← Matrix.mul_assoc, hba', Matrix.one_mul] at h2
    simpa only [hD, Matrix.map_mul, ← Matrix.mul_assoc] using h2
  have hdet : D.det = algebraMap R _ (L ^ m) * ∏ i, u i := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => ?_)]
    · rw [Finset.prod_congr rfl (fun i _ => (tri i i le_rfl).trans (if_pos rfl)),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow, mul_comm]
    · exact (tri i j (le_of_lt hij)).trans (if_neg (ne_of_lt hij))
  have hadj : (D.adjugate * (b * M)).map (locMap le)
      = locMap le D.det • (b.map (locMap le) * X) := by
    rw [Matrix.map_mul, hC, ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.adjugate_mul]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, apply_ite (locMap le)]
  have hz : ∀ i j, ∃ z, (D.adjugate * (b * M)) i j = algebraMap R _ (L ^ m) * z := by
    intro i j
    refine key _ (locMap le (∏ i, u i) * (b.map (locMap le) * X) i j) ?_
    have h2 := congrFun (congrFun hadj i) j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hdet, map_mul] at h2
    rw [h2, mul_assoc]
    congr 1
    unfold locMap
    rw [IsLocalization.map_eq, RingHom.id_apply]
  choose z hz using hz
  have hU : IsUnit (∏ i, u i) := IsUnit.prod_iff.mpr fun i _ => hu i
  obtain ⟨v, hv⟩ := hU
  have hL0 : algebraMap R (Localization.AtPrime 𝔭) (L ^ m) ≠ 0 := fun h0 =>
    pow_ne_zero m hL.ne_zero
      ((map_eq_zero_iff _ (IsLocalization.injective (Localization.AtPrime 𝔭) 𝔭.primeCompl_le_nonZeroDivisors)).mp h0)
  have hDZ : D * Matrix.of z = (∏ i, u i) • (b * M) := by
    have h2 : D.adjugate * (b * M) = algebraMap R (Localization.AtPrime 𝔭) (L ^ m) • Matrix.of z := by
      ext i j
      simp [hz i j]
    have h3 := congrArg (fun Y => D * Y) h2
    simp only [← Matrix.mul_assoc D, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hdet, mul_smul] at h3
    ext i j
    have h4 := congrFun (congrFun h3 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at h4 ⊢
    exact (mul_left_cancel₀ hL0 h4).symm
  refine ⟨a * ((↑v⁻¹ : Localization.AtPrime 𝔭) • Matrix.of z), ?_⟩
  have h5 : D * ((↑v⁻¹ : Localization.AtPrime 𝔭) • Matrix.of z) = b * M := by
    rw [Matrix.mul_smul, hDZ, ← hv, smul_smul, Units.inv_mul, one_smul]
  have h6 : a * b * M * (a * b) * (a * ((↑v⁻¹ : Localization.AtPrime 𝔭) • Matrix.of z))
      = a * (D * (b * a * ((↑v⁻¹ : Localization.AtPrime 𝔭) • Matrix.of z))) := by
    simp only [hD, Matrix.mul_assoc]
  rw [h6, hba, Matrix.one_mul, h5, Matrix.mul_assoc]

end ArtinAllFieldsProofs.NoPoleAtZeros
