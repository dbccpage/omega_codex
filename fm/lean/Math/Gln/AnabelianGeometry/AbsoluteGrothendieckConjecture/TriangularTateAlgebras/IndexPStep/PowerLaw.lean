import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.PrincipalUnitNorms

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : ℕ}

theorem st_psLaw {p : ℕ} {Z : Fin g → MvPowerSeries (Fin g) K}
    {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K} (hZ : Coord Z) (hL : Law Z F)
    (hF : ∀ i, constantCoeff (F i) = 0) {E ps : MvPowerSeries (Fin g) K}
    (hEa : addV E = inL E * inR E) (hp : E ^ p = subst Z ps) :
    subst F ps = inL ps * inR ps := by
  have hsb : HasSubst (both Z) := st_hs (both_const hZ.1)
  apply hZ.both_inj
  rw [← addV_subst hZ.1 hF hL ps, ← hp, addV_pow, hEa, mul_pow, ← inL_pow₂, ← st_inR_pow, hp,
    inL_subst hZ.1, inR_subst hZ.1, subst_mul hsb]

theorem st_Bid {p : ℕ} {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K}
    (hF : ∀ i, constantCoeff (F i) = 0) {ps q q' f : MvPowerSeries (Fin g) K} {β : K}
    (hps : ps = q ^ p * (1 + C (β ^ p) * f)) (hqq : q * q' = 1)
    (hlaw : subst F ps = inL ps * inR ps) :
    (inL q * inR q * subst F q') ^ p * ((1 + C (β ^ p) * inL f) * (1 + C (β ^ p) * inR f)) =
      1 + C (β ^ p) * subst F f := by
  have hs : HasSubst F := st_hs hF
  have eL : inL ps = inL q ^ p * (1 + C (β ^ p) * inL f) := by
    rw [hps, inL_mul₂, inL_pow₂, inL_add₂, inL_one₂, inL_mul₂, inL_C]
  have eR : inR ps = inR q ^ p * (1 + C (β ^ p) * inR f) := by
    rw [hps, st_inR_mul, st_inR_pow, st_inR_add, st_inR_one, st_inR_mul, st_inR_C]
  have eF : subst F ps = subst F q ^ p * (1 + C (β ^ p) * subst F f) := by
    rw [hps, subst_mul hs, subst_pow hs, subst_add hs, st_subst_one hs, subst_C_mul hs]
  have qq : subst F q * subst F q' = 1 := by rw [← subst_mul hs, hqq, st_subst_one hs]
  calc (inL q * inR q * subst F q') ^ p * ((1 + C (β ^ p) * inL f) * (1 + C (β ^ p) * inR f))
      = (inL q ^ p * (1 + C (β ^ p) * inL f)) * (inR q ^ p * (1 + C (β ^ p) * inR f)) *
          subst F q' ^ p := by ring
    _ = subst F ps * subst F q' ^ p := by rw [← eL, ← eR, hlaw]
    _ = (subst F q * subst F q') ^ p * (1 + C (β ^ p) * subst F f) := by rw [eF]; ring
    _ = 1 + C (β ^ p) * subst F f := by rw [qq, one_pow, one_mul]

theorem exists_gaussNorm_additive_defect_sub_lt_one {p : ℕ} [Fact p.Prime] [CharZero K] (hB : ScaledPthPowerStep p)
    {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K} (hT : Tri F) {ps q q' f : MvPowerSeries (Fin g) K}
    {β : K} (hβp : ‖(p : K)‖ ≤ ‖β‖ ^ (p - 1)) (hβ : ‖β‖ < 1) (hq : IsInUnitTateAlgebra q) (hq1 : gn (q - 1) < 1)
    (hq' : IsInUnitTateAlgebra q') (hq1' : gn (q' - 1) < 1) (hf : IsInUnitTateAlgebra f) (hf1 : gn f ≤ 1)
    (hps : ps = q ^ p * (1 + C (β ^ p) * f)) (hqq : q * q' = 1)
    (hlaw : subst F ps = inL ps * inR ps) :
    ∃ η : MvPowerSeries (Fin g ⊕ Fin g) K, IsInUnitTateAlgebra η ∧ gn η ≤ 1 ∧
      inL q * inR q * subst F q' - 1 = C β * η ∧
      gn (subst F f - inL f - inR f - (η ^ p + C ((p : K) / β ^ (p - 1)) * η)) < 1 := by
  have h0 : ∀ i, constantCoeff (F i) = 0 := fun i => (hT i).2.2.1
  have hr : ∀ i, IsInUnitTateAlgebra (F i) := fun i => (hT i).1
  have hi : ∀ i, HasIntegralCoeffs₃ (F i) := fun i => (hT i).2.1
  obtain ⟨rL, gL⟩ := isInUnitTateAlgebra_inL_and_gaussNorm_sub_one_lt hq hq1
  obtain ⟨rR, gR⟩ := st_inR_unit hq hq1
  obtain ⟨rF, gF⟩ := st_subst_unit h0 hr hi hq' hq1'
  have hLR := gaussNorm_mul_sub_one_lt rL rR gL gR
  have hH := gaussNorm_mul_sub_one_lt (rL.mul rR) rF hLR gF
  obtain ⟨r1, g1⟩ := isInUnitTateAlgebra_inL_and_gaussNorm_le hf
  obtain ⟨r2, g2⟩ := isInUnitTateAlgebra_inR_and_gaussNorm_le hf
  obtain ⟨r3, g3⟩ := isInUnitTateAlgebra_subst_and_gaussNorm_le h0 hr hi hf
  have hid := st_Bid (p := p) h0 hps hqq hlaw
  have e1 : inL q * inR q * subst F q' = 1 + (inL q * inR q * subst F q' - 1) := by ring
  rw [e1] at hid
  obtain ⟨η, h1, h2, h3, h4⟩ := hB K (Fin g ⊕ Fin g) β _ (inL f) (inR f) (subst F f) hβp hβ
    (((rL.mul rR).mul rF).sub isInUnitTateAlgebra_one) r1 r2 r3 hH (g1.trans hf1) (g2.trans hf1) (g3.trans hf1) hid
  exact ⟨η, h1, h2, h3, by simpa [sub_sub] using h4⟩

end

end AbsoluteGrothendieck.UltrametricPolydiscs
