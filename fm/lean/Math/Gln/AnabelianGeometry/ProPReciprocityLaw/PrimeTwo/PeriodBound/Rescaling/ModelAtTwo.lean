import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.DyadicFamilies
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Rescaling.EtaleModelOfBase
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Rescaling.Theta
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.One

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale

open MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing.L Two.Dyadic

variable {ι : ℂ →+* ℂ_[2]} {K₀ K : IntermediateField ℚ ℂ} {n g l N e : ℕ} {Φ : Raw K₀ n g} {Y : Sc K n}
  {Z : LevelRing.Lin n g} {c : Fin g → ℕ} {y₀ : Fin n → ℂ}

def withHalf (Y : Sc K n) : Sc K n :=
  { Y with b := 2 * Y.b, d := Y.d.map (Subring.inclusion (localizedIntegers_le_two_mul K Y.b)) }

theorem aeval_inclusion {S S' : Subring ℂ} (h : S ≤ S') (x : Fin n → ℂ) (Q : MvPolynomial (Fin n) S) :
    MvPolynomial.aeval x (Q.map (Subring.inclusion h)) = MvPolynomial.aeval x Q :=
  MvPolynomial.eval₂_map ..

theorem half_mem_localizedIntegers {b : ℕ} (ne : b ≠ 0) (even : 2 ∣ b) : 2⁻¹ ∈ IntegersAwayFrom₂ K b := by
  obtain ⟨m, rfl⟩ := even
  have : (m : ℂ) ≠ 0 := mod_cast right_ne_zero_of_mul ne
  convert mul_mem (natCast_mem (IntegersAwayFrom₂ K (2 * m)) m) (Subring.subset_closure (.inl rfl)) using 1
  push_cast
  field_simp

theorem admissible_withHalf (h : Adm Φ Y) : Adm Φ (withHalf Y) := by
  obtain ⟨c, mem, ne, eq⟩ := h.d_eq
  obtain ⟨A, u, v, monic, bezout, root⟩ := h.etale
  let f := MvPolynomial.map (σ := Fin n) (Subring.inclusion (localizedIntegers_le_two_mul K Y.b))
  have bezout' : u.map f * A.map f + v.map f * (A.map f).derivative = .C (f Y.d) := by
    simpa using congrArg (Polynomial.map f) bezout
  refine ⟨h.le, h.fin, mul_ne_zero two_ne_zero h.b_ne, h.mem, h.ne,
    ⟨c, mem, ne, fun τ => (aeval_inclusion ..).trans (eq τ)⟩, A.map f, u.map f, v.map f, monic.map f, bezout',
    fun τ hτ => (Polynomial.eval₂_map f _ _).trans (.trans ?_ (root τ hτ))⟩
  exact congrArg (A.eval₂ · _) (RingHom.ext (aeval_inclusion _ _))

theorem away_rescaledBase_le (h : Adm Φ Y) : away (rescaledBase Φ Y) ≤ rescaledBase Φ (withHalf Y) :=
  away_le (rescaledBase_le_of_generators_mem (fun _ hc => const_mem_rescaledBase (localizedIntegers_le_two_mul K Y.b hc)) (coord_mem_rescaledBase (Y := withHalf Y))
      (scaled_primitive_mem_rescaledBase (Y := withHalf Y))
      (mem_eq (inv_discriminant_mem_rescaledBase (admissible_withHalf h).b_ne) fun _ => congrArg Inv.inv (aeval_inclusion ..).symm))
    (const_mem_rescaledBase (half_mem_localizedIntegers (admissible_withHalf h).b_ne (dvd_mul_right ..)))
    (funext fun _ => inv_mul_cancel₀ two_ne_zero)

theorem IsCentred.scale_eq_cube_mul (hY : IsCentred ι Φ Y l N y₀) (hN : e * 3 ≤ N) :
    Y.s = (2 ^ e : ℕ) ^ 3 * (2 ^ (N - e * 3) : ℕ) := by
  push_cast
  rw [hY.s_eq, ← pow_mul, pow_mul_pow_sub _ hN]

theorem standard_rescale₂ (hS : LevelRing.Std Φ Z c) (hB : LevelRing.Bas Φ l) (hF : Φ.Fam l) (hY : IsCentred ι Φ Y l N y₀)
    (hR : RegK Φ K₀ ≤ away (rescaledBase Φ Y)) (hN : e * 3 ≤ N) :
    LevelRing.Std (invertTwo (rescale Φ Y (2 ^ e))) Z c ∧ (invertTwo (rescale Φ Y (2 ^ e))).Fam l := by
  have cast : (2 : ℂ) ^ e = (2 ^ e : ℕ) := by simp
  have ne : ((2 ^ e : ℕ) : ℂ) ≠ 0 := by simp
  have inv : ((2 ^ e : ℕ) : ℂ)⁻¹ ∈ IntegersAwayFrom₂ K₀ Φ.b := by
    rw [← cast, ← inv_pow]
    exact pow_mem (half_mem_localizedIntegers hF.b_dvd.2.1 (dvd_of_mul_right_dvd hF.b_dvd.2.2)) e
  have mem (f) (hf : f ∈ Φ.Reg) : (fun τ : Φ.T => f τ) ∈ rescaledBase Φ (withHalf Y) :=
    away_rescaledBase_le hY.adm (hR (reg_mem ⟨hF, le_rfl, hS.fin⟩ ⟨f, hf⟩))
  obtain ⟨std, -, fam⟩ := fam_resc LevelRing.brgRow (PeriodBoundSiegelFamilies.klein PeriodBoundSiegelFamilies.law) (LevelRing.apartRow_of LevelRing.stk)
    (admissible_mulTheta (admissible_withHalf hY.adm)) (pow_ne_zero e two_ne_zero) (hY.scale_eq_cube_mul hN)
    (congrArg (2 * ·) hY.b_eq.symm).dvd (standard_mulTheta hS ne) (bas_mulTheta hB)
    (relations_mulTheta (fam_jet hF).1 ne (natCast_mem _ _) inv) (jet_mulTheta (fam_jet hF).2) mem
    fun f hf => mul_mem (natCast_mem (rescaledBase Φ (withHalf Y)) (2 ^ e)) (mem f hf)
  rw [cast]
  exact ⟨std, fam⟩

theorem isModel_rescale (hY : IsCentred ι Φ Y l N y₀) (hN : e * 3 ≤ N)
    (fam : (invertTwo (rescale Φ Y (2 ^ e))).Fam l) {J : Set (Fn n)} (hJ : Jet Φ J)
    (mem : ∀ f ∈ J, 2 ^ e * (fun τ : Φ.T => f τ) ∈ rescaledBase Φ Y) : IsModel (rescale Φ Y (2 ^ e)) l := by
  have jet : Jet (rescale Φ Y (2 ^ e : ℕ)) (rescale Φ Y (2 ^ e : ℕ)).Reg := by
    choose π regular eq using fun (m : ℕ) (f : J) =>
      (LevelRing.brgRow _ _ _ (rescale Φ Y (2 ^ e : ℕ)) hY.adm.b_ne _).1
        (mul_mem (natCast_mem (rescaledBase Φ Y) m) (mem f.1 f.2))
    refine jet_rescale (pow_ne_zero e two_ne_zero) (hY.scale_eq_cube_mul hN) (jet_mulTheta hJ)
      (fun m f => ⟨π m f, regular m f⟩) fun m f τ hτ => (eq m f ⟨τ, hτ⟩).symm.trans ?_
    change m * (2 ^ e * f.1 τ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  rw [Nat.cast_pow, Nat.cast_ofNat] at jet
  exact ⟨fam, show Odd Y.b from hY.b_eq ▸ fam.b_dvd.1, hY.adm.etale, jet.1, jet.2.1, jet.2.2.1⟩

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale
