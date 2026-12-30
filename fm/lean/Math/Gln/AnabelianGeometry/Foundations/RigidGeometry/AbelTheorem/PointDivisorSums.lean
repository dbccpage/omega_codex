import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PointDivisor
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Y1eGlB
variable {Kf L : Type} [Field Kf] [Field L] [Algebra Kf L]

theorem isDivOf_mul₇ {f g : L} {D D' : HDiv Kf L} (hf : IsDivOf Kf L f D) (hg : IsDivOf Kf L g D') :
    IsDivOf Kf L (f * g) (D + D') := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_pow₆ {f : L} {D : HDiv Kf L} (hf : IsDivOf Kf L f D) (m : ℕ) :
    IsDivOf Kf L (f ^ m) (m • D) := by
  induction m with
  | zero => intro V t _; simp
  | succ m ih => rw [pow_succ, succ_nsmul]; exact isDivOf_mul₇ ih hf

theorem isDivOf_inv₇ {f : L} {D : HDiv Kf L} (hf : IsDivOf Kf L f D) : IsDivOf Kf L f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem divisor_mul₂ {f g : L} {D D' : HDiv Kf L} (hf : IsPrincipalDivisorOf f D) (hg : IsPrincipalDivisorOf g D') : IsPrincipalDivisorOf (f * g) (D + D') :=
  ⟨mul_ne_zero hf.1 hg.1, isDivOf_mul₇ hf.2 hg.2⟩

theorem divisor_pow₂ {f : L} {D : HDiv Kf L} (hf : IsPrincipalDivisorOf f D) (m : ℕ) : IsPrincipalDivisorOf (f ^ m) (m • D) :=
  ⟨pow_ne_zero _ hf.1, isDivOf_pow₆ hf.2 m⟩

theorem divisor_inv₂ {f : L} {D : HDiv Kf L} (hf : IsPrincipalDivisorOf f D) : IsPrincipalDivisorOf f⁻¹ (-D) :=
  ⟨inv_ne_zero hf.1, isDivOf_inv₇ hf.2⟩

theorem val_inv_one {V : HPlace Kf L} {h : L} (hv : Val V h 1) : Val V h⁻¹ 1 := by
  have hv' : V.1.valuation (h - 1) < 1 := by simpa [PadicSections.V.IsValueAtPlace] using hv
  have h1 : V.1.valuation h = 1 := by
    have e : h = (h - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one])]
    exact map_one _
  have h0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  show V.1.valuation (h⁻¹ - algebraMap Kf L 1) < 1
  rw [map_one, show h⁻¹ - 1 = -(h - 1) * h⁻¹ by field_simp; ring, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact hv'
end Y1eGlB

section Y1eGlD
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B} {M : GaussModel b F}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} (U : TiltedModelCover X Y)

theorem discPointDivisor_add {ι : Type} [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e e' : ι → ℤ) :
    DiscPointDivisor₃ U jj yy e + DiscPointDivisor₃ U jj yy e' = DiscPointDivisor₃ U jj yy (fun s => e s + e' s) := by
  unfold DiscPointDivisor₃; rw [← Finset.sum_add_distrib]; simp only [add_smul]

theorem discPointDivisor_smul {ι : Type} [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℤ) (n : ℤ) :
    n • DiscPointDivisor₃ U jj yy e = DiscPointDivisor₃ U jj yy (fun s => n * e s) := by
  unfold DiscPointDivisor₃; rw [Finset.smul_sum]; simp only [smul_smul]

theorem discPointDivisor_sum_elim {ι ι' : Type} [Fintype ι] [Fintype ι'] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℤ)
    (jj' : ι' → Fin (r + 1)) (yy' : ι' → B) (e' : ι' → ℤ) :
    DiscPointDivisor₃ U (Sum.elim jj jj') (Sum.elim yy yy') (Sum.elim e e') = DiscPointDivisor₃ U jj yy e + DiscPointDivisor₃ U jj' yy' e' := by
  unfold DiscPointDivisor₃; rw [Fintype.sum_sum_type]; rfl
end Y1eGlD
end PadicSections.G.LocalCurveModels
