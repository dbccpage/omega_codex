import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.TaylorSeries

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base MvPowerSeries Finset

noncomputable section

theorem inv_of_integral {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A) (r : R)
    (y : A) (hy : f.IsIntegralElem y) (h : f r * y = 1) : ∃ z, y = f z := by
  obtain ⟨P, hm, hP⟩ := hy
  have h1 : f r ^ P.natDegree * Polynomial.eval₂ f y P =
      f (∑ i ∈ range (P.natDegree + 1), P.coeff i * r ^ (P.natDegree - i)) := by
    rw [Polynomial.eval₂_eq_sum_range, mul_sum, map_sum]
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ P.natDegree := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hsplit : f r ^ P.natDegree = f r ^ (P.natDegree - i) * f r ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hik]
    rw [map_mul, map_pow, hsplit]
    calc f r ^ (P.natDegree - i) * f r ^ i * (f (P.coeff i) * y ^ i)
        = f (P.coeff i) * f r ^ (P.natDegree - i) * (f r * y) ^ i := by ring
      _ = f (P.coeff i) * f r ^ (P.natDegree - i) := by rw [h, one_pow, mul_one]
  rw [hP, mul_zero, sum_range_succ, Nat.sub_self, pow_zero, mul_one, hm.coeff_natDegree] at h1
  have h2 : ∑ i ∈ range P.natDegree, P.coeff i * r ^ (P.natDegree - i) =
      r * ∑ i ∈ range P.natDegree, P.coeff i * r ^ (P.natDegree - 1 - i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    have : P.natDegree - i = (P.natDegree - 1 - i) + 1 := by omega
    rw [this, pow_succ]
    ring
  rw [h2, map_add, map_one, map_mul] at h1
  refine ⟨-∑ i ∈ range P.natDegree, P.coeff i * r ^ (P.natDegree - 1 - i), ?_⟩
  rw [map_neg]
  linear_combination (-y) * h1 - f (∑ i ∈ range P.natDegree, P.coeff i * r ^ (P.natDegree - 1 - i)) * h

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def monoZeroHom (S : W4Base p Cp G) : S.PS →+* S.Ainf :=
  (Ideal.Quotient.mk (Ideal.span S.rel)).comp AddMonoidAlgebra.singleZeroRingHom

theorem monoZeroHom_apply (S : W4Base p Cp G) (f : S.PS) : monoZeroHom S f = S.mono 0 f := rfl

def monoZeroHomRestrict (S : W4Base p Cp G) : S.PolydiscTateAlgebra S.F' →+* S.Ainf :=
  (monoZeroHom S).comp (S.PolydiscTateAlgebra S.F').subtype

theorem monoZeroHomRestrict_apply (S : W4Base p Cp G) (f : S.PolydiscTateAlgebra S.F') : monoZeroHomRestrict S f = S.mono 0 f := rfl

theorem OP_top (S : W4Base p Cp G) {F : Subfield Cp} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F) :
    f ∈ S.PolydiscTateAlgebra ⊤ :=
  ⟨hf.1, fun _ => Subfield.mem_top _⟩

theorem isIntegralElem_monoZeroHomRestrict (S : W4Base p Cp G) (n : ℕ) {x : S.Ainf} (hx : x ∈ S.A n S.F') :
    (monoZeroHomRestrict S).IsIntegralElem x := by
  refine IsIntegral.of_mem_closure'' _ (fun y hy => ?_) x hx
  obtain ⟨a, _, g, hg, rfl⟩ := hy
  have hsplit : S.mono a g = S.mono a 1 * monoZeroHomRestrict S ⟨g, hg⟩ := by
    rw [monoZeroHomRestrict_apply, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_mul_mono_eq, add_zero, one_mul]
  rw [hsplit]
  refine RingHom.IsIntegralElem.mul _ ?_ (RingHom.isIntegralElem_map _)
  obtain ⟨M, hM⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.T_exists S a
  have hexp := AbsoluteGrothendieck.PadicPeriodAnalysis.R.expLin_lin_mem_OP S hM
  refine ⟨Polynomial.X ^ (p ^ M) - Polynomial.C ⟨_, hexp⟩,
    Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, monoZeroHomRestrict_apply,
    AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.mono_pow_eq_mono_nsmul, one_pow, sub_eq_zero]
  have hc : (p ^ M : ℕ) • a = (p : ℚ_[p]) ^ M • a := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
  rw [hc]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_one_eq_mono_zero_expLin S hM

theorem mono0_inj (S : W4Base p Cp G) (hW : W4Norm S) {f g : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤)
    (hg : g ∈ S.PolydiscTateAlgebra ⊤) (h : S.mono 0 f = S.mono 0 g) : f = g := by
  have hmem : f - g ∈ S.PolydiscTateAlgebra ⊤ := sub_mem hf hg
  have h0 : S.mono 0 (f - g) = 0 := by
    rw [← monoZeroHom_apply, map_sub, monoZeroHom_apply, monoZeroHom_apply, h, sub_self]
  have h1 := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_mono S hW 0 hmem
  rw [h0, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero] at h1
  by_contra hne
  have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.gauss_pos_of_ne_zero hmem (sub_ne_zero.2 hne)
  linarith

theorem exists_mul_eq_one_of_mono_zero_unit (S : W4Base p Cp G) (hW : W4Norm S) (n : ℕ) {δ : S.PS} (hδ : δ ∈ S.PolydiscTateAlgebra S.F')
    (h : ∃ y ∈ S.A n S.F', S.mono 0 δ * y = 1) : ∃ z ∈ S.PolydiscTateAlgebra S.F', δ * z = 1 := by
  obtain ⟨y, hy, hdy⟩ := h
  obtain ⟨z, rfl⟩ := inv_of_integral (monoZeroHomRestrict S) ⟨δ, hδ⟩ y (isIntegralElem_monoZeroHomRestrict S n hy) hdy
  refine ⟨z, z.2, ?_⟩
  rw [monoZeroHomRestrict_apply, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_mul_mono_eq, add_zero,
    ← AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_zero_one S] at hdy
  exact mono0_inj S hW (mul_mem (OP_top S hδ) (OP_top S z.2))
    (one_mem _) hdy

end

end AbsoluteGrothendieck.UniformSenBounds.Core
