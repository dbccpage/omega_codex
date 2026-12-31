import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.SpanOfReductions
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PointDivisorSums
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.DiscCentre
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TwoPlaceValues
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section AfG
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B} {M : GaussModel b F}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem discPointDivisor_apply (U : TiltedModelCover X Y) {ι : Type} [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℤ)
    (i : Fin M.n) (W' : HPlace B (U.L i)) :
    DiscPointDivisor₃ U jj yy e i W' = ∑ s, if h : (X.w (jj s)).1 = i then
      e s * ((if (h ▸ U.Q (jj s) (yy s) : HPlace B (U.L i)) = W' then 1 else 0) -
        (if (h ▸ U.Q (jj s) 0 : HPlace B (U.L i)) = W' then 1 else 0)) else 0 := by
  unfold DiscPointDivisor₃
  rw [Finset.sum_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : (X.w (jj s)).1 = i
  · subst h
    rw [dif_pos rfl, Pi.smul_apply, Pi.single_eq_same, Finsupp.smul_apply, Finsupp.sub_apply,
      Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul]
  · rw [dif_neg h, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm h), smul_zero, Finsupp.zero_apply]

theorem exists_centre_of_discPointDivisor_neg (U : TiltedModelCover X Y) {ι : Type} [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℕ)
    (i : Fin M.n) (W' : HPlace B (U.L i)) (hn : DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) i W' < 0) :
    ∃ s, ∃ h : (X.w (jj s)).1 = i, (h ▸ U.Q (jj s) 0 : HPlace B (U.L i)) = W' := by
  by_contra hc
  push_neg at hc
  rw [discPointDivisor_apply] at hn
  refine absurd hn (not_lt.2 (Finset.sum_nonneg fun s _ => ?_))
  by_cases h : (X.w (jj s)).1 = i
  · rw [dif_pos h, if_neg (hc s h)]
    split_ifs <;> simp
  · rw [dif_neg h]

theorem exists_place_red_not_mem_of_pole (U : TiltedModelCover X Y) {ι : Type} [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℕ)
    {g : ∀ i, U.L i} (hg : ∀ i, IsPrincipalDivisorOf (g i) (DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) i)) (i : Fin M.n) (W' : HPlace B (U.L i))
    (h1 : 1 < W'.1.valuation (g i)) :
    ∃ W : HPlace κ (M.Fb i), W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 ∧ M.red i M.t ∉ W.1 := by
  have : IsAlgClosed B := (U.xt.1 i).2.2.2.2.1
  obtain ⟨t, ht⟩ := PadicSections.G.TwoPlaceUnits.unif (U.xt.1 i).2.2.2.2.2.2.1 W'
  have hv := (hg i).2 W' t ht
  have hneg : DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) i W' < 0 := by
    by_contra hc
    push_neg at hc
    rw [hv] at h1
    have h0 : 0 < W'.1.valuation t := zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ ht)
    exact absurd h1 (not_lt.2 ((zpow_le_one_iff_right_of_lt_one₀ h0 ht.1).2 hc))
  obtain ⟨s, hs, hQ⟩ := exists_centre_of_discPointDivisor_neg U jj yy e i W' hneg
  subst hs
  refine ⟨(X.w (jj s)).2, ?_, (X.pl.2.2.2.1 (X.w (jj s))).2 ⟨jj s, rfl⟩⟩
  rw [← hQ]
  exact comap_disc_centre_eq U (jj s)

theorem discPointDivisor_eq_zero_of_over_bad (U : TiltedModelCover X Y) {ι : Type} [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℤ)
    (hy : ∀ s, ‖yy s‖ < 1) (i : Fin M.n) (W' : HPlace B (U.L i)) (W : HPlace κ (M.Fb i)) (hGd : ¬ M.Gd ⟨i, W⟩)
    (hc : W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1) : DiscPointDivisor₃ U jj yy e i W' = 0 := by
  rw [discPointDivisor_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h : (X.w (jj s)).1 = i
  · subst h
    have hne : ∀ z : B, ‖z‖ < 1 → U.Q (jj s) z ≠ W' := by
      intro z hz hQ
      subst hQ
      have hW := eq_of_comap_disc_place_eq U (jj s) z hz W hc
      subst hW
      exact hGd (X.pl.2.2.2.2 (jj s)).1
    rw [dif_pos rfl, if_neg (hne _ (hy s)), if_neg (hne 0 (by simp))]
    simp
  · rw [dif_neg h]

theorem constant_mem_A (U : TiltedModelCover X Y) (c : B) : U.C.c c ∈ U.C.A := by
  refine (U.C.ft _).1.2 fun j n => ?_
  have h0 : ∀ p : PolarIndex r, po (U.C.co (U.C.c c)) p = 0 := fun p => by
    simp only [po, U.C.cs]; rw [if_neg (by omega)]
  simp only [h0, zero_mul]
  convert hasSum_zero using 1
  rw [U.C.cs, U.C.cs]
  split_ifs <;> simp_all
end AfG
end PadicSections.G.LocalCurveModels
