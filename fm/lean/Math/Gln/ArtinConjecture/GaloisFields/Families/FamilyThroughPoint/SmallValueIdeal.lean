import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.Parts
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.FiniteExtensionIntegers
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
open scoped Classical IntermediateField
noncomputable section
namespace ArtinGaloisProofs.InertialClassConstancy
open ArtinGalois.Fam ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
variable {B : Base}

lemma pow_near_one (z : Ql B.p) (hz : ‖z‖ = 1) : ∃ m : ℕ, 0 < m ∧ ‖z ^ m - 1‖ < 1 := by
  let E : IntermediateField ℚ_[B.p] (Ql B.p) := ℚ_[B.p]⟮z⟯
  have : FiniteDimensional ℚ_[B.p] E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  obtain ⟨π, hπ⟩ := exists_good E
  have hzE : z ∈ Oof B E := mem_Oof.2 ⟨IntermediateField.mem_adjoin_simple_self _ z, hz.le⟩
  obtain ⟨t, ht, ⟨u, hu⟩⟩ := Oof_teich hπ ⟨z, hzE⟩
  have hu' : z - (t : Ql B.p) = π * (u : Ql B.p) := by
    have := congrArg Subtype.val hu
    simpa using this
  have hzt : ‖z - (t : Ql B.p)‖ < 1 := by
    rw [hu', norm_mul]
    have h1 : ‖(u : Ql B.p)‖ ≤ 1 := (mem_Oof.1 u.2).2
    have h2 : ‖π‖ < 1 := hπ.lt_one
    calc ‖π‖ * ‖(u : Ql B.p)‖ ≤ ‖π‖ * 1 := by gcongr
      _ < 1 := by simpa using h2
  rcases ht with h0 | ⟨m, hm, hmt⟩
  · rw [h0, sub_zero, hz] at hzt
    exact absurd hzt (lt_irrefl _)
  · have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        exact absurd (Nat.coprime_zero_left _ |>.1 hm) B.fp.out.ne_one
      · exact h
    refine ⟨m, hm0, ?_⟩
    have ht1 : ‖(t : Ql B.p)‖ ≤ 1 := (mem_Oof.1 t.2).2
    rw [← hmt, ← geom_sum₂_mul, norm_mul]
    have hs : ‖∑ i ∈ Finset.range m, z ^ i * (t : Ql B.p) ^ (m - 1 - i)‖ ≤ 1 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
      rw [norm_mul, norm_pow, norm_pow, hz, one_pow, one_mul]
      exact pow_le_one₀ (norm_nonneg _) ht1
    calc _ ≤ 1 * ‖z - (t : Ql B.p)‖ := by gcongr
      _ < 1 := by simpa using hzt

lemma norm_le_one_of_root {R : Type} [CommRing R] (f : R →+* Ql B.p) (hf : ∀ r, ‖f r‖ ≤ 1)
    (P : R[X]) (hP : P.Monic) (z : Ql B.p) (hz : P.eval₂ f z = 0) : ‖z‖ ≤ 1 := by
  by_contra h
  push Not at h
  have hz0 : 0 < ‖z‖ := lt_trans zero_lt_one h
  rw [hP.as_sum, eval₂_add, eval₂_X_pow, eval₂_finsetSum] at hz
  set n := P.natDegree
  have hn : n ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp at hz
  have key : ‖∑ i ∈ Finset.range n, (C (P.coeff i) * X ^ i).eval₂ f z‖ ≤ ‖z‖ ^ (n - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, norm_mul, norm_pow]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc ‖f (P.coeff i)‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ (n - 1) := by
          gcongr
          · exact hf _
          · exact h.le
      _ = _ := one_mul _
  have e : z ^ n = -∑ i ∈ Finset.range n, (C (P.coeff i) * X ^ i).eval₂ f z := eq_neg_of_add_eq_zero_left hz
  have h1 : ‖z‖ ^ n ≤ ‖z‖ ^ (n - 1) := by rw [← norm_pow, e, norm_neg]; exact key
  have h2 : ‖z‖ ^ (n - 1) < ‖z‖ ^ n := pow_lt_pow_right₀ h (by omega)
  exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)


lemma norm_unit_of_pow {u : (Ql B.p)ˣ} {m : ℕ} (hm : 0 < m) (h : u ^ m = 1) : ‖(u : Ql B.p)‖ = 1 := by
  have : ‖(u : Ql B.p)‖ ^ m = 1 := by rw [← norm_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this

lemma norm_hom_fin {G : Type} [Group G] (φ : G →* (Ql B.p)ˣ) (hφ : IsOfFinOrder φ) (g : G) :
    ‖(φ g : Ql B.p)‖ = 1 := by
  obtain ⟨m, hm, hmo⟩ := hφ.exists_pow_eq_one
  refine norm_unit_of_pow hm ?_
  have := congrArg (fun ψ : G →* (Ql B.p)ˣ => ψ g) hmo
  simpa using this

lemma evSr_le {D : Datum B} {c : Coef B} (χ : Arith D) (hμ : IsOfFinOrder χ.μ) (f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p)
    (hf : EvSr χ f) (s : WeightDiamondIwasawaAlgebra D c) : ‖f s‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := hf.2.2 0
  have hq : ∀ q : ArtinSoluble.Iwasawa.Level c.O U, ∃ s' : WeightDiamondIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U s' = q ∧ ‖f s'‖ ≤ 1 := by
    intro q
    induction q using ArtinSoluble.Iwasawa.Level.induction with
    | single g a =>
      refine ⟨algebraMap c.O (WeightDiamondIwasawaAlgebra D c) a * ArtinSoluble.Iwasawa.of c.O g, ?_, ?_⟩
      · rw [map_mul, ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.proj_of, MonoidAlgebra.single_mul_single]
        simp
      · rw [map_mul, hf.1, norm_mul]
        have h1 : f (ArtinSoluble.Iwasawa.of c.O g) = (χ.μ g.1 : Ql B.p) * χ.δ g.2 := hf.2.1 g
        rw [h1, norm_mul, norm_hom_fin _ hμ, norm_hom_fin _ χ.fδ, mul_one, mul_one]
        exact (mem_Oof.1 a.2).2
    | add x y hx hy =>
      obtain ⟨s1, e1, n1⟩ := hx
      obtain ⟨s2, e2, n2⟩ := hy
      refine ⟨s1 + s2, by rw [map_add, e1, e2], ?_⟩
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le n1 n2)
  obtain ⟨s', hproj, h2⟩ := hq (ArtinSoluble.Iwasawa.proj U s)
  have h1 : ‖f (s - s')‖ ≤ 1 := by
    have := hU (s - s') (by rw [map_sub, hproj, sub_self])
    simpa using this
  calc ‖f s‖ = ‖f (s - s') + f s'‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ max ‖f (s - s')‖ ‖f s'‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le h1 h2

def pI {A : Type} [CommRing A] (x : A →+* Ql B.p) (hx : ∀ a, ‖x a‖ ≤ 1) : Ideal A where
  carrier := {a | ‖x a‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
    calc ‖x r‖ * ‖x a‖ ≤ 1 * ‖x a‖ := by gcongr; exact hx r
      _ < 1 := by simpa using ha

lemma pI_isMaximal {A : Type} [CommRing A] (x : A →+* Ql B.p) (hx : ∀ a, ‖x a‖ ≤ 1) : (pI x hx).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J a hle ha haJ => ?_⟩
  · have : ‖x 1‖ < 1 := h
    simp at this
  · have ha1 : ‖x a‖ = 1 := le_antisymm (hx a) (not_lt.1 ha)
    obtain ⟨m, hm, hm1⟩ := pow_near_one (x a) ha1
    have h1 : a ^ m - 1 ∈ J := hle (show ‖x (a ^ m - 1)‖ < 1 by rwa [map_sub, map_pow, map_one])
    have h2 : a ^ m ∈ J := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
      rw [pow_succ]
      exact J.mul_mem_left _ haJ
    have := J.sub_mem h2 h1
    simpa using this

lemma pI_eq_maximalIdeal {A : Type} [CommRing A] [IsLocalRing A] (x : A →+* Ql B.p) (hx : ∀ a, ‖x a‖ ≤ 1) :
    pI x hx = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal (pI_isMaximal x hx)

lemma cong_local {A : Type} [CommRing A] [IsLocalRing A] (x x0 : A →+* Ql B.p) (hx : ∀ a, ‖x a‖ ≤ 1)
    (hx0 : ∀ a, ‖x0 a‖ ≤ 1) (ι : Ql B.p → A) (hι : ∀ a, x (ι (x0 a)) = x0 a ∧ x0 (ι (x0 a)) = x0 a)
    (a : A) : ‖x a - x0 a‖ < 1 := by
  have hb : a - ι (x0 a) ∈ pI x0 hx0 := by
    show ‖x0 (a - ι (x0 a))‖ < 1
    rw [map_sub, (hι a).2, sub_self, norm_zero]
    exact zero_lt_one
  rw [pI_eq_maximalIdeal, ← pI_eq_maximalIdeal x hx] at hb
  have : ‖x (a - ι (x0 a))‖ < 1 := hb
  rwa [map_sub, (hι a).1] at this

lemma int_le {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsIntegral R A] (x : A →+* Ql B.p)
    (hR : ∀ r, ‖x (algebraMap R A r)‖ ≤ 1) (a : A) : ‖x a‖ ≤ 1 := by
  obtain ⟨P, hP, hPa⟩ := Algebra.IsIntegral.isIntegral (R := R) a
  refine norm_le_one_of_root (x.comp (algebraMap R A)) hR P hP (x a) ?_
  rw [← Polynomial.hom_eval₂, hPa, map_zero]
section fam
variable {D : Datum B} {c : Coef B} {H : Type}

lemma liftS_algebraMap (n : ℕ) (o : c.O) :
    liftLevelToIwasawa D c (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) o)) = algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o := by
  have hc : ∀ e : DiamondGroupModPow D n, (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from
      algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) o)).coeff e =
      if (1 : DiamondGroupModPow D n) = e then algebraMap c.O (WeightIwasawaAlgebra D c) o else 0 := fun e => by
    show (MonoidAlgebra.single (1 : DiamondGroupModPow D n) (algebraMap c.O (WeightIwasawaAlgebra D c) o)).coeff e = _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  unfold liftLevelToIwasawa
  rw [Finset.sum_eq_single 1]
  · have h1 : diamondRepresentativeLift (1 : DiamondGroupModPow D n) = 1 := by
      unfold diamondRepresentativeLift
      simp
      rfl
    rw [h1, hc, if_pos rfl]
    have h2 : ArtinSoluble.Iwasawa.of c.O ((1 : WeightGroup D), (1 : Dg D)) = 1 := by
      rw [Prod.mk_one_one, map_one]
    rw [h2, mul_one]
    simp [inW, iwasawaAlgebraMap]
  · intro e _ he
    rw [hc, if_neg (Ne.symm he), map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma x0_O {Z : Cmp D c} {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (x0 : Z.A →+* Ql B.p)
    (h : IsOldFormLimitPoint χ0 (x0.comp Z.π) φ0) (o : c.O) :
    x0 (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o)) = o := by
  obtain ⟨-, f0s, hev, hlim⟩ := h
  let s : bS D c := fun n => algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) o)
  have hs : IsLimS D c s (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o) := by
    intro U k
    refine Filter.Eventually.of_forall fun n => ?_
    show ArtinSoluble.Iwasawa.proj U (liftLevelToIwasawa D c (s n) - _) ∈ _
    rw [liftS_algebraMap, sub_self, map_zero]
    exact Ideal.zero_mem _
  rw [← Z.compat s _ hs]
  have ht := hlim (levelwiseAlgebraMap D c s)
  have hc : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f0s n (levelwiseAlgebraMap D c s n) = o := by
    filter_upwards [hev] with n hn
    have e : levelwiseAlgebraMap D c s n = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s n) := rfl
    rw [e]
    exact hn.2.1.1.1 o
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hc.mono fun n h => h.symm))

end fam

end ArtinGaloisProofs.InertialClassConstancy
