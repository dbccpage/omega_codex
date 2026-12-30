import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.FiniteOrderPoint
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly ArtinGalois.Fam

variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

theorem even_iN (i : ℕ) : Even (i * (D.N - i)) := by
  have hN : Odd D.N := by
    show Odd B.p
    rw [B.hp]; exact odd_two_mul_add_one _
  rcases Nat.even_or_odd i with h | h
  · exact Nat.even_mul.2 (Or.inl h)
  · refine Nat.even_mul.2 (Or.inr ?_)
    rcases le_or_gt i D.N with hle | hlt
    · exact Nat.Odd.sub_odd hN h
    · rw [Nat.sub_eq_zero_of_le hlt.le]; exact ⟨0, rfl⟩

theorem eval_mem_of_hecke_values_mem (hO : CoefficientRingProperties) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* DworkFamily.St.Ql B.p}
    (hlim : LimOf χ y fun _ => φ) (V : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)) (hμ : IsOfFinOrder χ.μ)
    (hcV : c.Ep ≤ V) (hμV : ∀ g, (χ.μ g : DworkFamily.St.Ql B.p) ∈ V) (hδ : χ.δ = 1)
    (hH : ∀ w : RamanujanSelberg.Pl D.K, Off D (fun _ => w) → ∀ j, y ((LimitHeckePolynomial₂ D c fun _ => w).coeff j) ∈ V)
    {n : ℕ} (hF : IsForm n χ φ) {f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p} (hf : EvF n χ φ f) (z : AbstractLevelHeckeAlgebra D c n) : f z ∈ V := by
  have hval : ArtinGaloisProofs.ComplexRankBound.characterValueField₂ c χ ≤ V := by
    refine sup_le hcV (IntermediateField.adjoin_le_iff.2 ?_)
    rintro x (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact hμV g
    · simp [hδ]
  have hS : ∀ s, f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) ∈ V := fun s =>
    hval (ArtinGaloisProofs.ComplexRankBound.evaluation_mem_characterValueField χ hμ hf.1 s)
  have hT : ∀ (w : PlaceOutsideLevel D n) (i : ℕ), 0 < i → i ≤ D.N → f (T D c n w i) ∈ V := by
    intro w i h0 h1
    obtain ⟨-, ψ, h1', h2', a, h4⟩ := hF.2.2.2.1 w.1 w.2
    have hsat : HasSatakeParameters₂ w.1 φ a := ⟨ψ, h1', h2', h4⟩
    rw [hf.2 w i a h0 h1 hsat, map_mul]
    refine mul_mem ?_ ?_
    · obtain ⟨m, hm⟩ := even_iN (D := D) i
      have hq : ((Real.sqrt (RamanujanSelberg.q w.1) : ℂ)) ^ (i * (D.N - i)) = ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ m := by
        rw [hm, ← two_mul, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by unfold RamanujanSelberg.q; positivity)]
        simp [RamanujanSelberg.q]
      rw [hq, map_pow, map_natCast]
      exact pow_mem (natCast_mem V _) _
    · have hw0 : Off D (fun _ => w.1) := ArtinGaloisProofs.AnchorFamilyExistence.off_const (⟨w.1, fun h => w.2 (by
        obtain ⟨v, hv, hov⟩ := h
        refine ⟨v, ?_, hov⟩
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp [Datum.AuxiliaryPlaceSet₂] at hv)⟩ : PlaceOutsideLevel D 0)
      have e := ArtinGaloisProofs.OldPointHeckePolynomials.map_HW_const_eq_satake_poly hO hlim hw0 hsat
      have ec := congrArg (fun P : (DworkFamily.St.Ql B.p)[X] => P.coeff i) e
      simp only [Polynomial.coeff_map, ArtinGaloisProofs.F10_one.hp_coeff] at ec
      have h2 := hH w.1 hw0 i
      rw [ec] at h2
      have h3 := mul_mem (pow_mem (V.neg_mem V.one_mem) i) h2
      rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h3
  let gP : MvPolynomial (ArtinGalois.Fam.Gen D n) (LevelWeightDiamondAlgebra D c n) →+* DworkFamily.St.Ql B.p := f.comp (Ideal.Quotient.mk (heckeRelationIdeal D c n))
  suffices hall : ∀ P, gP P ∈ V by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hall P
  intro P
  induction P using MvPolynomial.induction_on with
  | C s => exact hS s
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p g hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases g with ⟨w, idx⟩ | w
    · have e : Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, idx))) = T D c n w (idx.val + 1) := by
        have h1 : 0 < idx.val + 1 ∧ idx.val + 1 ≤ D.N := ⟨Nat.succ_pos _, idx.isLt⟩
        rw [T, dif_pos h1]
        rfl
      show f (Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, idx)))) ∈ V
      rw [e]
      exact hT w _ (Nat.succ_pos _) idx.isLt
    · have hr : Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨w, rfl⟩)
      have e : gP (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * gP (MvPolynomial.X (Sum.inr w)) = 1 := by
        rw [← map_mul, ← sub_eq_zero, ← map_one gP, ← map_sub]
        show f (Ideal.Quotient.mk (heckeRelationIdeal D c n) _) = 0
        rw [hr]
        exact map_zero f
      have hTN : gP (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) = f (T D c n w D.N) := by
        have h1 : 0 < D.N ∧ D.N ≤ D.N := ⟨by have := B.h7; unfold Datum.N; omega, le_rfl⟩
        show f (Ideal.Quotient.mk _ _) = _
        rw [T, dif_pos h1]
        rfl
      rw [hTN] at e
      rw [eq_inv_of_mul_eq_one_right e]
      exact inv_mem (hT w D.N (by have := B.h7; unfold Datum.N; omega) le_rfl)

theorem frac_away {A TT : Type} [CommRing A] [CommRing TT] [IsDomain TT] (ι : A →+* TT) (a : A)
    (hbij : Function.Bijective (Localization.awayMap ι a)) (ha0 : ι a ≠ 0) (u : TT) :
    ∃ r s k, ι r = u * ι s ∧ a ^ k = s := by
  obtain ⟨z, hz⟩ := hbij.2 (algebraMap TT (Localization.Away (ι a)) u)
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) z
  obtain ⟨k, hk⟩ := s.2
  have hinj : Function.Injective (algebraMap TT (Localization.Away (ι a))) :=
    IsLocalization.injective (Localization.Away (ι a)) (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  refine ⟨r, s, k, ?_, hk⟩
  unfold Localization.awayMap IsLocalization.Away.map at hz
  rw [IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hz
  exact hinj hz

theorem val_mem (fi : ArtinGalois.ReciprocityTheoremAssembly.FIn) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (χ : Arith D)
    (x : 𝓕.TT →+* DworkFamily.St.Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ) (hAp : 𝓕.Appr χ x fun _ => φ)
    (V : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)) [FiniteDimensional ℚ_[B.p] V] (hcV : c.Ep ≤ V)
    (hμV : ∀ g, (χ.μ g : DworkFamily.St.Ql B.p) ∈ V) (hδ : χ.δ = 1)
    (hH : ∀ w : RamanujanSelberg.Pl D.K, Off D (fun _ => w) → ∀ j, x ((𝓕.FamilyHeckePolynomial fun _ => w).coeff j) ∈ V) (u : 𝓕.TT) : x u ∈ V := by
  have hμ : IsOfFinOrder χ.μ := hAp.1.2.1
  have : FiniteDimensional ℚ_[B.p] V.toSubalgebra.toSubmodule := inferInstanceAs (FiniteDimensional ℚ_[B.p] V)
  have hcl : IsClosed (V.toSubalgebra.toSubmodule : Set (DworkFamily.St.Ql B.p)) := Submodule.closed_of_finiteDimensional _
  obtain ⟨f, hf, hlim⟩ := hAp.2.1
  have hH' : ∀ w : RamanujanSelberg.Pl D.K, Off D (fun _ => w) → ∀ j, (x.comp 𝓕.πT) ((LimitHeckePolynomial₂ D c fun _ => w).coeff j) ∈ V := by
    intro w hw j
    have := hH w hw j
    simpa only [FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.coeff_map, RingHom.comp_apply] using this
  have hy : ∀ t, (x.comp 𝓕.πT) t ∈ V := by
    intro t
    refine hcl.mem_of_tendsto (hlim t) ?_
    filter_upwards [hf] with n hn
    exact eval_mem_of_hecke_values_mem fi.coefficientRingProperties₂ hAp.2.1 V hμ hcV hμV hδ hH' hn.1 hn.2 (t n)
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, hK, -, -, -, -⟩ := (fi.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, -, -, ⟨J, -, -, hJ, -⟩, -⟩ := hP
  obtain ⟨a, haJ, ha⟩ := (hJ _ (x.comp (algebraMap 𝓕.A 𝓕.TT))).1 hAp.1.1
  have hbij := hK.2 J hJ a haJ
  have hA : ∀ r : 𝓕.A, x (algebraMap 𝓕.A 𝓕.TT r) ∈ V := fun r => by
    obtain ⟨t, rfl⟩ := 𝓕.surj r
    exact hy t
  have hxa : x (algebraMap 𝓕.A 𝓕.TT a) ≠ 0 := ha
  have ha0 : algebraMap 𝓕.A 𝓕.TT a ≠ 0 := fun h => hxa (by rw [h, map_zero])
  obtain ⟨r, s, k, e, hk⟩ := frac_away (algebraMap 𝓕.A 𝓕.TT) a hbij ha0 u
  have hs0 : x (algebraMap 𝓕.A 𝓕.TT s) ≠ 0 := by
    rw [← hk, map_pow, map_pow]; exact pow_ne_zero _ hxa
  have e2 : x u = x (algebraMap 𝓕.A 𝓕.TT r) / x (algebraMap 𝓕.A 𝓕.TT s) := by
    rw [e, map_mul, mul_div_assoc, div_self hs0, mul_one]
  rw [e2]
  exact div_mem (hA r) (hA s)

end ArtinGaloisProofs.AnchorLifting
