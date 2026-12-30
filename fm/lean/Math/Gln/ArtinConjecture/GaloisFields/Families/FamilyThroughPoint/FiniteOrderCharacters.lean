import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.Parts
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Density
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.RootPairing
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.DivisibilityByNorm
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_21y
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem eval_fin {A K G : Type} [CommRing A] [Field K] [IsAlgClosed K] [CharZero K]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (f : A →+* K) (hf : Function.Injective f) (h : ArtinSoluble.Iwasawa A G) (hh : h ≠ 0) :
    ∃ (e : ArtinSoluble.Iwasawa A G →+* K) (χ : G →* Kˣ) (U : OpenSubgroup G), IsOfFinOrder χ ∧ (∀ g ∈ U, χ g = 1) ∧
      (∀ a, e (algebraMap A _ a) = f a) ∧
      (∀ g, e (ArtinSoluble.Iwasawa.of A g) = χ g) ∧ (∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → e x = 0) ∧ e h ≠ 0 := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, ArtinSoluble.Iwasawa.proj U h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (ArtinSoluble.Iwasawa.ext fun U => by rw [hc U, map_zero])
  set Q := G ⧸ U.toSubgroup
  have : Finite Q := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  have : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Q : ℕ) : K) := NeZero.charZero
  let E := Q →* Kˣ
  let v : Q → (E →* K) := fun q => (Units.coeHom K).comp (MonoidHom.eval q)
  have hv : Function.Injective v := by
    intro q r hqr
    by_contra hne
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q K
      (a := q / r) (by simpa [div_eq_one] using hne)
    refine hφ ?_
    have := DFunLike.congr_fun hqr φ
    rw [map_div, div_eq_one]
    exact Units.ext this
  have li := (linearIndependent_monoidHom E K).comp v hv
  set x := ArtinSoluble.Iwasawa.proj U h with hx
  obtain ⟨φ, hφ⟩ : ∃ φ : E, (x.coeff.sum fun q a => f a * v q φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : x.coeff.mapRange f f.map_zero = 0 := by
      refine linearIndependent_iff.1 li _ ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      funext φ
      simpa [Finsupp.sum, Finset.sum_apply] using hc φ
    exact hU (by
      apply MonoidAlgebra.coeff_injective
      ext q
      refine hf ?_
      simpa using DFunLike.congr_fun h0 q)
  let χ : G →* Kˣ := φ.comp (QuotientGroup.mk' U.toSubgroup)
  have hχ : ∀ g ∈ U, χ g = 1 := fun g hg => by
    have : (g : Q) = 1 := (QuotientGroup.eq_one_iff g).2 hg
    show φ (g : Q) = 1
    rw [this, map_one]
  refine ⟨(ArtinSoluble.Iwasawa.evalLevel f χ U hχ).comp (ArtinSoluble.Iwasawa.proj U).toRingHom, χ, U, ?_, hχ, fun a => ?_, fun g => ?_,
    fun y hy => ?_, ?_⟩
  · refine isOfFinOrder_iff_pow_eq_one.2 ⟨Monoid.exponent Q, Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite, ?_⟩
    ext g
    show ((φ (g : Q) ^ Monoid.exponent Q : Kˣ) : K) = 1
    rw [← map_pow, Monoid.pow_exponent_eq_one, map_one, Units.val_one]
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ (ArtinSoluble.Iwasawa.proj U (algebraMap A _ a)) = f a
    rw [ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.evalLevel_single]; simp
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ (ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of A g)) = χ g
    rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.evalLevel_single, map_one, one_mul]
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ (ArtinSoluble.Iwasawa.proj U y) = 0
    rw [hy, map_zero]
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ x ≠ 0
    refine fun he => hφ (Eq.trans ?_ he)
    have : x = x.coeff.sum fun q a => MonoidAlgebra.single q a := (MonoidAlgebra.sum_coeff_single x).symm
    conv_rhs => rw [this]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | _ g => rw [ArtinSoluble.Iwasawa.evalLevel_single]; rfl

theorem cont_of_open {G K : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [Field K] [TopologicalSpace K]
    (χ : G →* Kˣ) (U : OpenSubgroup G) (hU : ∀ g ∈ U, χ g = 1) : Continuous fun g => (χ g : K) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_)
  refine ⟨(fun u => g⁻¹ * u) ⁻¹' (U : Set G), U.isOpen.preimage (continuous_const_mul g⁻¹), by simpa using U.one_mem, fun u hu => ?_⟩
  show (χ u : K) = χ g
  rw [show u = g * (g⁻¹ * u) by simp, map_mul, hU _ hu, mul_one]

variable {B : Base} {D : Datum B} {c : Coef B}

theorem isOfFinOrder_monoidHom_comp {H G M : Type} [CommGroup H] [CommGroup G] [CommGroup M] (ψ : G →* M) (i : H →* G) (h : IsOfFinOrder ψ) :
    IsOfFinOrder (ψ.comp i) := by
  obtain ⟨m, hm, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, MonoidHom.ext fun x => DFunLike.congr_fun hp (i x)⟩

theorem exists_arith (μ : WeightGroup D →* (Ql B.p)ˣ) (δ : Dg D →* (Ql B.p)ˣ) (cμ : Continuous fun x => (μ x : Ql B.p))
    (cδ : Continuous fun x => (δ x : Ql B.p)) (fμ : IsOfFinOrder μ) (fδ : IsOfFinOrder δ) :
    ∃ χ : Arith D, χ.μ = μ ∧ χ.δ = δ := by
  refine ⟨{ μ := μ, δ := δ, cμ := cμ, cδ := cδ, fδ := fδ
            χ := fun v => μ.comp ((QuotientGroup.mk' _).comp (MonoidHom.mulSingle (fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v))
            fχ := fun v => isOfFinOrder_monoidHom_comp μ _ fμ
            m := 0
            m0 := fun _ _ => rfl
            eq := ?_ }, rfl, rfl⟩
  intro v x
  have h1 : (∏ᶠ σ : Emb (D := D) v.1, σ.1 (x : v.1.adicCompletion D.F) ^ (-((0 : (D.F →+* Ql B.p) → ℕ) σ.res : ℤ))) = 1 :=
    finprod_eq_one_of_forall_eq_one fun σ => by rw [Pi.zero_apply, Nat.cast_zero, neg_zero, zpow_zero]
  rw [h1, mul_one]
  rfl

theorem exists_chi (s : WeightDiamondIwasawaAlgebra D c) (hs : s ≠ 0) :
    ∃ (χ : Arith D) (e : WeightDiamondIwasawaAlgebra D c →+* Ql B.p), IsOfFinOrder χ.μ ∧ EvSr χ e ∧ e s ≠ 0 := by
  obtain ⟨e, ψ, U, hψ, hψU, hea, heg, heU, hes⟩ :=
    eval_fin (G := WeightGroup D × Dg D) (Oof B c.Ep).subtype Subtype.val_injective s hs
  have hc := cont_of_open ψ U hψU
  obtain ⟨χ, hμ, hδ⟩ := exists_arith (ψ.comp (MonoidHom.inl _ _)) (ψ.comp (MonoidHom.inr _ _))
    (hc.comp (continuous_id.prodMk continuous_const)) (hc.comp (continuous_const.prodMk continuous_id))
    (isOfFinOrder_monoidHom_comp ψ _ hψ) (isOfFinOrder_monoidHom_comp ψ _ hψ)
  refine ⟨χ, e, hμ ▸ isOfFinOrder_monoidHom_comp ψ _ hψ, ⟨hea, fun g => ?_, fun k => ⟨U, fun x hx => ?_⟩⟩, hes⟩
  · rw [hμ, hδ]
    refine (heg g).trans ?_
    rw [← Units.val_mul, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, MonoidHom.inl_apply,
      MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul]
  · rw [heU x hx, norm_zero]; positivity

theorem exists_point (Z : Cmp D c) (hi : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A)) [Module.Finite (WeightDiamondIwasawaAlgebra D c) Z.A]
    (t : Z.A) (ht : t ≠ 0) :
    ∃ (χ : Arith D) (x : Z.A →+* Ql B.p), IsOfFinOrder χ.μ ∧ EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A)) ∧ x t ≠ 0 := by
  obtain ⟨r, hr0, u, hu⟩ := ((Algebra.IsIntegral.isIntegral (R := WeightDiamondIwasawaAlgebra D c) t).isAlgebraic).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ht)
  obtain ⟨χ, e, hμ, he, her⟩ := exists_chi r hr0
  obtain ⟨x, hx⟩ := ArtinGaloisProofs.DescentMatchAlmostAll.exists_ext (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A) hi
    (fun a => Algebra.IsIntegral.isIntegral a) e
  refine ⟨χ, x, hμ, hx.symm ▸ he, fun h => her ?_⟩
  rw [← hx, RingHom.comp_apply, hu, map_mul, h, zero_mul]

end ArtinGaloisProofs.f2_21y
