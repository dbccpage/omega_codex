import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F8R_dense

theorem key {A K L G : Type} [CommRing A] [Field K] [IsAlgClosed K] [CharZero K] [Field L]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (f : A →+* L) (hf : Function.Injective f) (ι : K →+* L) (h : ArtinSoluble.Iwasawa A G) (hh : h ≠ 0) :
    ∃ e : ArtinSoluble.Iwasawa A G →+* L, (∀ a, e (algebraMap A _ a) = f a) ∧
      (∀ g, IsOfFinOrder (e (ArtinSoluble.Iwasawa.of A g))) ∧ e h ≠ 0 := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, ArtinSoluble.Iwasawa.proj U h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (ArtinSoluble.Iwasawa.ext fun U => by rw [hc U, map_zero])
  set Q := G ⧸ U.toSubgroup
  have : Finite Q := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  have : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Q : ℕ) : K) := NeZero.charZero
  let D := Q →* Kˣ
  let v : Q → (D →* L) := fun q => (ι.toMonoidHom.comp (Units.coeHom K)).comp (MonoidHom.eval q)
  have hv : Function.Injective v := by
    intro q r hqr
    by_contra hne
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q K
      (a := q / r) (by simpa [div_eq_one] using hne)
    refine hφ ?_
    have := ι.injective (DFunLike.congr_fun hqr φ)
    rw [map_div, div_eq_one]
    exact Units.ext this
  have li := (linearIndependent_monoidHom D L).comp v hv
  set x := ArtinSoluble.Iwasawa.proj U h with hx
  obtain ⟨φ, hφ⟩ : ∃ φ : D, (x.coeff.sum fun q a => f a * v q φ) ≠ 0 := by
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
  let χ : G →* Lˣ := ((Units.map ι.toMonoidHom).comp φ).comp (QuotientGroup.mk' U.toSubgroup)
  have hχ : ∀ g ∈ U, χ g = 1 := fun g hg => by
    have : (g : Q) = 1 := (QuotientGroup.eq_one_iff g).2 hg
    show Units.map (ι : K →* L) (φ (g : Q)) = 1
    rw [this, map_one, map_one]
  refine ⟨(ArtinSoluble.Iwasawa.evalLevel f χ U hχ).comp (ArtinSoluble.Iwasawa.proj U).toRingHom, fun a => ?_, fun g => ?_, ?_⟩
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ (ArtinSoluble.Iwasawa.proj U (algebraMap A _ a)) = f a
    rw [ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.evalLevel_single]; simp
  · change IsOfFinOrder (ArtinSoluble.Iwasawa.evalLevel f χ U hχ (ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of A g)))
    rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.evalLevel_single, map_one, one_mul]
    exact ((ι.toMonoidHom.comp (Units.coeHom K)).comp φ).isOfFinOrder (isOfFinOrder_of_finite (g : Q))
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ x ≠ 0
    refine fun he => hφ (Eq.trans ?_ he)
    have : x = x.coeff.sum fun q a => MonoidAlgebra.single q a := (MonoidAlgebra.sum_coeff_single x).symm
    conv_rhs => rw [this]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | _ g => rw [ArtinSoluble.Iwasawa.evalLevel_single]; rfl

end ArtinGaloisProofs.F8R_dense

theorem ArtinGalois.Fam.densityImplication_holds : ArtinGalois.Fam.DensityImplication := by
  unfold ArtinGalois.Fam.DensityImplication ArtinGalois.Fam.FinOrderCharsZariskiDense
  intro _ _ B c m
  have := B.fp
  refine ⟨fun h hh => ArtinGaloisProofs.F8R_dense.key (K := DworkFamily.St.Ql B.p) (ArtinGalois.Fam.Oof B c.Ep).subtype Subtype.val_injective (RingHom.id _) h hh,
    fun h hh => ?_⟩
  exact ArtinGaloisProofs.F8R_dense.key (K := DworkFamily.St.Ql B.p) (ArtinGalois.Fam.WW (ArtinGalois.Fam.Oof B c.Ep)).subtype Subtype.val_injective (ArtinGalois.Fam.cstQ B.p) h hh
