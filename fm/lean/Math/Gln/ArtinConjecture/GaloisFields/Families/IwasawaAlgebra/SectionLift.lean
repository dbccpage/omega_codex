import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.UltrafilterLimits
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_S
open ArtinSoluble ArtinSoluble.Iwasawa
variable {p : ℕ} {O W Δ Υ : Type} [CommRing O] [CommGroup W] [TopologicalSpace W] [CommGroup Δ] [TopologicalSpace Δ]
  [CommGroup Υ]

variable (O W Δ) in
def inl' : Iwasawa O W →+* Iwasawa O (W × Δ) :=
  ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) (MonoidHom.inl _ _) (Continuous.prodMk_left 1)

theorem inl'_algebraMap (a : O) : inl' O W Δ (algebraMap O _ a) = algebraMap O _ a := by
  simp [inl', ArtinGalois.Fam.iwasawaAlgebraMap]

theorem inl'_of (w : W) : inl' O W Δ (of O w) = of O (w, 1) := by
  simp [inl', ArtinGalois.Fam.iwasawaAlgebraMap]
  rfl

variable (O W) in
def iwasawaSectionLift (sec : Υ → Δ) : MonoidAlgebra (Iwasawa O W) Υ →+ Iwasawa O (W × Δ) :=
  MonoidAlgebra.liftNC (inl' O W Δ).toAddMonoidHom fun d => of O (1, sec d)

theorem iwasawaSectionLift_single (sec : Υ → Δ) (d : Υ) (a : Iwasawa O W) :
    iwasawaSectionLift O W sec (MonoidAlgebra.single d a) = inl' O W Δ a * of O (1, sec d) :=
  MonoidAlgebra.liftNC_single _ _ _ _

theorem iwasawaSectionLift_eq_sum [Fintype Υ] (sec : Υ → Δ) (s : MonoidAlgebra (Iwasawa O W) Υ) :
    iwasawaSectionLift O W sec s = ∑ e : Υ, inl' O W Δ (s.coeff e) * of O (1, sec e) := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib, hx, hy]
  | single d a =>
    rw [iwasawaSectionLift_single, Finset.sum_eq_single d]
    · simp
    · intro e _ he; simp [Finsupp.single_apply, Ne.symm he]
    · simp

variable (φ : Δ →* Υ) (sec : Υ → Δ) (hsec : ∀ d, φ (sec d) = d)
include hsec

theorem mk_sec {U : OpenSubgroup (W × Δ)} (h : ∀ g : Δ, φ g = 1 → ((1, g) : W × Δ) ∈ U) (g : Δ) :
    (((1, sec (φ g)) : W × Δ) : (W × Δ) ⧸ U.toSubgroup) = ((1, g) : W × Δ) := by
  refine QuotientGroup.eq.2 ?_
  have := h ((sec (φ g))⁻¹ * g) (by rw [map_mul, map_inv, hsec, inv_mul_cancel])
  simpa [Prod.inv_mk, Prod.mk_mul_mk] using this

def levelSectionLift (U : OpenSubgroup (W × Δ)) (h : ∀ g : Δ, φ g = 1 → ((1, g) : W × Δ) ∈ U) :
    MonoidAlgebra (Iwasawa O W) Υ →+* Level O U :=
  MonoidAlgebra.liftNCRingHom ((proj U).toRingHom.comp (inl' O W Δ))
    { toFun := fun d => proj U (of O (1, sec d))
      map_one' := by
        rw [proj_of, ← map_one φ, mk_sec φ sec hsec h]
        exact MonoidAlgebra.one_def.symm
      map_mul' := fun d d' => by
        rw [← map_mul, ← map_mul, proj_of, proj_of]
        congr 1
        conv_lhs => rw [← hsec d, ← hsec d', ← map_mul, mk_sec φ sec hsec h]
        simp [Prod.mk_mul_mk] }
    fun _ _ => Commute.all _ _

theorem levelSectionLift_single {U : OpenSubgroup (W × Δ)} (h : ∀ g : Δ, φ g = 1 → ((1, g) : W × Δ) ∈ U) (d : Υ)
    (a : Iwasawa O W) :
    levelSectionLift φ sec hsec U h (MonoidAlgebra.single d a) = proj U (inl' O W Δ a) * proj U (of O (1, sec d)) :=
  MonoidAlgebra.liftNC_single _ _ _ _

theorem proj_iwasawaSectionLift {U : OpenSubgroup (W × Δ)} (h : ∀ g : Δ, φ g = 1 → ((1, g) : W × Δ) ∈ U)
    (s : MonoidAlgebra (Iwasawa O W) Υ) : proj U (iwasawaSectionLift O W sec s) = levelSectionLift φ sec hsec U h s := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single d a => rw [iwasawaSectionLift_single, levelSectionLift_single, map_mul]

omit hsec
variable [IsFiniteZpModule p W] [IsFiniteZpModule p Δ] [PComplete p O] (hop : IsOpen (φ.ker : Set Δ))

variable (O W) in
def iwasawaProductReduction : Iwasawa O (W × Δ) →+* MonoidAlgebra (Iwasawa O W) Υ :=
  (toGroupRing (Iwasawa O W) φ hop).toRingHom.comp (prodEquiv O W Δ).toAlgHom.toRingHom

theorem iwasawaProductReduction_of (g : W × Δ) : iwasawaProductReduction O W φ hop (of O g) = MonoidAlgebra.single (φ g.2) (of O g.1) := by
  show toGroupRing _ _ _ (prodEquiv O W Δ (of O g)) = _
  rw [prodEquiv_of, map_mul, AlgHom.commutes, toGroupRing_of]
  simp

theorem iwasawaProductReduction_algebraMap (a : O) :
    iwasawaProductReduction O W φ hop (algebraMap O _ a) = MonoidAlgebra.single 1 (algebraMap O (Iwasawa O W) a) := by
  show toGroupRing _ _ _ (prodEquiv O W Δ (algebraMap O _ a)) = _
  rw [AlgEquiv.commutes, ArtinSoluble.Iwasawa.algebraMap_apply (A := Iwasawa O W), AlgHom.commutes]
  rfl

include hsec in
theorem proj_sectionLift_productReduction [IsFiniteZpModule p (W × Δ)] {U : OpenSubgroup (W × Δ)}
    (h : ∀ g : Δ, φ g = 1 → ((1, g) : W × Δ) ∈ U) (x : Iwasawa O (W × Δ)) :
    proj U (iwasawaSectionLift O W sec (iwasawaProductReduction O W φ hop x)) = proj U x := by
  rw [proj_iwasawaSectionLift φ sec hsec h]
  refine eq_comp_proj ((levelSectionLift φ sec hsec U h).comp (iwasawaProductReduction O W φ hop)) U (RingHom.id _) (fun a => ?_) (fun g => ?_) x
  · rw [RingHom.comp_apply, RingHom.id_apply, iwasawaProductReduction_algebraMap, levelSectionLift_single, inl'_algebraMap, proj_of,
      ← map_one φ, mk_sec φ sec hsec h, ← proj_of, ← map_mul, ← Prod.one_eq_mk, map_one, mul_one]
  · rw [RingHom.comp_apply, RingHom.id_apply, iwasawaProductReduction_of, levelSectionLift_single, inl'_of,
      proj_of (g := (1, sec (φ g.2))), mk_sec φ sec hsec h, ← proj_of, ← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

end ArtinGaloisProofs.F8R_S
