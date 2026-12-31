import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.CohenMacaulayCoefficients
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems

namespace ArtinSoluble.R
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] (C : X.LagrangianModules) (K : D.Cover X.toSliceRing 5)
  (ℭ : Type) [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ] [CA.IsBigCM (Iwasawa X.Λ D.Γ) ℭ]

theorem Setting.frame_isNormalPGroupFrame (D : Setting p) [D.Strict] (n : ℕ) (lam : ℤ_[p]ˣ) : (D.frame n lam).Ok p where
  normal L := (inferInstance : L.L.sub.Normal)
  finite L := @Subgroup.finiteIndex_of_finite_quotient _ _ L.L.sub (inferInstance : Finite L.L.Gal)
  le h := h.le
  pgroup {B L} _ := QuotientGroup.forall_mk.2 fun g => L.L.exists_pow_toGal_eq_one.imp fun k h =>
    (QuotientGroup.eq_one_iff (g ^ p ^ k)).2 (L.L.toGal_eq_one.1 ((map_pow _ _ _).trans (h g.1 (B.L.le_Kω g.2))))

theorem Slice.LagrangianModules.exists_complexes :
    ∃ Z : Complexes (D.frame X.n C.relabel.lam) ((maximalIdeal (Iwasawa X.Λ D.Γ)).map (algebraMap _ ℭ)),
      ∀ t (a : (K.probing X.n).Stage), (Z.matrix t a.L).From (((C.glue K).tri (.hat _ K.lift ℭ)).S t) a := by
  have := Big.torsionFree (Iwasawa X.Λ D.Γ) ℭ
  have h := Big.ringHyp D X.toSliceRing ℭ
  obtain ⟨T⟩ := C.glue_truth K ℭ
  exact Tri.exists_complexes (D.frame_isNormalPGroupFrame X.n C.relabel.lam) (fun _ _ h _ hg => h hg) (Ideal.mem_of_dvd _ h.dvd (Big.base ℭ K).mem)
    ((C.glue_hyp K C.relabel.lam).raw h (C.glue_models K ℭ)) T

end ArtinSoluble.R
