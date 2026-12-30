import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingChange
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalArtinImage
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld DecompositionGroupAt Ind Ql)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.LocalArtinImage (GalTrans EmbSame PowNbhd LocalArtinKernel LocalGaloisImage SplitE)

theorem units_coe_mul {K : Type} [Field K] (O : ValuationSubring K) {a b : Kˣ} {x y : Oˣ}
    (hx : (a : K) = ((x : O) : K)) (hy : (b : K) = ((y : O) : K)) : ((a * b : Kˣ) : K) = ((x * y : Oˣ) : O) := by
  simp [hx, hy]

theorem units_coe_pow {K : Type} [Field K] (O : ValuationSubring K) {a : Kˣ} {x z : Oˣ} {n : ℕ}
    (hx : (a : K) = ((x : O) : K)) (hz : z ^ n = x) : a = (Units.map O.subtype.toMonoidHom z) ^ n := by
  apply Units.ext
  rw [hx, ← hz]
  simp

section wd
variable {B : Base} {D : Datum B} (A : F0 D) {v : D.P} (r0 : Ref A v)

theorem exists_weil_galois_artin_preimage (ar0 : LocalCorrespondence.ArtinMapFamily) (har0 : LocalCorrespondence.IsArt ar0) (x : (v.1.adicCompletionIntegers D.F)ˣ) :
    ∃ (u : (LocalCorrespondence.lf v.1).W) (g : AbsGaloisRat),
      ((ar0 (LocalCorrespondence.lf v.1) u : (LocalCorrespondence.lf v.1).Kˣ) : (LocalCorrespondence.lf v.1).K) = (x : v.1.adicCompletionIntegers D.F) ∧
      RegularReciprocity.St.IsWeilGroupImage r0.i u g := by
  obtain ⟨u, hu⟩ := (har0 (LocalCorrespondence.lf v.1)).1 (Units.map (v.1.adicCompletionIntegers D.F).subtype.toMonoidHom x)
  obtain ⟨-, hloc⟩ := RegularReciprocity.LocalGlobal₂.locSan
  obtain ⟨-, -, himg, -⟩ := hloc D.F v.1
  obtain ⟨g, ⟨hg, -⟩, -⟩ := himg r0.i r0.hov u
  exact ⟨u, g, by rw [hu]; rfl, hg⟩

theorem key_same (hAK : LocalArtinKernel) (ar0 : LocalCorrespondence.ArtinMapFamily) (har0 : LocalCorrespondence.IsArt ar0) {u1 u2 : (LocalCorrespondence.lf v.1).W} {g1 g2 : AbsGaloisRat}
    (h1 : RegularReciprocity.St.IsWeilGroupImage r0.i u1 g1) (h2 : RegularReciprocity.St.IsWeilGroupImage r0.i u2 g2)
    (he : ((ar0 (LocalCorrespondence.lf v.1) u1 : (LocalCorrespondence.lf v.1).Kˣ) : (LocalCorrespondence.lf v.1).K) = ar0 (LocalCorrespondence.lf v.1) u2) :
    A.a g1 = A.a g2 := by
  have hg1 := gi_H A r0 (img_gi h1)
  have hg2 := gi_H A r0 (img_gi h2)
  have himg := img_mul (img_inv h1) h2
  have har : ar0 (LocalCorrespondence.lf v.1) (u1⁻¹ * u2) = 1 := by
    rw [map_mul, map_inv, Units.ext he, inv_mul_cancel]
  have hsmall : ∀ (ε : ℝ) (hε : 0 < ε), g1⁻¹ * g2 ∈ SmallXiSubgroup A ε hε := by
    intro ε hε
    obtain ⟨n, -, hN⟩ := hAK D.F v.1 ar0 har0 r0.i r0.hov (SmallXiSubgroup A ε hε) (smallXiSubgroup_open A ε hε)
      (fun g hg m hm => smallXiSubgroup_norm A ε hε (gi_H A r0 hg) hm)
      (fun g hg g' hg' => smallXiSubgroup_comm A ε hε (gi_H A r0 hg) (gi_H A r0 hg'))
    exact hN _ _ himg ⟨1, by rw [har, one_pow]⟩
  have ha : A.a (g1⁻¹ * g2) = -A.a g1 + A.a g2 := by rw [a_mul A (inv_mem hg1) hg2, a_inv A hg1]
  funext t
  have h0 : ‖A.a (g1⁻¹ * g2) t‖ = 0 := by
    by_contra hc
    have hpos : 0 < ‖A.a (g1⁻¹ * g2) t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)
    exact lt_irrefl _ ((hsmall _ hpos).2 t)
  rw [norm_eq_zero, ha, Pi.add_apply, Pi.neg_apply] at h0
  exact neg_add_eq_zero.1 h0

variable (ar0 : LocalCorrespondence.ArtinMapFamily) (har0 : LocalCorrespondence.IsArt ar0)

def WeilArtinPreimage (x : (v.1.adicCompletionIntegers D.F)ˣ) : (LocalCorrespondence.lf v.1).W := (exists_weil_galois_artin_preimage A r0 ar0 har0 x).choose
def GaloisArtinPreimage (x : (v.1.adicCompletionIntegers D.F)ˣ) : AbsGaloisRat := (exists_weil_galois_artin_preimage A r0 ar0 har0 x).choose_spec.choose

theorem artinPreimage_spec (x : (v.1.adicCompletionIntegers D.F)ˣ) :
    ((ar0 (LocalCorrespondence.lf v.1) (WeilArtinPreimage A r0 ar0 har0 x) : (LocalCorrespondence.lf v.1).Kˣ) : (LocalCorrespondence.lf v.1).K) = (x : v.1.adicCompletionIntegers D.F) ∧
      RegularReciprocity.St.IsWeilGroupImage r0.i (WeilArtinPreimage A r0 ar0 har0 x) (GaloisArtinPreimage A r0 ar0 har0 x) :=
  (exists_weil_galois_artin_preimage A r0 ar0 har0 x).choose_spec.choose_spec

theorem galoisArtinPreimage_mem_gal (x : (v.1.adicCompletionIntegers D.F)ˣ) : GaloisArtinPreimage A r0 ar0 har0 x ∈ Gal (D.kF ⊔ A.M) :=
  gi_H A r0 (img_gi (artinPreimage_spec A r0 ar0 har0 x).2)

theorem a_galoisArtinPreimage_mul (hAK : LocalArtinKernel) (x y : (v.1.adicCompletionIntegers D.F)ˣ) :
    A.a (GaloisArtinPreimage A r0 ar0 har0 (x * y)) = A.a (GaloisArtinPreimage A r0 ar0 har0 x) + A.a (GaloisArtinPreimage A r0 ar0 har0 y) := by
  have hx := artinPreimage_spec A r0 ar0 har0 x
  have hy := artinPreimage_spec A r0 ar0 har0 y
  have hxy := artinPreimage_spec A r0 ar0 har0 (x * y)
  have e := key_same A r0 hAK ar0 har0 hxy.2 (img_mul hx.2 hy.2) (by
    rw [hxy.1, map_mul]
    exact (units_coe_mul _ hx.1 hy.1).symm)
  rw [e, a_mul A (galoisArtinPreimage_mem_gal A r0 ar0 har0 x) (galoisArtinPreimage_mem_gal A r0 ar0 har0 y)]

def fW (hAK : LocalArtinKernel) : (v.1.adicCompletionIntegers D.F)ˣ →* A.Wax :=
  MonoidHom.mk' (fun x => A.xi (GaloisArtinPreimage A r0 ar0 har0 x)) (fun x y => by
    show Multiplicative.ofAdd (A.a (GaloisArtinPreimage A r0 ar0 har0 (x * y))) =
      Multiplicative.ofAdd (A.a (GaloisArtinPreimage A r0 ar0 har0 x)) * Multiplicative.ofAdd (A.a (GaloisArtinPreimage A r0 ar0 har0 y))
    rw [a_galoisArtinPreimage_mul A r0 ar0 har0 hAK x y]
    rfl)

end wd
end ArtinGaloisProofs.LocalArtinImage
