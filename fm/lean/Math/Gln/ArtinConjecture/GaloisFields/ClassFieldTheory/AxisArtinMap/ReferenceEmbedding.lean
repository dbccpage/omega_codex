import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.AdditiveCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalArtinImage
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld DecompositionGroupAt Ind Ql)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.LocalArtinImage (GalTrans EmbSame PowNbhd LocalArtinKernel LocalGaloisImage SplitE)

variable {B : Base} {D : Datum B}

theorem P_sub (A : F0 D) (v : RamanujanSelberg.Pl D.F) (hv : v ∈ D.P) : ∃ w : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w v ∧ PlaceLiesAbove w D.vv := by
  have h := hv
  simp only [Datum.P, A.usesPlaceSet, if_true] at h
  obtain ⟨w, h1, -, h3⟩ := h
  exact ⟨w, h1, h3⟩

theorem p_mem_of_liesOver {w : RamanujanSelberg.Pl D.kF} {v : RamanujanSelberg.Pl D.F} (h1 : PlaceLiesAbove w v) (h3 : PlaceLiesAbove w D.vv) :
    (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  obtain ⟨P1, -, e1, f1⟩ := h1
  obtain ⟨P2, -, e2, f2⟩ := h3
  have hp2 : (B.p : Zb) ∈ P2 := by
    rw [← natCast_mem_under D.kk, f2]; exact D.hvv
  have h4 : (B.p : 𝓞 D.kF) ∈ P1.under (𝓞 D.kF) := by
    rw [e1, ← e2, natCast_mem_under]; exact hp2
  rw [natCast_mem_under] at h4
  rw [← f1, natCast_mem_under]; exact h4

theorem P_finite (A : F0 D) : D.P.Finite := by
  apply D.S0.finite_toSet.subset
  intro v hv
  obtain ⟨w, h1, h3⟩ := P_sub A v hv
  exact D.hS0 v (p_mem_of_liesOver h1 h3)

structure Ref (A : F0 D) (v : D.P) where
  i : Qb →+* (LocalCorrespondence.lf v.1).Kb
  j : Qb →+* Ql B.p
  P : Ideal Zb
  Pw : Ideal Zb
  hov : RegularReciprocity.St.Over v.1 i
  same : RegularReciprocity.St.InduceSamePrime i j P
  small : LieOverSamePlace A.Gv P A.Pv
  max : P.IsMaximal
  pw : Lies Pw D.vv
  kf : LieOverSamePlace D.kF Pw P
  uniq : ∀ P'', P''.IsMaximal → LieOverSamePlace D.kF Pw P'' → LieOverSamePlace A.Gv P'' A.Pv → LieOverSamePlace (D.kF ⊔ A.M) P P''
  underF : P.under (𝓞 D.F) = v.1.asIdeal

theorem nonempty_referenceEmbedding (hGT : GalTrans) (A : F0 D) (v : D.P) : Nonempty (Ref A v) := by
  obtain ⟨w, h1, h3⟩ := P_sub A v.1 v.2
  have hp := p_mem_of_liesOver h1 h3
  obtain ⟨P1, -, e1, f1⟩ := h1
  obtain ⟨Pw, hPw, e2, f2⟩ := h3
  obtain ⟨P', hP', hk, hg, hu⟩ := A.small Pw ⟨hPw, f2⟩
  have hP'F : P'.under (𝓞 D.F) = v.1.asIdeal :=
    (under_tower F_le_kF (hk.symm.trans (e2.trans e1.symm))).trans f1
  obtain ⟨-, hloc⟩ := RegularReciprocity.LocalGlobal₂.locSan
  obtain ⟨-, ⟨i0, hi0⟩, -, -, hpc⟩ := hloc D.F v.1
  obtain ⟨j, Pj, ⟨hInd, hnorm⟩, hvPj, -⟩ := hpc B.p i0 hi0 hp
  have := ind_prime hInd
  have hPjmax : Pj.IsMaximal := max_of_prime_under D.F (by rw [← hvPj]; exact v.1.isMaximal)
  obtain ⟨τ, hτ, hτP⟩ := hGT D.F inferInstance Pj P' hPjmax hP' (hvPj.symm.trans hP'F.symm)
  have key : ∀ z : Zb, z ∈ P' ↔ τ⁻¹ • z ∈ Pj := by
    intro z; rw [← hτP, mem_smul_iff]
  have hτ' : τ⁻¹ ∈ Gal D.F := inv_mem hτ
  exact ⟨{
    i := i0.comp (τ⁻¹ : AbsGaloisRat)
    j := j.comp (τ⁻¹ : AbsGaloisRat)
    P := P'
    Pw := Pw
    hov := fun a => by
      show i0 (τ⁻¹ (a : Qb)) = _
      rw [(gal_iff _ _).1 hτ' a a.2]
      exact hi0 a
    same := ⟨fun z => (key z).trans (hInd _), fun z => (key z).trans (hnorm _)⟩
    small := hg
    max := hP'
    pw := ⟨hPw, f2⟩
    kf := hk
    uniq := hu
    underF := hP'F }⟩

theorem rel_exists (A : F0 D) {v : D.P} (r0 : Ref A v) (ar : LocalCorrespondence.ArtinMapFamily) (har : LocalCorrespondence.IsArt ar)
    (x : (v.1.adicCompletionIntegers D.F)ˣ) : ∃ y, AxisClassFieldTheory.Rel A ar v x y := by
  obtain ⟨u, hu⟩ := (har (LocalCorrespondence.lf v.1)).1 (Units.map (v.1.adicCompletionIntegers D.F).subtype.toMonoidHom x)
  obtain ⟨-, hloc⟩ := RegularReciprocity.LocalGlobal₂.locSan
  obtain ⟨-, -, himg, -⟩ := hloc D.F v.1
  obtain ⟨g, ⟨hg, -⟩, -⟩ := himg r0.i r0.hov u
  exact ⟨A.xi g, r0.i, r0.j, r0.P, u, g, r0.hov, r0.same, r0.small, hg, by rw [hu]; rfl, rfl⟩

theorem locTot (hGT : GalTrans) : AxisClassFieldTheory.LocTot := by
  intro B D A _
  refine ⟨P_finite A, fun ar ε r hL v x => ?_⟩
  obtain ⟨r0⟩ := nonempty_referenceEmbedding hGT A v
  exact rel_exists A r0 ar hL.1 x

end ArtinGaloisProofs.LocalArtinImage
