import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.FamilyLift
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.FamilyClosed
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Ultrapower
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.HeckeCommutation
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.AlgebraicOccurrence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.An.Block ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.EF.Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫) {S : D.K.Lev}

theorem closed_psi_of (deep : S.IsDeep) {E₀ : PField p} (hE : ∀ u, IntermediateField.normalClosure ℚ_[p] (V.𝒦 u) (PadicAlgCl p) ≤ E₀) (𝒱' : Weight D.N)
    (hT : ∀ {R : ℕ → Type} [∀ n, CommRing (R n)], (∀ n, IsNilpotent (p : R n)) →
      ∀ j : (i : ArtinAllFields.Pat.StageIndex₂) → (u : V.ι) → NormalClosureIntegers (V.𝒦 u) →+* R i.1, Sh.IsTest p V.set fun i => Sh.one.obj (V.ind (V.alg' 𝒱' (j i))))
    (hS : ∀ {R : ℕ → Type} [∀ n, CommRing (R n)], (∀ n, IsNilpotent (p : R n)) →
      ∀ j : (i : ArtinAllFields.Pat.StageIndex₂) → (u : V.ι) → NormalClosureIntegers (V.𝒦 u) →+* R i.1, Sh.IsSlope p V.set 1 fun i => Sh.one.obj (V.ind (V.alg' 𝒱' (j i))))
    (hiff : ∀ {δ ρ η} (L : V.Lift S δ ρ η), V.Ψ S 𝒱' δ ρ η ↔ L.HeckePolynomialsOccur fun _ _ r => Sh.one.obj (V.ind (V.alg' 𝒱' fun u => r.comp (L.j u)))) :
    EveryFieldAutomorphy.Closed D S E₀ fun _ _ => V.Ψ S 𝒱' := by
  intro E hE₀ B P w m δ hP _ _ hδ hZ b
  beta_reduce at hZ ⊢
  obtain ⟨alg, j, y, hsm, hpt⟩ := exists_family V deep hE hE₀ B P δ hP hδ (fun b => (V.Ψ S 𝒱').SupportContains δ P b.f) hZ
    (fun b hb => let ⟨L, _⟩ := hb; ⟨L⟩)
  let φ : B.R →+* ArtinAllFields.Pat.OO B.R := (ArtinAllFields.Pat.ultraLimitHom B.R).comp (Pi.constRingHom ArtinAllFields.Pat.StageIndex₂ B.R)
  let e : B.R ≃+* ArtinAllFields.Pat.OO B.R := RingEquiv.ofBijective φ (ultrapower_diagonal_bijective B)
  let L : ∀ b : B.Pt, V.Lift S (fun v g i => b.f (δ v g i)) (P.map b.f).x (P.map b.f).η := fun b =>
    { E := E, B := B, alg := alg, b := b, f := b.f.comp e.symm.toRingHom
      f_eq := fun a => by
        show b.f (e.symm (e a)) = b.f a
        rw [e.symm_apply_apply]
      j := j, j_eq := (hpt b).1, y := y, small := hsm, δ_eq := (hpt b).2.1, tame := (hpt b).2.2 }
  let ι : Type := {v : D.K.Prime // v ∉ S.primes} × ℕ
  let T : ι → 𝔫.Ops D.N S (TruncatedStageRing B.R) := fun a => 𝔫.hecke D.N S (TruncatedStageRing B.R) a.1.1 a.2
  let c : ι → B.R := fun a => (P.x (ArtinAllFields.Gal.frob a.1.1)).charpolyRev.coeff a.2
  have hc : ∀ (b : B.Pt) (a : ι), b.f (c a) = ((P.map b.f).x (ArtinAllFields.Gal.frob a.1.1)).charpolyRev.coeff a.2 := by
    intro b a
    have map : ∀ X : Matrix (Fin D.N) (Fin D.N) B.R, (X.map b.f).charpolyRev = X.charpolyRev.map b.f := by
      intro X
      rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det, map_sub, map_one]
      congr 2; ext1; simp
    simp only [c, EveryFieldAutomorphy.Sol.map_x, map, Polynomial.coeff_map]
  let π : Tower D.N 𝔫.K (TruncatedStageRing B.R) := fun i => Sh.one.obj (V.ind (V.alg' 𝒱' fun u => (algebraMap B.R (TruncatedStageRing B.R i.1)).comp (j u)))
  let W : Tower D.N 𝔫.K (TruncatedStageRing B.R) := (𝔫.blkWild y.st V.blk).obj π
  have key : ∀ b : B.Pt, (L b).HeckePolynomialsOccur (fun _ _ r => Sh.one.obj (V.ind (V.alg' 𝒱' fun u => r.comp ((L b).j u)))) ↔
      EigenvaluesOccurAt y.st W T c b (L b).f :=
    fun b => ClosedPsi.occurs_iff_occursAt_algebraic (L b) _ c (hc b)
  have nil : ∀ n, IsNilpotent ((p : TruncatedStageRing B.R n)) := fun n => (isSt_st (EveryFieldAutomorphy.Dom.p_nonunit B) n).nil
  have hFin : 𝔫.IsFin y.st (p ^ 0) W :=
    Num.IsFin.blk V.blk π 0 V.set_le (IsTest.isTower 𝔫 (hT nil fun i u => (algebraMap B.R (TruncatedStageRing B.R i.1)).comp (j u)))
      (by rw [pow_zero]; exact hS nil fun i u => (algebraMap B.R (TruncatedStageRing B.R i.1)).comp (j u))
  have hOk : y.st.Ok := hsm.ok deep (EveryFieldAutomorphy.Dom.p_nonunit B)
  have hocc : ∀ b : B.Pt, (V.Ψ S 𝒱').SupportContains δ P b.f → ∃ f : ArtinAllFields.Pat.OO B.R →+* PadicAlgCl p,
      (∀ a, f (ArtinAllFields.Pat.ultraLimitHom B.R fun _ => a) = b.f a) ∧ EigenvaluesOccurAt y.st W T c b f :=
    fun b hb => ⟨(L b).f, (L b).f_eq, (key b).1 ((hiff (L b)).1 hb)⟩
  exact (hiff (L b)).2 ((key b).2 (family_closed B hFin hOk T (fun a a' => hecke_comm 𝔫 S _ ⊥ _ a.1.1 a'.1.1 a.2 a'.2)
    c _ hZ hocc b (L b).f (L b).f_eq))

end ArtinAllFieldsProofs.InducedTowerSupport
