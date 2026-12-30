import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.MarkUnit
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.FamilyClosed
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.ClosedPhi
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.An.Block ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.EF.Sh

theorem charpolyRev_map {R R' : Type} [CommRing R] [CommRing R'] [Nontrivial R'] {n : Type} [DecidableEq n] [Fintype n]
    (M : Matrix n n R) (f : R →+* R') : (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Matrix.charpoly_map, Polynomial.reverse, Polynomial.reverse,
    (Matrix.charpoly_monic M).natDegree_map f, Polynomial.reflect_map]

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫)

theorem exists_marks {E : PField p} (B : EveryFieldAutomorphy.Dom E) (m : EveryFieldAutomorphy.InV D → Fin D.N → B.Pt → PadicAlgCl p)
    (hm : ∀ v i, B.IsMark (m v i)) :
    ∃ (e c : ℕ) (x : V.ι → Fin D.N → B), (∀ u i, x u i ∣ (p : B) ^ c) ∧
      ∀ (b : B.Pt) u i, b.f (x u i) * m (V.idx u) i b = p ^ e * V.q u ^ (V.𝒱.hw i + i.rev) := by
  choose k c a hka hac using fun v i => ArtinAllFieldsProofs.InducedTowerSupport.mark_dvd B (hm v i)
  choose a' ha' using fun v i => exists_eq_mul_right_of_dvd (hac v i)
  let C := Finset.univ.sup fun ui : V.ι × Fin D.N => c (V.idx ui.1) ui.2
  have hC : ∀ u i, c (V.idx u) i ≤ C := fun u i =>
    Finset.le_sup (f := fun ui : V.ι × Fin D.N => c (V.idx ui.1) ui.2) (Finset.mem_univ (u, i))
  let x : V.ι → Fin D.N → B := fun u i =>
    a' (V.idx u) i * (p : B) ^ (k (V.idx u) i + (C - c (V.idx u) i)) * (V.q u : B) ^ (V.𝒱.hw i + i.rev)
  let r : V.ι → ℕ := fun u => ArtinSoluble.Place.resDeg D.K.G (↑↑(V.idx u) : D.K.Prime).place
  let t : V.ι → Fin D.N → ℕ := fun u i =>
    c (V.idx u) i + (k (V.idx u) i + (C - c (V.idx u) i)) + r u * (V.𝒱.hw i + i.rev)
  let T := Finset.univ.sup fun ui : V.ι × Fin D.N => t ui.1 ui.2
  refine ⟨C, T, x, fun u i => ?_, fun b u i => ?_⟩
  · have h1 : x u i ∣ (p : B) ^ t u i := by
      have hq : (V.q u : B) = (p : B) ^ r u := by rw [V.q_eq u, Nat.cast_pow]
      have ha : a' (V.idx u) i ∣ (p : B) ^ c (V.idx u) i := Dvd.intro_left _ (ha' (V.idx u) i).symm
      simp only [x, t, hq, ← pow_mul, pow_add]
      exact mul_dvd_mul (mul_dvd_mul ha dvd_rfl) (dvd_of_eq (by rw [← pow_add, ← mul_add]))
    exact h1.trans (pow_dvd_pow _ (Finset.le_sup (f := fun ui : V.ι × Fin D.N => t ui.1 ui.2) (Finset.mem_univ (u, i))))
  · have e1 := congrArg b.f (ha' (V.idx u) i)
    rw [map_pow, map_natCast, map_mul] at e1
    have hCc : (p : PadicAlgCl p) ^ C = p ^ c (V.idx u) i * p ^ (C - c (V.idx u) i) := by
      rw [← pow_add, Nat.add_sub_cancel' (hC _ _)]
    simp only [x, map_mul, map_pow, map_natCast]
    rw [hCc, e1, ← hka]
    ring


theorem occurs_iff_occursAt {S : D.K.Lev} {δ : EveryFieldAutomorphy.Chars D (PadicAlgCl p)} {ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)}
    {η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p} (L : V.Lift S δ ρ η)
    (π : ∀ (R : Type) [CommRing R], (L.B →+* R) → RepCochainComplex R (ArtinAllFields.Cx.GA 𝔫.K D.N))
    (c : {v : D.K.Prime // v ∉ S.primes} × ℕ → L.B)
    (hc : ∀ a, L.b.f (c a) = (ρ (ArtinAllFields.Gal.frob a.1.1)).charpolyRev.coeff a.2) :
    L.HeckePolynomialsOccur π ↔ EigenvaluesOccurAt L.y.st ((𝔫.blkWild L.y.st V.blk).obj fun i => π (TruncatedStageRing L.B i.1) (algebraMap _ _))
      (fun a => 𝔫.hecke D.N S (TruncatedStageRing L.B) a.1.1 a.2) c L.b L.f := by
  unfold Lift.HeckePolynomialsOccur EigenvaluesOccurAt
  simp only [Prod.forall, Subtype.forall, hc]

end ArtinAllFieldsProofs.InducedTowerSupport.ClosedPhi
