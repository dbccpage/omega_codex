import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EffacementAlongTower
open ArtinAllFields ArtinAllFields.EisensteinLadder ArtinSoluble IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O]
  {Th : Theory E O} {n : ℕ}

theorem ok_of_le_of_le {N : ℕ} {S T B : F.Lev} {v : HVar p N} (l₁ : S ≤ T) (l₂ : T ≤ B) (a : v.Ok S) (b : v.Ok B) : v.Ok T := by
  cases v with
  | hecke w i => exact fun e => b (l₂ e)
  | sym w g i => exact ⟨l₁ a.1, a.2⟩

theorem eval_congr {σ R : Type} [CommRing R] (h : MvPolynomial σ ℤ) {a b : σ → R} (e : ∀ v ∈ h.vars, a v = b v) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) a h = MvPolynomial.eval₂Hom (Int.castRingHom R) b h :=
  MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => e v hv) rfl

theorem eval_map {σ R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (a : σ → R) (h : MvPolynomial σ ℤ) :
    g (MvPolynomial.eval₂Hom (Int.castRingHom R) a h) = MvPolynomial.eval₂Hom (Int.castRingHom R') (fun v => g (a v)) h := by
  rw [MvPolynomial.map_eval₂Hom, RingHom.eq_intCast' (g.comp (Int.castRingHom R))]

omit [IsCoef p O] in
theorem locPoly_map {N : ℕ} {T : F.Lev} {R R' : Type} [CommRing R] [CommRing R'] (x : Pt O (T.Tor N) R) (g : R →+* R')
    (w : Place p) (a : 𝔾 p) : T.locPoly (x.map g) w a = (T.locPoly x w a).map g := by
  simp [Fld.Lev.locPoly, Polynomial.map_prod]

omit [IsCoef p O] in
theorem locPoly_pull {N : ℕ} {T : F.Lev} {S' : F'.Lev} (le : F' ≤ F) {R : Type} [CommRing R] (x : Pt O (T.Tor N) R)
    {w : Place p} {a : 𝔾 p} (hw : w ∈ S') (ha : a ∈ F'.G) :
    S'.locPoly (x.pull (S'.toTor T N le)) w a = T.locPoly x w a := by
  simp [Fld.Lev.locPoly, Fld.Lev.toTor, Fld.Lev.levelNormHom_loc _ _ le hw ha]

theorem heckeFamily_isAdmissibleFamily (H : Hyp Th n) {S T : F.Lev} {h : MvPolynomial (HVar p (n + 2)) ℤ}
    (ok : ∀ v ∈ h.vars, v.Ok S ∧ v.Ok T) : Fam.Ok Th (heckeFam F Th h) S T where
  map := fun V l₁ l₂ {R R'} _ _ _ _ x g hx hg => by
    simp only [heckeFam, eval_map]
    refine eval_congr h fun v hv => ?_
    have := ok_of_le_of_le l₁ l₂ (ok v hv).1 (ok v hv).2
    cases v with
    | hecke w i =>
      have e := (H.one.atLevel hx.large (n + 1)).hecke_map x g hx.on.near hg w this
      simp [Theory.heckeVariableValue, e]
    | sym w a i => simp [Theory.heckeVariableValue, locPoly_map]
  adm := fun V l₁ l₂ {R} _ _ x _ _ => by
    simp only [heckeFam, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    refine sum_mem fun d hd => mul_mem (intCast_mem _ _) (prod_mem fun v hv => pow_mem ?_ _)
    have hv' : v ∈ h.vars := (MvPolynomial.mem_vars v).2 ⟨d, hd, hv⟩
    exact Subring.subset_closure (.inl (.inl ⟨v, ok_of_le_of_le l₁ l₂ (ok v hv').1 (ok v hv').2, fun _ => trivial, rfl⟩))
  lower := fun U V l₁ l₂ l₃ {R} _ _ x hx hu hx₀ => by
    refine eval_congr h fun v hv => ?_
    have hU := ok_of_le_of_le l₁ (l₂.trans l₃) (ok v hv).1 (ok v hv).2
    have hV := ok_of_le_of_le (l₁.trans l₂) l₃ (ok v hv).1 (ok v hv).2
    cases v with
    | hecke w i =>
      have e := (H.two.levels hx₀.large hx.large l₂ x hx.on.near hu _ rfl hx₀.on.near).hecke hx.on w hV
      simp [Theory.heckeVariableValue, e]
    | sym w a i =>
      simp [Theory.heckeVariableValue, locPoly_pull le_rfl x hU.1 hU.2.2]

theorem heckeFam_isPull (H : Hyp Th n) {h : MvPolynomial (HVar p (n + 2)) ℤ} {S : F.Lev} {S' : F'.Lev}
    {ψ : F.G → ZMod p} (hs : S.HasStep S' ψ) (ok : ∀ v ∈ h.vars, v.Ok S ∧ v.Ok S' ∧ v.place.Split F.G F'.G) :
    Fam.IsPull Th (heckeFam F Th h) (heckeFam F' Th h) hs := by
  intro R _ _ x hx ht hx'
  refine eval_congr h fun v hv => ?_
  obtain ⟨a, b, c⟩ := ok v hv
  cases v with
  | hecke w i =>
    have e := (H.two.baseChange hs x hx.on ht _ rfl hx'.on.near.seed).2 w a c
    simp [Theory.heckeVariableValue, e]
  | sym w g i =>
    simp [Theory.heckeVariableValue, locPoly_pull hs.step.le x b.1 b.2.2]

end ArtinAllFieldsProofs.EffacementAlongTower
