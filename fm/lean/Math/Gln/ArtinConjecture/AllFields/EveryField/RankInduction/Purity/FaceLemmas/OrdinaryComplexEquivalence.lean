import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CriticalTestBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.TransportLemmas.WildCharacters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.NumberedRootTwist
open CategoryTheory Sh _root_.ArtinAllFields.Cx InductionComplexes
variable {p N M : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra ℤ_[p] (R' j)]
  {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {y z : Datum N (StageRingProduct R) S}

theorem disc_dvd {y : Datum N A S} {z : Datum M A S} (ix : Fin M ↪ Fin N) (h : ∀ i, z.δ i = y.δ (ix i)) : z.disc ∣ y.disc := Finset.prod_dvd_prod_of_dvd _ _ fun v _ => by
  simpa [h] using Finset.prod_dvd_prod_of_subset (Finset.univ.offDiag.map (ix.prodMap ix)) Finset.univ.offDiag (fun i => (y.δ i.1 v.φ).1 - y.δ i.2 v.φ) (Finset.forall_mem_map.2 (by simp))

theorem padicInt_ringHom_ext_of_isNilpotent (nil : IsNilpotent (p : A)) (f g : ℤ_[p] →+* A) (t) : f t = g t := by
  obtain ⟨n, z⟩ := nil
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (t.appr_spec n)
  rw [sub_eq_iff_eq_add.1 e]; simp [z]

theorem ordWild_same (ok : y.Ok) (ok' : z.Ok) (h : y.Same z) : D.ordWild y = D.ordWild z := funext fun i => by
  have k (i a) : y.δ i (D.toH S a) = z.δ i (D.toH S a) := by
    rw [FixedFieldPlaces.wildPartLimit_apply, D.lim_part S fun _ => wild p D.K]; simp only [(D.stagePlace_wild _ _).1, Filter.eventually_const, h.δ]
  have e : D.X.wt (wild p _) (D.stageCharacter₂ y i) = D.X.wt (wild p _) (D.stageCharacter₂ z i) := Finset.prod_congr rfl fun _ _ => MonoidHom.ext fun t => by
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, D.stageCharacter_part_wild ok, D.stageCharacter_part_wild ok', Datum.map, k]
  exact congrArg (fun 𝔅 => Sh.one.obj ((ind 𝔅).obj (.trivial (R i.1) Unit (R i.1)))) (by rw [psRel, psRel, e])

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.ordWild Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd

theorem equiv_ord {z : Datum N (StageRingProduct R') S} (ok : y.Ok) (ok' : z.Ok) (nb : z.Numbered) (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) (same : z.Same (y.map (sqMap φ))) {x} {x' : StageRingProduct R' →+* A}
    (ae : FactorsThroughGerm x') (e : x = x'.comp (sqMap φ)) (un : IsUnit (p * x' z.disc)) {τ} (hτ : τ = D.ordWild y) : ∃ e : HomotopyEquiv ((D.cx S x ⊥).obj ((D.sharp y).obj τ)) (D.patchedFlagComplex x' ⊥ z),
      ∀ X : D.Ops N S R, ArtinAllFields.OperatorCalculus.Htpy ((D.op x ⊥ X).app _ ≫ e.hom) (e.hom ≫ D.patchedOperatorEnd _ _ (D.push S φ X) _) := by
  subst hτ
  have := ok'.ring
  obtain ⟨a, ha, -⟩ := (eqv_change ok (isUnit_of_mul_isUnit_left un) ae e ⟨0, .ord⟩ (D.nonempty_baseChange_ordWild φ ok)).symm
  obtain ⟨c, k, hc, iso⟩ := D.compare_ord ok' ae (.inl rfl) nb
  have key {Z} (h : (D.sharp z).obj (D.ordWild z) = Z) : Eqv (fun X : D.Ops N S R => (D.op x' ⊥ (D.push S φ X)).app Z) fun X => D.patchedOperatorEnd x' ⊥ (D.push S φ X) z := by
    subst h; exact .of (iso.isHomotopyEquivalence_of_isog_of_isUnit ((isUnit_of_mul_isUnit_right un).pow k)) fun _ => hc _
  rw [sharp_same D same, ordWild_same D ok' (ok_map_sqMap ok this φ) same] at key
  obtain ⟨b, hb, -⟩ := key rfl
  exact ⟨a.trans b, fun X => paste (ha X) (hb X)⟩

end ArtinAllFields.EF.RankInduction₂.NumberedRootTwist
