import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.FamilyCharacters
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.An.Block ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.EF.Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫) {S : D.K.Lev}

theorem exists_family (deep : S.IsDeep) {E₀ : PField p} (hE : ∀ u, IntermediateField.normalClosure ℚ_[p] (V.𝒦 u) (PadicAlgCl p) ≤ E₀)
    {E : PField p} (hE₀ : E ≥ E₀) (B : EveryFieldAutomorphy.Dom E) (P : EveryFieldAutomorphy.Sol D.K (2 * D.b) B) (δ : EveryFieldAutomorphy.Chars D B)
    (hP : EveryFieldAutomorphy.IsSol S P) (hδ : EveryFieldAutomorphy.IsChars δ) (Z : B.Pt → Prop) (hZ : B.Dense Z)
    (hL : ∀ b, Z b → Nonempty (V.Lift S (fun v g i => b.f (δ v g i)) (P.map b.f).x (P.map b.f).η)) :
    ∃ (_ : Algebra ℤ_[p] B) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* B) (y : Sh.Datum D.N B S), y.Small ∧ ∀ b : B.Pt,
      (∀ u a, b.f (j u a) = a) ∧
      (∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) i, b.f (y.δ i (S.loc v.1.1.place g.1)) = b.f (δ v g i)) ∧
      (∀ (v : Sh.Tame S) (v' : ArtinAllFields.EF.RankInduction₂.TamePrime D.K), v'.1 = v.1.1 → ∀ i, b.f (y.η v i) = (P.map b.f).η v' i ∧
        b.f (y.s v i) = (-1) ^ (i.1 + 1) * ((P.map b.f).x (ArtinAllFields.Gal.frob v'.1)).charpolyRev.coeff (i + 1)) := by
  classical
  have hrel : ∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) i, S.loc v.1.1.place g.1 = 1 → δ v g i = 1 := by
    intro v g i h
    refine sub_eq_zero.1 (hZ _ fun b hb => ?_)
    obtain ⟨L⟩ := hL b hb
    have e := L.δ_eq v g i
    simp only [h, map_one, Units.val_one] at e
    rw [map_sub, map_one, ← e, sub_self]
  have hOK : ∀ u, NormalClosureIntegers (V.𝒦 u) ≤ EveryFieldAutomorphy.IntegerSubring₂ E := fun u x hx => by
    obtain ⟨h1, h2⟩ := Subring.mem_inf.1 hx
    refine ⟨hE₀ (hE u h1), ?_⟩
    have h3 := Subring.mem_comap.1 h2
    simpa [ArtinSoluble.C.Rec.padicComplexIntegers₄, PadicComplex.norm_extends] using h3
  refine ⟨((algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E) B).comp (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E)).toAlgebra,
    fun u => (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E) B).comp (Subring.inclusion (hOK u)),
    ⟨fun i => Family.dl δ hδ hrel i, fun v i => P.η ⟨v.1.1, v.2⟩ i,
      fun v i => (-1) ^ (i.1 + 1) * (P.x (ArtinAllFields.Gal.frob v.1.1)).charpolyRev.coeff (i + 1)⟩,
    ⟨fun i h => Family.not_isUnit_familyCharacter_sub_one δ hδ hrel i h, fun v i => hP.η_res ⟨v.1.1, v.2⟩ i⟩,
    fun b => ⟨fun u a => b.lin _, fun v g i => by rw [Family.dl_apply_loc_eq], ?_⟩⟩
  intro v v' hv' i
  obtain rfl : v' = ⟨v.1.1, v.2⟩ := Subtype.ext hv'
  refine ⟨rfl, ?_⟩
  simp only [EveryFieldAutomorphy.Sol.map]
  rw [map_mul, map_pow, map_neg, map_one, Family.charpolyRev_map, Polynomial.coeff_map]

end ArtinAllFieldsProofs.InducedTowerSupport
