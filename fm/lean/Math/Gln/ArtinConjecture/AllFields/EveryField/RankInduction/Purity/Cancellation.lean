import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.MeasureSubstitution
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

theorem ZetaOperatorFamily.Times.unique {k : Type} [Field k] {g : C.𝕋₃ (OO W) D.K →+* k} {a a' c c' : (𝔷.zetaAlphabet r S).L → k} (dp : S.IsDeep) (h : ZetaOperatorFamily.Times u g a a' c)
    (h' : ZetaOperatorFamily.Times u g a a' c') : c = c' := CancellationLemmas₂.times_unique dp h h'

variable (u) in
theorem ZetaOperatorFamily.exists_bd (dp : S.IsDeep) (hS : S.Large) (e : C.k' = 0) (b) : ∃ d, ZetaOperatorFamily.IsBd u C b d ∧ (𝔷.zetaAlphabet true S).Cancels C d b ∧
    ∀ l, ∀ l' ∈ (d l).support, l'.1.1 = l.1.1 ∧ l'.1.2.S = l.1.2.S := CancellationLemmas₂.exists_bd u dp hS e b

end ArtinAllFields.EF.RankInduction₂.Purity₃
