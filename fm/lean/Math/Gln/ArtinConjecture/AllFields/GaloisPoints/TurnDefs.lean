import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} (z y : Point (Y n b S)) (v : F.Prime)

variable (b S) in
abbrev Y0.ratio (i l : Fin (n + 1)) : S.Λ →+* Y0 n b S := S.ev (Y0.chars n b S i / Y0.chars n b S l)
variable (b S) in
def Y0.gap (i l : Fin (n + 1)) : Y0 n b S := Y0.ratio b S i l (Iwasawa.of ℤ_[p] (S.toCl (frob v)) - 1)
variable (b S) in
def Y0.cofactor (j : Fin n) : Y0 n b S := ∏ c ∈ .Iio j.castSucc, Y0.ratio b S c j.succ S.zeta
variable (S) in
def wronskian (η η' : F.G → ℤ_[p]) : S.Λ := S.zetaMul η * S.zetaMul (F.dε * η') - S.zetaMul η' * S.zetaMul (F.dε * η)

def Point.DvdOn (f g : Y0 n b S) : Prop := ∃ s ∉ z.specialFibrePrime, ∃ r, s * g - f * r ∈ y.specialFibrePrime

def Point.Turns (i k : Fin (n + 1)) : Prop := ∀ j : Fin n, k = j.succ → ∃ y : Point (Y n b S), y.IsSeed ∧ y.ker ≤ z.ker ∧
  (∀ a ∈ S.U₀, (∀ m, S.proj ⟨v, m⟩ a = 1) → z.pt.tripleAt S j a ≠ 0 →
    z.DvdOn y (Y0.cofactor b S j * Y0.ratio b S j.castSucc j.succ (S.zetaDifferential (S.kummerClass a))) (Y0.gap b S v i j.succ)) ∧
  ∃ η ∈ S.homs ℤ_[p], ∃ η' ∈ S.homs ℤ_[p], (∀ g ∈ Dec v, η g = 0 ∧ η' g = 0) ∧
    z.DvdOn y (Y0.cofactor b S j ^ 2 * Y0.ratio b S j.castSucc j.succ (wronskian S η η')) (Y0.gap b S v i j.succ ^ 2)

end ArtinAllFields.Gal
