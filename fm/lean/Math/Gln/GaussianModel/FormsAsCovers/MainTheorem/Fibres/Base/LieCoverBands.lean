import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.PlaceExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Main
import Gln.GaussianModel.FormsAsCovers.Cover.Main

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close Filter NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (𝓖 : Grand.Setting L n)
  (𝓗 : Grand.Setting L (base n)) {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} (Fr : Ideles.DegOne (Fld n) → flow Λ)
  (S : Finset (Ideles.Place (Fld n)))

structure OverCover where
  Y : GaussianFoundations.Flow
  cover : Integers.Cover (thetaCode L) Y
  lie : Y.Lie
  labels : LanglandsGroupTheory.Labels cover (Fld n)
  q : flow Λ →ₜ* flow labels
  restricts : Fast.IsRestriction q
  L' : Lin
  [world : World L']
  [sheaves : GaussianFoundations.Sheaves L']
  [places : GaussianFoundations.Places L']
  R : Realisation cover L'
  surface : Total.Surface L n
  field : surface.F = .of cover
  total : Total 𝓖 𝓗 surface
  good : Summit.Cover.IsGood R S (q ∘ Fr) total.base

namespace OverCover
attribute [instance] world sheaves places
variable {𝓖 𝓗 Fr S}

def bands (X : OverCover 𝓖 𝓗 Fr S) : Summit.Cover.Bands (n := base n) X.R X.labels S (X.q ∘ Fr) fun p => (X.total.place p).1.det :=
  (X.good _ X.total.mem_base X.total.places.dets fun χ => (X.total.places.mem_units _).2 ⟨(0, χ), by simp [Period.Over.val]⟩).some

variable (𝓗 S)

theorem exists_above (B : Total.Bases n) (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n) {m}
    (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) (G : Total.Ground L n) {Y} (M : Integers.Cover (thetaCode L) Y) (lie : Y.Lie) :
    ∃ X : OverCover 𝓖 𝓗 Fr S, M.field ≤ X.cover.field ∧ X.total.ground = G ∧ X.total.bases = B := by
  obtain ⟨Y', M', Γ, q, res, lie, le⟩ := FormsAsCovers.Cover.exists_restriction abs Λ M lie
  replace true := FormsAsCovers.Cover.isTrue_base true
  obtain ⟨⟨L', _, _, _, R, rich⟩, leg, group⟩ := And.intro (Powers.Bands.exists_realisation_rich M') (FormsAsCovers.Cover.group_eq_fixing (n := base n) abs true res)
  obtain ⟨⟨𝓜⟩, 𝓣, two⟩ := And.intro (CoverField.moderate_of_lie M' lie) (CoverField.exists_two (F := .of M') n (Graph.Base.legField_base (L := L) (n := n) ▸ leg))
  obtain ⟨E, u, -, h⟩ := Summit.Cover.exists_good (n := n) R S leg group (Summit.Cover.isEven (n := base n) R (Fast.isOrdinary (n := base n) abs true) frob res lie)
    rich lie rank 𝓖 𝓗 𝓜 𝓣
  obtain ⟨p, U, cauchy, steady, h⟩ := h.exists
  obtain ⟨T, rfl⟩ := Total.exists_core rank uses 𝓗 ⟨_, 𝓜, 𝓣, two, u p, U, cauchy, steady⟩ G
  obtain ⟨X, rfl, e, k⟩ := T.exists_total B (h _ T.adelic.legs)
  exact ⟨⟨Y', M', lie, Γ, q, res, L', R, _, rfl, X, k⟩, le, rfl, e⟩

omit [World L] [Arith L] in
theorem nonvacuous {i : 𝓞 (Fld n)} (hi : i * i = -1) (deg : fdeg n = 2) (rank : 2 ≤ frank n) :
    ∃ (L : Lin) (_ : World L) (_ : Arith L) (Z : GaussianFoundations.Flow) (W : Integers.Cover (thetaCode L) Z) (Λ : LanglandsGroupTheory.Labels W (Fld n)) (Fr : _) (𝓖 : Grand.Setting L n) (𝓗 : _),
      LanglandsGroupTheory.IsAbsolute W ∧ Λ.IsTrue (Fast.ordinary L n) ∧ AreFrobenius Λ Fr ∧ 𝓖.SeesLegs ∧ 𝓗.SeesLegs ∧
        ∀ S {Y} (M : Integers.Cover (thetaCode L) Y), Y.Lie → ∃ X : OverCover 𝓖 𝓗 Fr S, M.field ≤ X.cover.field := by
  obtain ⟨L, _, _, Z, W, Λ, Fr, abs, true, frob, -⟩ := FormsAsCovers.Cover.exists_labels (n := n)
  obtain ⟨⟨𝓖, -, sees, uses⟩, 𝓗, legs⟩ := And.intro (Total.exists_setting (L := L) rank Classical.ofNonempty (S := ∅) (by simp)) (Powers.Points.exists_seesLegs_one L n)
  exact ⟨L, _, _, Z, W, Λ, Fr, 𝓖, 𝓗, abs, true, frob, sees, legs, fun S _ M lie =>
    (exists_above 𝓗 S (Total.nonempty_bases hi deg).some abs true frob rank uses Classical.ofNonempty M lie).imp fun _ => And.left⟩

end OverCover
end FormsAsCovers.Summit
