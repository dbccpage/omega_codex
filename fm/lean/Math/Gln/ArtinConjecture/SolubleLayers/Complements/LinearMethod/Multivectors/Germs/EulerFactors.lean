import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.Chart
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.Points
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam Polynomial
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : Coef J} {G : Main.Ground Δ c} {R R' : Type} [CommRing R] [CommRing R'] {g : G.fam.TT →+* R}
  {w : RamanujanSelberg.Pl G.D.K} {Q Q' : R[X]}

variable (G) in
theorem seed_unr : ∀ w, UnrAt w G.φ0 := (Fam.Tr.axis_form Fam.Partner.moreF .one G.seed.2.2.2 Fam.Partner.descentsToralLevelZero₃).2 rfl

variable (hF : Main.FamilyTheorems)
include hF

variable (G) in
noncomputable def chart : Chart G.fam := (nonempty_chart _ hF (seed_origin G hF) (seed_unr G)).some

theorem IsGerm.eq_zero (hg : IsGerm G.fam g) {t} (h : ∀ χ x Fs, G.fam.Appr χ x Fs → χ.μ = 1 → (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n)) → x t = 0) : g t = 0 :=
  (chart G hF).eq_zero hF hg h

theorem IsGerm.exists_euler (hg : IsGerm G.fam g) (hw : (J.p : NumberField.RingOfIntegers G.D.K) ∈ w.asIdeal) : ∃! Q, EulerAt G.fam g w Q := by
  have U := chart G hF
  obtain ⟨v, rfl⟩ := Main.LayerFamilies.place_surjective₃ w
  obtain ⟨f, e⟩ := U.lift hg.wt (hg.unit _ U.ne)
  obtain ⟨-, -, Q, -, -, h, -⟩ := U.exists_euler hF hg e (Main.LayerFamilies.natCast_mem_place_iff.1 hw)
  exact ⟨Q, h, fun _ k => U.euler_unique hF hg k h⟩

theorem EulerAt.seed {x Q} (h : EulerAt G.fam x w Q) (hx : G.fam.LiesOverAnchor x) : ∃ a, SatAt w G.φ0 a ∧ Q = hp J a := h.at0 hF (seed_origin G hF) hx

end ArtinSoluble.L.Multivectors.Germ
