import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.BigMonodromy.BigImageOnDeepLevels
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.BigMonodromy.BigImageStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Weights.FrameOfWeilLayers

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
open AnabelianReciprocityLaw

variable {p : ℕ} [hp : Fact p.Prime]

theorem weilHasBigLevels (framed : Weights.WeilIsFramed p) : WeilHasBigLevels p := by
  intro g K _ _ X hX
  have F := framed g K X hX
  obtain ⟨a, b, surface⟩ := F.generators
  obtain ⟨l, m, hl, hm, one⟩ := ProPGrothendieck.FinitelyGeneratedFields.et_ex_one surface
  constructor
  · have cont : Continuous fun z : X.E × X.Δ => MulAut.conjNormal z.1 z.2 :=
      continuous_induced_rng.2 ((continuous_fst.mul continuous_snd.subtype_val).mul continuous_fst.inv)
    exact (eventually_hasBigImage
      { Q := X.Δ, g := g, a := a, b := b, odd := hp.out.two_le, pro := F.surface.1, sf := surface }
      (κ := MulAut.conjNormal) cont F.norms hl fun h : l = 1 => by simp [ProPGrothendieck.om, h] at one).mono
      fun V big six G α le => big six G α fun q : X.Δ => ⟨⟨q, le q.2⟩, MulAut.conjNormal_val⟩
  obtain ⟨μ, ⟨-, cup⟩, near⟩ := F.cyclotomic a b surface
  filter_upwards [(X.continuous.tendsto' 1 1 X.proj.map_one).eventually near] with e near fixes
  have fix {l : X.Δ →* Multiplicative ℤ_[p]} (hl : Continuous l) : ∀ y, l (MulAut.conjNormal e y) = l y := fixes ⟨l, hl⟩
  have same : ProPGrothendieck.om p (MulAut.conjNormal e ∘ a) (MulAut.conjNormal e ∘ b) l m = ProPGrothendieck.om p a b l m := by
    simp only [ProPGrothendieck.om, Function.comp_apply, fix hl, fix hm]
  rw [cup e (MulAut.conjNormal e) (fun _ => rfl) l m hl hm, one, mul_one, near] at same
  exact Units.ext same

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
