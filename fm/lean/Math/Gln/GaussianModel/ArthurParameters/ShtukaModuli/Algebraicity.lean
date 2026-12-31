import Gln.GaussianModel.ArthurParameters.ShtukaModuli.SiegelBound
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.Main
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Connected
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

theorem Embedding.identity (all : ∀ s, s ∈ w) {E : Embedding 𝔖} {g f} (formal : Germs.IsFormal E.germ g f) : ∀ y z, f y = 0 → f z = 0 :=
  Path.connected all (fun y z m e => by simpa [e] using (order_eq formal (one_mem _) m).symm) fun _ _ _ _ _ b _ h =>
    eq_zero_along formal ⟨_, b.mem, by simpa using b.within _ le_rfl⟩

theorem nonempty_moduli (G : Chevalley C n) (all : ∀ s, s ∈ w) : ∃ Q, ∀ (𝔊 : Ground) (𝔖 : Setup G 𝔊 w) (E : Embedding 𝔖), Q ≤ 𝔊.q → Nonempty E.Moduli := by
  refine (siegel G w).imp fun Q h 𝔊 𝔖 E large => ?_
  let o : Still 𝔖 := ⟨1, one_mem _, map_one _⟩
  refine (Germs.IsTube.nonempty_model (T := E.germ) 𝔊.p ⟨⟨o.path⟩, fun e s => ?_, E.proper, E.identity all, ?_⟩).some.nonempty_moduli
  · obtain ⟨δ, m, p⟩ := E.exists_moves e
    exact E.order_eq (E.isFormal_form s) m p
  · refine (Still.exists_finset 𝔖).imp fun S cover g => (h 𝔊 𝔖 E large g).imp fun K h m f formal deep => funext fun z =>
      E.identity all formal _ z (h m f formal (fun o => ?_) o)
    obtain ⟨z, mz, δ, m, p⟩ := cover o
    exact (deep z mz).trans_eq (E.order_eq formal m p)

end ArthurParameters.Carrier
