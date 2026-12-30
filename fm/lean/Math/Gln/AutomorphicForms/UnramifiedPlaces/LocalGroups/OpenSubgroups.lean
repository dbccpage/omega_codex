import Gln.GaussianModel.LanglandsGroup.Main
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Transfer

open GaussianFoundations GaussianFoundations.Integers

theorem UnramifiedPlaces.labels {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} (h : LanglandsGroupTheory.Equipped L)
    (a : LanglandsGroupTheory.IsAbsolute N) (F : Type) [Field F] [NumberField F] : Nonempty (LanglandsGroupTheory.Labels N F) :=
  ((h.character (E := F) Θ ⟨1, rfl⟩).absolute a).1
