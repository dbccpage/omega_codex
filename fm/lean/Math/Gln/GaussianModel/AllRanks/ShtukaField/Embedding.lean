import Gln.GaussianModel.AllRanks.RestrictionOfScalars.NumberFieldDatum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[irreducible] noncomputable def Grand.embeddingInAlgebraicClosure₂ (n : ℕ) [HasField n] : Fld n →+* AlgebraicClosure ℚ := (IsAlgClosed.lift (R := ℚ)).toRingHom
