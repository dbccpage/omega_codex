import Gln.GaussianModel.AllRanks.AmbientModel.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.AmbientField.Origin

noncomputable section
namespace Grand
open GaussianFoundations Maass

theorem exists_arith : ∃ (L : Lin) (_ : World L), Nonempty (Arith L) :=
  have ⟨O⟩ : Nonempty SteinbergRankThree.Origin := inferInstance
  ⟨O.L, _, ⟨O.τ, O.W, O.codes.Θ, O.codes.primes_eq, O.separating, O.dvd⟩⟩

variable {L L' : Lin} [World L] [World L'] [Arith L]

@[instance_reducible] def Arith.map [Integers.Large L'] (φ : Ext L L') : Arith L' where
  τ := Arith.τ L
  W := (matrices L).map φ
  Θ := (thetaCode L).map φ.weak
  primes_eq := by rw [primeDivisorsOfAllFields, AllFields.splitting_map, Motives.Fields.Splitting.map_primes, ← primeDivisorsOfAllFields, ← Arith.primes_eq]; rfl
  readings := Motives.ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 inferInstance
  separating := (Arith.separating (L := L)).imp fun _ h => ⟨h.1, fun J ε p => (h.2 J ε p).mono fun _ h k g =>
    let ⟨X, x, h⟩ := h k g
    ⟨φ X, φ.neutral_iff.2 x, by simpa only [HardSubspace₂.moved, ← φ.map_right, ← φ.map_map, φ.excess_hom_eq] using h⟩⟩
  dvd := Arith.dvd

variable (L) in
theorem Arith.hardSubspaces : HardSubspace₂.HardSubspaces (Integers.constants L) :=
  HardSubspace₂.Separating.hardSubspaces (Arith.separating (L := L)) (Integers.hasPackings le_rfl) (HardSubspace₂.halves (matrices L).rat)

end Grand
