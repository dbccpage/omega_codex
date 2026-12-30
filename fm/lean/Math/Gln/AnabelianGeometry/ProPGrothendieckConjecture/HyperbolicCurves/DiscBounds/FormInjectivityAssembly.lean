import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
theorem towerLevels_of (_hR : RestrictionCompositionFormRules ∧ OrderOfZeroOfForms ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ GeneratorsAndCharacterOnLine) (i4 : I4) (g0 : G0) (lkg : LKg) : DeepLayersSatisfyLayerCondition := by
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  obtain ⟨N, h⟩ := i4 p X hp Q A tg na cs
  refine ⟨N, fun O le r x ch r1 fr => ?_⟩
  obtain ⟨h1, h2⟩ := h O le r x ch r1 fr
  let O' : OpenNormalSubgroup Q := ⟨⟨O, fr.1⟩, ⟨fun u m g => (ch (MulAut.conj g) ((continuous_const.mul continuous_id).mul continuous_const) u).2 m⟩⟩
  refine lkg p X hp Q A O' tg fun n G T S s e => ?_
  obtain ⟨a, m, V, k1, k2, k3, -⟩ := g0 p X hp Q A O' tg h1 (fun V => (h2 (fun _ => V) 1 fun _ _ _ => rfl).imp fun _ k => ⟨k.1, (k.2 0).trans_ne one_ne_zero⟩) n G T S s e
  refine ⟨a, m, V, k1, k2, k3, fun j i n => ?_⟩
  obtain ⟨F, f1, f2⟩ := h2 (V ∘ Fin.cons j i) (fun k => if (Fin.cons j i : Fin 4 → Fin m) k = j then 1 else 0) fun u v c => by rw [k2.2.1 _ _ c]
  exact ⟨F, f1, (f2 0).trans_ne (by simp), fun k => (f2 k.succ).trans (if_neg fun e => n ⟨k, e⟩)⟩
end ProPGrothendieck.HyperbolicCurves
