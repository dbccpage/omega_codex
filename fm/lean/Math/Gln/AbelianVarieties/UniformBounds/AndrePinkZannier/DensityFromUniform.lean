import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.FieldsOfDefinition

set_option autoImplicit false
noncomputable section
open SiegelZilberPink SiegelEffective

theorem AndrePinkZannierTheory.P.fin (few : AndrePinkZannierTheory.FewOptimalAtLevel) (snd : AndrePinkZannierTheory.CongruenceSubgroupFrame) (f : SiegelEffective.SiegelBackgroundResults) : AndrePinkZannierTheory.AndrePinkZannierOfUniform := by
  intro U g h s hs Γ cg V hV
  have fr := snd g h s hs Γ cg
  refine ⟨fun dense => (fr.sound.2.1 V).1 ?_, fun a Z z => fr.dense V Z ((fr.sound.2.1 V).2 a) z⟩
  obtain ⟨N, n0, hN⟩ := cg
  have m0 : 0 < N * lev g := Nat.mul_pos n0 (Nat.factorial_pos _)
  have d : lev g ∣ N * lev g := Dvd.intro_left N rfl
  have ov : Over Γ (N * lev g) := fun γ c => hN γ fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro _ rfl)).trans (c i j)
  generalize N * lev g = M at m0 d ov
  have hl := (few g M m0 d).1.1
  obtain ⟨δ, _, K, -, 𝒢, a, e⟩ := SiegelEffective.exists_cut (f.fKR _ _ _ _ _ (f.firstAuxiliaryFact g M _ hl)).1 ((f.closedSetFormsComparison₂ g M _ hl Γ ov V).1 hV.1).1
  obtain ⟨-, ⟨𝒬, -, q1, q2, -⟩, -⟩ := U g h M m0 d Γ ov V hV.1 δ ⟨𝒢, fun P m => ⟨(a P m).1, fun _ => trivial⟩, e⟩ s hs _ rfl
  obtain ⟨Q, m, le⟩ := ((f.fN1 _ _ _ fr.noeth).2.2.1 (↑𝒬) 𝒬.finite_toSet
    fun Q m => (fr.sound.1 Q ((fr.sound.2.1 Q).1 (q1 Q m).1).1).1).2 V hV (dense _ q2.1.1 q2.1.2)
  exact (Set.Subset.antisymm (q1 Q m).2.1 le) ▸ (q1 Q m).1
