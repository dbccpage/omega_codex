import Gln.Functoriality.Icosahedral.ProjectiveImageA5
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.A.AutomorphicCharacterRing
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂)

variable {F : Fld} [NumberField F]

omit [NumberField F] in
theorem character_apply_eq_trace {n : ℕ} (ρ : Gal F →* Mat n ℂ) (g : Gal F) : WeilDeligneTheory.ch ρ (g : G) = (ρ g).trace := by
  unfold WeilDeligneTheory.ch WeilDeligneTheory.subgroupExtendByZero₃
  rw [dif_pos g.2]

theorem rank_eq (hA : SolubleTowers.MtA) {n : ℕ} (ρ : Gal F →* Mat n ℂ) (A : Isob F) (h : MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)) : AutomorphicTensorProduct.rank A = n := by
  have h2 := (hA F A A (WeilDeligneTheory.ch ρ) (WeilDeligneTheory.ch ρ) h).2.1
  have h1 : WeilDeligneTheory.ch ρ (1 : G) = n := by
    have := character_apply_eq_trace ρ 1
    simp only [OneMemClass.coe_one, map_one, Matrix.trace_one, Fintype.card_fin] at this
    exact this
  exact_mod_cast h2.trans h1

theorem matches_zero : MatchesAlmostEverywhere₂ (0 : Isob F) 0 := by
  refine ⟨fun π h => by simp at h, ∅, fun P hP _ g _ => ?_⟩
  simp [AutomorphicTensorProduct.satI]

omit [NumberField F] in
theorem characterDifference_zero : Chf F 0 :=
  ⟨0, 1, ⟨⊥, inferInstance, fun _ _ => rfl⟩, fun g => by simp⟩

def Z0 (X : Isob F) : Prop := ∀ φ : F →+* ℂ, BaseChangeAndInduction.isobaricInfinitesimalCharacter X φ = Multiset.replicate (AutomorphicTensorProduct.rank X) 0

theorem z0_zero : Z0 (0 : Isob F) := fun φ => by simp [BaseChangeAndInduction.isobaricInfinitesimalCharacter, AutomorphicTensorProduct.rank]

theorem rank_add (X Y : Isob F) : AutomorphicTensorProduct.rank (X + Y) = AutomorphicTensorProduct.rank X + AutomorphicTensorProduct.rank Y := by
  simp only [AutomorphicTensorProduct.rank, Multiset.map_add, Multiset.sum_add]

theorem infinitesimalCharacter_add (X Y : Isob F) (φ : F →+* ℂ) : BaseChangeAndInduction.isobaricInfinitesimalCharacter (X + Y) φ = BaseChangeAndInduction.isobaricInfinitesimalCharacter X φ + BaseChangeAndInduction.isobaricInfinitesimalCharacter Y φ := by
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.add_bind]

theorem z0_add {X Y : Isob F} (hx : Z0 X) (hy : Z0 Y) : Z0 (X + Y) := fun φ => by
  rw [infinitesimalCharacter_add, hx, hy, rank_add, Multiset.replicate_add]

theorem rep_bind (a b : ℕ) : (Multiset.replicate a (0 : ℂ)).bind (fun p => (Multiset.replicate b (0 : ℂ)).map (p + ·)) =
    Multiset.replicate (a * b) 0 := by
  rw [Multiset.eq_replicate]
  refine ⟨by simp [Multiset.card_bind], fun x hx => ?_⟩
  simp only [Multiset.mem_bind, Multiset.mem_replicate, Multiset.mem_map] at hx
  obtain ⟨p, ⟨-, rfl⟩, y, ⟨-, rfl⟩, rfl⟩ := hx
  simp

def Gd (θ : G → ℂ) (X : Isob F) : Prop := Chf F θ ∧ MatchesAlmostEverywhere₂ X θ ∧ Z0 X

theorem good_zero_zero : Gd (0 : G → ℂ) (0 : Isob F) := ⟨characterDifference_zero, matches_zero, z0_zero⟩

theorem good_add_add (hA : SolubleTowers.MtA) (hV : SolubleTowers.VAg) {θ θ' : G → ℂ} {X Y : Isob F} (h : Gd θ X) (h' : Gd θ' Y) :
    Gd (θ + θ') (X + Y) :=
  ⟨((hV F).1 θ θ' h.1 h'.1).1, (hA F X Y θ θ' h.2.1).2.2.2.1 h'.2.1, z0_add h.2.2 h'.2.2⟩

end IcosahedralArtin.A.AutomorphicCharacterRing
