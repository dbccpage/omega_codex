import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Dichotomy.CardinalityBound

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

open Classical in
theorem card_filter_le_card_noninverted_trivial_edges (c : LowerLevelCombinatorics π x N N') {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker}
    (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) (sp : Fin a → Prop) [DecidablePred sp]
    (s1 : ∀ i : Fin a, sp i → ¬ HasNontrivialFlagStabiliser π x N N' (V i)) {A : Subgroup π.ker} (hA : A ∈ LevelVertices₂ π x N')
    (s2 : ∀ i : Fin a, sp i → ∀ u ∈ N, A ≠ cj u (V i)) : (Finset.univ.filter sp).card ≤
      (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card := by
  let D : ({i : Fin a // sp i} → Prop) → Subgroup π.ker → Prop := fun S W =>
    ∃ z : {i : Fin a // sp i}, S z ∧ ∃ u ∈ N, W = cj u (V z.1)
  have na : ∀ (S : {i : Fin a // sp i} → Prop) (W : Subgroup π.ker), HasNontrivialFlagStabiliser π x N N' W → ¬ D S W := by
    rintro S W h ⟨z, -, u, hu, rfl⟩
    exact s1 _ z.2 ((alive_conj_iff_lowerLevel c hu).1 h)
  have di : ∀ (S : {i : Fin a // sp i} → Prop) (W : Subgroup π.ker), ∀ u ∈ N, D S W → D S (cj u W) := by
    rintro S W u hu ⟨z, h, v, hv, rfl⟩
    exact ⟨z, h, u * v, N.mul_mem hu hv, by rw [cj_mul_left u]⟩
  have dz : ∀ (S : {i : Fin a // sp i} → Prop) (z : {i : Fin a // sp i}), D S (V z.1) ↔ S z := by
    refine fun S z => ⟨?_, fun h => ⟨z, h, 1, N.one_mem, (cj_one_left _).symm⟩⟩
    rintro ⟨z', h, u, hu, e⟩
    have e1 : z = z' := Subtype.ext ((hV.2 _ (hV.1 z.1)).unique ⟨1, N.one_mem, (cj_one_left _).symm⟩ ⟨_, hu, e⟩)
    rwa [e1]
  have := card_le_two_pow_collapsedEdges_lowerLevel c (Subgroup.isOpen_mono c.le c.op) (proPResidual_le₂ N) (K := 1) (rp := fun _ => 1) (fun _ => N.one_mem)
    (fun a ha => ⟨0, a, ha, (mul_one a).symm⟩) hC D (fun t W hW u hu => ?_) (fun t X V1 V2 en al => ?_) hA
    (fun t ⟨z, _, u, hu, e⟩ => s2 _ z.2 u hu e) (fun t t' h => funext fun z => propext ?_)
  · rw [Fintype.card_fun, Fintype.card_prop, Fintype.card_subtype, mul_one,
      Nat.pow_le_pow_iff_right (by norm_num)] at this
    convert this
  · exact ⟨fun h => by simpa [cj_inv_cj₂] using di _ _ _ (N.inv_mem hu) h, di _ _ _ hu⟩
  · have a1 : HasNontrivialFlagStabiliser π x N N' V1 := ⟨en.2.1, X, Or.inl en.1, en.2.2.2.2.1, al⟩
    have a2 : HasNontrivialFlagStabiliser π x N N' V2 := ⟨en.2.2.1, X, Or.inl en.1, en.2.2.2.2.2, al⟩
    simp only [na _ _ a1, na _ _ a2]
  · simpa only [dz] using h _ (hV.1 z.1)
open Classical in
theorem card_not_alive_le_card_noninverted_trivial_edges (c : LowerLevelCombinatorics π x N N') {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker}
    (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) {A : Subgroup π.ker} (hA : HasNontrivialFlagStabiliser π x N N' A) :
    (Finset.univ.filter fun i : Fin a => ¬ HasNontrivialFlagStabiliser π x N N' (V i)).card ≤
      (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card :=
  card_filter_le_card_noninverted_trivial_edges c hV hC _ (fun _ h => h) hA.1 fun _ h _ hu e => h ((alive_conj_iff_lowerLevel c hu).1 (e ▸ hA))
open Classical in
theorem le_card_noninverted_trivial_edges_add_one (c : LowerLevelCombinatorics π x N N') {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker}
    (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) (h : ∀ W : Subgroup π.ker, ¬ HasNontrivialFlagStabiliser π x N N' W) :
    a ≤ (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card + 1 := by
  rcases Nat.eq_zero_or_pos a with e | e
  · omega
  have := card_filter_le_card_noninverted_trivial_edges c hV hC (fun i => i ≠ ⟨0, e⟩) (fun _ _ => h _) (hV.1 ⟨0, e⟩) fun i hi u hu q =>
    hi ((hV.2 _ (hV.1 ⟨0, e⟩)).unique ⟨u, hu, q⟩ ⟨1, N.one_mem, (cj_one_left _).symm⟩)
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at this
  omega
theorem card_conj_representatives_le {S : Subgroup π.ker → Prop} {A : Subgroup π.ker} {m m' : ℕ} {X : Fin m → Subgroup π.ker}
    {X' : Fin m' → Subgroup π.ker} (h1 : ∀ j : Fin m, S (X j)) (h1' : ∀ j : Fin m', S (X' j))
    (h2 : ∀ Y : Subgroup π.ker, S Y → ∃! j : Fin m, ∃ s ∈ A, Y = cj s (X j))
    (h2' : ∀ Y : Subgroup π.ker, S Y → ∃ j : Fin m', ∃ s ∈ A, Y = cj s (X' j)) : m ≤ m' := by
  choose f s hs e using fun j : Fin m => h2' _ (h1 j)
  have inj : Function.Injective f := fun j k q => (h2 _ (h1' (f j))).unique
    ⟨(s j)⁻¹, A.inv_mem (hs j), by rw [e j, cj_inv_cj₂]⟩ ⟨(s k)⁻¹, A.inv_mem (hs k), by rw [e k, cj_inv_cj₂, q]⟩
  simpa using Fintype.card_le_of_injective f inj

end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
