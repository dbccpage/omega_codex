import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.Connectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.CardinalityBound

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

open Classical in
theorem two_pow_mul_card_le_two_pow_collapsedEdges (c : TwoLevelCombinatorics₂ π x N N') {U : Subgroup π.ker} (hU : IsOpen (U : Set π.ker)) (u1 : Op p N ≤ U) (u2 : U ≤ N)
    {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker} (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V)
    (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) (sp : Fin a → Prop) [DecidablePred sp] (s1 : ∀ i : Fin a, sp i → ¬ HasNontrivialFlagStabiliser π x N N' (V i))
    (s2 : ∀ i : Fin a, sp i → ∀ s ∈ N ⊓ nz (V i), ∀ t ∈ N, t * s * t⁻¹ ∈ U) {ι : Type} [Fintype ι]
    (Ψ : ι → Subgroup π.ker → Prop) (f1 : ∀ t : ι, ∀ W ∈ LevelVertices₂ π x N', ∀ u ∈ U, Ψ t (cj u W) ↔ Ψ t W)
    (f2 : ∀ (t : ι) (X V1 V2 : Subgroup π.ker), Ends π x N' X V1 V2 → Im p N X ≠ Op p N → (Ψ t V1 ↔ Ψ t V2))
    {A : Subgroup π.ker} (hA : HasNontrivialFlagStabiliser π x N N' A) (f3 : ∀ t : ι, ¬ Ψ t A)
    (f4 : ∀ t t' : ι, (∀ W : Subgroup π.ker, HasNontrivialFlagStabiliser π x N N' W → (Ψ t W ↔ Ψ t' W)) → t = t') :
    ∃ K : ℕ, 0 < K ∧ 2 ^ ((Finset.univ.filter sp).card * K) * Fintype.card ι ≤
      2 ^ ((Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card * K) := by
  obtain ⟨K, rp, r1, r2, r3⟩ := exists_coset_representatives c hU
  obtain ⟨q0, -⟩ := r2 1 N.one_mem
  let D : ({i : Fin a // sp i} × Fin K → Prop) → Subgroup π.ker → Prop := fun S W =>
    ∃ z : {i : Fin a // sp i} × Fin K, S z ∧ ∃ u ∈ U, W = cj (u * rp z.2) (V z.1)
  have na : ∀ (S : {i : Fin a // sp i} × Fin K → Prop) (W : Subgroup π.ker), HasNontrivialFlagStabiliser π x N N' W → ¬ D S W := by
    rintro S W h ⟨z, -, u, hu, rfl⟩
    exact s1 _ z.1.2 ((alive_conj_iff c (N.mul_mem (u2 hu) (r1 _))).1 h)
  have di : ∀ (S : {i : Fin a // sp i} × Fin K → Prop) (W : Subgroup π.ker), ∀ u ∈ U, D S W → D S (cj u W) := by
    rintro S W u hu ⟨z, h, v, hv, rfl⟩
    exact ⟨z, h, u * v, U.mul_mem hu hv, by rw [mul_assoc, cj_mul_left u]⟩
  have dz : ∀ (S : {i : Fin a // sp i} × Fin K → Prop) (z : {i : Fin a // sp i} × Fin K),
      D S (cj (rp z.2) (V z.1)) ↔ S z := by
    refine fun S z => ⟨?_, fun h => ⟨z, h, 1, U.one_mem, by rw [one_mul]⟩⟩
    rintro ⟨z', h, u, hu, e⟩
    have m := N.mul_mem (u2 hu) (r1 z'.2)
    have e1 : z.1 = z'.1 := Subtype.ext ((hV.2 _ (c.tV _ (r1 z.2) _ (hV.1 z.1))).unique ⟨_, r1 _, rfl⟩ ⟨_, m, e⟩)
    have e2 : (rp z.2)⁻¹ * (u * rp z'.2) ∈ nz (V z.1) := by
      rw [mem_normaliser_iff_conj_eq, cj_mul_left, e1, ← e, ← e1, cj_inv_cj₂]
    have := U.mul_mem (U.inv_mem hu) (U.mul_mem (s2 _ z.1.2 _ ⟨N.mul_mem (N.inv_mem (r1 _)) m, e2⟩ _ (r1 z.2)) U.one_mem)
    have e3 : z.2 = z'.2 := r3 _ _ (by simpa [mul_assoc] using this)
    rwa [Prod.ext e1 e3]
  have := card_le_two_pow_collapsedEdges c hU u1 r1 r2 hC (ι := ({i : Fin a // sp i} × Fin K → Prop) × ι)
    (fun t W => D t.1 W ∨ (HasNontrivialFlagStabiliser π x N N' W ∧ Ψ t.2 W)) (fun t W hW u hu => ?_) (fun t X V1 V2 en al => ?_) hA.1
    (fun t h => h.elim (na _ _ hA) fun h => f3 _ h.2) (fun t t' h => Prod.ext (funext fun z => propext ?_) (f4 _ _ fun W hW => ?_))
  · exact ⟨K, q0.pos, by simpa [Fintype.card_subtype] using this⟩
  · rw [alive_conj_iff c (u2 hu), f1 _ W hW u hu]
    exact or_congr_left ⟨fun h => by simpa [cj_inv_cj₂] using di _ _ _ (U.inv_mem hu) h, di _ _ _ hu⟩
  · have a1 : HasNontrivialFlagStabiliser π x N N' V1 := ⟨en.2.1, X, Or.inl en.1, en.2.2.2.2.1, al⟩
    have a2 : HasNontrivialFlagStabiliser π x N N' V2 := ⟨en.2.2.1, X, Or.inl en.1, en.2.2.2.2.2, al⟩
    simp only [na _ _ a1, na _ _ a2, a1, a2, f2 _ X V1 V2 en al]
  · have := h _ (c.tV _ (r1 z.2) _ (hV.1 z.1))
    simpa only [dz, alive_conj_iff c (r1 z.2), s1 _ z.1.2, false_and, or_false] using this
  · simpa only [na _ _ hW, hW, true_and, false_or] using h W hW.1
open Classical in
theorem card_not_alive_le_card_collapsedEdges (c : TwoLevelCombinatorics₂ π x N N') {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker}
    (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) :
    (Finset.univ.filter fun i : Fin a => ¬ HasNontrivialFlagStabiliser π x N N' (V i)).card ≤
      (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card := by
  obtain ⟨A, hA⟩ := c.alv
  obtain ⟨K, k, h⟩ := two_pow_mul_card_le_two_pow_collapsedEdges c (Subgroup.isOpen_mono c.le c.op) (proPResidual_le₂ N) le_rfl hV hC
    (fun i => ¬ HasNontrivialFlagStabiliser π x N N' (V i)) (fun _ h => h)
    (fun i _ s hs t ht => N.mul_mem (N.mul_mem ht hs.1) (N.inv_mem ht)) (ι := Unit) (fun _ _ => False)
    (by simp) (by simp) hA (by simp) (fun _ _ _ => rfl)
  rw [Fintype.card_unit, mul_one, Nat.pow_le_pow_iff_right (by norm_num)] at h
  exact Nat.le_of_mul_le_mul_right h k
open Classical in
theorem alive_vertices_connected (c : TwoLevelCombinatorics₂ π x N N') {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker}
    (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C)
    (hd : (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card ≤
      (Finset.univ.filter fun i : Fin a => ¬ HasNontrivialFlagStabiliser π x N N' (V i) ∧ Im p N (V i) = Op p N).card)
    (U : Subgroup π.ker) (f : Subgroup π.ker → Prop) (hU : IsOpen (U : Set π.ker)) (u1 : Op p N ≤ U) (u2 : U ≤ N)
    (f1 : ∀ W ∈ LevelVertices₂ π x N', ∀ u ∈ U, f (cj u W) ↔ f W)
    (f2 : ∀ X V1 V2 : Subgroup π.ker, Ends π x N' X V1 V2 → Im p N X ≠ Op p N → (f V1 ↔ f V2))
    (V1 V2 : Subgroup π.ker) (a1 : HasNontrivialFlagStabiliser π x N N' V1) (a2 : HasNontrivialFlagStabiliser π x N N' V2) : f V1 ↔ f V2 := by
  by_contra ne
  obtain ⟨K, k, h⟩ := two_pow_mul_card_le_two_pow_collapsedEdges c hU u1 u2 hV hC
    (fun i => ¬ HasNontrivialFlagStabiliser π x N N' (V i) ∧ Im p N (V i) = Op p N) (fun _ h => h.1)
    (fun i h s hs t ht => u1 (conj_mem_proPResidual (mem_normaliser_of_mem_level ht) (stabiliserImage_eq_proPResidual_iff.1 h.2 hs))) (ι := Bool)
    (fun t W => t = true ∧ ¬ (f V1 ↔ f W)) (fun t W hW u hu => by rw [f1 W hW u hu])
    (fun t X W1 W2 en al => by rw [f2 X W1 W2 en al]) a1 (by simp) (fun t t' h => by
      have := h V2 a2
      cases t <;> cases t' <;> simp_all)
  rw [Fintype.card_bool, ← pow_succ, Nat.pow_le_pow_iff_right (by norm_num)] at h
  have := Nat.mul_le_mul_right K hd
  omega

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
