import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.CardinalityBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.TwoLevelCombinatorics

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ch (mem_normaliser_of_mem_level)
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem ends_unique (c : TwoLevelCombinatorics₂ π x N N') {C V1 V2 W1 W2 : Subgroup π.ker} (h : Ends π x N' C V1 V2)
    (h' : Ends π x N' C W1 W2) : (V1 = W1 ∧ V2 = W2) ∨ (V1 = W2 ∧ V2 = W1) := by
  obtain ⟨A, B, -, q⟩ := c.ends C h.1
  have a1 := q _ h.2.1 h.2.2.2.2.1
  have a2 := q _ h.2.2.1 h.2.2.2.2.2
  have a3 := q _ h'.2.1 h'.2.2.2.2.1
  have a4 := q _ h'.2.2.1 h'.2.2.2.2.2
  have n1 := h.2.2.2.1
  have n2 := h'.2.2.2.1
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;> rcases a4 with a4 | a4 <;>
    simp_all
theorem ends_symm₂ {C V1 V2 : Subgroup π.ker} (h : Ends π x N' C V1 V2) : Ends π x N' C V2 V1 :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩
theorem exists_other_end (c : TwoLevelCombinatorics₂ π x N N') {C V : Subgroup π.ker} (hC : C ∈ LevelEdges₂ π x N') (hV : V ∈ LevelVertices₂ π x N') (l : C ≤ V) :
    ∃ W : Subgroup π.ker, Ends π x N' C V W := by
  obtain ⟨A, B, e, q⟩ := c.ends C hC
  rcases q V hV l with rfl | rfl
  · exact ⟨_, e⟩
  · exact ⟨_, ends_symm₂ e⟩
theorem conj_mem_levelFlags (c : TwoLevelCombinatorics₂ π x N N') {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} (h : X ∈ LevelFlags₂ π x N') :
    cj u X ∈ LevelFlags₂ π x N' := h.imp (c.tE u hu X) (c.tC u hu X)
theorem ends_conj (c : TwoLevelCombinatorics₂ π x N N') {u : π.ker} (hu : u ∈ N) {C V1 V2 : Subgroup π.ker} (h : Ends π x N' C V1 V2) :
    Ends π x N' (cj u C) (cj u V1) (cj u V2) :=
  ⟨c.tE u hu _ h.1, c.tV u hu _ h.2.1, c.tV u hu _ h.2.2.1, fun e => h.2.2.2.1 (cj_eq_cj_iff.1 e),
    cj_le_cj_iff.2 h.2.2.2.2.1, cj_le_cj_iff.2 h.2.2.2.2.2⟩
theorem inverted_conj (c : TwoLevelCombinatorics₂ π x N N') {u : π.ker} (hu : u ∈ N) {C : Subgroup π.ker} (h : Inv π x N N' C) :
    Inv π x N N' (cj u C) := by
  obtain ⟨s, hs, V1, V2, e, a, b⟩ := h
  refine ⟨u * s * u⁻¹, N.mul_mem (N.mul_mem hu hs) (N.inv_mem hu), _, _, ends_conj c hu e, ?_, ?_⟩
  · rw [cj_mul_left, cj_inv_cj₂, cj_mul_left, a]
  · rw [cj_mul_left, cj_inv_cj₂, cj_mul_left, b]
theorem alive_conj (c : TwoLevelCombinatorics₂ π x N N') {u : π.ker} (hu : u ∈ N) {V : Subgroup π.ker} (h : HasNontrivialFlagStabiliser π x N N' V) :
    HasNontrivialFlagStabiliser π x N N' (cj u V) := by
  obtain ⟨a, X, hX, l, ne⟩ := h
  exact ⟨c.tV u hu V a, _, conj_mem_levelFlags c hu hX, cj_le_cj_iff.2 l, fun e => ne ((Im_cj_eq_Op_iff (mem_normaliser_of_mem_level hu) X).1 e)⟩
theorem alive_conj_iff (c : TwoLevelCombinatorics₂ π x N N') {u : π.ker} (hu : u ∈ N) {V : Subgroup π.ker} :
    HasNontrivialFlagStabiliser π x N N' (cj u V) ↔ HasNontrivialFlagStabiliser π x N N' V :=
  ⟨fun h => by simpa [cj_inv_cj₂] using alive_conj c (N.inv_mem hu) h, alive_conj c hu⟩
theorem exists_conj_swap_ends_of_inverted (c : TwoLevelCombinatorics₂ π x N N') {C V1 V2 : Subgroup π.ker} (h : Inv π x N N' C) (e : Ends π x N' C V1 V2) :
    ∃ o ∈ Op p N, cj o C = C ∧ cj o V1 = V2 := by
  have d := c.d1 C h
  obtain ⟨s, hs, W1, W2, e', a, b⟩ := h
  have so : s ∈ Op p N := stabiliserImage_eq_proPResidual_iff.1 d ⟨hs, mem_normaliser_iff_conj_eq.2 a⟩
  rcases ends_unique c e e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨s, so, a, b⟩
  · refine ⟨s⁻¹, Subgroup.inv_mem _ so, ?_, by rw [← b, cj_inv_cj₂]⟩
    conv_lhs => rw [← a, cj_inv_cj₂]
theorem exists_coset_representatives (c : TwoLevelCombinatorics₂ π x N N') {U : Subgroup π.ker} (hU : IsOpen (U : Set π.ker)) :
    ∃ (K : ℕ) (rp : Fin K → π.ker), (∀ q : Fin K, rp q ∈ N) ∧ (∀ a ∈ N, ∃ q : Fin K, ∃ u ∈ U, a = u * rp q) ∧
      ∀ q q' : Fin K, rp q' * (rp q)⁻¹ ∈ U → q = q' := by
  have := c.fin U hU
  let Q := {q : π.ker ⧸ U // ∃ a ∈ N, q = ((a⁻¹ : π.ker) : π.ker ⧸ U)}
  obtain ⟨K, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  choose rp h1 h2 using fun q : Q => q.2
  refine ⟨K, fun k => rp (e.symm k), fun k => h1 _, fun a ha => ⟨e ⟨_, a, ha, rfl⟩, a * (rp ⟨_, a, ha, rfl⟩)⁻¹, ?_, by simp⟩,
    fun q q' h => e.symm.injective (Subtype.ext ?_)⟩
  · simpa using QuotientGroup.eq.1 (h2 ⟨_, a, ha, rfl⟩)
  · rw [h2, h2]; exact (QuotientGroup.eq.2 (by simpa using h)).symm
open Classical in
theorem card_le_two_pow_collapsedEdges (c : TwoLevelCombinatorics₂ π x N N') {U : Subgroup π.ker} (hU : IsOpen (U : Set π.ker)) (u1 : Op p N ≤ U)
    {K : ℕ} {rp : Fin K → π.ker} (r1 : ∀ q : Fin K, rp q ∈ N) (r2 : ∀ a ∈ N, ∃ q : Fin K, ∃ u ∈ U, a = u * rp q)
    {b : ℕ} {C : Fin b → Subgroup π.ker} (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) {ι : Type} [Fintype ι]
    (Φ : ι → Subgroup π.ker → Prop) (f1 : ∀ t : ι, ∀ W ∈ LevelVertices₂ π x N', ∀ u ∈ U, Φ t (cj u W) ↔ Φ t W)
    (f2 : ∀ (t : ι) (X V1 V2 : Subgroup π.ker), Ends π x N' X V1 V2 → Im p N X ≠ Op p N → (Φ t V1 ↔ Φ t V2))
    {A : Subgroup π.ker} (hA : A ∈ LevelVertices₂ π x N') (f3 : ∀ t : ι, ¬ Φ t A)
    (f4 : ∀ t t' : ι, (∀ W ∈ LevelVertices₂ π x N', Φ t W ↔ Φ t' W) → t = t') :
    Fintype.card ι ≤ 2 ^ ((Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card * K) := by
  choose W1 W2 hW _ using fun j : Fin b => c.ends _ (hC.1 j)
  let δ : ι → {j : Fin b // ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N} × Fin K → Prop :=
    fun t z => Φ t (cj (rp z.2) (W1 z.1)) ↔ Φ t (cj (rp z.2) (W2 z.1))
  have inj : Function.Injective δ := by
    intro t t' e
    refine f4 t t' fun W hW' => ?_
    refine (c.conn (U ⊓ N') (fun V => Φ t V ↔ Φ t' V) (hU.inter c.op) inf_le_right
      (fun V hV u hu => by simp only [f1 _ V hV u hu.1]) (fun X V1 V2 en => ?_) W hW' A hA).2 (by simp [f3])
    by_cases al : Im p N X = Op p N
    swap
    · simp only [f2 _ X V1 V2 en al]
    by_cases iv : Inv π x N N' X
    · obtain ⟨o, ho, -, rfl⟩ := exists_conj_swap_ends_of_inverted c iv en
      simp only [f1 _ V1 en.2.1 o (u1 ho)]
    obtain ⟨j, ⟨a, ha, rfl⟩, -⟩ := hC.2 X en.1
    obtain ⟨q, u, hu, eq⟩ := r2 a ha
    have z := congrFun e (⟨j, fun h => iv (inverted_conj c ha h), (Im_cj_eq_Op_iff (mem_normaliser_of_mem_level ha) _).1 al⟩, q)
    simp only [δ, eq_iff_iff] at z
    have k1 := fun s : ι => f1 s _ (c.tV _ (r1 q) _ (hW j).2.1) u hu
    have k2 := fun s : ι => f1 s _ (c.tV _ (r1 q) _ (hW j).2.2.1) u hu
    simp only [← cj_mul_left, ← eq] at k1 k2
    rcases ends_unique c en (ends_conj c ha (hW j)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [k1, k2] <;> tauto
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective δ inj

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
