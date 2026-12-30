import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.GraphProperties

namespace AbsoluteGrothendieck.LevelTreeComparison.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem exists_isConjugacyRepresentatives {F : Type} [Group F] {S : Set (Subgroup F)} {A : Subgroup F} {k : ℕ} {C : Fin k → Subgroup F}
    (h : ∀ W ∈ S, ∃ i : Fin k, ∃ u ∈ A, W = cj u (C i)) : ∃ (m : ℕ) (r : Fin m → Subgroup F), IsConjugacyRepresentatives S A r := by
  let s : Setoid S := ⟨fun W W' => ∃ u ∈ A, W'.1 = cj u W.1, fun W => ⟨1, A.one_mem, (cj_one_left _).symm⟩,
    fun ⟨u, hu, e⟩ => ⟨u⁻¹, A.inv_mem hu, by rw [e, cj_inv_cj₂]⟩,
    fun ⟨u, hu, e⟩ ⟨v, hv, e'⟩ => ⟨v * u, A.mul_mem hv hu, by rw [e', e, cj_mul_left]⟩⟩
  choose ix u hu e using fun q : Quotient s => h _ q.out.2
  have : Finite (Quotient s) := Finite.of_injective ix fun q q' he => by
    rw [← q.out_eq, ← q'.out_eq]
    exact Quotient.sound ⟨u q' * (u q)⁻¹, A.mul_mem (hu _) (A.inv_mem (hu _)), by
      rw [cj_mul_left, e q, cj_inv_cj₂, he, ← e q']⟩
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  refine ⟨m, fun i => (f.symm i).out.1, fun i => (f.symm i).out.2, fun W hW => ⟨f (Quotient.mk s ⟨W, hW⟩), ?_, fun i hi => ?_⟩⟩
  · simp only [Equiv.symm_apply_apply]; exact Quotient.mk_out (s := s) ⟨W, hW⟩
  · rw [← Equiv.symm_apply_eq, ← (f.symm i).out_eq]; exact Quotient.sound hi
theorem Rp_of_cj_representatives {F : Type} [Group F] {S : Set (Subgroup F)} {A : Subgroup F} {k : ℕ} {C C' : Fin k → Subgroup F}
    (h : IsConjugacyRepresentatives S A C) (h' : ∀ i : Fin k, C' i ∈ S ∧ ∃ u ∈ A, C' i = cj u (C i)) : IsConjugacyRepresentatives S A C' := by
  refine ⟨fun i => (h' i).1, fun W hW => ?_⟩
  refine (existsUnique_congr fun i => ?_).1 (h.2 W hW)
  obtain ⟨-, u, hu, e⟩ := h' i
  exact ⟨fun ⟨v, hv, e'⟩ => ⟨v * u⁻¹, A.mul_mem hv (A.inv_mem hu), by rw [cj_mul_left, e, cj_inv_cj₂, e']⟩,
    fun ⟨v, hv, e'⟩ => ⟨v * u, A.mul_mem hv hu, by rw [cj_mul_left, e', e]⟩⟩
open Classical in
variable (π x N N') in
def HasVertexNumbers (W : Subgroup π.ker) (γ ρ al : ℕ) : Prop := ∃ (m : ℕ) (X : Fin m → Subgroup π.ker),
  (∀ j : Fin m, X j ∈ LevelFlags π x N' ∧ X j ≤ W) ∧
  (∀ Y ∈ LevelFlags π x N', Y ≤ W → ∃! j : Fin m, ∃ s ∈ N ⊓ nz W, Y = cj s (X j)) ∧ 1 ≤ m ∧
  (Finset.univ.filter fun j : Fin m => Im p N (X j) = Op p N).card + al = m ∧ (al = 0 ↔ ¬ HasNonvanishingFlag π x N N' W) ∧
  HasCharacterRank p (Op p N') (N ⊓ nz W) (2 * γ + m - 1) ∧ HasCharacterRank p (Op p N) (Im p N W) ρ ∧
  (al = 0 → ρ + 1 ≤ 2 * γ ∨ (γ = 0 ∧ ρ = 0 ∧ Im p N W = Op p N)) ∧ (1 ≤ al → ρ + 1 ≤ 2 * γ + al)
theorem hasVertexNumbers_of_bounds {W O : Subgroup π.ker} {γ m ρ al : ℕ} {z : Fin m → (N ⊓ nz W : Subgroup π.ker)}
    {X : Fin m → Subgroup π.ker} {a : Fin al → Fin m} (hW : W ∈ LevelVertices π x N') (h : LsF π x N' W (N ⊓ nz W) O z X)
    (m1 : 1 ≤ m) (ha : Function.Injective a) (hx : ∀ j : Fin m, Im p N (X j) ≠ Op p N ↔ ∃ i : Fin al, a i = j)
    (r1 : HasCharacterRank p (Op p N') (N ⊓ nz W) (2 * γ + m - 1)) (r2 : HasCharacterRank p (Op p N) (Im p N W) ρ)
    (c1 : al = 0 → ρ + 1 ≤ 2 * γ ∨ (γ = 0 ∧ ρ = 0 ∧ Im p N W = Op p N)) (c2 : 1 ≤ al → ρ + 1 ≤ 2 * γ + al) :
    HasVertexNumbers π x N N' W γ ρ al := by
  classical
  refine ⟨m, X, fun j => ⟨(h.1 j).1, (h.1 j).2.1⟩, h.2, m1, ?_, ⟨?_, fun na => ?_⟩, r1, r2, c1, c2⟩
  · have e : (Finset.univ.filter fun j : Fin m => ¬ Im p N (X j) = Op p N) = Finset.univ.image a := by
      ext j; simpa using hx j
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : Fin m => Im p N (X j) = Op p N)
    rw [e, Finset.card_image_of_injective _ ha] at this
    simpa using this
  · rintro rfl ⟨-, Y, hY, l, ne⟩
    obtain ⟨j, ⟨s, hs, rfl⟩, -⟩ := h.2 Y hY l
    obtain ⟨i, -⟩ := (hx j).1 fun e => ne ((Im_cj_eq_Op_iff (mem_normaliser_of_mem_level hs.1) _).2 e)
    exact i.elim0
  · by_contra ne
    exact na ⟨hW, _, (h.1 _).1, (h.1 _).2.1, (hx _).2 ⟨⟨0, Nat.pos_of_ne_zero ne⟩, rfl⟩⟩
open Classical in
theorem vertexNumbers_eq_of_sum_bounds {a r d iv : ℕ} {γ ρ al m dd : Fin a → ℕ} {P : Fin a → Prop}
    (h1 : ∀ i : Fin a, 1 ≤ m i ∧ dd i + al i = m i ∧ (al i = 0 → ρ i + 1 ≤ 2 * γ i ∨ (γ i = 0 ∧ ρ i = 0 ∧ P i)) ∧
      (1 ≤ al i → ρ i + 1 ≤ 2 * γ i + al i))
    (hA : ∑ i : Fin a, (2 * γ i + m i - 1) ≤ r + a + iv) (hB : r + a ≤ ∑ i : Fin a, ρ i + d)
    (hG : ∑ i : Fin a, dd i = 2 * d + iv) (hN : (Finset.univ.filter fun i : Fin a => al i = 0).card ≤ d) :
    (∀ i : Fin a, (al i = 0 → ρ i = 0 ∧ P i) ∧ (1 ≤ al i → ρ i + 1 = 2 * γ i + al i)) ∧
      (Finset.univ.filter fun i : Fin a => al i = 0).card = d ∧ r + a = ∑ i : Fin a, ρ i + d := by
  let t : Fin a → ℕ := fun i => if al i = 0 then 1 else 0
  have le : ∀ i ∈ Finset.univ, ρ i + dd i ≤ (2 * γ i + m i - 1) + t i := fun i _ => by
    obtain ⟨b1, b2, b3, b4⟩ := h1 i
    simp only [t]
    split_ifs with q
    · rcases b3 q with q | q <;> omega
    · omega
  have s := Finset.sum_le_sum le
  have ht : ∑ i : Fin a, t i = (Finset.univ.filter fun i : Fin a => al i = 0).card := (Finset.card_filter _ _).symm
  have eq := (Finset.sum_eq_sum_iff_of_le le).1 (by simp only [Finset.sum_add_distrib] at s ⊢; omega)
  simp only [Finset.sum_add_distrib] at s
  refine ⟨fun i => ?_, by omega, by omega⟩
  obtain ⟨b1, b2, b3, b4⟩ := h1 i
  have := eq i (Finset.mem_univ i)
  simp only [t] at this
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rw [if_pos q] at this
    rcases b3 q with q | q
    · omega
    · exact q.2
  · rw [if_neg (by omega)] at this; omega

end
end AbsoluteGrothendieck.LevelTreeComparison.Ch
