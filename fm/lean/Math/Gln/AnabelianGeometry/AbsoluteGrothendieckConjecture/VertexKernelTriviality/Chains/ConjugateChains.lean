import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.OneLevelTrees
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.MarkedExtensionTwoLevels.ConjugateChains

namespace AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.MarkedExtensionTwoLevels AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ nz HasCharacterRank)
open AbsoluteGrothendieck.ClosedGroupLevels (LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Chain)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* Γ) (x : Fin 0 → π.ker)

def ch0_Eq (N : Subgroup π.ker) : Prop := ∀ h ∈ nz N, ∀ X : Subgroup π.ker, (X ∈ LevelVertices₂ π x N → cj h X ∈ LevelVertices₂ π x N) ∧
  (X ∈ LevelEdges₂ π x N → cj h X ∈ LevelEdges₂ π x N) ∧ (X ∈ LevelCusps₂ π x N → cj h X ∈ LevelCusps₂ π x N)
def chainsUniqueUpToConj (N N' V X : Subgroup π.ker) : Prop :=
  ∃ (m : ℕ) (A : Fin (m + 1) → Subgroup π.ker) (B : Fin m → Subgroup π.ker) (X' : Subgroup π.ker),
    ∀ (m2 : ℕ) (A2 : Fin (m2 + 1) → Subgroup π.ker) (B2 : Fin m2 → Subgroup π.ker) (X2 : Subgroup π.ker),
      Chain π x N N' V X m2 A2 B2 X2 → ∃ h : m = m2, ∀ i : Fin m, ∃ o ∈ LevelTreeComparison.Op p N, B2 (i.cast h) = cj o (B i) ∧
        A2 (i.cast h).castSucc = cj o (A i.castSucc) ∧ A2 (i.cast h).succ = cj o (A i.succ)

variable {π x}
theorem chain_conj₂ {N N' V X X' : Subgroup π.ker} {m : ℕ} {A : Fin (m + 1) → Subgroup π.ker}
    {B : Fin m → Subgroup π.ker} (e1 : ch0_Eq π x N) (e2 : ch0_Eq π x N') {h : π.ker} (h2 : h ∈ nz N') (h1 : h ∈ nz N)
    (hV : cj h V = V) (hX : cj h X = X) (c : Chain π x N N' V X m A B X') :
    Chain π x N N' V X m (fun i : Fin (m + 1) => cj h (A i)) (fun i : Fin m => cj h (B i)) (cj h X') where
  vt := fun i => (e2 h h2 _).1 (c.vt i)
  ed := fun i => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := c.ed i
    exact ⟨(e2 h h2 _).2.1 a1, subgroup_cj_mono h a2, subgroup_cj_mono h a3, fun q => a4 (subgroup_eq_of_cj_eq q), by
      rw [Im_cj_eq_cj_Im p h1, a5, hX]⟩
  inj := fun i j o ho q => c.inj i j _ (conj_mem_Op_of_mem_nz p h1 ho) (by
    rw [subgroup_cj_mul, subgroup_cj_mul, ← q, subgroup_cj_inv_cj])
  fst := by rw [Im_cj_eq_cj_Im p h1, c.fst, hV]
  mid := fun i a b => by rw [Im_cj_eq_cj_Im p h1, c.mid i a b, hX]
  lastE := fun q => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := c.lastE q
    rw [Im_cj_eq_cj_Im p h1]
    exact ⟨a1, by rw [a2, subgroup_cj_bot], (e1 h h1 _).1 a3, fun r => a4 (subgroup_eq_of_cj_eq (r.trans hV.symm)),
      hX ▸ subgroup_cj_mono h a5⟩
  lastC := fun q => by
    obtain ⟨a1, a2, a3, a4⟩ := c.lastC q
    exact ⟨fun r => by rw [Im_cj_eq_cj_Im p h1, a1 r, hX], (e2 h h2 _).2.2 a2, subgroup_cj_mono h a3, by
      rw [Im_cj_eq_cj_Im p h1, a4, hX]⟩

theorem ch0_mv {N N' V X X' : Subgroup π.ker} {m : ℕ} {A : Fin (m + 1) → Subgroup π.ker}
    {B : Fin m → Subgroup π.ker} (e1 : ch0_Eq π x N) (e2 : ch0_Eq π x N') (u : chainsUniqueUpToConj π x N N' V X) {h : π.ker}
    (h2 : h ∈ nz N') (h1 : h ∈ nz N) (hV : cj h V = V) (hX : cj h X = X) (c : Chain π x N N' V X m A B X')
    (i : Fin m) : MovesTripleAs N h (B i) (A i.castSucc) (A i.succ) := by
  obtain ⟨m0, A0, B0, X0, u⟩ := u
  obtain ⟨q, a⟩ := u _ _ _ _ c
  obtain ⟨q', a'⟩ := u _ _ _ _ (chain_conj₂ e1 e2 h2 h1 hV hX c)
  subst q
  simp only [Fin.cast_eq_self] at a a'
  obtain ⟨o, ho, b1, b2, b3⟩ := a i
  obtain ⟨o', ho', c1, c2, c3⟩ := a' i
  refine ⟨o' * o⁻¹, N.mul_mem (Op_le_self p N ho') (N.inv_mem (Op_le_self p N ho)), ?_, ?_, ?_⟩
  · rw [c1, b1, subgroup_cj_mul, subgroup_cj_inv_cj]
  · rw [c2, b2, subgroup_cj_mul, subgroup_cj_inv_cj]
  · rw [c3, b3, subgroup_cj_mul, subgroup_cj_inv_cj]

theorem ch0_path {N N' V X X' : Subgroup π.ker} {m : ℕ} {A : Fin (m + 1) → Subgroup π.ker}
    {B : Fin m → Subgroup π.ker} (e1 : ch0_Eq π x N) (e2 : ch0_Eq π x N') (u : chainsUniqueUpToConj π x N N' V X)
    (c : Chain π x N N' V X m A B X') (P : π.ker → Prop)
    (hP : ∀ h : π.ker, P h → h ∈ nz N' ∧ h ∈ nz N ∧ cj h V = V ∧ cj h X = X) (i : Fin (m + 1)) :
    (td0 p π x).Path N' N P (A 0) (A i) := by
  induction i using Fin.induction with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih =>
    obtain ⟨a1, a2, a3, a4, -⟩ := c.ed i
    refine Relation.ReflTransGen.tail ih ⟨B i, ⟨a1, c.vt _, c.vt _, a4, a2, a3⟩, fun h hh => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hP h hh
    exact ch0_mv e1 e2 u b1 b2 b3 b4 c i

theorem ch0_chain_one {N N' C U U' : Subgroup π.ker} (hd : Disjoint (LevelEdges₂ π x N) (LevelCusps₂ π x N))
    (h' : ClosedGroupLevels.Ends π x N' C U U') (h : ClosedGroupLevels.Ends π x N (Im p N C) (Im p N U) (Im p N U')) :
    Chain π x N N' (Im p N U) (Im p N C) 1 ![U, U'] ![C] ⊥ where
  vt := fun i => by
    fin_cases i
    · exact h'.2.1
    · exact h'.2.2.1
  ed := fun i => by
    fin_cases i
    exact ⟨h'.1, h'.2.2.2.2.1, h'.2.2.2.2.2, h'.2.2.2.1, rfl⟩
  inj := fun i j _ _ _ => Subsingleton.elim i j
  fst := rfl
  mid := fun i a b => by
    fin_cases i
    · exact absurd rfl a
    · exact absurd rfl b
  lastE := fun _ => ⟨one_ne_zero, rfl, h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2.2⟩
  lastC := fun q => (Set.disjoint_left.1 hd h.1 q).elim

end
end AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
