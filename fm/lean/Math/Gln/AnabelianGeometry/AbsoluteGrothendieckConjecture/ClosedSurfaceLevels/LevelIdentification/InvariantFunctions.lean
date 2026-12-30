import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.FlagSystem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.ProPResidual

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem id_pow {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] (hP : ProP p F)
    {U : Subgroup F} (hU : IsOpen (U : Set F)) : ∃ k : ℕ, ∀ g : F, g ^ p ^ k ∈ U := by
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, hk⟩ := hP U.normalCore (Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ (U.isClosed_of_isOpen hU))) inferInstance
  exact ⟨k, fun g => U.normalCore_le (hk ▸ U.normalCore.pow_index_mem g)⟩
theorem Cx.id_jEn (c : Cx π x N N') {u : π.ker} (hu : u ∈ N) {C V1 V2 : Subgroup π.ker} (h : Ends π x N' C V1 V2) :
    Ends π x N' (cj u C) (cj u V1) (cj u V2) :=
  ⟨c.conj_mem_levelEdges_of_pair hu h.1, c.conj_mem_levelVertices_of_pair hu h.2.1, c.conj_mem_levelVertices_of_pair hu h.2.2.1, fun e => h.2.2.2.1 (cj_eq_cj_iff.1 e), cj_le_cj_iff.2 h.2.2.2.2.1,
    cj_le_cj_iff.2 h.2.2.2.2.2⟩
theorem Cx.id_two (c : Cx π x N N') {C V1 V2 W1 W2 : Subgroup π.ker} (h : Ends π x N' C V1 V2)
    (h' : Ends π x N' C W1 W2) : (V1 = W1 ∧ V2 = W2) ∨ (V1 = W2 ∧ V2 = W1) := by
  obtain ⟨a, -, b, -, -, -, -, u⟩ := c.ed2 C h.1
  have n1 := h.2.2.2.1
  have n2 := h'.2.2.2.1
  rcases u V1 h.2.1 h.2.2.2.2.1 with e1 | e1 <;> rcases u V2 h.2.2.1 h.2.2.2.2.2 with e2 | e2 <;>
    rcases u W1 h'.2.1 h'.2.2.2.2.1 with e3 | e3 <;> rcases u W2 h'.2.2.1 h'.2.2.2.2.2 with e4 | e4 <;> simp_all
theorem id_inv [CompactSpace π.ker] (c : Cx π x N N') (hN : IsOpen (N : Set π.ker)) {U U2 : Subgroup π.ker}
    (hU : U ≤ N) (k : ℕ) (hk : ∀ g ∈ N, g ^ p ^ k ∈ U) (o2 : IsOpen (U2 : Set π.ker)) (l2 : U2 ≤ U) (l3 : U2 ≤ N')
    (f : Subgroup π.ker → ZMod p) (h1 : ∀ V ∈ LevelVertices₂ π x N', ∀ u ∈ U2, f (cj u V) = f V)
    (h2 : ∀ s ∈ U, ∀ C V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 → f (cj s V2) - f (cj s V1) = f V2 - f V1)
    (hc : ∀ (U : Subgroup π.ker) (b : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → U ≤ N' →
      (∀ V ∈ LevelVertices₂ π x N', ∀ u ∈ U, b (cj u V) ↔ b V) →
      (∀ C ∈ LevelEdges₂ π x N', ∀ V1 ∈ LevelVertices₂ π x N', ∀ V2 ∈ LevelVertices₂ π x N', C ≤ V1 → C ≤ V2 → (b V1 ↔ b V2)) →
      ∀ V1 ∈ LevelVertices₂ π x N', ∀ V2 ∈ LevelVertices₂ π x N', b V1 ↔ b V2) :
    ∀ o ∈ Op p N, ∀ V ∈ LevelVertices₂ π x N', f (cj o V) = f V := by
  have cst : ∀ s ∈ U, ∀ V ∈ LevelVertices₂ π x N', ∀ W ∈ LevelVertices₂ π x N', f (cj s W) - f W = f (cj s V) - f V := by
    intro s hs V hV W hW
    refine (hc (U2 ⊓ cj s⁻¹ U2) (fun Z => f (cj s Z) - f Z = f (cj s V) - f V)
      (o2.inter (cE_coe_eq_cj π s⁻¹ U2 ▸ isOpen_cE π _ o2)) (inf_le_left.trans l3) (fun Z hZ u hu => ?_)
      (fun C hC V1 a1 V2 a2 b1 b2 => ?_) V hV W hW).1 rfl
    · have e : cj s (cj u Z) = cj (s⁻¹⁻¹ * u * s⁻¹) (cj s Z) := by
        rw [← cj_mul_left, ← cj_mul_left, inv_inv, inv_mul_cancel_right]
      rw [e, h1 _ (c.conj_mem_levelVertices_of_pair (hU hs) hZ) _ (mem_cj_iff.1 hu.2), h1 Z hZ u hu.1]
    · by_cases hne : V1 = V2
      · rw [hne]
      · have e := h2 s hs C V1 V2 ⟨hC, a1, a2, hne, b1, b2⟩
        have e2 : f (cj s V1) - f V1 = f (cj s V2) - f V2 := by linear_combination -e
        rw [e2]
  let K : Subgroup π.ker :=
    { carrier := {s | s ∈ N ∧ ∀ V ∈ LevelVertices₂ π x N', f (cj s V) = f V}
      one_mem' := ⟨one_mem _, fun V _ => by rw [cj_one_left]⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun V hV => by
        rw [cj_mul_left, ha.2 _ (c.conj_mem_levelVertices_of_pair hb.1 hV), hb.2 V hV]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun V hV => by
        rw [← ha.2 _ (c.conj_mem_levelVertices_of_pair (inv_mem ha.1) hV), cj_cj_inv₂]⟩ }
  have hK : IsOpen (K : Set π.ker) := Subgroup.isOpen_mono (H₁ := U2) (fun u hu => ⟨hU (l2 hu), fun V hV => h1 V hV u hu⟩) o2
  have pw : ∀ s ∈ U, ∀ V ∈ LevelVertices₂ π x N', ∀ j : ℕ, f (cj (s ^ j) V) = f V + j * (f (cj s V) - f V) := by
    intro s hs V hV j
    induction j with
    | zero => simp [cj_one_left]
    | succ j ih =>
      have e := cst s hs V hV _ (c.conj_mem_levelVertices_of_pair (N.pow_mem (hU hs) j) hV)
      rw [pow_succ', cj_mul_left]
      push_cast
      linear_combination e + ih
  refine fun o ho => (LevelTreeComparison.MaximalProPQuotient.proPResidual_le_of_pow_mem (M := K) (N.isClosed_of_isOpen hN) (hK.preimage continuous_subtype_val) (k + 1)
    (fun g hg => ⟨N.pow_mem hg _, fun V hV => ?_⟩) ho).2
  rw [pow_succ, pow_mul, pw _ (hk g hg) V hV, ZMod.natCast_self, zero_mul, add_zero]
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id
