import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
namespace Qq
variable {G : Type} [Group G] {B U W : Subgroup G}

theorem exists_mul_mem_of_not_le_simple_quotient (n : IsAbelianSimpleQuotient B U) (nc : ¬ ⁅B, B⁆ ≤ U) (l : W ≤ B) (nw : NormalizesSubgroup₃ B W) (h : ¬ W ≤ U) {b : G} (hb : b ∈ B) : ∃ w ∈ W, b * w ∈ U := by
  let P : Subgroup G :=
    { carrier := {g | g ∈ B ∧ ∃ w ∈ W, g * w ∈ U}
      one_mem' := ⟨B.one_mem, 1, W.one_mem, by simp⟩
      mul_mem' := fun {g g'} ⟨m, w, mw, e⟩ ⟨m', w', mw', e'⟩ => ⟨B.mul_mem m m', _, W.mul_mem (nw _ (B.inv_mem m') w mw) mw', by
        convert U.mul_mem e e' using 1
        group⟩
      inv_mem' := fun {g} ⟨m, w, mw, e⟩ => ⟨B.inv_mem m, _, nw g m _ (W.inv_mem mw), by
        convert U.inv_mem e using 1
        group⟩ }
  rcases n.2.2.resolve_left nc P (fun u m => ⟨n.1 m, 1, W.one_mem, by simpa using m⟩) (fun g m => m.1)
    (fun c hc g ⟨m, w, mw, e⟩ => ⟨B.mul_mem (B.mul_mem hc m) (B.inv_mem hc), _, nw c hc w mw, by
      convert n.2.1 c hc _ e using 1
      group⟩) with e | e
  · exact absurd (fun w m => e.le ⟨l m, _, W.inv_mem m, by simp⟩) h
  · exact (e.ge hb).2
end Qq

theorem simultaneous_lift_simple_quotients : HilbertianFields.SimultaneousLiftSimpleQuotients := by
  intro G _ B W T c fin
  induction T, fin using Set.Finite.induction_on generalizing W c with
  | empty => exact fun _ _ _ _ => ⟨1, W.one_mem, fun U m => m.elim⟩
  | @insert V T _ _ ih =>
    intro ni l nw hc
    have nV := ni V (Set.mem_insert _ _)
    have nT : ∀ U ∈ T, IsAbelianSimpleQuotient B U := fun U m => ni U (Set.mem_insert_of_mem _ m)
    by_cases e : ⁅B, B⁆ ≤ V ∨ W ≤ V
    · obtain ⟨w, m, h⟩ := ih W c nT l nw hc
      refine ⟨w, m, fun U mU => ?_⟩
      rcases mU with rfl | mU
      exacts [e.imp id Or.inl, h U mU]
    obtain ⟨w₀, m₀, h₀⟩ := Qq.exists_mul_mem_of_not_le_simple_quotient nV (not_or.1 e).1 l nw (not_or.1 e).2 hc
    obtain ⟨w₁, m₁, h⟩ := ih (W ⊓ V) (c * w₀) nT (inf_le_left.trans l) (fun b hb u m => ⟨nw b hb u m.1, nV.2.1 b hb u m.2⟩) (B.mul_mem hc (l m₀))
    have inV : c * (w₀ * w₁) ∈ V := by rw [← mul_assoc]; exact V.mul_mem h₀ m₁.2
    refine ⟨w₀ * w₁, W.mul_mem m₀ m₁.1, fun U mU => ?_⟩
    rcases mU with rfl | mU
    · exact Or.inr (Or.inr inV)
    rcases h U mU with k | k | k
    · exact Or.inl k
    · by_contra z
      obtain ⟨z1, z2⟩ := not_or.1 z
      obtain ⟨z2, z3⟩ := not_or.1 z2
      have nU := nT U mU
      refine z1 (Subgroup.commutator_le.2 fun a ha b hb => ?_)
      obtain ⟨w, mw, ew⟩ := Qq.exists_mul_mem_of_not_le_simple_quotient nU z1 l nw z2 ha
      obtain ⟨v, mv, ev⟩ := Qq.exists_mul_mem_of_not_le_simple_quotient nU z1 nV.1 nV.2.1 (fun q => z3 (q inV)) hb
      have c1 : w⁻¹ * (v⁻¹ * w * v⁻¹⁻¹) ∈ U := k (Subgroup.mem_inf.2 ⟨W.mul_mem (W.inv_mem mw) (nw _ (B.inv_mem (nV.1 mv)) w mw), by
        rw [show w⁻¹ * (v⁻¹ * w * v⁻¹⁻¹) = w⁻¹ * v⁻¹ * w⁻¹⁻¹ * v by group]
        exact V.mul_mem (nV.2.1 _ (B.inv_mem (l mw)) _ (V.inv_mem mv)) mv⟩)
      have c2 := U.mul_mem (U.mul_mem ew (U.mul_mem (U.mul_mem (nU.2.1 _ (B.inv_mem (l mw)) _ ev) c1) (U.inv_mem ev))) (nU.2.1 b hb _ (U.inv_mem ew))
      convert c2 using 1
      rw [commutatorElement_def]
      group
    · exact Or.inr (Or.inr (by rwa [← mul_assoc]))

end HilbertianFields.HilbertianProofs
