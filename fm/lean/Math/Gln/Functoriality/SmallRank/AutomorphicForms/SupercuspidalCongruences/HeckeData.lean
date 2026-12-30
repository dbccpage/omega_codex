import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.HeckeData
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements

open scoped NumberField TensorProduct Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix Filter DefiniteUnitaryGroup

set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems.SupercuspidalCongruence
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {n : ℕ} {S : Finset (Pl E)}

def IsMinusculeDiagonal {k : Type} [Field k] {n : ℕ} (ϖ : k) (j : ℕ) (g : GL (Fin n) k) : Prop :=
  g.val = Matrix.diagonal fun i => if i.val < j then ϖ else 1

structure MinusculeHeckeData (F : Frame n B C S) where
  g : HeckeOperatorIndex₃ F × ℕ → FiniteAdelicUnitaryGroup₄ B C
  J : HeckeOperatorIndex₃ F × ℕ → Finset (FiniteAdelicUnitaryGroup₄ B C)
  mem : ∀ i, g i ∈ LocalUnitarySubgroup₂ B C i.1.1.1
  eq : ∀ i, IsMinusculeDiagonal i.1.1.2.2 i.2 (splitPlaceProjection C i.1.1.2.1 (g i))
  reps : ∀ i, IsReps (F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1.1) (g i) (J i)
  repsL : ∀ i, IsReps (SymplecticTransfer.IntegralGLSubgroup i.1.1.1 (Fin n)) (splitPlaceProjection C i.1.1.2.1 (g i)) ((J i).image (splitPlaceProjection C i.1.1.2.1))
  inj : ∀ i : HeckeOperatorIndex₃ F, Set.InjOn (splitPlaceProjection C i.1.2.1) (LocalUnitarySubgroup₂ B C i.1.1)
  KL : ∀ i : HeckeOperatorIndex₃ F, ∀ x ∈ LocalUnitarySubgroup₂ B C i.1.1, x ∈ F.K ↔ splitPlaceProjection C i.1.2.1 x ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n)
  inv : ∀ i, ∃ i' : HeckeOperatorIndex₃ F, i'.1.1 = conjPlace E i.1.1.1 ∧ g (i', i.2) = (g i)⁻¹

theorem Frame.hkj (F : Frame n B C S) (hD : Datum B n C S) : Nonempty (MinusculeHeckeData F) := by
  choose j j1 j2 j3 using fun i : HeckeOperatorIndex₃ F => F.exists_j i.2.2.1 i.1.2.1 i.2.2.2.1
  have h0 : ∀ i : HeckeOperatorIndex₃ F, i.1.2.2 ≠ 0 := fun i e => by
    have := i.2.2.2.2; rw [e, map_zero] at this; exact WithZero.exp_ne_zero this.symm
  let d : ∀ i : HeckeOperatorIndex₃ F × ℕ, GL (Fin n) (Ew E i.1.1.1) := fun i =>
    SymplecticTransfer.dg fun a => if a.val < i.2 then Units.mk0 _ (h0 i.1) else 1
  have hd : ∀ i : HeckeOperatorIndex₃ F × ℕ, IsMinusculeDiagonal i.1.1.2.2 i.2 (d i) := fun i => by
    simp only [IsMinusculeDiagonal, d, SymplecticTransfer.dg, apply_ite Units.val, Units.val_mk0, Units.val_one]
  choose J hJ using fun i : HeckeOperatorIndex₃ F × ℕ => exists_isReps _ SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact (d i)
  have mem : ∀ i x, j i x ∈ LocalUnitarySubgroup₂ B C i.1.1 := fun i x => j1 i ▸ ⟨x, rfl⟩
  have KL : ∀ i : HeckeOperatorIndex₃ F, ∀ x ∈ LocalUnitarySubgroup₂ B C i.1.1, x ∈ F.K ↔ splitPlaceProjection C i.1.2.1 x ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n) := by
    intro i x hx
    obtain ⟨x, rfl⟩ := (j1 i).ge hx
    rw [j2, j3]
  refine ⟨⟨fun i => j i.1 (d i), fun i => (J i).image (j i.1), fun i => mem i.1 _,
    fun i => j2 i.1 _ ▸ hd i, fun i => ?_, fun i => ?_, fun i => injOn_splitMatrixComponent C i.2.2.1 _, KL, fun i => ?_⟩⟩
  · convert (hJ i).map (j i.1) (Function.LeftInverse.injective (j2 i.1))
    ext x
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (j1 i.1).ge h.2
      exact ⟨x, (j3 i.1 x).1 h.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨(j3 i.1 x).2 hx, mem i.1 x⟩
  · rw [Finset.image_image, show (splitPlaceProjection C i.1.1.2.1) ∘ j i.1 = id from funext (j2 i.1), Finset.image_id, j2]
    exact hJ i
  · obtain ⟨e, he, h⟩ := tSplAt (n := n) (B := B) C i.1.1.1
    obtain ⟨ψ', hψ'⟩ := h i.1.1.2.1
    have hw : conjPlace E (conjPlace E i.1.1.1) ≠ conjPlace E i.1.1.1 := fun e => i.1.2.2.1 (cPl_inj e)
    let i' : HeckeOperatorIndex₃ F := ⟨⟨conjPlace E i.1.1.1, ψ', e i.1.1.2.2⟩,
      fun h => i.1.2.1 (cPl_cPl i.1.1.1 ▸ (hD.spl _ h).2), hw, F.O_c _ i.1.2.2.2.1 he ψ' hψ',
      (he.1 _).trans i.1.2.2.2.2⟩
    refine ⟨i', rfl, injOn_splitMatrixComponent C hw ψ' (mem i' _) (by rw [Gv_conjugate_place]; exact inv_mem (mem i.1 _)) ?_⟩
    refine (j2 i' _).trans (Units.ext ((hd (i', i.2)).trans ?_))
    rw [coe_splitMatrixComponent, ← dagger_eq_inv_of_unitary, hψ', ← coe_splitMatrixComponent, j2, hd i, diagonal_map (map_zero _), diagonal_transpose]
    congr 1; ext a; split_ifs <;> simp [i']

end TameTaylorWilesSystems.SupercuspidalCongruence
