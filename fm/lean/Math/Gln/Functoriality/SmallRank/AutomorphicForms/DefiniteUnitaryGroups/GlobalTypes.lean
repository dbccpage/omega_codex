import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.TwistedTensorAction
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped UnitaryBaseChange
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ prG act Datum)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
def GlobalTypeOfLocalFactors : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ (F : DefiniteUnitaryGroup.Frame N B C S), DefiniteUnitaryGroup.FrameFacts F → ∀ (l : UnitaryBaseChange.HighestWeightDatum A) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)),
  UnitaryBaseChange.ConstA (C := C) l π → ∀ (Q : Finset (AdelicSymplecticBasics.Pl E)), (∀ w ∈ Q, ∀ w' ∈ Q, w' = AutomorphyLiftingStatement.conjPlace E w → w' = w) →
  ∀ (J : AdelicSymplecticBasics.Pl E → Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (d : AdelicSymplecticBasics.Pl E → ℕ) (τ : ∀ w, FiniteAdelicUnitaryGroup₄ B C →* Mat (d w) ℂ),
  (∀ w ∈ Q, ∀ g, prG C w g = 1 → τ w g = 1) →
  (∀ w ∈ Q, J w ≤ F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ∧ IsCompact (J w : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ IsOpen {k : J w | τ w k = 1}) →
  (∀ w ∈ Q, ∃ j : (Fin (d w) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
    ∀ k ∈ J w, ∀ y, j (τ w k *ᵥ y) = act UnitaryBaseChange.t1 k (j y)) →
  (∀ w, w ∉ Q → AutomorphyLiftingStatement.conjPlace E w ∉ Q → DefiniteUnitaryGroup.HasNonzeroFixedVector UnitaryBaseChange.t1 π (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) →
  ∃ j : ((∀ w : Q, Fin (d w)) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
    ∀ u ∈ F.K, (∀ w ∈ Q, ∃ k ∈ J w, prG C w k = prG C w u) → ∀ y,
      j (DefiniteUnitaryGroup.piHom (fun w : Q => τ w.1) u *ᵥ y) = act UnitaryBaseChange.t1 u (j y)
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical DefiniteUnitaryGroup
open NumberField
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ prG act Frame FrameFacts HasNonzeroFixedVector TrivialComponentsSubgroup mem_trivialComponentsSubgroup_iff mem_iso1 Iso')
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems.GlobalTypeForms
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {n : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)} {F : Frame n B C S}
  {κ : Type} [Fintype κ] [DecidableEq κ] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ}
  {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}

theorem glob' (H : FrameFacts F) (hirr : DefiniteUnitaryGroup.Irr (act τ) π) (sm : ∀ f ∈ π, IsOpen {g | act τ g f = f})
    (T₀ : Set (AutomorphyLiftingStatement.Pl E)) (h : ∀ w ∉ T₀, HasNonzeroFixedVector τ π (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) :
    HasNonzeroFixedVector τ π (F.K ⊓ TrivialComponentsSubgroup B C T₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  have := H.top
  have key : ∀ T : Finset (AutomorphyLiftingStatement.Pl E), HasNonzeroFixedVector τ π (F.K ⊓ TrivialComponentsSubgroup B C (T₀ ∪ T) : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) →
      HasNonzeroFixedVector τ π (F.K ⊓ TrivialComponentsSubgroup B C T₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert w T _ ih =>
      rintro ⟨x, hx, x0, hf⟩
      refine ih ?_
      by_cases hw : w ∈ T₀
      · refine ⟨x, hx, x0, fun u hu => hf u ⟨hu.1, mem_trivialComponentsSubgroup_iff.2 ?_⟩⟩
        rintro v (hv | hv)
        · exact mem_trivialComponentsSubgroup_iff.1 hu.2 v (.inl hv)
        · rcases Finset.mem_insert.1 hv with rfl | hv
          · exact mem_trivialComponentsSubgroup_iff.1 hu.2 _ (.inl hw)
          · exact mem_trivialComponentsSubgroup_iff.1 hu.2 _ (.inr hv)
      · obtain ⟨y, hy, y0, hy'⟩ := h w hw
        obtain ⟨z, hz, h1, h2, z0⟩ := DefiniteUnitaryGroup.combine hirr sm _ _ (H.exists_trivialComponents_mul_localUnitary w) (H.cm w) _ inf_le_right
          (H.cptV w) 1 DefiniteUnitaryGroup.isOpen_setOf_one_hom_eq_one
          (Iso' (act τ) (F.K ⊓ TrivialComponentsSubgroup B C (T₀ ∪ T) ⊓ TrivialComponentsSubgroup B C {w, AutomorphyLiftingStatement.conjPlace E w}) 1)
          (fun a ha x hx => mem_iso1.2 fun k hk => by
            rw [← Module.End.mul_apply, ← map_mul, ← H.cm w a ha k hk.2, map_mul, Module.End.mul_apply,
              mem_iso1.1 hx k hk]) hx
          (mem_iso1.2 fun k hk => hf k ⟨hk.1.1, mem_trivialComponentsSubgroup_iff.2 (by
            rintro v (hv | hv)
            · exact mem_trivialComponentsSubgroup_iff.1 hk.1.2 v (.inl hv)
            · rcases Finset.mem_insert.1 hv with rfl | hv
              · exact mem_trivialComponentsSubgroup_iff.1 hk.2 _ (by simp)
              · exact mem_trivialComponentsSubgroup_iff.1 hk.1.2 _ (.inr hv))⟩) x0 hy (mem_iso1.2 hy') y0
        refine ⟨z, hz, z0, fun g hg => ?_⟩
        obtain ⟨a, ha, b1, b2, b3⟩ := H.dec' w g
        have : g = g * a⁻¹ * a := by simp
        rw [this, map_mul, Module.End.mul_apply, mem_iso1.1 h2 a ⟨b2 hg.1, ha⟩]
        refine mem_iso1.1 h1 _ ⟨⟨F.K.mul_mem hg.1 (F.K.inv_mem (b2 hg.1)), mem_trivialComponentsSubgroup_iff.2 fun u hu => ?_⟩, b1⟩
        have := mem_trivialComponentsSubgroup_iff.1 hg.2 u hu
        simp [this, b3 u this]
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 hirr.1
  obtain ⟨T, hT⟩ := H.nhd
    { carrier := {g | act τ g x = x}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp } (sm x hx)
  exact key T ⟨x, hx, x0, fun g hg => hT g hg.1 fun w hw => mem_trivialComponentsSubgroup_iff.1 hg.2 w (.inr hw)⟩

theorem glob_core (FF : FrameFacts F) (hirr : DefiniteUnitaryGroup.Irr (act (UnitaryBaseChange.t1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ)) π)
    (sm : ∀ f ∈ π, IsOpen {g | act (UnitaryBaseChange.t1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) g f = f})
    (Q : Finset (AutomorphyLiftingStatement.Pl E)) (hQ : ∀ w ∈ Q, ∀ w' ∈ Q, w' = AutomorphyLiftingStatement.conjPlace E w → w' = w)
    (J : AutomorphyLiftingStatement.Pl E → Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (d : AutomorphyLiftingStatement.Pl E → ℕ) (τ : ∀ w, FiniteAdelicUnitaryGroup₄ B C →* Mat (d w) ℂ)
    (hτ1 : ∀ w ∈ Q, ∀ g, prG C w g = 1 → τ w g = 1)
    (hJ : ∀ w ∈ Q, J w ≤ F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ∧ IsCompact (J w : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ IsOpen {k : J w | τ w k = 1})
    (hj : ∀ w ∈ Q, ∃ j : (Fin (d w) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
      ∀ k ∈ J w, ∀ y, j (τ w k *ᵥ y) = act UnitaryBaseChange.t1 k (j y))
    (hfx : ∀ w, w ∉ Q → AutomorphyLiftingStatement.conjPlace E w ∉ Q → HasNonzeroFixedVector UnitaryBaseChange.t1 π (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) :
    ∃ j : ((∀ w : Q, Fin (d w)) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
      ∀ u ∈ F.K, (∀ w ∈ Q, ∃ k ∈ J w, prG C w k = prG C w u) → ∀ y,
        j (DefiniteUnitaryGroup.piHom (fun w : Q => τ w.1) u *ᵥ y) = act UnitaryBaseChange.t1 u (j y) := by
  have := FF.top
  let T₀ : Set (AutomorphyLiftingStatement.Pl E) := {w | w ∈ Q ∨ AutomorphyLiftingStatement.conjPlace E w ∈ Q}
  obtain ⟨x, hx, x0, hxR⟩ := glob' FF hirr sm T₀ fun w hw =>
    hfx w (fun h => hw (.inl h)) (fun h => hw (.inr h))
  choose ji ji0 hiπ hiJ using fun w : Q => hj w.1 w.2
  have nc : ∀ w w' : Q, w' ≠ w → w'.1 ≠ w.1 ∧ w'.1 ≠ AutomorphyLiftingStatement.conjPlace E w.1 := fun w w' h =>
    ⟨fun e => h (Subtype.ext e), fun e => h (Subtype.ext (hQ _ w.2 _ w'.2 e))⟩
  have hGv : ∀ (w w' : Q), w' ≠ w → ∀ k ∈ J w, prG C w'.1 k = 1 := fun w w' h k hk =>
    DefiniteUnitaryGroup.mem_Gv'.1 ((hJ w.1 w.2).1 hk).2 _ (nc w w' h).1 (nc w w' h).2
  obtain ⟨j, j0, hjπ, hR, hJ'⟩ := tens (d := fun w : Q => d w) hirr sm (fun w : Q => DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w.1)
    (fun w : Q => TrivialComponentsSubgroup B C {w.1, AutomorphyLiftingStatement.conjPlace E w.1}) (fun w => FF.exists_trivialComponents_mul_localUnitary w.1) (fun w => FF.cm w.1)
    (fun w : Q => J w.1) (fun w k hk => ((hJ w.1 w.2).1 hk).2) (fun w => (hJ w.1 w.2).2.1)
    (fun w : Q => τ w.1) (fun w w' h k hk => hτ1 _ w'.2 _ (hGv w w' h k hk))
    (fun w => (hJ w.1 w.2).2.2)
    (fun w w' h k hk => mem_trivialComponentsSubgroup_iff.2 (by
      have h2 : ∀ u, u ≠ w'.1 → u ≠ AutomorphyLiftingStatement.conjPlace E w'.1 → prG C u k = 1 := DefiniteUnitaryGroup.mem_Gv'.1 ((hJ w'.1 w'.2).1 hk).2
      rintro u (rfl | rfl)
      · exact hGv w' w h.symm k hk
      · exact h2 _ (fun e => (nc w w' h).2 e.symm) (fun e => (nc w w' h).1 (by
          have := congrArg (AutomorphyLiftingStatement.conjPlace E) e
          simpa [AutomorphyLiftingStatement.cPl_cPl] using this.symm))))
    (F.K ⊓ TrivialComponentsSubgroup B C T₀) (fun w r hr => mem_trivialComponentsSubgroup_iff.2 (by
      rintro u (rfl | rfl)
      · exact mem_trivialComponentsSubgroup_iff.1 hr.2 _ (.inl w.2)
      · exact mem_trivialComponentsSubgroup_iff.1 hr.2 _ (.inr (by simpa [AutomorphyLiftingStatement.cPl_cPl] using w.2))))
    (fun w r hr => hτ1 _ w.2 _ (mem_trivialComponentsSubgroup_iff.1 hr.2 _ (.inl w.2))) hx x0 hxR ji ji0 hiπ hiJ
  refine ⟨j, j0, hjπ, fun u hu hk y => ?_⟩
  have key : ∀ s : Finset Q, ∀ u ∈ F.K, (∀ w ∈ s, ∃ k ∈ J w.1, prG C w.1 k = prG C w.1 u) →
      (∀ w : Q, w ∉ s → prG C w.1 u = 1) →
      tw (act UnitaryBaseChange.t1) (DefiniteUnitaryGroup.piHom (fun w : Q => τ w.1)) u j = j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u hu _ h1
      refine hR u ⟨hu, mem_trivialComponentsSubgroup_iff.2 ?_⟩
      rintro v (hv | hv)
      · exact h1 ⟨v, hv⟩ (by simp)
      · have := UnitaryFormsExistence.localComponent_conj_eq_one FF _ u (h1 ⟨_, hv⟩ (by simp))
        rwa [AutomorphyLiftingStatement.cPl_cPl] at this
    | insert w s hw ih =>
      intro u hu h0 h1
      obtain ⟨k, hk, e⟩ := h0 w (Finset.mem_insert_self _ _)
      have hkK : k ∈ F.K := ((hJ w.1 w.2).1 hk).1
      have hu' := ih (u * k⁻¹) (F.K.mul_mem hu (F.K.inv_mem hkK)) (fun w' hw' => by
        obtain ⟨k', hk', e'⟩ := h0 w' (Finset.mem_insert_of_mem hw')
        have hne : w' ≠ w := fun h => hw (h ▸ hw')
        refine ⟨k', hk', ?_⟩
        rw [e', map_mul, map_inv, hGv w w' hne k hk]; simp) (fun w' hw' => by
        by_cases h : w' = w
        · subst h; rw [map_mul, map_inv, e]; simp
        · rw [map_mul, map_inv, hGv w w' h k hk, h1 w' (by simp [h, hw'])]; simp)
      have e2 : u = u * k⁻¹ * k := by simp
      rw [e2, map_mul, Module.End.mul_apply, hJ' w k hk, hu']
  exact tw_fix.1 (key Finset.univ u hu (fun w _ => hk w.1 w.2) (by simp)) y

end
end TameTaylorWilesSystems.GlobalTypeForms

namespace TameTaylorWilesSystems.UnitaryDatumConstruction₂
open TameTaylorWilesSystems.GlobalTypeForms
theorem globalTypeOfLocalFactors_holds : GlobalTypeOfLocalFactors := by
  intro E _ _ B _ _ _ _ _ N C S A _ _ _ _ F FF l π hπ Q hQ J d τ hτ1 hJ hj hfx
  have := FF.top
  refine glob_core FF ⟨hπ.2.1, hπ.2.2.1, hπ.2.2.2⟩ (fun f hf => ?_) Q hQ J d τ hτ1 hJ hj hfx
  obtain ⟨-, U, hU, hU'⟩ := UnitaryFormsExistence.equivariant_and_smooth_of_mem_SFa l (hπ.1 hf)
  let H : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
    { carrier := {g | act UnitaryBaseChange.t1 g f = f}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := H) (fun u hu => hU' u hu) hU
end TameTaylorWilesSystems.UnitaryDatumConstruction₂
end
section

open scoped NumberField TensorProduct Matrix Topology Classical DefiniteUnitaryGroup
open NumberField
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ prG act Frame FrameFacts HasNonzeroFixedVector TrivialComponentsSubgroup mem_trivialComponentsSubgroup_iff)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems.GlobalTypeForms
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {n : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)} {F : Frame n B C S}
  {κ : Type} [Fintype κ] [DecidableEq κ]
  {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}

theorem exists_intertwiner_of_local_components (FF : FrameFacts F) (hirr : DefiniteUnitaryGroup.Irr (act (UnitaryBaseChange.t1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ)) π)
    (sm : ∀ f ∈ π, IsOpen {g | act (UnitaryBaseChange.t1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) g f = f})
    (Q : Finset (AutomorphyLiftingStatement.Pl E)) (hQ : ∀ w ∈ Q, ∀ w' ∈ Q, w' = AutomorphyLiftingStatement.conjPlace E w → w' = w)
    (J : AutomorphyLiftingStatement.Pl E → Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (d : AutomorphyLiftingStatement.Pl E → ℕ) (τ : ∀ w, J w →* Mat (d w) ℂ)
    (hJ : ∀ w ∈ Q, J w ≤ F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ∧ IsCompact (J w : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ IsOpen {k : J w | τ w k = 1})
    (hj : ∀ w ∈ Q, ∃ j : (Fin (d w) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
      ∀ k : J w, ∀ y, j (τ w k *ᵥ y) = act UnitaryBaseChange.t1 (k : FiniteAdelicUnitaryGroup₄ B C) (j y))
    (hfx : ∀ w, w ∉ Q → AutomorphyLiftingStatement.conjPlace E w ∉ Q → HasNonzeroFixedVector UnitaryBaseChange.t1 π (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) :
    ∃ j : ((∀ w : Q, Fin (d w)) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
      ∀ u ∈ F.K, ∀ k : ∀ w : Q, J w, (∀ w : Q, prG C w (k w : FiniteAdelicUnitaryGroup₄ B C) = prG C w u) → ∀ y,
        j ((Matrix.of fun a b => ∏ w : Q, τ w (k w) (a w) (b w)) *ᵥ y) = act UnitaryBaseChange.t1 u (j y) := by
  have := FF.top
  let T₀ : Set (AutomorphyLiftingStatement.Pl E) := {w | w ∈ Q ∨ AutomorphyLiftingStatement.conjPlace E w ∈ Q}
  obtain ⟨x, hx, x0, hxR⟩ := glob' FF hirr sm T₀ fun w hw =>
    hfx w (fun h => hw (.inl h)) (fun h => hw (.inr h))
  choose ji ji0 hiπ hiJ using fun w : Q => hj w.1 w.2
  have nc : ∀ w w' : Q, w' ≠ w → w'.1 ≠ w.1 ∧ w'.1 ≠ AutomorphyLiftingStatement.conjPlace E w.1 := fun w w' h =>
    ⟨fun e => h (Subtype.ext e), fun e => h (Subtype.ext (hQ _ w.2 _ w'.2 e))⟩
  have hGv : ∀ (w w' : Q), w' ≠ w → ∀ k ∈ J w, prG C w'.1 k = 1 := fun w w' h k hk =>
    DefiniteUnitaryGroup.mem_Gv'.1 ((hJ w.1 w.2).1 hk).2 _ (nc w w' h).1 (nc w w' h).2
  obtain ⟨j, j0, hjπ, St, hR, hJ', hSt⟩ := exists_tensor_intertwiner_and_subgroup (d := fun w : Q => d w) hirr sm
    (fun w : Q => DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w.1)
    (fun w : Q => TrivialComponentsSubgroup B C {w.1, AutomorphyLiftingStatement.conjPlace E w.1}) (fun w => FF.exists_trivialComponents_mul_localUnitary w.1) (fun w => FF.cm w.1)
    (fun w : Q => J w.1) (fun w k hk => ((hJ w.1 w.2).1 hk).2) (fun w => (hJ w.1 w.2).2.1)
    (fun w : Q => τ w.1) (fun w => (hJ w.1 w.2).2.2)
    (fun w w' h k hk => mem_trivialComponentsSubgroup_iff.2 (by
      have h2 : ∀ u, u ≠ w'.1 → u ≠ AutomorphyLiftingStatement.conjPlace E w'.1 → prG C u k = 1 := DefiniteUnitaryGroup.mem_Gv'.1 ((hJ w'.1 w'.2).1 hk).2
      rintro u (rfl | rfl)
      · exact hGv w' w h.symm k hk
      · exact h2 _ (fun e => (nc w w' h).2 e.symm) (fun e => (nc w w' h).1 (by
          have := congrArg (AutomorphyLiftingStatement.conjPlace E) e
          simpa [AutomorphyLiftingStatement.cPl_cPl] using this.symm))))
    (F.K ⊓ TrivialComponentsSubgroup B C T₀) (fun w r hr => mem_trivialComponentsSubgroup_iff.2 (by
      rintro u (rfl | rfl)
      · exact mem_trivialComponentsSubgroup_iff.1 hr.2 _ (.inl w.2)
      · exact mem_trivialComponentsSubgroup_iff.1 hr.2 _ (.inr (by simpa [AutomorphyLiftingStatement.cPl_cPl] using w.2))))
    hx x0 hxR ji ji0 hiπ hiJ
  refine ⟨j, j0, hjπ, fun u hu k hk y => hSt u k ?_ y⟩
  have key : ∀ s : Finset Q, ∀ u ∈ F.K, ∀ p : ∀ w : Q, J w.1,
      (∀ w ∈ s, prG C w.1 (p w : FiniteAdelicUnitaryGroup₄ B C) = prG C w.1 u) →
      (∀ w : Q, w ∉ s → p w = 1 ∧ prG C w.1 u = 1) → (u, p) ∈ St := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u hu p _ h1
      have hp : p = 1 := funext fun w => (h1 w (by simp)).1
      rw [hp]
      refine hR u ⟨hu, mem_trivialComponentsSubgroup_iff.2 ?_⟩
      rintro v (hv | hv)
      · exact (h1 ⟨v, hv⟩ (by simp)).2
      · have := UnitaryFormsExistence.localComponent_conj_eq_one FF _ u (h1 ⟨_, hv⟩ (by simp)).2
        rwa [AutomorphyLiftingStatement.cPl_cPl] at this
    | insert w s hw ih =>
      intro u hu p h0 h1
      have e := h0 w (Finset.mem_insert_self _ _)
      have hkK : (p w : FiniteAdelicUnitaryGroup₄ B C) ∈ F.K := ((hJ w.1 w.2).1 (p w).2).1
      have hne : ∀ w' : Q, w' ≠ w → (p * (ms (fun w : Q => J w.1) w (p w))⁻¹) w' = p w' := fun w' h => by
        simp [subgroupMulSingle_of_ne _ h]
      have hu' := ih (u * (p w : FiniteAdelicUnitaryGroup₄ B C)⁻¹) (F.K.mul_mem hu (F.K.inv_mem hkK))
        (p * (ms (fun w : Q => J w.1) w (p w))⁻¹) (fun w' hw' => by
          have h : w' ≠ w := fun h => hw (h ▸ hw')
          rw [hne w' h, h0 w' (Finset.mem_insert_of_mem hw'), map_mul, map_inv,
            hGv w w' h _ (p w).2]; simp) (fun w' hw' => by
          by_cases h : w' = w
          · subst h
            refine ⟨by simp [subgroupMulSingle_same], ?_⟩
            rw [map_mul, map_inv, e]; simp
          · have h2 := h1 w' (by simp [h, hw'])
            refine ⟨by rw [hne w' h]; exact h2.1, ?_⟩
            rw [map_mul, map_inv, hGv w w' h _ (p w).2, h2.2]; simp)
      have e2 : ((u, p) : FiniteAdelicUnitaryGroup₄ B C × ∀ w : Q, J w.1) =
          (u * (p w : FiniteAdelicUnitaryGroup₄ B C)⁻¹, p * (ms (fun w : Q => J w.1) w (p w))⁻¹) *
            ((p w : FiniteAdelicUnitaryGroup₄ B C), ms (fun w : Q => J w.1) w (p w)) :=
        Prod.ext (by simp) (by simp)
      rw [e2]
      exact St.mul_mem hu' (hJ' w (p w))
  exact key Finset.univ u hu k (fun w _ => hk w) (by simp)

end
end TameTaylorWilesSystems.GlobalTypeForms

namespace TameTaylorWilesSystems.UnitaryDatumConstruction₂
open TameTaylorWilesSystems.GlobalTypeForms
theorem globT2 : GlobT2 := by
  intro E _ _ B _ _ _ _ _ N C S A _ _ _ _ F FF l π hπ Q hQ J d τ hJ hj hfx
  have := FF.top
  refine exists_intertwiner_of_local_components FF ⟨hπ.2.1, hπ.2.2.1, hπ.2.2.2⟩ (fun f hf => ?_) Q hQ J d τ hJ hj hfx
  obtain ⟨-, U, hU, hU'⟩ := UnitaryFormsExistence.equivariant_and_smooth_of_mem_SFa l (hπ.1 hf)
  let H : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
    { carrier := {g | act UnitaryBaseChange.t1 g f = f}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := H) (fun u hu => hU' u hu) hU
end TameTaylorWilesSystems.UnitaryDatumConstruction₂
end
