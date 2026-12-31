import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicStepTranslation
import Gln.Functoriality.SmallRank.FieldTheory.SolubleExtensions.CyclicTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.PrescribedCompletion
section
open NumberField
open scoped Classical Pointwise commutatorElement
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Tw
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem tw_ex {k K : Fld} (S : SolStep k K) : ∃ n, PrimeCyclicTowerLe n k K := by
  have : FiniteDimensional ℚ K := S.2.1
  have := CharactersWithLocalConditions.nf K
  exact exists_primeCyclicTowerLe_of_tower (UnitaryConverseTheorem.SolubleBaseChangeInduction.SolubleCyclicTower.tw_of S)

theorem rank_nz {k K : Fld} [FiniteDimensional ℚ K] : k.relfinrank K ≠ 0 := fun h => by
  have d := IntermediateField.relfinrank_dvd_of_le_left (C := K) (bot_le : (⊥ : Fld) ≤ k)
  rw [h, zero_dvd_iff, IntermediateField.relfinrank_bot_left] at d
  exact Module.finrank_pos.ne' d

theorem rank_lt {k k₁ K : Fld} [FiniteDimensional ℚ K] (a : k ≤ k₁) (b : k₁ ≤ K) (c : ¬ k₁ ≤ k) :
    k₁.relfinrank K < k.relfinrank K := by
  have e := IntermediateField.relfinrank_mul_relfinrank a b
  have p : k.relfinrank K ≠ 0 := rank_nz
  have o : k.relfinrank k₁ ≠ 1 := fun h => c (IntermediateField.relfinrank_eq_one_iff.1 h)
  rw [← e] at p ⊢
  exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul p))
    (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨left_ne_zero_of_mul p, o⟩)

theorem rank_sup {k K X : Fld} [FiniteDimensional ℚ K] [FiniteDimensional ℚ X] (a : k ≤ X) (b : k ≤ K) :
    X.relfinrank (K ⊔ X) ≤ k.relfinrank K := by
  have s := IntermediateField.finrank_sup_le (IntermediateField.extendScalars b) (IntermediateField.extendScalars a)
  rw [IntermediateField.extendScalars_sup, ← IntermediateField.relfinrank_eq_finrank_of_le,
    ← IntermediateField.relfinrank_eq_finrank_of_le, ← IntermediateField.relfinrank_eq_finrank_of_le,
    ← IntermediateField.relfinrank_mul_relfinrank a (le_sup_right : X ≤ K ⊔ X), mul_comm (k.relfinrank K)] at s
  exact Nat.le_of_mul_le_mul_left s (Nat.pos_of_ne_zero rank_nz)

theorem first_step (k K : Fld) [NumberField k] [NumberField K] (S : SolStep k K) (hne : k ≠ K) :
    ∃ (k₁ : Fld) (_ : NumberField k₁) (d : ℕ) (s : G) (σ : k₁ ≃+* k₁) (η : Hecke k), d.Prime ∧
      CycExt k k₁ d s σ η ∧ SolStep k₁ K ∧ k₁.relfinrank K < k.relfinrank K := by
  have fin : ∀ X : Fld, X ≤ K → NumberField X := fun X h =>
    { to_finiteDimensional := .of_injective (IntermediateField.inclusion h).toLinearMap
        (IntermediateField.inclusion h).injective }
  refine TotallyRealAndCMFunctoriality.towerUp (Q := fun X => ∀ _ : NumberField X, X ≠ K → ∃ (k₁ : Fld) (_ : NumberField k₁) (d : ℕ) (s : G)
    (σ : k₁ ≃+* k₁) (η : Hecke X), d.Prime ∧ CycExt X k₁ d s σ η ∧ SolStep k₁ K ∧ k₁.relfinrank K < X.relfinrank K)
    _ k rfl S (fun d F₁ F₂ a b p _ nF _ => ?_) (fun _ h => absurd rfl h) inferInstance hne
  have n₂ := fin F₂ b
  obtain ⟨hd, le, ξ, s, h1, h2, h3, h4⟩ := p
  obtain ⟨σ, η, C⟩ := AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity F₁ F₂ d ξ s hd le h1 h2 h3 h4
  refine ⟨F₂, n₂, d, s, σ, η, hd, C, TotallyRealAndCMFunctoriality.solStep_mid C.le b (TotallyRealAndCMFunctoriality.solStep_mid a (C.le.trans b) S), rank_lt C.le b ?_⟩
  intro c
  obtain ⟨x, hx, hs⟩ := C.hom
  have e := (hx ⟨s, C.mem⟩).2 (CharactersWithLocalConditions.Gal_anti c C.mem)
  have : Fact d.Prime := ⟨hd⟩
  rw [hs] at e
  exact one_ne_zero (α := ZMod d) e

theorem char_field (k : Fld) [NumberField k] (χ : Gal k →* ℂˣ) (h : HasFiniteLevel₅ χ) :
    ∃ K : Fld, SolStep k K ∧ ∀ g : Gal k, (g : G) ∈ Gal K ↔ χ g = 1 := by
  obtain ⟨N, fN, hN⟩ := h
  obtain ⟨E, hS, hE⟩ := WeilDeligneTheory.B.core_field (WeilDeligneTheory.B.sol_refl k) χ N hN
  refine ⟨E, hS.step, fun g => ⟨fun m => ?_, fun m => ?_⟩⟩
  · exact ((hE g).1 m).2 1 (one_mem _) g (by simp)
  · refine (hE g).2 ⟨g.2, fun s hs x e => ?_⟩
    have e' : x = (⟨s, hs⟩ : Gal k)⁻¹ * g * ⟨s, hs⟩ := Subtype.ext e
    rw [e', map_mul, map_mul, m, mul_one, map_inv, inv_mul_cancel]

theorem tr_of {F : Fld} [NumberField F] (H : ∀ a ∈ F, ∀ φ : Qb →+* ℂ, (starRingEnd ℂ) (φ a) = φ a) :
    IsTotallyReal F := by
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb v.embedding
  ext x
  rw [ComplexEmbedding.conjugate_coe_eq, ← hφ, H x x.2]

theorem complexConj_mem_gal_of_isTotallyReal {X : Fld} (t : IsTotallyReal X) {c : G} {φ : Qb →+* ℂ}
    (hc : ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)) : c ∈ Gal X :=
  CharactersWithLocalConditions.mem_Gal.2 fun x hx => φ.injective (by rw [hc, AutomorphicRepresentationsGL.La.real_of t hx φ])

theorem sup_tr {k X : Fld} [NumberField (k ⊔ X : Fld)] (a : IsTotallyReal k) (b : IsTotallyReal X) :
    IsTotallyReal (k ⊔ X : Fld) :=
  tr_of fun x hx φ => by
    obtain ⟨c, hc⟩ := exists_conj φ
    have m : c ∈ Gal (k ⊔ X) := by rw [CharactersWithLocalConditions.Gal_sup]; exact ⟨complexConj_mem_gal_of_isTotallyReal a hc, complexConj_mem_gal_of_isTotallyReal b hc⟩
    rw [← hc, CharactersWithLocalConditions.mem_Gal.1 m x hx]

theorem cm_congr {A B : Fld} (e : A = B) [NumberField A] [NumberField B] (h : IsCMField A) : IsCMField B := by
  subst e; exact h

theorem sup_cm {k X : Fld} [NumberField k] [NumberField (k ⊔ X : Fld)] [NumberField (X ⊔ k : Fld)] (a : IsCMField k)
    (b : IsTotallyReal X) : IsCMField (k ⊔ X : Fld) :=
  cm_congr (sup_comm X k) (LocalLanglandsCorrespondence.fx.isCM_sup_real X k fun c ⟨φ, hc⟩ => complexConj_mem_gal_of_isTotallyReal b hc)

theorem plus_sol {F k : Fld} (h : AutomorphicRepresentationsGL.Plus F k) : WeilDeligneTheory.B.Sol F k := by
  refine ⟨h.1, ⟨AutomorphicRepresentationsGL.La.P.le h, fun g hg x hx => AutomorphicRepresentationsGL.La.P.nml h hg hx⟩, 1,
    Subgroup.commutator_le (H₃ := (Gal k).subgroupOf (Gal F)).2 fun a _ b _ => ?_⟩
  rw [Subgroup.mem_subgroupOf]
  show (a : G) * b * (a : G)⁻¹ * (b : G)⁻¹ ∈ Gal k
  by_cases ha : (a : G) ∈ Gal k
  · simpa [mul_assoc] using mul_mem ha (AutomorphicRepresentationsGL.La.P.nml h b.2 (inv_mem ha))
  by_cases hb : (b : G) ∈ Gal k
  · exact mul_mem (AutomorphicRepresentationsGL.La.P.nml h a.2 hb) (inv_mem hb)
  · simpa [mul_assoc] using mul_mem (AutomorphicRepresentationsGL.La.P.idx h a.2 b.2 ha hb) (inv_mem (AutomorphicRepresentationsGL.La.P.idx h b.2 a.2 hb ha))

theorem adm_tr (k : Fld) [NumberField k] (t : IsTotallyReal k) : Adm k :=
  ⟨k, k, inferInstance, t, le_rfl, le_rfl, (WeilDeligneTheory.B.sol_refl k).step⟩

theorem adm_cm (k : Fld) [NumberField k] (c : IsCMField k) : Adm k := by
  obtain ⟨F, h⟩ := AutomorphicRepresentationsGL.La.ex_plus (k := k) inferInstance (.inr c)
  have fF := AutomorphicRepresentationsGL.La.P.fd h
  have nF := CharactersWithLocalConditions.nf F
  exact ⟨F, k, nF, tr_of fun a ha φ => ((h.2.2 a).1 ha).2 φ, AutomorphicRepresentationsGL.La.P.le h, le_rfl, (plus_sol h).step⟩

end SolubleTowers.Tw
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem cmp : Cmp := Tw.cmp

theorem twF : TwF := by
  refine ⟨fun n k K h => ⟨Tw.primeCyclicTowerLe_le h, Tw.primeCyclicTowerLe_finiteDimensional h, Tw.primeCyclicTowerLe_mono h, fun m K' => Tw.primeCyclicTowerLe_trans h,
    fun X fX fk => Tw.primeCyclicTowerLe_sup h X fX fk, fun _ a => Tw.primeCyclicTowerLe_admissible h a⟩, fun k K _ S => Tw.tw_ex S,
    fun k K _ _ S hne => Tw.first_step k K S hne, fun k K X fX a S => ?_, fun k _ χ h => Tw.char_field k χ h,
    fun k _ => ⟨?_, ?_, ?_⟩, fun k X _ _ => ?_⟩
  · have fK : FiniteDimensional ℚ K := S.2.1
    have e := solStep_sup fX S
    rw [sup_eq_left.2 a, sup_comm X K] at e
    exact ⟨e, Tw.rank_sup a S.1⟩
  · rintro (t | c)
    · exact Tw.adm_tr k t
    · exact Tw.adm_cm k c
  · rintro (⟨F, nF, n, t, h⟩ | ⟨F, nF, n, c, h⟩)
    · exact Tw.primeCyclicTowerLe_admissible h (Tw.adm_tr F t)
    · exact Tw.primeCyclicTowerLe_admissible h (Tw.adm_cm F c)
  · rintro ⟨F, nF, n, c, h⟩
    exact CMBaseChange.isTotallyComplex_of_isCMField_le (Tw.primeCyclicTowerLe_le h)
  · have n₁ : NumberField (k ⊔ X : Fld) := CharactersWithLocalConditions.nf _
    have n₂ : NumberField (X ⊔ k : Fld) := CharactersWithLocalConditions.nf _
    exact ⟨n₁, fun t c => Tw.sup_cm c t, fun t t' => Tw.sup_tr t' t⟩

end SolubleTowers
end
end
