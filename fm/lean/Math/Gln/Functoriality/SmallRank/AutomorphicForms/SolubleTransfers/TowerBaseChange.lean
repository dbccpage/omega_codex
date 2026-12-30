import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.NonUnitaryCyclicLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.UnitarityCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
namespace NonUnitaryCyclicLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem twLe {n : ℕ} {k K : Fld} (t : PrimeCyclicTowerLe n k K) : k ≤ K := by
  induction t with
  | refl n k => exact le_rfl
  | step n k₀ k' k'' d s σ η C t hp ih => exact ih.trans C.le
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem eventually_good_place_tower (I : AutomorphicTensorProduct.In) (h : F ≤ K) (A : Isob K) : ∀ᶠ w in cofinite, Gd h A w := by
  obtain ⟨L, fL, le, st, -⟩ := CMBaseChange.exists_normalClosure_rat K
  have g : GalOver F L := ⟨h.trans le, fun g _ h hh => mem_Gal.2 fun x hx => by
    have e := mem_Gal.1 hh (g⁻¹ x) (st _ x hx)
    show g (h (g⁻¹ x)) = x
    rw [e]
    show (g * g⁻¹) x = x
    simp⟩
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fL }
  obtain ⟨-, f1b, f1c, f1d, -⟩ := CMBaseChange.f1 F L g
  have e2 : ∀ᶠ v : AutomorphicTensorProduct.Pl F in cofinite, ∀ x : AutomorphicTensorProduct.Pl K, und h x = v → SphI A x := by
    have fin : {x : AutomorphicTensorProduct.Pl K | ¬ SphI A x}.Finite := Filter.eventually_cofinite.1 (sph_ev I A)
    refine Filter.eventually_cofinite.2 ((fin.image (und h)).subset fun v hv => ?_)
    simp only [Set.mem_ofPred_eq, not_forall] at hv
    obtain ⟨x, e, n⟩ := hv
    exact ⟨x, n, e⟩
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) f1c, BaseChangeAndInduction.eventually_placeUnder (h := h) e2] with w a b P hP e
  exact ⟨((f1b P hP).1 (e ▸ a)).trans (Gal_anti le), b _ ((f1d F K h P hP).1.trans e)⟩
theorem weak_tensor_of_tensor (I : AutomorphicTensorProduct.In) (h : F ≤ K) (H : HasTensorProducts h) : TPw K := fun X Z uX uZ tX => by
  obtain ⟨B, hB⟩ := H X Z uX uZ
  have W : IsWeakTensorProduct₂ X Z B := by
    filter_upwards [eventually_good_place_tower I h (X + Z)] with w g using (hB w trivial g).2
  exact ⟨B, CMBaseChange.uni I K X Z B uX uZ tX W, W⟩
end
theorem tPu (I : AutomorphicTensorProduct.In) (hc : TPc) (ht : TensorProductsOverTowers) : TPu := fun K _ => by
  have tr : IsTotallyReal Q0 := IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv
  rintro (⟨F, _, n, tF, t⟩ | ⟨k, _, n, ck, t⟩)
  · exact weak_tensor_of_tensor I (twLe t) (ht n F K _ tF t)
  · exact weak_tensor_of_tensor I _ (hc n Q0 k K (rationals_le k) (twLe t) tr ck t)
theorem one (hN : NonUnitaryIsobaricCyclicTransfer) {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime)
    (hB : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange C.le) (A : Isob k) : ∃ A', rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' ∧ A.card ≤ A'.card) ∧
      ∀ w, SphI A (und C.le w) → SphI A' w ∧ satI A' w = (satI A (und C.le w)).map (· ^ fd C.le w) := by
  have H : ∀ a : CF k, ∃ L : Isob k', rank L = rank {a} ∧ (AutomorphicTensorProduct.Unit {a} → AutomorphicTensorProduct.Unit L) ∧ ∀ w, SphI {a} (und C.le w) →
      SphI L w ∧ satI L w = (satI {a} (und C.le w)).map (· ^ fd C.le w) := fun a => (hN k k' d s σ η C hd).1 hB {a}
  choose L r u e using H
  have r' : ∀ a, rank (L a) = a.rk := fun a => by rw [r]; simp [rank]
  have c1 : ∀ a, 1 ≤ Multiset.card (L a) := fun a => by
    by_contra n
    have z : L a = 0 := Multiset.card_eq_zero.1 (by omega)
    have := r' a
    rw [z] at this
    have p : 0 < a.rk := a.2
    simp [rank] at this
    omega
  have cc : ∀ B : Isob k, Multiset.card B ≤ Multiset.card (B.bind L) := fun B => by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih =>
      have := c1 a
      simp only [Multiset.cons_bind, Multiset.card_add, Multiset.card_cons]
      omega
  refine ⟨A.bind L, ?_, fun uA => ⟨fun π m => ?_, cc A⟩, fun w hw => ⟨fun π m => ?_, ?_⟩⟩
  · simp only [rank, Multiset.map_bind, Multiset.sum_bind]
    congr 1
    exact Multiset.map_congr rfl fun a _ => r' a
  · obtain ⟨a, ma, m'⟩ := Multiset.mem_bind.1 m
    exact u a (fun x e => by rw [Multiset.mem_singleton.1 e]; exact uA a ma) π m'
  · obtain ⟨a, ma, m'⟩ := Multiset.mem_bind.1 m
    exact (e a w (isobaric_spherical_singleton_iff.2 (hw a ma))).1 π m'
  · rw [isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun a m => ?_
    have := (e a w (isobaric_spherical_singleton_iff.2 (hw a m))).2
    rwa [AutomorphicTensorProduct.isobaric_satake_singleton] at this
theorem baseChange_tower_aux (I : AutomorphicTensorProduct.In) (hN : NonUnitaryIsobaricCyclicTransfer) (h : CyclicInductionAndBaseChange) (hI : CyclicTransferInfinitesimalCharacters) (hT : TwF) {n : ℕ} {k K : Fld} (t : PrimeCyclicTowerLe n k K) :
    ∀ [NumberField k] [NumberField K] (hle : k ≤ K), Adm k → ∀ A : Isob k,
    ∃ A', rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' ∧ A.card ≤ A'.card ∧ ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl hle))) ∧
      ∀ w, SphI A (und hle w) → SphI A' w ∧ satI A' w = (satI A (und hle w)).map (· ^ fd hle w) := by
  induction t with
  | refl n k =>
    intro _ _ hle _ A
    have e : ∀ w, und hle w = w := fun w => ((AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.1 w).1
    refine ⟨A, rfl, fun u => ⟨u, le_rfl, fun φ => ?_⟩, fun w s => ?_⟩
    · congr 1
    · rw [e] at s ⊢
      have : fd hle w = 1 := BaseChangeAndInduction.LocalBaseChange₃.fd_refl w
      simp [s, this]
  | step n k₀ k' k'' d s σ η C t hp ih =>
    intro _ _ hle adm A
    have h1 := twLe t
    have adm' : Adm k' := (hT.1 _ _ _ t).2.2.2.2.2 inferInstance adm
    obtain ⟨A1, r1, u1, e1⟩ := ih h1 adm A
    obtain ⟨-, bc, -⟩ := h k' k'' d s σ η C hp adm'
    obtain ⟨A2, r2, u2, e2⟩ := one hN C hp bc A1
    refine ⟨A2, r2.trans r1, fun uA => ?_, fun w hw => ?_⟩
    · obtain ⟨uA1, c1, i1⟩ := u1 uA
      obtain ⟨uA2, c2⟩ := u2 uA1
      have W : WBC C.le A1 A2 := by
        filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := C.le) (sph_ev I A1)] with w s using (e2 w s).2
      refine ⟨uA2, c1.trans c2, fun φ => ?_⟩
      rw [(hI k' k'' d s σ η C hp adm' A1 A2 uA1 uA2).1 W φ, i1]
      rfl
    · have sp := (AutomorphicTensorProduct.splitF k₀ k' k'' h1 C.le).1 w
      have hw' : SphI A (und h1 (und C.le w)) := sp.1 ▸ hw
      obtain ⟨a, b⟩ := e1 _ hw'
      obtain ⟨c, d'⟩ := e2 w a
      refine ⟨c, ?_⟩
      have s1 : und hle w = und h1 (und C.le w) := sp.1
      have s2 : fd hle w = fd h1 (und C.le w) * fd C.le w := sp.2
      rw [d', b, Multiset.map_map, s1, s2]
      exact Multiset.map_congr rfl fun x _ => (pow_mul x _ _).symm
theorem bCt (I : AutomorphicTensorProduct.In) (hN : NonUnitaryIsobaricCyclicTransfer) (h : CyclicInductionAndBaseChange) (hI : CyclicTransferInfinitesimalCharacters) (hT : TwF) : BCt :=
  fun n k K _ _ hle adm t A => baseChange_tower_aux I hN h hI hT t hle adm A
end NonUnitaryCyclicLifts
end SolubleTowers
