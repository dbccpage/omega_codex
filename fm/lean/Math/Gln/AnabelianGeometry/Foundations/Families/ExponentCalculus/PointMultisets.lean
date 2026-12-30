import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.FrobeniusPowers

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace PointwiseUnitMultisets

open SupportedGroupRingBracket BracketAtFixedPoints UnitMultisetProductFrobeniusPow

theorem multiset_bind_pure_coe_eq_map {F : Type*} [Field F] (A : Multiset Fˣ) :
    (A >>= fun a => pure (a : F) : Multiset F) = A.map (fun a : Fˣ => (a : F)) := by
  rw [show (A >>= fun a => pure (a : F)) = A.bind (fun a => {(a : F)}) from rfl, Multiset.bind_singleton]

theorem bind_prod {A G : Type*} [CommMonoid A] [CommMonoid G] (f : A →* G) (a : Multiset A) (B : Multiset G) :
    (a.bind fun x => B.map fun e => f x * e).prod = f a.prod ^ Multiset.card B * B.prod ^ Multiset.card a := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    rw [Multiset.cons_bind, Multiset.prod_add, ih, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, Multiset.map_id', Multiset.prod_cons, map_mul, Multiset.card_cons, mul_pow, pow_succ]
    ac_rfl

variable (X : ExponentCalculusContext p l n π) {ι : Type}
  (H : ι → (s : {s // s ∈ X.PL}) → (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1)) → X.C.L s.1)
  (rh : ι → KKs (l := l) X.b X.q' → ℕ)

open Classical in
def P5 (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (i : ι) (k : KKs (l := l) X.b X.q')
    (α : Multiset (kF (K := K) p)ˣ) : Prop :=
  α.card = rh i k ∧ α.prod ^ X.q' = 1 ∧
        ∀ j : ℕ, 1 ≤ j →
          weightedOrbitZeta (phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ j) (fun y =>
            if plH X.C X.PL X.Gla X.m X.b t.1.1 (y 0) =
                Sum.elim (X.C.S t.1.1.s) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) X.c then 0 else
              valAt (plH X.C X.PL X.Gla X.m X.b t.1.1 (y 0))
                  (H i (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t)) ^
                ((k : ℕ) * ((p ^ (t.1.2.1 * j) - 1) / X.q'))) =
            (α.map fun a => (1 - PowerSeries.C ((a : kF (K := K) p) ^ j) * PowerSeries.X :
              PowerSeries (kF (K := K) p))).prod

open Classical in
def al (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (i : ι) (k : KKs (l := l) X.b X.q') :
    Multiset (kF (K := K) p)ˣ :=
  if h : ∃ α, P5 X H rh t i k α then h.choose else Multiset.replicate (rh i k) 1

theorem pointMultiset_spec (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (i : ι) (k : KKs (l := l) X.b X.q')
    (h : ∃ α, P5 X H rh t i k α) : P5 X H rh t i k (al X H rh t i k) := by
  unfold al; rw [dif_pos h]; exact h.choose_spec

theorem pointMultiset_al_card (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (i : ι) (k : KKs (l := l) X.b X.q') :
    Multiset.card (al X H rh t i k) = rh i k := by
  unfold al; split_ifs with h
  · exact h.choose_spec.1
  · simp

theorem pointMultiset_prod (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (i : ι) (k : KKs (l := l) X.b X.q') :
    (al X H rh t i k).prod ^ X.q' = 1 := by
  unfold al; split_ifs with h
  · exact h.choose_spec.2.1
  · simp

def iu (s : ValuationSubring (HE.Cl K)) : (kF (K := K) p)ˣ →* (IsLocalRing.ResidueField X.PP)ˣ :=
  Units.map (X.io s).toMonoidHom

def ResidueUnitProductMultiset (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (k : KKs (l := l) X.b X.q') :
    List ι → Multiset (IsLocalRing.ResidueField X.PP)ˣ
  | [] => {1}
  | i :: is => (al X H rh t i k).bind fun a => (ResidueUnitProductMultiset t k is).map fun e => iu X t.1.1.s a * e

theorem pointMultiset_EE_card (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (k : KKs (l := l) X.b X.q') :
    ∀ is : List ι, Multiset.card (ResidueUnitProductMultiset X H rh t k is) = (is.map fun i => rh i k).prod
  | [] => by simp [ResidueUnitProductMultiset]
  | i :: is => by
    rw [ResidueUnitProductMultiset, Multiset.card_bind, List.map_cons, List.prod_cons]
    simp only [Function.comp_def, Multiset.card_map, pointMultiset_EE_card t k is, Multiset.map_const', Multiset.sum_replicate,
      pointMultiset_al_card, smul_eq_mul]

theorem pointMultiset_EE_prod (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (k : KKs (l := l) X.b X.q') :
    ∀ is : List ι, (ResidueUnitProductMultiset X H rh t k is).prod ^ X.q' = 1
  | [] => by simp [ResidueUnitProductMultiset]
  | i :: is => by
    have h1 := pointMultiset_prod X H rh t i k
    have h2 := pointMultiset_EE_prod t k is
    rw [ResidueUnitProductMultiset, bind_prod, mul_pow, ← pow_mul, ← pow_mul, mul_comm _ X.q', mul_comm _ X.q', pow_mul, pow_mul, ← map_pow,
      h1, h2, map_one, one_pow, one_pow, one_mul]

theorem pointExponent_pow (t t' : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (hs : t'.1.1.s = t.1.1.s)
    (k : KKs (l := l) X.b X.q') (j : ℕ) :
    ∀ is : List ι, (∀ i ∈ is, al X H rh t' i k = (al X H rh t i k).map (· ^ j)) →
      ResidueUnitProductMultiset X H rh t' k is = (ResidueUnitProductMultiset X H rh t k is).map (· ^ j)
  | [] => by intro _; simp [ResidueUnitProductMultiset]
  | i :: is => by
    intro h
    rw [ResidueUnitProductMultiset, ResidueUnitProductMultiset, h i List.mem_cons_self, Multiset.bind_map, Multiset.map_bind,
      pointExponent_pow t t' hs k j is (fun i' hi' => h i' (List.mem_cons_of_mem _ hi')), hs]
    congr 1
    funext a
    rw [Multiset.map_map, Multiset.map_map]
    congr 1
    funext e
    simp only [Function.comp, mul_pow, map_pow]

theorem pointMultiset_degree_mul_eq_pow (hH : (CurveFamilyPointData X.C X.PL X.Gla X.m X.b).HasPeriodicPoints) (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀)
    (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (j : ℕ) (hj : 1 ≤ j) (i : ι)
    (k : KKs (l := l) X.b X.q') (h1 : ∃ α, P5 X H rh t i k α)
    (h2 : ∃ α, P5 X H rh ⟨⟨t.1.1, t.1.2.1 * j, t.1.2.2⟩, t.2⟩ i k α) :
    al X H rh ⟨⟨t.1.1, t.1.2.1 * j, t.1.2.2⟩, t.2⟩ i k = (al X H rh t i k).map (· ^ j) := by
  have s1 := (pointMultiset_spec X H rh _ i k h2).2.2 1 le_rfl
  have s2 := (pointMultiset_spec X H rh t i k h1).2.2 j hj
  simp only [pow_one, mul_one] at s1
  rw [pointFrobenius_mul_degree_eq_pow hH.1 t ht.1.1 j hj 1] at s1
  have s3 := s1.symm.trans s2
  rw [multiset_bind_pure_coe_eq_map, multiset_bind_pure_coe_eq_map, Multiset.map_map, Multiset.map_map] at s3
  apply multiset_eq_of_prod_one_sub_C_mul_X_eq
  rw [Multiset.map_map]
  refine s3.trans ?_
  congr 1

def pre {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀ :=
  ⟨t.1, fun j => t.2 (Fin.castAdd N j)⟩

theorem pre_mem {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N))
    (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) :
    pre X t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀ :=
  ⟨ht.1, fun j => ht.2 _⟩

end PointwiseUnitMultisets
end HR
end G
end PadicSections
