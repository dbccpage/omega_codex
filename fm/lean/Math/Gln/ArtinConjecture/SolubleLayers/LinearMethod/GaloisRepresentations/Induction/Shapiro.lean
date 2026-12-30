import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Shapiro
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
noncomputable section
namespace ArtinSoluble.L.Rep.Ind
open Matrix
variable {p : ℕ} {K L : LimitField p} {A R R' N ν : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] [Fintype ν] [DecidableEq ν]
  [MulAction K.toSubgroup ν] [AddCommGroup N] [Module R N] {S Z : Set (Place p)}

variable (K L ν) in
structure Cosets where
  o : ν
  le : L.toSubgroup ≤ K.toSubgroup
  mem : ∀ g : K.toSubgroup, g • o = o ↔ g.1 ∈ L.toSubgroup
  trans : ∀ i, ∃ g : K.toSubgroup, g • i = o

abbrev Cosets.inc (C : Cosets K L ν) : L.toSubgroup →* K.toSubgroup := Subgroup.inclusion C.le

theorem Cosets.fix (C : Cosets K L ν) (l) : C.inc l • C.o = C.o := (C.mem _).2 l.2

structure IsInd (C : Cosets K L ν) (W : MatRep K.toSubgroup ν R) (r : MatRep L.toSubgroup Unit R) : Prop where
  zero : ∀ (g : K.toSubgroup) i j, g • j ≠ i → W g i j = 0
  corner : ∀ l, W (C.inc l) C.o C.o = r l () ()

namespace IsInd
variable {C : Cosets K L ν} {W : MatRep K.toSubgroup ν R} {r : MatRep L.toSubgroup Unit R} (h : IsInd C W r) {g : K.toSubgroup} {i j : ν}
include h

theorem map (f : R →+* R') : IsInd C (W.map f) (r.map f) :=
  ⟨fun g i j a => (congrArg f (h.zero g i j a)).trans f.map_zero, fun l => congrArg f (h.corner l)⟩

theorem mvec (e : g • j = i) (x : ν → N) : mvec (W g) x i = W g i j • x j :=
  Fintype.sum_eq_single j fun k a => by rw [h.zero _ _ _ (by simpa [← e]), zero_smul]

theorem mul (e : g • j = i) (x k) : W (g * x) i k = W g i j * W x j k := by rw [map_mul]; exact h.mvec e (W x · k)

theorem mul_inc (x l) : W (x * C.inc l) i C.o = W x i C.o * r l () () := by
  rw [map_mul, ← h.corner]; exact Fintype.sum_eq_single C.o fun k a => mul_eq_zero_of_right _ (h.zero _ _ _ (by rw [C.fix]; exact a.symm))

theorem presents (hS : IsStable K S) (hZ : IsStable K Z) (hu : UnramOutside K L S) {m n : Type} [Fintype n] {D : Matrix m n R} {u}
    (P : Presents (r.H1 A S Z) D u) : ∃ u', Presents (W.H1 A S Z) D u' ∧ ∀ t, u' t C.o = u t () := by
  have := Fintype.ofFinite (K.toSubgroup ⧸ L.toSubgroup.subgroupOf K.toSubgroup)
  obtain ⟨s, hs, s1⟩ : ∃ s : ν → K.toSubgroup, (∀ i, s i • i = C.o) ∧ s C.o = 1 := by
    choose s hs using C.trans
    exact ⟨Function.update s C.o 1, fun i => by by_cases a : i = C.o <;> simp [a, hs], by simp⟩
  refine ⟨fun t i => W (s i)⁻¹ i C.o • u (s i • t.1, s i • t.2) (), fun M _ _ _ _ => ?_, by simp [s1]⟩
  let up (b : Place p × Place p → Unit → M) (t : Place p × Place p) (i) := W (s i)⁻¹ i C.o • b (s i • t.1, s i • t.2) ()
  have hz (i z) : s i • z ∈ Z ↔ z ∈ Z := hZ.smul_mem_iff (s i).2
  refine (Set.BijOn.comp (g := up) (Set.InvOn.bijOn (f' := fun B t _ => B t C.o) ⟨fun b _ => ?_, fun B (hB : IsSymbol ..) => ?_⟩
    (fun b (hb : IsSymbol ..) => ?_) fun B (hB : IsSymbol ..) => ?_) (P M)).congr fun x _ => ?_
  · simp [up, s1]
  · ext t i
    simp only [up, hB.equiv, MatRep.tensor_apply, h.mvec (hs i), smul_smul]
    rw [← h.mul (inv_smul_eq_iff.2 (hs i).symm)]; simp
  · refine ⟨fun z z' a => funext fun i => ?_, fun z a z' a' z'' a'' => funext fun i => ?_, fun g z z' => funext fun i => ?_,
      fun z a g hg => funext fun i => ?_, fun z a => .pi fun i => .const_smul ?_ _⟩
    · simp [up, hb.zero (s i • z) (s i • z') (by simpa only [hz] using a)]
    · simp [up, ← hb.add _ ((hz i _).2 a) _ ((hz i _).2 a') _ ((hz i _).2 a'')]
    · obtain ⟨j, e⟩ := MulAction.surjective g i
      obtain ⟨l, hl⟩ : ∃ l, C.inc l = s i * g * (s j)⁻¹ :=
        ⟨⟨_, (C.mem (s i * g * (s j)⁻¹)).1 (by simp only [mul_smul, inv_smul_eq_iff.2 (hs j).symm, e, hs])⟩, rfl⟩
      have : b (C.inc l • s j • z, C.inc l • s j • z') () = W (C.inc l) C.o C.o • b (s j • z, s j • z') () :=
        (congrFun (hb.equiv l _ _) ()).trans (by simp [ArtinSoluble.mvec, h.corner])
      simp only [hl, mul_smul, inv_smul_smul] at this
      simp only [up, MatRep.tensor_apply, h.mvec e, this]
      rw [smul_smul, smul_smul, ← h.mul (inv_smul_eq_iff.2 (hs i).symm), ← h.mul e, mul_assoc, inv_mul_cancel_left]
    · obtain ⟨l, hl, e⟩ := Selmer.conj_inertia hS hu hg (s i)⁻¹.2
      exact smul_eq_zero_of_right _ (by simpa [Subgroup.smul_def, e, mul_smul] using congrFun (hb.unr _ ((hz i _).2 a) l hl) ())
    · refine (((Selmer.isCont_glue (A := A) (IsCosetReps.out C.le) (fun g => b (s i • z, g • z)) fun k hk => ?_).comp
        (f := fun g : K.toSubgroup => s i * g) (by fun_prop)).apply ()).congr fun g => by simp [Subgroup.smul_def, mul_smul]
      refine ((IsCont.const (b (s i • z, k • z))).add (hb.cont _ (hZ k hk z a))).congr fun l => ?_
      rw [mul_smul]
      exact hb.add _ ((hz _ _).2 a) _ (hZ k hk z a) _ (hZ _ (C.le l.2) _ (hZ k hk z a))
  · refine ⟨fun z z' a => funext fun _ => congrFun (hB.zero z z' a) _, fun z a z' a' z'' a'' => funext fun _ => congrFun (hB.add z a z' a' z'' a'') _,
      fun l z z' => funext fun _ => (congrFun (hB.equiv (C.inc l) z z') _).trans ((h.mvec (C.fix l) _).trans ?_),
      fun z a l hl => funext fun _ => congrFun (hB.unr z a (C.inc l) hl) _,
      fun z a => .pi fun _ => ((hB.cont z a).comp (f := C.inc) (continuous_inclusion C.le)).apply _⟩
    simp [ArtinSoluble.mvec, h.corner]
  · ext t i; simp [up, ArtinSoluble.mvec, Finset.smul_sum, mul_smul]

end IsInd
end ArtinSoluble.L.Rep.Ind
