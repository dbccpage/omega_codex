import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.LocallyConstantFunctions

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction Relation
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} {c : Fin k → F}
  {V : Type} [MulAction F V] (o t : procyclicCosetSpace c → V) (s : Fin k) (N : Subgroup F)

def pt_R (v w : V) : Prop := (∃ z : procyclicCosetSpace c, z.1 ≠ s ∧ v = o z ∧ w = t z) ∨ ∃ n ∈ N, w = n • v

def pt_S : Setoid V := EqvGen.setoid (pt_R o t s N)

abbrev pt_Y : Type := Quotient (pt_S o t s N)

variable {o t s N}

theorem pt_S_smul [N.Normal] (ho : ∀ (g : F) z, o (g • z) = g • o z) (ht : ∀ (g : F) z, t (g • z) = g • t z)
    (g : F) {v w : V} (h : EqvGen (pt_R o t s N) v w) : EqvGen (pt_R o t s N) (g • v) (g • w) := by
  induction h with
  | rel a b hab =>
    apply EqvGen.rel
    rcases hab with ⟨⟨i, y⟩, hz, rfl, rfl⟩ | ⟨n, hn, rfl⟩
    · exact Or.inl ⟨g • ⟨i, y⟩, hz, (ho g _).symm, (ht g _).symm⟩
    · refine Or.inr ⟨g * n * g⁻¹, ‹N.Normal›.conj_mem n hn g, ?_⟩
      rw [smul_smul, smul_smul, inv_mul_cancel_right]
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c' _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

@[instance_reducible]
def collapsedClassAction [N.Normal] (ho : ∀ (g : F) z, o (g • z) = g • o z) (ht : ∀ (g : F) z, t (g • z) = g • t z) :
    MulAction F (pt_Y o t s N) where
  smul g := Quotient.map' (g • ·) fun _ _ h => pt_S_smul ho ht g h
  one_smul y := Quotient.inductionOn' y fun v => congrArg Quotient.mk'' (one_smul F v)
  mul_smul g g' y := Quotient.inductionOn' y fun v => congrArg Quotient.mk'' (mul_smul g g' v)

theorem pt_S_resp {Y' : Type} (f : V → Y') (h1 : ∀ z : procyclicCosetSpace c, z.1 ≠ s → f (o z) = f (t z))
    (h2 : ∀ n ∈ N, ∀ v, f (n • v) = f v) {v w : V} (h : EqvGen (pt_R o t s N) v w) : f v = f w := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨z, hz, rfl, rfl⟩ | ⟨n, hn, rfl⟩
    · exact h1 z hz
    · exact (h2 n hn a).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c' _ _ ih1 ih2 => exact ih1.trans ih2

theorem pt_out [N.Normal] (g : F) : ∃ n ∈ N, (Quotient.out (g : F ⧸ N) : F) = n * g := by
  have h1 : ((Quotient.out (g : F ⧸ N) : F) : F ⧸ N) = g := QuotientGroup.out_eq' _
  have hx := QuotientGroup.eq.1 h1
  refine ⟨Quotient.out (g : F ⧸ N) * g⁻¹, ?_, by group⟩
  have := ‹N.Normal›.conj_mem _ (inv_mem hx) (Quotient.out (g : F ⧸ N))
  convert this using 1
  group

theorem pt_Y_fin [N.Normal] [Finite (F ⧸ N)] (ho : ∀ (g : F) z, o (g • z) = g • o z)
    (ht : ∀ (g : F) z, t (g • z) = g • t z) (hs : ∀ v, (∃ z, o z = v) ∨ ∃ z, t z = v) :
    Finite (pt_Y o t s N) := by
  let π : Fin k × Bool × (F ⧸ N) → pt_Y o t s N := fun a =>
    Quotient.mk'' (cond a.2.1 (t ⟨a.1, ((Quotient.out a.2.2 : F) : F ⧸ Cyc (c a.1))⟩)
      (o ⟨a.1, ((Quotient.out a.2.2 : F) : F ⧸ Cyc (c a.1))⟩))
  have key : ∀ (i : Fin k) (g : F), ∃ n ∈ N, (⟨i, ((Quotient.out (g : F ⧸ N) : F) : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) =
      n • ⟨i, (g : F ⧸ Cyc (c i))⟩ := by
    intro i g
    obtain ⟨n, hn, he⟩ := pt_out (N := N) g
    exact ⟨n, hn, by rw [he]; rfl⟩
  refine Finite.of_surjective π fun y => ?_
  induction y using Quotient.inductionOn' with | h v => ?_
  rcases hs v with ⟨⟨i, w⟩, rfl⟩ | ⟨⟨i, w⟩, rfl⟩
  · induction w using QuotientGroup.induction_on with | _ g => ?_
    obtain ⟨n, hn, he⟩ := key i g
    refine ⟨(i, false, (g : F ⧸ N)), ?_⟩
    show Quotient.mk'' (o ⟨i, ((Quotient.out (g : F ⧸ N) : F) : F ⧸ Cyc (c i))⟩) = _
    rw [he, ho]
    have hr : pt_R o t s N (o ⟨i, (g : F ⧸ Cyc (c i))⟩) (n • o ⟨i, (g : F ⧸ Cyc (c i))⟩) := Or.inr ⟨n, hn, rfl⟩
    exact (Quotient.sound (s := pt_S o t s N) (EqvGen.rel _ _ hr)).symm
  · induction w using QuotientGroup.induction_on with | _ g => ?_
    obtain ⟨n, hn, he⟩ := key i g
    refine ⟨(i, true, (g : F ⧸ N)), ?_⟩
    show Quotient.mk'' (t ⟨i, ((Quotient.out (g : F ⧸ N) : F) : F ⧸ Cyc (c i))⟩) = _
    rw [he, ht]
    have hr : pt_R o t s N (t ⟨i, (g : F ⧸ Cyc (c i))⟩) (n • t ⟨i, (g : F ⧸ Cyc (c i))⟩) := Or.inr ⟨n, hn, rfl⟩
    exact (Quotient.sound (s := pt_S o t s N) (EqvGen.rel _ _ hr)).symm
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
