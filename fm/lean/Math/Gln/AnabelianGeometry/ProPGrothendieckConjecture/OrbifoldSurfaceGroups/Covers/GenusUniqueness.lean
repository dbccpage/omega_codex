import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ArchimedeanValuation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
section
variable {k M Z : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  [Field Z] [Algebra (RatFunc k) Z] [FiniteDimensional (RatFunc k) Z] [Algebra k Z] [IsScalarTower k (RatFunc k) Z] [Algebra M Z]
theorem ord_algebraMap_eq_of_uniformizers {y : Place k Z} {V : Place k M} (h : y.1.comap (algebraMap M Z) = V.1) {t t' : M} (a : IsUnif V t) (b : IsUnif V t') :
    ord y (algebraMap M Z t) = ord y (algebraMap M Z t') := by
  have key : ∀ {t t' : M}, IsUnif V t → IsUnif V t' → ord y (algebraMap M Z t) ≤ ord y (algebraMap M Z t') := fun {t t'} a b => by
    have m : t' / t ∈ V.1 := by rw [mem_iff_ord, ord_div V b.1 a.1, ord_unif V a, ord_unif V b]; rfl
    have := (mem_iff_ord y _).1 (h.ge m)
    rw [map_div₀, ord_div y ((map_ne_zero _).2 b.1) ((map_ne_zero _).2 a.1)] at this
    omega
  exact (key a b).antisymm (key b a)
theorem riemann_hurwitz_unramified_outside [FiniteDimensional M Z] [IsScalarTower k M Z] (S : Finset (Place k M)) (S' : Finset (Place k Z))
    (hS : ∀ y, y ∈ S' ↔ ∃ V ∈ S, y.1.comap (algebraMap M Z) = V.1)
    (ur : ∀ (V : Place k M) (y : Place k Z) t, V ∉ S → y.1.comap (algebraMap M Z) = V.1 → IsUnif V t → IsUnif y (algebraMap M Z t)) :
    2 * (gen k Z : ℤ) - 2 + S'.card = Module.finrank M Z * (2 * (gen k M : ℤ) - 2 + S.card) := by
  classical
  obtain ⟨f1, f2⟩ := fund (k := k) (F := M) Z
  choose u hu using f1
  choose t ht using fun V : Place k M => exists_isUnif_thm V
  have uq : ∀ y V, y.1.comap (algebraMap M Z) = V.1 ↔ u y = V := fun y V => hu y ▸ Subtype.ext_iff.symm
  have mS : ∀ y, y ∈ S' ↔ u y ∈ S := fun y => by simp [hS, uq]
  rw [(rh (k := k) (F := M) Z (fun y => ord y (algebraMap M Z (t (u y)))) fun y V s a b => ord_algebraMap_eq_of_uniformizers a ((uq y V).1 a ▸ ht _) b).2,
    finsum_eq_sum_of_support_subset (s := S') _ fun y n => by_contra fun m => n (by
      simp only [ord_unif y (ur _ y _ (mt (mS y).2 m) (hu y) (ht _)), sub_self]), Finset.sum_sub_distrib,
    ← Finset.sum_fiberwise_of_maps_to (t := S) (g := u) fun y => (mS y).1, Finset.sum_congr rfl (g := fun _ => (Module.finrank M Z : ℤ)) fun V m => by
      rw [← (f2 V _ (ht V)).2.2, finsum_mem_eq_finite_toFinset_sum _ (f2 V _ (ht V)).1]
      refine Finset.sum_congr (Finset.ext fun y => ?_) fun y n => by rw [(uq y V).1 (by simpa using n)]
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, uq, mS]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ m, h⟩⟩]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring
end
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem genus_eq_of_isProPSurfaceGroup_of_le {g g' n : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p g' n P) (S : CuspidalExtension.ProPSurfaceGroup p g n P) (hg : g' ≤ g) : g' = g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hg
  rcases d with _ | d
  · rfl
  obtain ⟨ψ, p1, p2, p3⟩ := (surfaceUniversalProperty_holds p _ n P S P S.pro (Fin.append T.a fun _ => 1) (Fin.append T.b fun _ => 1)
    (fun i => T.c i (ofAdd 1)) ((relator_append_one ..).trans T.one)).exists
  obtain ⟨τ, hτ⟩ := surfaceGroupHopfian_holds p _ n P S ψ fun x => by
    refine closure_minimal (t := (ψ.toMonoidHom.range : Set P)) (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 ?_))
      (isCompact_range ψ.continuous).isClosed (T.dense x)
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [⟨_, (p1 (Fin.castAdd _ i)).trans (Fin.append_left ..)⟩, ⟨_, (p2 (Fin.castAdd _ i)).trans (Fin.append_left ..)⟩, ⟨_, p3 i⟩]
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨l, l1, -⟩ := (surfaceUniversalProperty_holds p _ n P S _ (padicPowersInProPGroups_holds p).2.1 (fun _ => ofAdd 1) (fun _ => 1) (fun _ => 1) (by simp [ProPGrothendieck.CuspidalExtension.rel])).exists
  have := l1 (Fin.natAdd g' 0)
  rw [show S.a (Fin.natAdd g' 0) = 1 from τ.injective (by rw [hτ, p1, Fin.append_right, map_one]), map_one] at this
  exact absurd (congrArg toAdd this) zero_ne_one
end ProPGrothendieck.OrbifoldSurfaceGroup
