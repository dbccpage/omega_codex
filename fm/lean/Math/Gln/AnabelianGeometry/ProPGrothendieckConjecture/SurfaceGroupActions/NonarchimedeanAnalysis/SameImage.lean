import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
theorem same_am (am : UltrametricFieldAmalgamation) (k L M : Type) [Field k] [NormedField L] [NormedField M] [IsUltrametricDist L] [IsUltrametricDist M] (i : k →+* L) (j : k →+* M) (w : k)
    (w0 : 0 < ‖i w‖) (w1 : ‖i w‖ < 1) (h : ∀ a, ‖i a‖ = ‖j a‖) :
    ∃ (E : Type) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E) (_ : IsAlgClosed E) (e : L →+* E) (f : M →+* E), Isometry e ∧ Isometry f ∧ e.comp i = f.comp j := by
  letI : NormedField k := NormedField.induced k L i i.injective
  exact am k L M i j w w0 w1 (AddMonoidHomClass.isometry_of_norm i fun _ => rfl) (AddMonoidHomClass.isometry_of_norm j fun a => (h a).symm)
theorem same_norm {k L : Type} [Field k] [IsAlgClosed k] [NormedField L] (i : k →+* L) (x : L) (P : k[X]) :
    ‖eval₂RingHom i x P‖ = ‖i P.leadingCoeff‖ * (P.roots.map fun a => ‖x - i a‖).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, norm_mul, map_multiset_prod, Multiset.map_map]
  congr 1
  · simp
  · induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]; simp
theorem same_of (am : UltrametricFieldAmalgamation) : EquidistantAmalgamEq := by
  intro k L M _ _ _ _ _ _ i j w x y w0 w1 hi hj h
  have ni := hi.norm_map_of_map_zero (map_zero i)
  have nj := hj.norm_map_of_map_zero (map_zero j)
  by_cases o : ∃ a, x = i a
  · obtain ⟨a, rfl⟩ := o
    have : y = j a := by
      have := h a
      rw [sub_self, norm_zero] at this
      exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)
    obtain ⟨E, _, _, _, _, e, f, he, hf, c⟩ := am k L M i j w w0 w1 hi hj
    exact ⟨E, _, ‹_›, ‹_›, ‹_›, e, f, he, hf, c, by rw [this]; exact RingHom.congr_fun c a⟩
  have n : ∀ P, ‖eval₂RingHom i x P‖ = ‖eval₂RingHom j y P‖ := fun P => by simp only [same_norm, ni, nj, h]
  have ix : Function.Injective (eval₂RingHom i x) := (injective_iff_map_eq_zero _).2 fun P z => by
    have := same_norm i x P
    rw [z, norm_zero, ni] at this
    rcases mul_eq_zero.1 this.symm with u | u
    · exact leadingCoeff_eq_zero.1 (norm_eq_zero.1 u)
    · obtain ⟨a, -, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 u)
      exact absurd ⟨a, sub_eq_zero.1 (norm_eq_zero.1 e)⟩ o
  have iy : Function.Injective (eval₂RingHom j y) := (injective_iff_map_eq_zero _).2 fun P z =>
    (injective_iff_map_eq_zero _).1 ix P (norm_eq_zero.1 (by rw [n, z, norm_zero]))
  let φ : FractionRing k[X] →+* L := IsFractionRing.lift ix
  let ψ : FractionRing k[X] →+* M := IsFractionRing.lift iy
  have a : ∀ P, φ (algebraMap k[X] _ P) = eval₂RingHom i x P := IsFractionRing.lift_algebraMap ix
  have b : ∀ P, ψ (algebraMap k[X] _ P) = eval₂RingHom j y P := IsFractionRing.lift_algebraMap iy
  obtain ⟨E, _, _, _, _, e, f, he, hf, c⟩ := same_am am _ L M φ ψ (algebraMap k[X] _ (Polynomial.C w)) (by simpa [a, ni] using w0) (by simpa [a, ni] using w1) fun r => by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) r
    rw [map_div₀, map_div₀, a, a, b, b, norm_div, norm_div, n, n]
  refine ⟨E, _, ‹_›, ‹_›, ‹_›, e, f, he, hf, RingHom.ext fun t => ?_, ?_⟩
  · simpa [a, b] using RingHom.congr_fun c (algebraMap k[X] _ (Polynomial.C t))
  · simpa [a, b] using RingHom.congr_fun c (algebraMap k[X] _ X)
end ProPGrothendieck.SurfaceActionLimitTower.A
