import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves.CurveOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.OpenCurveFreeGroup

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.OpenImageReduction
theorem proP_surface_or_free_of_nonabelian {p : ℕ} [hp : Fact p.Prime] {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C}
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {h : Ge L →* Q} (hC : Cv L C)
    (ι : Nonempty (algebraicClosure K Ω →+* L0.Qb p)) (h1 : Continuous h) (h2 : Function.Surjective h) (h3 : h.ker = NuS L C {p}) {u v : Q} (n : u * v ≠ v * u) :
    (∃ (g : ℕ) (a b : Fin g → Q), SfS {p} a b) ∨ C.Nonempty ∧ ∃ (r : ℕ) (a : Fin r → Q), FeS {p} a := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨⟨g, gn⟩, ha, -, -, ψ, S, c1, -, -, s1, s2⟩ := geometricGroup_comparison p K Ω L C hC
  have gm := gn
  obtain ⟨_, _, _, rfl⟩ := gm
  have := cof_cl _ Ω ha
  have hπ : CurveSurfaceGroup.Grp p S (h.comp ψ.toMonoidHom) := ⟨h1.comp c1, h2.comp ψ.surjective, fun γ => by rw [← s2, klP, ← klE, ← h3]; rfl⟩
  have hP := ((CurveSurfaceGroup.curveGroupExists_holds p _ _ Ω S).2.2 Q _ hπ).1
  obtain ⟨α, β, x, w⟩ := pk p _ _ Ω Q _ S ι hπ
  have hd : 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) + S.card := by
    by_contra hc
    by_cases h0 : FunctionFieldAdelesRiemannRoch.gen (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) = 0
    · exact n (comm_of_genus_zero_of_punctures_le_two hP w h0 (by omega) u v)
    · exact n (comm_of_genus_le_one_of_punctures_trivial hP w (by omega) (fun c => by have := c.2; omega) u v)
  obtain rfl | s0 := S.eq_empty_or_nonempty
  · refine .inl ⟨_, α, β, by rw [Finset.card_empty] at hd; omega, (ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators α β x).symm.trans w.1, fun G _ _ c a b r => ?_⟩
    obtain ⟨t, ⟨k0, ka, kb, -⟩, hu⟩ := w.2 G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (c _))) a b Fin.elim0 ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators a b _).trans r)
    exact ⟨t, ⟨k0, funext ka, funext kb⟩, fun t1 ⟨k0, ka, kb⟩ => hu t1 ⟨k0, congrFun ka, congrFun kb, fun c => c.elim0⟩⟩
  · obtain ⟨r, e⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hd)
    obtain ⟨G, _, _, _, _, a, f, f0, f1, f2, f3⟩ := ProSigmaFreeGroups.openCurveProPFree_holds K Ω L C hC p {p} _ r S ι gn s1 s0 e
    obtain ⟨q, q1, q2⟩ := CurveSurfaceGroup.as_lift f h f1 f2 h1 fun γ m => h3.ge (f3.le m)
    obtain ⟨o, o1, o2⟩ := CurveSurfaceGroup.as_lift h f h1 h2 f1 fun γ m => f3.ge (h3.le m)
    refine .inr ⟨⟨_, (s1 _).1 s0.choose_spec⟩, r, q ∘ a, by omega, fun H _ _ c b => ?_⟩
    obtain ⟨t, ⟨t1, t2⟩, hu⟩ := f0 H c b
    refine ⟨t.comp o, ⟨t1.comp_continuous o1, funext fun i => ?_⟩, fun s ⟨k1, k2⟩ => MonoidHom.ext fun y => ?_⟩
    · obtain ⟨γ, m⟩ := f2 (a i)
      exact (congrArg t (by rw [Function.comp, ← m, q2, o2, m])).trans (congrFun t2 i)
    · obtain ⟨γ, rfl⟩ := h2 y
      rw [← hu (s.comp q) ⟨k1.comp_continuous q1, k2⟩, MonoidHom.comp_apply, o2, MonoidHom.comp_apply, q2]
theorem cl : CompleteCurveGroupType := by
  rintro p _ _ K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm rfl s Z z ⟨x, ⟨-, x1⟩, y, ⟨-, y1⟩, n⟩
  obtain ⟨K1, Ω, _, _, _, _, _, _, _, _, _, L, C, e, φ, h, hC, -, -, h1, h2, h3, -, -, h4, -, h5⟩ := exists_curve_over_constants fm z
  obtain ⟨u, rfl⟩ := fm.2.2.2.le x1
  obtain ⟨v, rfl⟩ := fm.2.2.2.le y1
  have m : u * v ≠ v * u := fun m => n (by rw [← map_mul, m]; simp)
  have := (algebraicClosure.isAlgClosure K1 Ω).isAlgClosed
  have := Algebra.IsAlgebraic.trans K K1 (algebraicClosure K1 Ω)
  have : CharZero (algebraicClosure K1 Ω) := charZero_of_injective_algebraMap (algebraMap K1 _).injective
  have ι := (emb p (algebraicClosure K1 Ω) K s).1
  refine ⟨(proP_surface_or_free_of_nonabelian hC ι h1 h2 h3 m).imp_right (·.2), fun o => (proP_surface_or_free_of_nonabelian (C := ∅) ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, Set.finite_empty⟩ ι h1 h2
    (le_antisymm (h3.le.trans (sInf_le_sInf fun U ⟨a, b, c, d⟩ => ⟨a, b, c, fun V i _ => d V i id⟩)) fun t i => fm.2.2.1 ?_) m).resolve_right fun a => a.1.ne_empty rfl⟩
  rw [h4, map_one]
  exact (h5.symm.trans o).le ⟨_, ⟨t, i, rfl⟩, rfl⟩
end ProPGrothendieck.ProPGroupsOfCurves
