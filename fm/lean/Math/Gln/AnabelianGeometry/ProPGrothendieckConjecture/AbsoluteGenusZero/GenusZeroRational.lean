import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf)

theorem g0_range {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] :
    Set.range (algebraMap (algebraicClosure K F) F) = Set.range (algebraMap K F) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := algebraicClosure K F)).2 y
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨algebraMap K _ c, rfl⟩

theorem g0_adjoin {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (T : Set F) (x : F) :
    x ∈ adjoin (algebraicClosure K F) T ↔ x ∈ adjoin K T := by
  rw [← mem_toSubfield, ← mem_toSubfield, adjoin_toSubfield, adjoin_toSubfield, g0_range]

theorem g0_rat {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [CharZero (algebraicClosure K F)]
    [IsAlgClosed (algebraicClosure K F)] (M : IntermediateField K F) (hn : IsFunctionFieldOfGenus (algebraicClosure K F) (CurvesBelowTowersStatements.GeometricFunctionField M) 0) : ∃ s, M = K⟮s⟯ := by
  obtain ⟨_, _, _, h0⟩ := hn
  obtain ⟨u, hu⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.g0.1 h0
  have e := congrArg lift hu
  rw [lift_adjoin_simple, lift_top] at e
  refine ⟨u.1, IntermediateField.ext fun x => ?_⟩
  rw [← g0_adjoin, e, CurvesBelowTowersStatements.GeometricFunctionField, g0_adjoin, adjoin_self]

theorem g0_unr {p : ℕ} [Fact p.Prime] {r : ℕ} {P K F D : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P)
    [Field K] [CharZero K] [Field F] [Algebra K F] [IsAlgClosed F] {M : IntermediateField K F} {C : Set (ValuationSubring M)} {h : Ge M →* P}
    (m : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) [Group D] [Finite D] (hD : IsPGroup p D) (t : Ge M →* D) (ht : IsLocallyConstant t)
    (hI : ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → t s = 1) : t = 1 := by
  obtain ⟨hC, hc, hs, hk, -, hJ⟩ := m
  have := hC.2.2.2.1
  have := compactSpace_Ge M
  let : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨e, he⟩ := hD.exists_card_eq
  obtain ⟨q, hq, hqt⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift h t hc hs ht.continuous fun γ hγ =>
    Subgroup.mem_sInf.1 (hk.le hγ) t.ker ⟨inferInstance, ht.isOpen_fiber 1,
      fun l hl hd => (Nat.prime_dvd_prime_iff_eq hl Fact.out).1 (hl.dvd_of_dvd_pow (n := e) (hd.trans
        (by rw [Subgroup.index_ker, ← he]; exact Subgroup.card_subgroup_dvd_card _))),
      fun V hV _ s hs => hI V hV s hs⟩
  have hq1 : ∀ i, q (S.c i (ofAdd 1)) = 1 := fun i => by
    have : (Set.range fun t => 1 * S.c i t * 1⁻¹) ∈ CuspidalInertiaGroups S := Or.inr ⟨i, 1, rfl⟩
    rw [hJ] at this
    obtain ⟨V, hV, hR⟩ := this
    obtain ⟨s, hs, e⟩ := hR.le ⟨ofAdd 1, rfl⟩
    simp only [one_mul, inv_one, mul_one] at e
    rw [← e, hqt, hI V hV s hs]
  have hq0 : q = 1 := (S.univ D hD Fin.elim0 Fin.elim0 (fun _ => 1) (by simp [CuspidalExtension.rel])).unique
    ⟨(IsLocallyConstant.iff_continuous _).2 hq, fun i => i.elim0, fun i => i.elim0, hq1⟩
    ⟨IsLocallyConstant.const 1, fun i => i.elim0, fun i => i.elim0, fun _ => rfl⟩
  ext γ
  rw [← hqt, hq0]; rfl

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem g0_holds : G0 := by
  intro p _ n P _ _ _ S F _ _ _ M C h _ m
  have : CharZero (algebraicClosure (PadicAlgCl p) F) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have : IsAlgClosed (algebraicClosure (PadicAlgCl p) F) := (algebraicClosure.isAlgClosure (PadicAlgCl p) F).isAlgClosed
  obtain ⟨⟨g, hg⟩, -⟩ := geometricGroup_comparison p (PadicAlgCl p) F M C m.1
  obtain ⟨E, _, _, _, ρ, α, β, hc, hs, hE, -, hI⟩ := ProSigmaSurfaceGroups.exists_surface_presentation_geometric {p} m.1 (p := p)
    ⟨(IsAlgClosed.lift : algebraicClosure (PadicAlgCl p) F →ₐ[PadicAlgCl p] PadicAlgCl p).toRingHom⟩ hg
  obtain ⟨t, ⟨h1, h2, -⟩, -⟩ := hE.2 (Multiplicative (ZMod p)) (fun _ _ _ => trivial) (fun _ => ofAdd 1) 1 (by simp [ProPGrothendieck.rel])
  have h3 := g0_unr S m AbsoluteGrothendieck.CurveSurfaceGroup.as_zmodp (t.comp ρ) (h1.comp_continuous hc) fun V hV s hs => by
    rw [MonoidHom.comp_apply, hI V hV s hs, map_one]
  obtain rfl : g = 0 := by
    by_contra hne
    obtain ⟨γ, hγ⟩ := hs (α ⟨0, Nat.pos_of_ne_zero hne⟩)
    have h4 : t (ρ γ) = 1 := DFunLike.congr_fun h3 γ
    rw [hγ] at h4
    have h5 : (ofAdd 1 : Multiplicative (ZMod p)) = 1 := (congrFun h2 _).symm.trans h4
    exact one_ne_zero (ofAdd_eq_one.1 h5)
  exact g0_rat M hg
end ProPGrothendieck.AbsoluteGenusZero
