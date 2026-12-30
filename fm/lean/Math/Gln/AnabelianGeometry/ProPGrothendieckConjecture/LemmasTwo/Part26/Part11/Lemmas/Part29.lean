import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelDegreeDividesIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CharacterComparison

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)
theorem tt_fn {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (M : IntermediateField k L) {g : ℕ} (gn : IsFunctionFieldOfGenus k M g) :
    ∃ t ∈ M, Transcendental k t ∧ relfinrank k⟮t⟯ M ≤ g + 1 := by
  classical
  obtain ⟨_, _, _, rfl⟩ := gn
  obtain ⟨P⟩ := exists_place (k := k) (F := M)
  let D : Dv k M := Finsupp.single P ((gen k M : ℤ) + 1)
  have r := riemann_roch₂ D
  rw [deg_single] at r
  have n : ¬ RiemannRochSubspace₄ D ≤ RiemannRochSubspace₄ 0 := fun le => by
    have := riemannRochSpace_finiteDimensional (0 : Dv k M)
    have m := Submodule.finrank_mono le
    rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, dim_riemannRoch_zero] at m
    omega
  obtain ⟨f, fD, f0⟩ := SetLike.not_le_iff_exists.1 n
  have fo := ((mem_riemannRochSpace_iff₆ D f).1 fD).resolve_left fun e => f0 (e ▸ zero_mem _)
  have tr : Transcendental k f := fun a => by
    obtain ⟨c, e⟩ := const_of_algebraic a
    exact f0 ((mem_riemannRochSpace_iff₆ 0 f).2 (.inr fun V => by rw [e, ord_const]; simp))
  refine ⟨f, f.2, fun a => tr ((isAlgebraic_algHom_iff M.val M.val.injective).1 a), ?_⟩
  zify
  rw [ProPGrothendieck.SurfaceActionLimitTower.C.relfinrank_adjoin_eq_finsum_poles, ← deg_poleDivisor, ← deg_single (k := k) P ((gen k M : ℤ) + 1)]
  refine deg_mono (Finsupp.le_def.mpr fun V => ?_)
  have a := fo V
  have b : 0 ≤ D V := by
    show 0 ≤ Finsupp.single P ((gen k M : ℤ) + 1) V
    rw [Finsupp.single_apply]; split <;> omega
  rw [poleDivisor_apply₄]
  change _ ≤ D V
  exact max_le b (by omega)
section
variable {p : ℕ} [Fact p.Prime] {Ω P : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* P}
omit [IsAlgClosed Ω] in
theorem inertia_fixes_root {l : ℕ} (l0 : l ≠ 0) {y : Ω} (kv : Kv M l (y ^ l)) {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants (Qb p) V) (s : Ge M) (w : ∀ x ∈ V, V.valuation (s.1 x - x) < 1) : s.1 y = y := by
  obtain ⟨ym, y0, hv⟩ := kv
  obtain ⟨u, um, e⟩ := hv V v
  have y1 : y ≠ 0 := fun o => y0 (by rw [o, zero_pow l0])
  have u1 : u ≠ 0 := fun o => by rw [o, map_zero, zero_pow l0, map_eq_zero] at e; exact y0 e
  rw [map_pow, pow_left_inj₀ zero_le zero_le l0] at e
  have r1 : V.valuation (y / u) = 1 := by rw [map_div₀, e, div_self ((map_ne_zero _).2 u1)]
  have c1 : (s.1 y / y) ^ l = 1 := by rw [div_pow, ← map_pow, show s.1 (y ^ l) = y ^ l from s.1.commutes ⟨_, ym⟩]; exact div_self y0
  have i := w _ ((V.valuation_le_one_iff _).1 r1.le)
  rw [map_div₀, show s.1 u = u from s.1.commutes ⟨u, um⟩, show s.1 y / u - y / u = (s.1 y / y - 1) * (y / u) by field_simp, map_mul, r1, mul_one] at i
  have := MarkedLine.isAlgebraic_eq_zero_of_valuation_lt_one v ((IsAlgebraic.of_pow l0.bot_lt (c1 ▸ isAlgebraic_one)).sub isAlgebraic_one) i
  exact (div_eq_one_iff_eq y1).1 (sub_eq_zero.1 this)
theorem exists_isFieldOfLayer_adjoin_root (cv : Cv M C) (hc : Continuous h) (hs : Function.Surjective h) (hk : h.ker = NuS M C Set.univ) {l : ℕ} (l0 : l ≠ 0) {y : Ω} (kv : Kv M l (y ^ l)) :
    ∃ O : OpenSubgroup P, O.toSubgroup.index ≤ l ∧ IsFieldOfLayer h O (M ⊔ (Qb p)⟮y⟯) := by
  classical
  have := cv.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := M)
  let U : Subgroup (Ge M) := (MulAction.stabilizer (Ω ≃ₐ[M] Ω) y).comap (Ge M).subtype
  have ho : IsOpen (U : Set (Ge M)) := (isOpen_stabilizer_algEquiv _ y).preimage continuous_subtype_val
  have kU : h.ker ≤ U := ker_le_of_inertia_mem h hk U ho fun V v _ s w => inertia_fixes_root l0 kv v s w
  have := U.quotient_finite_of_isOpen ho
  have fi := Subgroup.finiteIndex_of_finite_quotient (H := U)
  have ix : (U.map h).index = U.index := Subgroup.index_map_eq U hs kU
  have : (U.map h).FiniteIndex := ⟨ix ▸ fi.index_ne_zero⟩
  have cl : IsClosed ((U.map h : Subgroup P) : Set P) := by
    rw [Subgroup.coe_map]
    exact ((U.isClosed_of_isOpen ho).isCompact.image hc).isClosed
  have eU : U = MulAction.stabilizer (Ge M) y := rfl
  have ob : MulAction.orbit (Ge M) y ⊆ ((Polynomial.nthRoots l (y ^ l)).toFinset : Set Ω) := by
    rintro _ ⟨s, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots l0.bot_lt]
    show (s.1 y) ^ l = y ^ l
    rw [← map_pow]
    exact s.1.commutes ⟨_, kv.1⟩
  refine ⟨⟨U.map h, Subgroup.isOpen_of_isClosed_of_finiteIndex _ cl⟩, ?_, le_sup_left, fun s => ?_⟩
  · show (U.map h).index ≤ l
    rw [ix, eU, MulAction.index_stabilizer]
    exact (Set.ncard_le_ncard ob (Finset.finite_toSet _)).trans ((Set.ncard_coe_finset _).trans_le ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)))
  · have a : h s ∈ U.map h ↔ s ∈ U := by
      conv_rhs => rw [← Subgroup.comap_map_eq_self kU]
      rfl
    refine a.trans ⟨fun m z o => ?_, fun o => o y (le_sup_right (a := M) (mem_adjoin_simple_self _ y))⟩
    exact (sup_le (fun z m => s.1.commutes ⟨z, m⟩) (adjoin_simple_le_iff.2 m) :
      _ ≤ (RingHom.eqLocusField s.1.toRingEquiv.toRingHom (.id Ω)).toIntermediateField (s.1.restrictScalars (Qb p)).commutes) o
end
theorem tt_holds : TT := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h _ gn mc
  exact ⟨tt_fn M gn, fun l l0 y kv => exists_isFieldOfLayer_adjoin_root mc.1 mc.2.1 mc.2.2.1 mc.2.2.2.1 l0 kv⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
