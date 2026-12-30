import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Cusps

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem exists_ine_and_not_inG (p2 : p ≠ 2) {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]
    (hA : Algebra.IsAlgebraic M Ω) {n : ℕ} (hG : IsFunctionFieldOfGenus k M n) (S : Finset (Place k M))
    (na : ∃ x y : Ω ≃ₐ[M] Ω, ¬ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S (x * y * x⁻¹ * y⁻¹)) {V : Place k M} (hV : V ∈ S) {O : ValuationSubring Ω} (hO : O.comap (algebraMap M Ω) = V.1) :
    ∃ δ, CurveSurfaceGroup.Ine V O δ ∧ ¬ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S δ := by
  have c := @ProSigmaSurfaceGroups.inertia_fixes_prime_pow_root p _ p2 k M Ω _ _ _ _ _ _ _ _ hA n hG S na V hV O
  obtain ⟨_, _, _, -⟩ := hG
  have hp : p.Prime := Fact.out
  have : IsAlgClosure M Ω := ⟨inferInstance, hA⟩
  obtain ⟨⟨ε, hε⟩, ⟨G, _, _, _, _, _, _, π, hπ⟩, hP⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M Ω S
  obtain ⟨γ, hγ⟩ := (hP G π hπ).2 ε hε V O hO
  obtain ⟨t, ht⟩ := cutex_exists_isUnif V
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) (pow_pos hp.pos 1)
  have y0 : y ≠ 0 := fun e0 => ht.1 (by simpa [e0, hp.ne_zero] using hy.symm)
  refine ⟨γ, hγ.1, fun h => (hε 1).1.ne_one (by simpa using hp.one_lt) ((algebraMap k M).injective ((algebraMap M Ω).injective ?_))⟩
  rw [map_one, map_one]
  exact (mul_eq_right₀ y0).1 ((hγ.2 t 1 y ht hy).symm.trans (c hγ.1 h hy.symm))
theorem nuS_ne_nuS_empty_of_cusp {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
    (p2 : p ≠ 2) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (na : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) {V} (pl : IsPlaceTrivialOnConstants K V) (hC : V.comap (algebraMap L Ω) ∈ C) :
    NuS L C {p} ≠ NuS L ∅ {p} := by
  obtain ⟨A, le, al, a⟩ : ∃ A ≤ L, Algebra.IsAlgebraic K A ∧ ∀ x ∈ L, IsAlgebraic K x → x ∈ A := ⟨L ⊓ algebraicClosure K Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  obtain ⟨M, rfl⟩ : ∃ M : IntermediateField A Ω, M.restrictScalars K = L := ⟨extendScalars le, rfl⟩
  have aM : Algebra.IsAlgebraic M Ω := ‹Algebra.IsAlgebraic (M.restrictScalars K) Ω›
  have : Algebra.EssFiniteType K M := essFiniteType_iff.2 f
  have : CharZero A := algebraRat.charZero _
  have : CharZero (algebraicClosure A Ω) := algebraRat.charZero _
  have := (algebraicClosure.isAlgClosure A Ω).isAlgClosed
  obtain ⟨⟨n, hn⟩, hA, -, b1, ψ, S, -, -, b2, b3, b4⟩ := geometricGroup_comparison p A Ω M C ⟨essFiniteType_iff.1 (.of_comp K A M),
    by rw [← d, hs_tr, hs_tr, ← trdeg_add_eq K A, trdeg_eq_zero (R := K), zero_add],
    bot_unique fun x u => ⟨⟨x, a _ x.2 ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars K)⟩, rfl⟩, aM, c⟩
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ C Fact.out] at na ⊢
  let i : Ge (M.restrictScalars K) →* (Ω ≃ₐ[CurvesBelowTowersStatements.GeometricFunctionField M] Ω) := MonoidHom.mk' (fun s => ψ.symm ⟨s.1, (hn_ge (K := K) M).le s.2⟩) fun s u =>
    map_mul ψ.symm ⟨s.1, (hn_ge (K := K) M).le s.2⟩ ⟨u.1, (hn_ge (K := K) M).le u.2⟩
  have i2 : ∀ s, CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S (i s) ↔ s ∈ MaxProPUnramifiedKernel (M.restrictScalars K) C p := fun s => by
    rw [← b4, show ψ (i s) = ⟨s.1, (hn_ge (K := K) M).le s.2⟩ from ψ.apply_symm_apply _]
    exact (Subgroup.mem_map_iff_mem (Ge M).subtype_injective).symm.trans ((SetLike.ext_iff.1 (maxProPUnramifiedKernel_restrictScalars_map (K := K) M C p) s.1).symm.trans
      (Subgroup.mem_map_iff_mem (Ge _).subtype_injective (x := s)))
  have pl' : IsPlaceTrivialOnConstants A V := ⟨pl.1, fun x hx => pl.2 x (hx.restrictScalars K)⟩
  obtain ⟨x, y, h⟩ := na
  obtain ⟨δ, d1, d2⟩ := exists_ine_and_not_inG p2 hA hn S ⟨i x, i y, fun q => h ((i2 _).1 (by simpa only [map_mul, map_inv] using q))⟩
    (V := ⟨V.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField M) Ω), fun z => pl'.2 _ (mem_algebraicClosure_iff.1 z.2), fun q => pl.1 (top_le_iff.1 fun z _ =>
      ProSigmaSurfaceGroups.mem_valuationSubring_of_isAlgebraic (A := CurvesBelowTowersStatements.GeometricFunctionField M) V (fun w => q.ge trivial) (hA.isAlgebraic z))⟩) ((b3 _).2 hC) (O := V) rfl
  intro e
  have := (i2 ⟨(ψ δ).1, (hn_ge (K := K) M).ge (ψ δ).2⟩).2 (e.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V pl (Set.notMem_empty _) _
    ((b1 V pl' (ψ δ)).1 fun z => by rw [b2]; exact d1.2 z)))
  exact d2 (ψ.symm_apply_apply δ ▸ this)
end ProPGrothendieck.HyperbolicCurves
