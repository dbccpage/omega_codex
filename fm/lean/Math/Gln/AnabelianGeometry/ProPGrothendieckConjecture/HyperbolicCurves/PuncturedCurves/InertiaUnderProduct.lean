import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.FiniteLevelsToLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.GenericPlacesConjugate

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.CurvesBelowTowersStatements
theorem u2_emb {F Ω T : Type} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [Field T] (ι : Ω →+* T) : Nonempty (AlgebraicClosure F →+* T) :=
  ⟨ι.comp (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] Ω).toRingHom⟩
section
variable {K Ω Ω' : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
  {C : Set (ValuationSubring L)} {F : IntermediateField K Ω} {J : Ω →+* Ω'} {M : IntermediateField F Ω'} {D : Set (ValuationSubring M)} (pu : IsGenericPuncture L C F J M D) (d : Algebra.trdeg K L = 1)
include pu d
omit [CharZero K] [IsAlgClosed Ω'] in
theorem u2_fr : ∃ (E : IntermediateField (GeometricFunctionField L) Ω') (_ : Algebra.IsAlgebraic E Ω') (q t : (Ω' ≃ₐ[E] Ω') →* ProPGrothendieck.Ge L), Continuous q ∧ (∀ τ z, algebraMap Ω Ω' ((q τ).1 z) = τ (algebraMap Ω Ω' z)) ∧
    (∀ τ z, J ((t τ).1 z) = τ (J z)) ∧ ∀ (s : ProPGrothendieck.Ge L) (τ : Ω' ≃+* Ω'), (∀ z, τ (algebraMap Ω Ω' z) = algebraMap Ω Ω' (s.1 z)) → (∀ z ∈ L, τ (J z) = J z) → ∃ σ : Ω' ≃ₐ[E] Ω', σ.toRingEquiv = τ ∧ q σ = s := by
  obtain ⟨h1, h2, x, xL, ha, ht⟩ := u2_bas pu d
  have := isAlgebraic_constant_extension (L := L)
  obtain ⟨E, hE⟩ : ∃ E, E = adjoin (GeometricFunctionField L) (J '' L) := ⟨_, rfl⟩
  have jE : ∀ z ∈ L, J z ∈ E := fun z m => hE.ge (subset_adjoin _ _ ⟨z, m, rfl⟩)
  have aE : ∀ z ∈ L, algebraMap Ω Ω' z ∈ E := fun z m => E.algebraMap_mem ⟨z, subset_adjoin _ _ m⟩
  have cE : ∀ z, IsAlgebraic K z → algebraMap Ω Ω' z ∈ E := fun z m => E.algebraMap_mem ⟨z, (GeometricFunctionField L).algebraMap_mem ⟨z, mem_algebraicClosure_iff.2 m⟩⟩
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (by rw [← trdeg_add_eq (GeometricFunctionField L) Ω, h2, trdeg_eq_zero, zero_add]) E (jE x xL) (ht.restrictScalars (algebraMap (GeometricFunctionField L) Ω).injective)).2
  have fx : ∀ (τ : Ω' ≃ₐ[E] Ω') {y}, y ∈ E → τ y = y := fun τ y m => τ.commutes ⟨y, m⟩
  have mk : ∀ G : Ω →+* Ω', (∀ z ∈ L, G z ∈ E) → (∀ z, IsAlgebraic K z → G z ∈ E) → ∃ q : (Ω' ≃ₐ[E] Ω') →* ProPGrothendieck.Ge L, Continuous q ∧ ∀ τ z, G ((q τ).1 z) = τ (G z) := fun G a b => by
    obtain ⟨q, q1, q2⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom ((G.comp (algebraMap L Ω)).codRestrict E fun z => a z z.2) G fun _ => rfl
    exact ⟨q.codRestrict _ fun τ => (hs_mem _).2 fun z m => G.injective ((q2 τ z).trans (fx τ (b z m))), q1.subtype_mk _, q2⟩
  obtain ⟨q, qc, hq⟩ := mk _ aE cE
  obtain ⟨t, -, hτ⟩ := mk J jE fun z m => pu.2.1 z m ▸ cE z m
  have up : ∀ (s : ProPGrothendieck.Ge L) (τ : Ω' ≃+* Ω'), (∀ z, τ (algebraMap Ω Ω' z) = algebraMap Ω Ω' (s.1 z)) → (∀ z ∈ L, τ (J z) = J z) → ∃ σ : Ω' ≃ₐ[E] Ω', σ.toRingEquiv = τ ∧ q σ = s := fun s τ a b =>
    ⟨.ofRingEquiv (f := τ) fun y => u2_fix (F := GeometricFunctionField L) τ (fun z => (a z).trans (congrArg _ (geometricGroup_apply_eq_of_mem_constantExtension L s z z.2))) (by rintro _ ⟨z, m, rfl⟩; exact b z m) _ (hE.le y.2), rfl,
      Subtype.ext (AlgEquiv.ext fun z => (algebraMap Ω Ω').injective ((hq _ z).trans (a z)))⟩
  exact ⟨E, this, q, t, qc, hq, hτ, up⟩
theorem u2_mid {E : IntermediateField (GeometricFunctionField L) Ω'} [Algebra.IsAlgebraic E Ω'] {q t : (Ω' ≃ₐ[E] Ω') →* ProPGrothendieck.Ge L} (hq : ∀ τ z, algebraMap Ω Ω' ((q τ).1 z) = τ (algebraMap Ω Ω' z)) (hτ : ∀ τ z, J ((t τ).1 z) = τ (J z))
    {ρ : ProPGrothendieck.Ge M →* (Ω' ≃ₐ[E] Ω')} (hρ : ∀ u y, ρ u y = u.1 y) : (∀ δ ∈ klJ M D, ∀ τ δ', ρ δ' = τ * ρ δ * τ⁻¹ → δ' ∈ klJ M D) ∧
    ∀ δ ∈ {δ : ProPGrothendieck.Ge M | ∃ V, IsPlaceTrivialOnConstants F V ∧ ¬ (V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap L Ω) ∈ C) ∧ ∀ y ∈ V, V.valuation (δ.1 y - y) < 1}, δ ∈ klJ M D ∨ ∀ τ, ∃ u, τ * ρ δ * τ⁻¹ = ρ (u * δ * u⁻¹) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap Ω Ω').injective
  have : CharZero E := algebraRat.charZero _
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed E Ω'
  have fj : ∀ τ : Ω' ≃ₐ[E] Ω', ∀ z ∈ L, τ (J z) = J z := fun τ z m => (hτ τ z).symm.trans (congrArg J ((t τ).1.commutes ⟨z, m⟩))
  have pl : ∀ (τ : Ω' ≃ₐ[E] Ω') V, IsPlaceTrivialOnConstants F V → IsPlaceTrivialOnConstants F (V.comap (τ : Ω' →+* Ω')) := fun τ V v => (isPlace_iff_ne_top_and_algebraMap_mem pu _).2 ⟨fun e => v.1 (eq_top_iff.2 fun y _ =>
    τ.apply_symm_apply y ▸ (e.ge trivial : τ.symm y ∈ V.comap (τ : Ω' →+* Ω'))), fun z => show τ _ ∈ V from hq τ z ▸ ((isPlace_iff_ne_top_and_algebraMap_mem pu _).1 v).2 _⟩
  have dg : ∀ (τ : Ω' ≃ₐ[E] Ω') (V : ValuationSubring Ω'), ∀ y ∈ L, (V.comap (τ : Ω' →+* Ω')).valuation (J y - algebraMap Ω Ω' y) < 1 ↔ V.valuation (J y - algebraMap Ω Ω' y) < 1 := fun τ V y m => by
    rw [valuation_comap_algEquiv_lt_one_iff, map_sub, fj τ y m, ← hq, show (q τ).1 y = y from (q τ).1.commutes ⟨y, m⟩]
  exact And.intro
    (fun δ ⟨V, v, n, i⟩ τ δ' e => ⟨V.comap (τ⁻¹ : Ω' ≃ₐ[E] Ω'), pl _ V v, fun m => n ((pu.2.2.2.2.2.2 V v).2 (((pu.2.2.2.2.2.2 _ (pl _ V v)).1 m).imp (fun ⟨a, b⟩ =>
      ⟨fun o => a (eq_top_iff.2 fun z _ => show τ⁻¹ (J z) ∈ V from hτ τ⁻¹ z ▸ o.ge trivial), by
        refine Set.mem_of_eq_of_mem (SetLike.ext fun z : L => ?_) b
        exact iff_of_eq (congrArg (· ∈ V) (fj τ⁻¹ z z.2).symm)⟩)
      fun a y m => (dg _ V y m).1 (a y m))), fun y m => by
        rw [valuation_comap_algEquiv_lt_one_iff, map_sub, ← hρ, e, ← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, AlgEquiv.mul_apply, hρ]
        exact i _ m⟩)
    (fun δ ⟨V, v, n, i⟩ => or_iff_not_imp_left.2 fun o τ => by
      have a := ((pu.2.2.2.2.2.2 V v).1 (not_not.1 fun m => o ⟨V, v, m, i⟩)).resolve_left n
      obtain ⟨u, hu⟩ := places_over_genericPoint_conjugate pu d v (pl τ⁻¹ V v) a fun y m => (dg _ V y m).2 (a y m)
      have := u2_comm (V := V) (τ := τ⁻¹ * ρ u) (δ := ρ δ) (fun n n0 => ((V.valuation_le_one_iff _).2 (natCast_mem V n)).eq_of_not_lt fun l =>
        ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 l).elim (Nat.cast_ne_zero.2 n0) (· (v.2 _ (isAlgebraic_natCast n).inv))) (fun y => by rw [AlgEquiv.mul_apply, hρ]; exact hu y) (fun n n0 ζ e => by
          obtain ⟨z, rfl⟩ := (isAlgebraic_iff_exists_algebraMap_eq₂ pu ζ).1 (.of_pow (Nat.pos_of_ne_zero n0) (e ▸ isAlgebraic_one))
          refine (hq _ z).symm.trans (congrArg _ ((hs_mem _).1 (q _).2 z (.of_pow (Nat.pos_of_ne_zero n0) ?_)))
          rw [show z ^ n = 1 from (algebraMap Ω Ω').injective (by simpa using e)]
          exact isAlgebraic_one) fun y m => hρ δ y ▸ i y m
      refine ⟨u, ?_⟩
      conv_lhs => rw [← this]
      simp [mul_assoc])
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} (p2 : p ≠ 2) (ι : Ω →+* PadicAlgCl p) (f : L.FG) (c : C.Finite) {r : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge L} (rs : Function.Surjective r) (hr : ∀ u x, u.1 (J x) = J ((r u).1 x))
include p2 ι f c rs hr
theorem mem_inertiaClosure_of_liftActsTrivially (pP : p ∈ P) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) (fM : M.FG) (nM : ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p}) (rN : (NuS M D P).map r ≤ NuS L C P)
    (s : ProPGrothendieck.Ge L) (h : LiftActsTrivially P L F J M D s.1) : s ∈ NuS L C P := by
  obtain ⟨h1, h2, x, xL, ha, ht⟩ := u2_bas pu d
  obtain ⟨g1, g2⟩ := u2_ge pu
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨lift, V₀, hV₀⟩ := u2_two (fun a => pu.2.1 _ (mem_algebraicClosure_iff.1 a.2)) ha ht (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 _ (mem_adjoin_simple_self _ _) ht).2
  have : CharZero F := algebraRat.charZero _
  have := pu.2.2.2.2.1
  obtain ⟨E, _, q, t, qc, hq, hτ, up⟩ := u2_fr pu d
  obtain ⟨τ, a, b, sa⟩ := h
  obtain ⟨τ, rfl, rfl⟩ := up s τ a b
  have tN : t τ ∈ NuS L C P := mem_unramifiedKernel_of_commutator_mem fixed_tower_holds p2 (u2_emb ι) f d c na pP Set.finite_empty _ fun u _ => by
    obtain ⟨u, rfl⟩ := rs u
    obtain ⟨_, w, e, -, m⟩ := sa u
    have : r u * t τ = t τ * r w := Subtype.ext (AlgEquiv.ext fun z => J.injective (by
      change J ((r u).1 ((t τ).1 z)) = J ((t τ).1 ((r w).1 z))
      rw [← hr, hτ, hτ, ← hr]; exact (e _).2))
    rw [mul_assoc _ (r u), this, inv_mul_cancel_left, ← map_inv, ← map_mul]
    exact rN ⟨_, m, rfl⟩
  refine mem_unramifiedKernel_of_fixes_fixedField_via_galois f d c _ fun z hz => (algebraMap Ω Ω').injective ?_
  have e : τ (J z) = J z := by rw [← hτ, hz _ tN]
  rw [hq]
  obtain o | o := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V₀ _).1 (hV₀ z).2
  · rwa [← sub_eq_zero.1 o]
  have pl : IsPlaceTrivialOnConstants F V₀ := (isPlace_iff_ne_top_and_algebraMap_mem pu _).2 ⟨fun k => o (k ▸ trivial), fun z => (hV₀ z).1⟩
  have := map_mem_cusp_iff_of_actsTriviallyOnProGroup p2 pP (u2_emb ι) fM pu.2.2.2.1 pu.2.2.2.2.2.1 nM (fun y m => by
    obtain ⟨y, rfl⟩ := (isAlgebraic_iff_exists_algebraMap_eq₂ pu y).1 m
    exact (isAlgebraic_iff_exists_algebraMap_eq₂ pu _).2 ⟨_, hq τ y⟩) sa (x := (J z - algebraMap Ω Ω' z)⁻¹) (fun u m => by rw [map_inv₀, map_sub, (g1 u).1, hr, hz _ (rN ⟨u, m, rfl⟩)]) pl
    ((pu.2.2.2.2.2.2 V₀ pl).2 (.inr fun y _ => (hV₀ y).2))
  change τ _ ∈ V₀ ↔ _ at this
  rw [map_inv₀, map_sub, e] at this
  have := V₀.valuation.map_sub_lt (hV₀ z).2 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V₀ _).2 (.inr (mt this.1 o)))
  rw [sub_sub_sub_cancel_left, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← hq, ← map_sub, ← map_inv₀] at this
  rw [← sub_eq_zero, ← hq, ← map_sub]
  exact this.resolve_right (· (hV₀ _).1)
theorem liftActsTrivially_of_mem_inertiaClosure (hP : P = {p} ∨ P = Set.univ) (u1 : ∀ (V : ValuationSubring Ω) (s : ProPGrothendieck.Ge L), IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → LiftActsTrivially P L F J M D s.1)
    (s : ProPGrothendieck.Ge L) (hs : s ∈ NuS L C P) : LiftActsTrivially P L F J M D s.1 := by
  obtain ⟨h1, h2, x, xL, ha, ht⟩ := u2_bas pu d
  obtain ⟨g1, g2⟩ := u2_ge pu
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨lift, -⟩ := u2_two (fun a => pu.2.1 _ (mem_algebraicClosure_iff.1 a.2)) ha ht (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 _ (mem_adjoin_simple_self _ _) ht).2
  have : CharZero F := algebraRat.charZero _
  have := pu.2.2.2.2.1
  obtain ⟨E, _, q, t, qc, hq, hτ, up⟩ := u2_fr pu d
  have : CharZero Ω := ι.charZero
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap Ω Ω').injective
  have : CharZero E := algebraRat.charZero _
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed E Ω'
  have fj : ∀ τ : Ω' ≃ₐ[E] Ω', ∀ z ∈ L, τ (J z) = J z := fun τ z m => (hτ τ z).symm.trans (congrArg J ((t τ).1.commutes ⟨z, m⟩))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ProPGrothendieck.Ge M →* (Ω' ≃ₐ[E] Ω'), ∀ u y, ρ u y = u.1 y := by
    choose ρ a _ using fun u : ProPGrothendieck.Ge M => up 1 u.1 (g1 u).1 (g1 u).2
    have : ∀ u y, ρ u y = u.1 y := fun u => RingEquiv.congr_fun (a u)
    exact ⟨.mk' ρ fun u v => AlgEquiv.ext fun y => by rw [AlgEquiv.mul_apply, this, this, this]; rfl, this⟩
  have rc : Continuous ρ := continuous_of_continuousAt_one _ fun U hU => by
    rw [map_one] at hU
    obtain ⟨B, hB⟩ := hs_fin hU
    exact Filter.mem_map.2 (Filter.mem_of_superset (((isOpen_fixing_finset B).preimage continuous_subtype_val).mem_nhds fun _ _ => rfl) fun u o => hB _ fun y m => (hρ u y).trans (o y m))
  have : ρ.range.Normal := (show q.ker = ρ.range from SetLike.ext fun τ => ⟨fun (m : q τ = 1) => (g2 τ (fun z => (hq τ z).symm.trans (by rw [m]; rfl)) fun z m => fj τ z m).imp fun u e =>
    AlgEquiv.ext fun y => (hρ u y).trans (e y), by
      rintro ⟨u, rfl⟩
      exact Subtype.ext (AlgEquiv.ext fun z => (algebraMap Ω Ω').injective ((hq _ z).trans ((hρ _ _).trans ((g1 u).1 z))))⟩) ▸ inferInstance
  have tr : ∀ u, t (ρ u) = r u := fun u => Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [hτ, hρ, hr]))
  have := compactSpace_Ge M
  rw [klE] at hs
  obtain ⟨τ, rfl, h⟩ := u2_abs (J₀ := klJ M D) (J := klJ L C)
    (J₁ := {δ : ProPGrothendieck.Ge M | ∃ V, IsPlaceTrivialOnConstants F V ∧ ¬ (V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap L Ω) ∈ C) ∧ ∀ y ∈ V, V.valuation (δ.1 y - y) < 1}) hP ρ rc (fun u v e => Subtype.ext (AlgEquiv.ext fun y => by rw [← hρ, e, hρ])) q qc
    (fun s => by
      obtain ⟨τ, e⟩ := lift (.ofRingEquiv (f := s.1.toRingEquiv) (geometricGroup_fixes_algebraicClosure L s))
      exact (up s τ (fun z => (e z).1) fun z _ => (e z).2).imp fun _ => And.right)
    (u2_mid pu d hq hτ hρ).1 (u2_mid pu d hq hτ hρ).2
    (fun τ => (rs (t τ)).imp fun w e u u' k => mem_inertiaClosure_of_fixes_second_copy pu p2 ι f d c _ fun z => by
      rw [hr, map_mul, map_mul, map_mul, map_inv, map_inv, ← tr u', k, e]
      simp [tr, mul_assoc])
    (fun s ⟨V, v, n, i⟩ => by
      obtain ⟨τ, a, b, sa⟩ := u1 V s v n i
      obtain ⟨τ, rfl, rfl⟩ := up s τ a b
      refine ⟨τ, rfl, fun u => ?_⟩
      obtain ⟨v, _, e, m, -⟩ := sa u
      exact ⟨v, eq_mul_inv_of_mul_eq (AlgEquiv.ext fun y => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hρ, hρ]; exact (e y).1), (klE M D P).le m⟩) hs
  refine ⟨τ, fun z => (hq τ z).symm, fun z m => fj τ z m, fun u => ?_⟩
  obtain ⟨v, w, a, b, m⟩ := h u
  refine ⟨v, w, fun y => ?_, (klE M D P).ge m.1, (klE M D P).ge m.2⟩
  simp [← hρ, a, b]
end
theorem u2_of (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (_sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (_cf : ProPGrothendieck.HyperbolicCurves.TrivialActionPreservesCusps) (u4 : ProPGrothendieck.HyperbolicCurves.U4) (u1 : ProPGrothendieck.HyperbolicCurves.U1) : ProPGrothendieck.HyperbolicCurves.U2 := by
  intro p _ P K Ω _ _ _ _ _ L _ C p2 pP hK f d c na hP Ω' _ _ _ F J M D pu s
  obtain ⟨fM, -, nM, -, r, rs, hr, rN⟩ := u4 p P K Ω L C p2 pP hK f d c na hP Ω' F J M D pu
  replace u1 := u1 p P K Ω L C p2 pP hK f d c na hP Ω' F J M D pu
  obtain ⟨ι⟩ : Nonempty (Ω →+* PadicAlgCl p) := (gs p L L ((gs p K L hK).2 (fg_top_iff.2 (essFiniteType_iff.2 f)))).1.map fun i => i.comp (IsAlgClosed.lift : Ω →ₐ[L] AlgebraicClosure L).toRingHom
  exact ⟨mem_inertiaClosure_of_liftActsTrivially pu d p2 ι f c rs hr pP na fM nM rN s, liftActsTrivially_of_mem_inertiaClosure pu d p2 ι f c rs hr hP u1 s⟩
end ProPGrothendieck.HyperbolicCurves
