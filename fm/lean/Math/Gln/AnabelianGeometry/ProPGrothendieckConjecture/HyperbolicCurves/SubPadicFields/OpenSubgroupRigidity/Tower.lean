import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
theorem adjoin_algebraicClosure_eq {t : Set Ω} (ht : adjoin K t = L) : adjoin (algebraicClosure K Ω) t = GeometricFunctionField L := by
  refine le_antisymm (adjoin.mono _ _ _ (ht ▸ subset_adjoin K _)) ?_
  have : L ≤ (adjoin (algebraicClosure K Ω) t).restrictScalars K := by
    rw [← ht, adjoin_le_iff]; exact subset_adjoin (algebraicClosure K Ω) _
  exact adjoin_le_iff.2 this
theorem isAlgebraic_algebraicClosure_iff_base (x : Ω) : IsAlgebraic (algebraicClosure K Ω) x ↔ IsAlgebraic K x := ⟨(·.restrictScalars K), (·.tower_top _)⟩
variable [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)} {p : ℕ} [Fact p.Prime]
omit [CharZero K] [IsAlgClosed Ω] in
theorem isAlgebraic_constant_extension : Algebra.IsAlgebraic (GeometricFunctionField L) Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := L) _ fun a => subset_adjoin _ _ a.2
theorem exists_curve_over_closed_constants (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) : ∃ (D : _) (ρ : ProPGrothendieck.Ge (GeometricFunctionField L) →* ProPGrothendieck.Ge L), Cv (GeometricFunctionField L) D ∧ Continuous ρ ∧ Function.Surjective ρ ∧
    (∀ t x, (ρ t).1 x = t.1 x) ∧ ∀ t, t ∈ MaxProPUnramifiedKernel (GeometricFunctionField L) D p ↔ ρ t ∈ NuS L C {p} := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have hb := isAlgebraic_constant_extension (L := L)
  obtain ⟨t, ht⟩ := f
  obtain ⟨x, hxL, hx, hxa⟩ := exists_transcendental_over_algebraicClosure L d
  obtain ⟨n, hn⟩ := exists_genus_of_adjoin_finset x hx t _ (adjoin_algebraicClosure_eq ht) (subset_adjoin _ _ hxL)
  have hS : {V : Place (algebraicClosure K Ω) (GeometricFunctionField L) | V.1.comap (geometricFunctionFieldInclusion L) ∈ C}.Finite := by
    let _ : Algebra L (GeometricFunctionField L) := (geometricFunctionFieldInclusion L).toAlgebra
    have : IsScalarTower L (GeometricFunctionField L) Ω := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic L (GeometricFunctionField L) := .tower_bot_of_injective (A := Ω) (algebraMap (GeometricFunctionField L) Ω).injective
    exact finite_places_comap_mem hn C c
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (L := L) (C := C) (M := GeometricFunctionField L) isAlgebraic_algebraicClosure_iff_base (geometricFunctionFieldInclusion L) fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s (geometricGroup_apply_eq_of_mem_constantExtension L s)
  have e : klJ (GeometricFunctionField L) {W | W.comap (geometricFunctionFieldInclusion L) ∈ C} = klJ (GeometricFunctionField L) (Subtype.val '' {V : Place (algebraicClosure K Ω) (GeometricFunctionField L) | V.1.comap (geometricFunctionFieldInclusion L) ∈ C}) :=
    Set.ext fun s => exists_congr fun V => and_congr_right fun hV => and_congr_left' (not_congr ⟨fun h => by
      obtain ⟨W, hW⟩ := (exists_place_comap_eq_iff (k := algebraicClosure K Ω) (M := GeometricFunctionField L) V).2 ⟨fun c => hV.2 _ (isAlgebraic_algebraMap c), hV.1⟩
      exact ⟨W, show W.1.comap (geometricFunctionFieldInclusion L) ∈ C from hW ▸ h, hW.symm⟩, fun ⟨W, h, hW⟩ => hW ▸ h⟩)
  rw [e] at r3
  have := compactSpace_Ge L
  have := compactSpace_Ge (GeometricFunctionField L)
  refine ⟨_, ρ, ⟨⟨t, adjoin_algebraicClosure_eq ht⟩, by rw [← d, klT, klT, ← trdeg_add_eq K (algebraicClosure K Ω), trdeg_eq_zero (R := K), zero_add],
    eq_bot_of_isAlgClosed_of_isAlgebraic _, hb, hS.image Subtype.val⟩, r1, r5, r0, fun s => ?_⟩
  rw [klP, klE]
  exact ⟨klA ρ r1 r3.ge, klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl⟩
omit [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] in
theorem nuS_normal₂ (P : Set ℕ) : (NuS L C P).Normal := ⟨fun _ u g => Subgroup.mem_sInf.2 fun U v => v.1.1 _ (Subgroup.mem_sInf.1 u U v) g⟩
theorem fixes_tower_of_trivial_on_open_subgroup (ub : UB') (p2 : p ≠ 2) (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite)
    (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) {S : Set Ω} (fS : S.Finite) (θ : Ω ≃+* Ω) (hθ : ∀ x, IsAlgebraic K x → θ x = x)
    (H : ∀ u : ProPGrothendieck.Ge L, (∀ x ∈ S, u.1 x = x) → ∃ v : ProPGrothendieck.Ge L, (∀ x, u.1 (θ x) = θ (v.1 x)) ∧ v * u⁻¹ ∈ NuS L C {p}) (z : Ω) (hz : ∀ u ∈ NuS L C {p}, u.1 z = z) : θ z = z := by
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨D, ρ, cv, r1, r2, r0, r3⟩ := exists_curve_over_closed_constants (p := p) f d c
  obtain ⟨G, _, _, _, _, j, j1, j2, j3⟩ := mvQ (nuS_normal₂ (C := C) {p}) (by rw [NuS, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  let M := L ⊔ adjoin K S
  have := hs_alg (le_sup_left : L ≤ M)
  have := isAlgebraic_constant_extension (L := M)
  obtain ⟨t, ht⟩ : M.FG := fg_sup f (fg_adjoin_of_finite fS)
  obtain ⟨σ, -, -, s0, -⟩ := klR (L := L) (C := C) (M := GeometricFunctionField M) isAlgebraic_algebraicClosure_iff_base ((geometricFunctionFieldInclusion M).comp (inclusion (le_sup_left : L ≤ M) : L →+* M)) fun _ => rfl
  have k : (j.comp ρ).ker = MaxProPUnramifiedKernel (GeometricFunctionField L) D p := SetLike.ext fun s => by rw [r3, ← j3]; rfl
  refine ub p (algebraicClosure K Ω) Ω G (GeometricFunctionField L) D (j.comp ρ) p2 (ι.map fun i => i.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom)
    ⟨cv, j1.comp r1, j2.comp r2, k⟩ (let ⟨x, y, h⟩ := na; ⟨j x, j y, fun e => h (by simp [← j3, e])⟩) (GeometricFunctionField M) (j ∘ σ)
    (.ofRingEquiv (f := θ) fun a => hθ _ (mem_algebraicClosure_iff.1 a.2)) 1 ⟨t, adjoin_algebraicClosure_eq ht⟩ (fun u => ?_) (fun u => ?_) z fun u hu => (r0 u z).symm.trans (hz _ ((r3 u).1 (k ▸ hu)))
  · obtain ⟨v, h1, h2⟩ := H (σ u) fun x hx => (s0 u x).trans (u.1.commutes ⟨x, subset_adjoin _ _ ((le_sup_right : _ ≤ M) (subset_adjoin _ _ hx))⟩)
    obtain ⟨v, rfl⟩ := r2 v
    refine ⟨v, fun x => (s0 u _).symm.trans ((h1 x).trans (congrArg θ (r0 v x))), ?_⟩
    rwa [← j3, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at h2
  · obtain ⟨v, e⟩ := r2 (σ u)
    exact ⟨v, fun x => (s0 u _).symm.trans (e ▸ r0 v x), congrArg j e⟩
end
end ProPGrothendieck.HyperbolicCurves
