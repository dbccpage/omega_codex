import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.GaussPlace

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
def InducesOnResidueField {Ω R : Type} [Field Ω] [Field R] {W : ValuationSubring Ω} (r : W →+* R) (s : Ω → Ω) (t : R → R) : Prop := (∀ y, s y ∈ W ↔ y ∈ W) ∧ ∀ w w' : W, w'.1 = s w → r w' = t (r w)
section
variable {F F0 Ω R : Type} [Field F] [Field F0] [Field Ω] [Field R] [Algebra F Ω] [Algebra F0 R] {W : ValuationSubring Ω} {r : W →+* R} {s s' : Ω ≃ₐ[F] Ω} {t t' : R ≃ₐ[F0] R}
theorem InducesOnResidueField.mul (a : InducesOnResidueField r s t) (b : InducesOnResidueField r s' t') : InducesOnResidueField r (s * s' :) (t * t' :) := ⟨fun y => (a.1 _).trans (b.1 y), fun w w' e =>
  (a.2 ⟨_, (b.1 w).2 w.2⟩ w' e).trans (congrArg t (b.2 w _ rfl))⟩
theorem InducesOnResidueField.inv (a : InducesOnResidueField r s t) : InducesOnResidueField r (s⁻¹ :) (t⁻¹ :) := ⟨fun y => (a.1 _).symm.trans (by simp), fun w w' e => t.eq_symm_apply.2 (a.2 w' w (s.eq_symm_apply.1 e).symm).symm⟩
theorem InducesOnResidueField.uniq (h : Function.Surjective r) (a : InducesOnResidueField r s t) (b : InducesOnResidueField r s t') : t = t' := AlgEquiv.ext (h.forall.2 fun w => (a.2 w ⟨_, (a.1 w).2 w.2⟩ rfl).symm.trans (b.2 w _ rfl))
theorem sz_q [IsGalois F Ω] [Algebra.IsAlgebraic F0 R] (hr : Function.Surjective r) (h : ∀ y, (∃ a, algebraMap F0 R a = y) ↔ ∃ z : W, (∃ a, algebraMap F Ω a = z) ∧ r z = y) :
    ∃ (D : Subgroup (Ω ≃ₐ[F] Ω)) (q : D →* (R ≃ₐ[F0] R)), CompactSpace D ∧ Continuous q ∧ Function.Surjective q ∧ ∀ s, InducesOnResidueField r s.1 (q s) := by
  let D : Subgroup (Ω ≃ₐ[F] Ω) := ⟨⟨⟨{s | ∀ y, s y ∈ W ↔ y ∈ W}, fun h h' y => (h _).trans (h' y)⟩, fun _ => .rfl⟩, fun {s} h y => (h _).symm.trans (by simp)⟩
  choose q e using fun s : D => show ∃ t : R ≃ₐ[F0] R, InducesOnResidueField r s.1 t from (HigherDimensionalSources.exists_residue_algEquiv_of_stabilizes hr (fun a => (h _).1 ⟨a, rfl⟩) s.1 s.2).imp fun _ o => ⟨s.2, o⟩
  refine ⟨D, .mk' q fun s t => (e _).uniq hr ((e s).mul (e t)), isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_), HigherDimensionalSources.continuous_decomposition_to_residue hr D _ fun s => (e s).2, fun σ => ?_, e⟩
  · change IsClosed {s : Ω ≃ₐ[F] Ω | ∀ z, s z ∈ W ↔ z ∈ W}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun z => (HigherDimensionalSources.isClopen_apply_mem z {w | w ∈ W ↔ z ∈ W}).isClosed
  obtain ⟨g, o, H⟩ := (HigherDimensionalSources.residue_automorphism_lifts_decomposition hr h).2 σ
  exact ⟨⟨g, o⟩, AlgEquiv.ext fun y => let ⟨z, z', c, a, b⟩ := H y; c ▸ ((e ⟨g, o⟩).2 z z' a).symm.trans (c ▸ b)⟩
end
theorem sz_g {k κ Ω : Type} [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ] {M : IntermediateField k Ω}
    [Algebra.IsAlgebraic M Ω] {z : M} (e : k⟮z.1⟯ = M) (n : Transcendental k z) : Transcendental κ z.1 ∧ Algebra.IsAlgebraic κ⟮z.1⟯ Ω ∧
      ∃ a : (Ω ≃ₐ[κ⟮z.1⟯] Ω) →* Ge M, Continuous a ∧ Function.Surjective a ∧ ∀ s y, (a s).1 y = s y := by
  have le : M ≤ κ⟮z.1⟯.restrictScalars k := e.ge.trans (adjoin_simple_le_iff.2 (mem_adjoin_simple_self κ z.1))
  have : Algebra.IsAlgebraic κ⟮z.1⟯ Ω := (hs_alg le :)
  let a : (Ω ≃ₐ[κ⟮z.1⟯] Ω) →* Ω ≃ₐ[M] Ω := .mk' (fun g => .ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes ⟨x, le x.2⟩) fun _ _ => rfl
  refine ⟨fun o => n (isAlgebraic_iff.2 (o.restrictScalars k)), this, a.codRestrict _ fun g => (hs_mem _).2 fun y o => ?_, (continuous_galois_monoidHom_of_apply_eq a fun _ _ => rfl).subtype_mk _, fun s =>
    ⟨.ofRingEquiv (f := s.1.toRingEquiv) fun y => ringEquiv_fixes_adjoin_of_fixes_generators s.1.toRingEquiv {z.1} (fun c => (hs_mem _).1 s.2 _ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap) (by rintro _ rfl; exact s.1.commutes z) y y.2, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one κ y (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible (o.tower_top κ).isIntegral))
  exact g.commutes (algebraMap κ _ c)
theorem sz_a {K Ω Ω' R Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {F : IntermediateField K Ω} {D} (cv : Cv F D) {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V)
    [Field Ω'] [Algebra F Ω'] [IsAlgClosed Ω'] {M : IntermediateField F Ω'} [Algebra.IsAlgebraic M Ω'] {z : M} (e : F⟮z.1⟯ = M) (n : Transcendental F z) (θ : Ω →ₐ[F] Ω')
    [Field R] [Algebra K R] [IsAlgClosed R] {N : IntermediateField K R} [Algebra.IsAlgebraic N R] {u : N} (e0 : K⟮u.1⟯ = N) (n0 : Transcendental K u) (η : algebraicClosure K Ω →ₐ[K] R)
    [Group Q] [TopologicalSpace Q] {h : Ge M →* Q} (hc : Continuous h) : ∃ (W : ValuationSubring Ω') (r : W →+* R) (g : Ge N →* Q), Continuous g ∧ Function.Surjective r ∧ (∃ m, r ⟨z, m⟩ = u) ∧
      (∀ y (c : algebraicClosure K Ω), V.valuation (y - c) < 1 → ∃ m, r ⟨θ y, m⟩ = η c) ∧ (∀ t : Ge N, ∃ s : Ge M, InducesOnResidueField r s.1 t.1) ∧ (∀ (s : Ge M) (t : Ge N), InducesOnResidueField r s.1 t.1 → g t = h s) ∧
      ∀ (s : Ω ≃ₐ[F] Ω) σ (s0 : Ω' ≃ₐ[M] Ω'), StabilizesPlaceInducing V s σ → (∀ y, θ (s y) = s0 (θ y)) → ∃ (s1 : Ω' ≃ₐ[M] Ω') (t : R ≃ₐ[N] R), (∀ y, θ (s y) = s1 (θ y)) ∧ (∀ c, η (σ c) = t (η c)) ∧ InducesOnResidueField r s1 t := by
  have := cv.2.2.2.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  let := θ.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := F) (S := Ω) (A := Ω') fun c => (θ.commutes c).symm
  let := η.toRingHom.toAlgebra
  have : IsScalarTower K (algebraicClosure K Ω) R := .of_algebraMap_eq fun c => (η.commutes c).symm
  obtain ⟨n, _, a, a1, a2, a3⟩ := sz_g (κ := Ω) e n
  obtain ⟨n0, _, b, b1, b2, b3⟩ := sz_g (κ := algebraicClosure K Ω) e0 n0
  have jv : ∀ c, algebraMap (algebraicClosure K Ω) Ω c ∈ V := fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2)
  have js := (rationalPointDecomposition_holds K Ω F D V cv).1 v
  obtain ⟨W, r, w, rs, rc, m, rz⟩ := sz_res _ jv js n n0
  have := hs_gal Ω⟮z.1⟯
  obtain ⟨G, q, _, q1, q2, q3⟩ := sz_q (F := Ω⟮z.1⟯) (F0 := (algebraicClosure K Ω)⟮u.1⟯) rs fun y => by simpa [rz] using w.rs _ jv js rs rc m y
  have on : ∀ {s s' : Ge M} {t : R ≃ₐ[N] R}, InducesOnResidueField r s.1 t → InducesOnResidueField r s'.1 t → s = s' := fun {s s' t} o o' => inv_mul_eq_one.1 (Subtype.ext (w.one (fun l l0 => by
    simpa using ((W.valuation_le_one_iff _).2 (natCast_mem W l)).eq_of_not_lt fun o => l0 (Nat.cast_eq_zero.1 (HigherDimensionalSources.eq_zero_of_valuation_algebraMap_lt_one₂ jv (c := l) (by rw [map_natCast]; exact (w.c l).1.1 (by rwa [map_natCast])))))
    (fun c => (hs_mem _).1 (s⁻¹ * s').2 _ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap) fun y p => by
      have i := o.inv.mul o'
      exact (HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ rs (⟨_, (i.1 y).2 p⟩ - ⟨y, p⟩)).1 (by rw [map_sub, i.2 ⟨y, p⟩ _ rfl]; simp)))
  have rl : ∀ s : G, InducesOnResidueField r (a s).1 (b (q s)).1 := fun s => by rw [funext (a3 s), funext (b3 (q s))]; exact q3 s
  obtain ⟨g, g1, g2⟩ := hs_via (.id _) (b.comp q) (h.comp (a.comp G.subtype)) continuous_id (b1.comp q1) (hc.comp (a1.comp continuous_subtype_val)) (b2.comp q2) fun s o =>
    (congrArg h (on (rl s) (s' := 1) (by rw [show b (q s) = 1 from o]; exact ⟨fun _ => .rfl, fun _ _ o => congrArg r (Subtype.ext o)⟩))).trans (map_one h)
  refine ⟨W, r, g, g1, rs, ⟨m, rz⟩, fun y c o => ?_, (b2.comp q2).forall.2 fun s => ⟨_, rl s⟩, fun s => (b2.comp q2).forall.2 fun t o => (g2 _ t rfl).trans (congrArg h (on (rl t) o)), fun s σ s0 d o => ?_⟩
  · have p : θ y ∈ W := (w.c y).2.2 (by simpa using add_mem ((V.valuation_le_one_iff _).1 o.le) (jv c))
    exact ⟨p, (sub_eq_zero.1 ((map_sub r ..).symm.trans ((HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ rs (⟨_, p⟩ - ⟨_, (w.c _).2.2 (jv c)⟩)).2 (map_sub (algebraMap Ω Ω') y c ▸ (w.c _).1.2 o :)))).trans (rc ..)⟩
  obtain ⟨l, i⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ _ _ ((w.mv s0.toRingEquiv s.toRingEquiv (fun c => (o c).symm) (s0.commutes z) d.1).eq w).symm
  have i1 : ∀ y, (s0 * (a l).1) y ∈ W ↔ y ∈ W := fun y => by rw [AlgEquiv.mul_apply, a3]; exact i y
  have i2 : ∀ y, θ (s y) = (s0 * (a l).1) (θ y) := fun y => by rw [AlgEquiv.mul_apply, a3, o]; exact congrArg s0 (l.commutes (algebraMap Ω _ y)).symm
  obtain ⟨t, i3⟩ := HigherDimensionalSources.exists_residue_algEquiv_of_stabilizes (F0 := N) rs (fun y => let ⟨y, p, p'⟩ := (adjoin_simple_le_iff (K := (szR r rs M.toSubfield).toIntermediateField fun c => ⟨⟨_, (w.c _).2.2 (jv (algebraMap K _ c))⟩,
    (congrArg (· ∈ M) (θ.commutes (algebraMap K F c))).mpr (M.algebraMap_mem _), (rc ..).trans (η.commutes c)⟩)).2 ⟨_, z.2, rz⟩ (e0.ge y.2); ⟨y, ⟨⟨_, p⟩, rfl⟩, p'⟩) _ i1
  exact ⟨_, t, i2, fun c => (rc (σ c) ((w.c _).2.2 (jv _))).symm.trans ((i3 ⟨_, (w.c _).2.2 (jv c)⟩ _ ((congrArg θ (d.2 c)).trans (i2 c))).trans (congrArg t (rc ..))), i1, i3⟩
end ProPGrothendieck.MarkedLine
