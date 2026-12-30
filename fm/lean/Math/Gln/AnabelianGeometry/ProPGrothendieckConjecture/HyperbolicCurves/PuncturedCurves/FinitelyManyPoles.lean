import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField AbsoluteGrothendieck.ResiduesAndForms.C.Res
theorem u0_J {k Ω Ω' : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω'] {x : Ω} (hx : Transcendental k x) [Algebra.IsAlgebraic k⟮x⟯ Ω]
    {T : Ω'} (hT : Transcendental k T) : ∃ J : Ω →ₐ[k] Ω', J x = T := by
  let j : k⟮x⟯ →ₐ[k] Ω' := k⟮T⟯.val.comp ((RatFunc.algEquivOfTranscendental x hx).symm.trans (RatFunc.algEquivOfTranscendental T hT)).toAlgHom
  let _ : Algebra k⟮x⟯ Ω' := j.toRingHom.toAlgebra
  have : IsScalarTower k k⟮x⟯ Ω' := .of_algebraMap_eq fun c => (j.commutes c).symm
  let J : Ω →ₐ[k⟮x⟯] Ω' := IsAlgClosed.lift
  refine ⟨J.restrictScalars k, (J.commutes (AdjoinSimple.gen k x)).trans ?_⟩
  change j _ = _
  simp [j]
theorem u0_fin {k Ω M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [Field M] [Algebra M Ω] {T : Ω} (hT : Transcendental k T) [Algebra.IsAlgebraic k⟮T⟯ Ω] (s : Finset Ω)
    (m : T ∈ adjoin k (s : Set Ω)) (le : ∀ z, algebraMap M Ω z ∈ adjoin k (s : Set Ω)) (g : M) :
    {W : ValuationSubring M | g ∉ W ∧ ∃ V : ValuationSubring Ω, (∀ c, algebraMap k Ω c ∈ V) ∧ V.comap (algebraMap M Ω) = W}.Finite := by
  obtain ⟨n, _, _, _, -⟩ := exists_genus_of_adjoin_finset T hT s _ rfl m
  let e : M →+* adjoin k (s : Set Ω) := (algebraMap M Ω).codRestrict _ le
  refine ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_finite (k := k) (e g)).image fun P => P.1.comap e).subset ?_
  rintro _ ⟨a, V, b, rfl⟩
  refine ⟨⟨V.comap (algebraMap _ Ω), b, fun o => a (show e g ∈ V.comap (algebraMap _ Ω) from o ▸ trivial)⟩, fun o => a ?_, rfl⟩
  exact (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord _ _).2 (le_of_eq o.symm)
theorem u0_main {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (C : Set (ValuationSubring L))
    (fg : L.FG) (hd : Algebra.trdeg K L = 1) (fC : C.Finite) {Ω' : Type} [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] (d : Algebra.trdeg Ω Ω' = 1) :
    ∃ J : Ω →+* Ω', ∀ F : IntermediateField K Ω, L ≤ F → ∃ M D, IsGenericPuncture L C F J M D := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨x, xL, hx, _⟩ := exists_transcendental_over_algebraicClosure L hd
  obtain ⟨T, hT⟩ := (trdeg_ne_zero_iff.1 (d ▸ one_ne_zero : Algebra.trdeg Ω Ω' ≠ 0)).transcendental
  obtain ⟨J, rfl⟩ := u0_J hx (T := T) (hT.restrictScalars (algebraMap (algebraicClosure K Ω) Ω).injective)
  have jc : ∀ z, IsAlgebraic K z → J z = algebraMap Ω Ω' z := fun z a => J.commutes ⟨z, mem_algebraicClosure_iff.2 a⟩
  obtain ⟨t, ht⟩ := fg
  have jN : ∀ z ∈ L, J z ∈ adjoin Ω ((t.image J : Finset Ω') : Set Ω') := fun z m => by
    rw [← ht] at m
    induction m using adjoin_induction with
    | mem y m => exact subset_adjoin _ _ (Finset.mem_image_of_mem J m)
    | algebraMap c => rw [jc _ (isAlgebraic_algebraMap c)]; exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | inv _ _ a => rw [map_inv₀]; exact inv_mem a
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d Ω⟮J x⟯ (mem_adjoin_simple_self _ _) hT).2
  refine ⟨J, fun F le => ?_⟩
  have : Algebra.IsAlgebraic F Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := L) F fun a => le a.2
  let M := adjoin F ((J : Ω →+* Ω') '' L)
  have jM : ∀ z ∈ L, J z ∈ M := fun z m => subset_adjoin _ _ ⟨z, m, rfl⟩
  have dM : ∀ z ∈ L, J z - algebraMap Ω Ω' z ∈ M := fun z m => sub_mem (jM z m) (M.algebraMap_mem ⟨z, le m⟩)
  obtain ⟨a1, a2⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (F := F) (by rw [← trdeg_add_eq F Ω (A := Ω'), d, trdeg_eq_zero, zero_add]) M (jM x xL) (hT.restrictScalars (algebraMap F Ω).injective)
  have mN : M ≤ (adjoin Ω ((t.image J : Finset Ω') : Set Ω')).restrictScalars F := adjoin_le_iff.2 (by rintro _ ⟨z, m, rfl⟩; exact jN z m)
  have fin := u0_fin (M := M) hT _ (jN x xL) fun z => mN z.2
  let j : L →+* M := ((J : Ω →+* Ω').comp (algebraMap L Ω)).codRestrict M fun z => jM z z.2
  let R : ValuationSubring M → Prop := fun W => ∃ V : ValuationSubring Ω', (∀ c, algebraMap Ω Ω' c ∈ V) ∧ V.comap (algebraMap M Ω') = W
  refine ⟨M, {W | R W ∧ ((W.comap j ≠ ⊤ ∧ W.comap j ∈ C) ∨ ∀ f (m : f ∈ L), J f - algebraMap Ω Ω' f = 0 ∨ (⟨_, dM f m⟩ : M)⁻¹ ∉ W)}, le, jc, rfl, a1, a2, ?_, fun V v => ?_⟩
  · have : ∀ c : ValuationSubring L, ∃ f, c ≠ ⊤ → f ∉ c := fun c => by
      by_contra! o
      exact (o 0).1 (top_unique fun f _ => (o f).2)
    choose f hf using this
    refine ((fC.biUnion fun c _ => fin (j (f c))).union (fin (⟨_, dM x xL⟩ : M)⁻¹)).subset ?_
    rintro W ⟨r, ⟨a, b⟩ | a⟩
    · exact .inl (Set.mem_biUnion b ⟨hf _ a, r⟩)
    · exact .inr ⟨(a x xL).resolve_left fun e => hT (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap x), r⟩
  · refine (and_iff_right ⟨V, fun c => v.2 _ (Algebra.IsAlgebraic.isAlgebraic (R := F) c).algebraMap, rfl⟩).trans (or_congr (and_congr_left' (not_congr ⟨fun e => ?_, fun e => ?_⟩)) (forall₂_congr fun f m => ?_))
    · exact valuationSubring_eq_top_of_isAlgebraic (A := L) _ fun a => e.ge (ValuationSubring.mem_top a)
    · exact top_unique fun a _ => e.ge (ValuationSubring.mem_top a.1)
    · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]; rfl
theorem u0_of (_ : SubPadicGaloisFieldClass) (_ : TrivialCentraliserInfiniteImageUp) (_ : TrivialActionPreservesCusps) : U0 := by
  intro p _ P K Ω
  intros
  refine ⟨AlgebraicClosure (RatFunc Ω), _, inferInstance, inferInstance, u0_main _ _ ‹_› ‹_› ‹_› ?_⟩
  have : Algebra.IsAlgebraic (Polynomial Ω) (RatFunc Ω) := IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial Ω))
  rw [← trdeg_add_eq Ω (RatFunc Ω) (A := AlgebraicClosure (RatFunc Ω)), ← trdeg_add_eq Ω (Polynomial Ω) (A := RatFunc Ω), Polynomial.trdeg_of_isDomain,
    trdeg_eq_zero (R := RatFunc Ω), trdeg_eq_zero (R := Polynomial Ω), add_zero, add_zero]
end ProPGrothendieck.HyperbolicCurves
