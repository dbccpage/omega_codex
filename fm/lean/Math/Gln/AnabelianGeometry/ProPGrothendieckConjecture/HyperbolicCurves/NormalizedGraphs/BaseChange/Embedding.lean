import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.ConditionalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.FixedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.Lift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.CofinalSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts
section
variable {K Ω F : Type} [Field K] [Field Ω] [Algebra K Ω] [Field F]
theorem ringHom_eq_on_adjoin {f g : Ω →+* F} {S : Set Ω} (a : ∀ c, f (algebraMap K Ω c) = g (algebraMap K Ω c)) (b : ∀ z ∈ S, f z = g z) : ∀ z ∈ adjoin K S, f z = g z :=
  fun _ m => (adjoin_le_iff.2 b : _ ≤ (f.eqLocusField g).toIntermediateField a) m
theorem map_mem_adjoin_of_fix_generators {f : Ω →+* Ω} {S : Set Ω} (a : ∀ c, ∃ d, f (algebraMap K Ω c) = algebraMap K Ω d) (b : ∀ z ∈ S, f z = z) : ∀ z ∈ adjoin K S, f z ∈ adjoin K S :=
  fun _ m => (adjoin_le_iff.2 fun z h => show f z ∈ adjoin K S from (b z h).symm ▸ subset_adjoin _ _ h :
    _ ≤ ((adjoin K S).toSubfield.comap f).toIntermediateField fun c => (a c).elim fun d e => show f _ ∈ adjoin K S from e ▸ IntermediateField.algebraMap_mem _ d) m
theorem exists_algEquiv_of_embeddings_agree [IsAlgClosed Ω] {x : Ω} (h : Algebra.IsAlgebraic K⟮x⟯ Ω) (f g : Ω →+* F) (a : ∀ c, g (algebraMap K Ω c) = f (algebraMap K Ω c)) (b : g x = f x) :
    ∃ s : Ω ≃ₐ[K⟮x⟯] Ω, ∀ z, f (s z) = g z :=
  have : IsAlgClosure K⟮x⟯ Ω := ⟨inferInstance, h⟩
  FinitelyGeneratedFields.exists_algEquiv_comp_eq_of_eq_on_base f g fun z => ringHom_eq_on_adjoin (S := {x}) a (by simpa using b) z.1 z.2
variable [IsAlgClosed K]
theorem exists_conj_of_mapsTo_intermediateField {M : IntermediateField K Ω} (s : Ω ≃+* Ω) (h : ∀ z ∈ M, s z ∈ M) (u : ProPGrothendieck.Ge M) : ∃ v : ProPGrothendieck.Ge M, ∀ z, u.1 (s z) = s (v.1 z) :=
  ⟨⟨.ofRingEquiv (f := (s.trans u.1.toRingEquiv).trans s.symm) fun y => s.symm_apply_eq.2 (u.1.commutes ⟨_, h _ y.2⟩), AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M _⟩, fun _ => (s.apply_symm_apply _).symm⟩
variable [IsAlgClosed Ω]
theorem exists_ringEquiv_extending_apply_eq (d : Algebra.trdeg K Ω = 1) (σ : K ≃+* K) {x y : Ω} (hx : Transcendental K x) (hy : Transcendental K y) :
    ∃ s : Ω ≃+* Ω, (∀ c, s (algebraMap K Ω c) = algebraMap K Ω (σ c)) ∧ s x = y := by
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d x hx
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d y hy
  obtain ⟨f, a, b⟩ := FinitelyGeneratedFields.exists_ringHom_extension_transcendental_eq x hx ((algebraMap K Ω).comp σ) y fun c e => hy (e ▸ isAlgebraic_algebraMap _)
  obtain ⟨g, a', b'⟩ := FinitelyGeneratedFields.exists_ringHom_extension_transcendental_eq y hy ((algebraMap K Ω).comp σ.symm) x fun c e => hx (e ▸ isAlgebraic_algebraMap _)
  let t : Ω →ₐ[K⟮y⟯] Ω := ⟨f.comp g, fun z => ringHom_eq_on_adjoin (g := .id Ω) (fun c => by simp [a, a']) (by simp [b, b']) z.1 z.2⟩
  exact ⟨.ofBijective f ⟨f.injective, Function.Surjective.of_comp (g := g) (Algebra.IsAlgebraic.algHom_bijective t).2⟩, a, b⟩
variable {K' : Type} [Field K'] [CharZero K'] [IsAlgClosed K'] [Algebra K' F] [IsAlgClosed F] {ι : K →+* K'} {J : Ω →+* F}
omit [IsAlgClosed Ω] in
theorem mem_range_of_fixed_by_automorphisms (hJ : ∀ c, J (algebraMap K Ω c) = algebraMap K' F (ι c)) (d : Algebra.trdeg K Ω = 1) (d' : Algebra.trdeg K' F = 1) {x : Ω} (hx : Transcendental K' (J x)) {y : F}
    (h : ∀ (σ : K' ≃+* K') (τ : F ≃+* F), (∀ c, τ (algebraMap K' F c) = algebraMap K' F (σ c)) → (∀ z, τ (J z) = J z) → τ y = y) : y ∈ Set.range J := by
  have : CharZero K := ι.charZero
  obtain ⟨j, c, e⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι J hJ _ rfl x (AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d x fun o => hx (o.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm))) hx
  generalize hE : adjoin K' (Set.range J) = E at j c e
  have al := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d' _ hx
  have : Algebra.IsAlgebraic E F := ⟨fun z => (al.isAlgebraic z).tower_top_of_subalgebra_le (A := K'⟮J x⟯.toSubalgebra) (B := E.toSubalgebra)
    (adjoin_simple_le_iff.2 (e x ▸ (j x).2))⟩
  have := isGalois_of_isAlgClosed_of_charZero E
  have : IsAlgClosure E F := ⟨inferInstance, inferInstance⟩
  obtain ⟨w, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) y).2 fun u =>
    h (.refl _) u.toRingEquiv (fun c => u.commutes (algebraMap K' E c)) fun z => e z ▸ u.commutes (j z)
  obtain ⟨z, rfl⟩ := constantExtension_fixed_elements K K' ι Ω E j c w fun σ τ a b => (algebraMap E F).injective (by
    have q := IsAlgClosure.equivOfEquiv_algebraMap F F τ
    rw [← q]
    exact h σ _ (fun c => (q (algebraMap K' E c)).trans (congrArg _ (a c))) fun z => e z ▸ (q (j z)).trans (congrArg _ (b z)))
  exact ⟨z, (e z).symm⟩
end
theorem exists_embedding_near_one_descends {p : ℕ} [Fact p.Prime] {k K Ω : Type} [Field k] [Field K] [IsAlgClosed K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra k Ω]
    [IsScalarTower k K Ω] (sp : ProPGrothendieck.IsSubPadic p k) (i : K →+* Qb p) (d : Algebra.trdeg K Ω = 1) {x : Ω} (hx : Transcendental K x) {Z : Set Ω} (hZ : Z.Countable) :
    ∃ (X : ClosedCurveField p) (ι : K →+* Qb p) (J : Ω →+* X.Ω), (∀ c, J (algebraMap K Ω c) = algebraMap _ _ (ι c)) ∧ Transcendental (Qb p) (J x) ∧
      HoldsNearIdentity₃ X fun s' => ∃ s : Ω ≃ₐ[k] Ω, ∀ z ∈ Z, J (s z) = s' (J z) := by
  classical
  have : CharZero K := i.charZero
  have ax := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d x hx
  choose A hA hA' using fun z => exists_countable_isAlgebraic_adjoin_subfield x z (ax.isAlgebraic z)
  obtain ⟨k0, K0, _, _, h1, h2, h3, h4⟩ := countableConstantsDescent_holds p K k (⋃ z ∈ Z, A z) (hZ.biUnion fun z _ => hA z)
  obtain ⟨c0, h4⟩ := h4 ∅
  obtain ⟨ι0, f0⟩ := (emb p K0 k0 (let ⟨F, a, b, c, ⟨j⟩⟩ := sp; ⟨F, a, b, c, ⟨j.comp k0.subtype⟩⟩)).2 h2
  obtain ⟨ι, hι⟩ : ∃ ι : K →+* Qb p, ∀ c : K0, ι c = ι0 c := by
    let _ := ι0.toAlgebra
    exact emb_card K0 K (Qb p) ((Algebra.IsAlgebraic.cardinalMk_le_max k0 K0).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
      (Cardinal.aleph0_lt_continuum.trans_le ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (Qb p)).injective)))
      (Cardinal.mk_le_of_injective i.injective)
  obtain ⟨X, w, hw⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (MarkedLine.rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  obtain ⟨J, hJ, rfl⟩ := FinitelyGeneratedFields.exists_ringHom_extension_transcendental_eq x hx (X.c.comp ι) w fun c e => hw (e ▸ isAlgebraic_algebraMap _)
  obtain ⟨T, hT⟩ := intermediateField_fg_of_finiteDimensional (adjoin ℚ_[p] (Set.range fun c : k0 => ι0 (algebraMap k0 K0 c)))
  refine ⟨X, ι, J, hJ, hw, insert (J x) (X.c '' (T ∪ ι0 '' c0)), ((T.finite_toSet.union (c0.finite_toSet.image _)).image _).insert _, fun s' hs => ?_⟩
  have fx : ∀ a ∈ (T ∪ ι0 '' c0 : Set (Qb p)), X.res s' a = a := fun a m => X.c.injective ((c_res_eq_apply_c s' a).trans (mem_Fx_iff_forall_apply_eq.1 hs _ (.inr ⟨a, m, rfl⟩)))
  have : IsAlgClosure k0 K0 := ⟨inferInstance, h1⟩
  obtain ⟨σ0, e0⟩ := FinitelyGeneratedFields.exists_algEquiv_comp_eq_of_eq_on_base (E := k0) ι0 ((X.res s' : Qb p →+* Qb p).comp ι0) fun a =>
    ringEquiv_fixes_adjoin_of_fixes_generators (X.res s').toRingEquiv T (X.res s').commutes (fun a m => fx a (.inl m)) _ (hT.ge (subset_adjoin _ _ ⟨a, rfl⟩))
  obtain ⟨σ, -, e1⟩ := h4 σ0 fun a m => ι0.injective ((e0 a).trans (fx _ (.inr ⟨a, m, rfl⟩)))
  obtain ⟨s, s1, s2⟩ := exists_ringEquiv_extending_apply_eq d σ.toRingEquiv hx hx
  let E := (algebraicClosure K0⟮x⟯ Ω).restrictScalars K0
  have hE : ∀ z, z ∈ E ↔ IsAlgebraic K0⟮x⟯ z := fun z => mem_algebraicClosure_iff
  have : IsAlgClosed E := (algebraicClosure.isAlgClosure K0⟮x⟯ Ω).isAlgClosed
  let x0 : E := ⟨x, (hE x).2 (isAlgebraic_algebraMap (⟨x, mem_adjoin_simple_self K0 x⟩ : K0⟮x⟯))⟩
  have a0 : Algebra.IsAlgebraic K0⟮x0⟯ E := ⟨fun z => isAlgebraic_adjoin_of_algHom E.val x0 z ((hE z.1).1 z.2)⟩
  let j : E →+* Ω := algebraMap E Ω
  obtain ⟨u0, e2⟩ := exists_algEquiv_of_embeddings_agree a0 ((J.comp s).comp j) (((s' : X.Ω →+* X.Ω).comp J).comp j) (fun c => by
    change s' (J (algebraMap K Ω c)) = J (s (algebraMap K Ω c))
    rw [s1, hJ, hJ]
    change s' (X.c (ι c)) = X.c (ι (σ c))
    rw [e1, hι, hι, e0, ← c_res_eq_apply_c]; rfl) ((mem_Fx_iff_forall_apply_eq.1 hs _ (.inl rfl)).trans (congrArg J s2.symm))
  have : Algebra.IsAlgebraic (adjoin K (j '' K0⟮x0⟯)) Ω := ⟨fun z => (ax.isAlgebraic z).tower_top_of_subalgebra_le (A := K⟮x⟯.toSubalgebra) (B := (adjoin K (j '' K0⟮x0⟯)).toSubalgebra)
    (adjoin_simple_le_iff.2 (subset_adjoin _ (j '' K0⟮x0⟯) ⟨x0, mem_adjoin_simple_self _ _, rfl⟩))⟩
  obtain ⟨u, e3⟩ := AbsoluteGenusZero.exists_algEquiv_extending K0.subtype j (fun _ => rfl) K0⟮x0⟯ _ rfl x0 a0 hx u0
  refine ⟨.ofRingEquiv (f := u.toRingEquiv.trans s) fun c => ?_, fun z m => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k K Ω]
    exact (congrArg s (u.commutes (algebraMap K _ _))).trans ((s1 _).trans (congrArg _ (σ.commutes c)))
  · let z0 : E := ⟨z, (hE z).2 (hA' z K0 ((Set.subset_biUnion_of_mem (u := A) m).trans h3))⟩
    exact (congrArg (fun y => J (s y)) (e3 z0)).symm.trans (e2 z0)
end ProPGrothendieck.HyperbolicCurves
