import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField MulAction Polynomial
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
theorem exists_restrictScalars_eq_of_fixes {B : Set Ω} {φ : Ω ≃ₐ[k] Ω} (h : ∀ x ∈ B, φ x = x) : ∃ ψ : Ω ≃ₐ[adjoin k B] Ω, ψ.restrictScalars k = φ :=
  ⟨.ofRingEquiv (f := φ.toRingEquiv) fun y => (adjoin_le_iff (T := fixedField (Subgroup.zpowers φ))).2 (fun x m => (mem_fixedField_iff _ _).2
    fun _ n => (Subgroup.zpowers_le (H := stabilizer _ x)).2 (h x m) n) y.2 ⟨φ, Subgroup.mem_zpowers φ⟩, rfl⟩
theorem exists_transcendental_fixed_of_relIndex_ne_zero [IsAlgClosed k] (Γ : Subgroup (Ω ≃ₐ[k] Ω)) {x : Ω} (t : Transcendental k x) (h : (stabilizer _ x).relIndex Γ ≠ 0) : ∃ u, Transcendental k u ∧ ∀ φ ∈ Γ, φ u = u := by
  classical
  have f : (orbit Γ x).Finite := Set.finite_of_ncard_ne_zero (index_stabilizer Γ x ▸ h)
  by_contra! n
  let P : Polynomial Ω := ∏ y ∈ f.toFinset, (X - C y)
  obtain ⟨Q, hQ⟩ := (lifts_iff_coeff_lifts (f := algebraMap k Ω) P).2 fun i => by
    have : IsAlgebraic k (P.coeff i) := not_not.1 fun o => by
      obtain ⟨φ, m, e⟩ := n _ o
      refine e ((coeff_map φ.toRingEquiv.toRingHom i).symm.trans (congrArg (coeff · i) ?_))
      rw [Polynomial.map_prod]
      exact Finset.prod_equiv φ.toEquiv (fun y => by
        rw [f.mem_toFinset, f.mem_toFinset, ← Set.smul_mem_smul_set_iff (a := (⟨φ, m⟩ : Γ)), smul_orbit]; rfl) fun y _ => by simp
    exact minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this.isIntegral))
  have hQ : Q.map (algebraMap k Ω) = P := hQ
  refine t ⟨Q, fun o => (monic_prod_X_sub_C id f.toFinset).ne_zero (hQ.symm.trans (by rw [o, Polynomial.map_zero])), ?_⟩
  rw [← eval_map_algebraMap, hQ, eval_prod]
  exact Finset.prod_eq_zero (f.mem_toFinset.2 (mem_orbit_self x)) (by simp)
variable (d : Algebra.trdeg k Ω = 1)
include d
theorem relIndex_stabilizer_ne_zero {u : Ω} (t : Transcendental k u) (S : Finset Ω) {H : Subgroup (Ω ≃ₐ[k] Ω)} (h : ∀ φ, (∀ x ∈ S, φ x = x) → φ ∈ H) : H.relIndex (stabilizer _ u) ≠ 0 := by
  have a := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self k u) t).2
  refine mt (Subgroup.relIndex_eq_zero_of_le_left (H := ⨅ s : S, stabilizer _ s.1) fun φ m => h φ fun x o => Subgroup.mem_iInf.1 m ⟨x, o⟩) (Subgroup.relIndex_iInf_ne_zero fun s => ?_)
  refine (index_stabilizer (stabilizer (Ω ≃ₐ[k] Ω) u) s.1).trans_ne (Set.ncard_ne_zero_of_mem (mem_orbit_self _) (((minpoly k⟮u⟯ s.1).rootSet_finite Ω).subset ?_))
  rintro _ ⟨⟨φ, m⟩, rfl⟩
  obtain ⟨ψ, rfl⟩ := exists_restrictScalars_eq_of_fixes (B := {u}) (φ := φ) (by rintro _ rfl; exact m)
  exact mem_rootSet.2 ⟨minpoly.ne_zero (a.1 _).isIntegral, minpoly.aeval_algHom _ ψ.toAlgHom _⟩
variable [CharZero k] [IsAlgClosed Ω]
theorem isGalois_adjoin_of_transcendental_mem {B : Set Ω} {u : Ω} (m : u ∈ B) (t : Transcendental k u) : IsGalois (adjoin k B) Ω :=
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (subset_adjoin k B m) t).2
  have : IsAlgClosure (adjoin k B) Ω := ⟨inferInstance, this⟩
  have : CharZero (adjoin k B) := algebraRat.charZero _
  inferInstance
theorem mem_adjoin_of_forall_fixes {B : Set Ω} {u : Ω} (m : u ∈ B) (t : Transcendental k u) {y : Ω} (h : ∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ B, φ x = x) → φ y = y) : y ∈ adjoin k B := by
  have := isGalois_adjoin_of_transcendental_mem d m t
  obtain ⟨z, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := adjoin k B) y).2 fun ψ => h (ψ.restrictScalars k) fun x o => ψ.commutes ⟨x, subset_adjoin k B o⟩
  exact z.2
theorem exists_transcendental_stabilizer_eq {x u : Ω} (tx : Transcendental k x) (tu : Transcendental k u) (Γ : Subgroup (Ω ≃ₐ[k] Ω)) (h : stabilizer _ x ≤ Γ) (f : ∀ φ ∈ Γ, φ u = u) :
    ∃ t ∈ k⟮x⟯, Transcendental k t ∧ ∀ φ, φ t = t ↔ φ ∈ Γ := by
  let e := (k⟮x⟯.val).comp (RatFunc.algEquivOfTranscendental x tx).toAlgHom
  obtain ⟨s, hs⟩ : ∃ s, (fixedField Γ).comap e = k⟮s⟯ := ⟨_, RatFunc.Luroth.eq_adjoin_generator⟩
  have a : fixedField Γ = k⟮e s⟯ := by
    rw [← Set.image_singleton, ← adjoin_map, ← hs]
    refine le_antisymm (fun y m => ?_) (map_le_iff_le_comap.2 le_rfl)
    obtain ⟨z, hz⟩ := (RatFunc.algEquivOfTranscendental x tx).surjective ⟨y, mem_adjoin_of_forall_fixes d (B := {x}) rfl tx fun φ o => m ⟨φ, h (o x rfl)⟩⟩
    obtain rfl : e z = y := congrArg Subtype.val hz
    exact ⟨z, m, rfl⟩
  have b : ∀ φ ∈ Γ, φ (e s) = e s := fun φ m => a.ge (mem_adjoin_simple_self k _) ⟨φ, m⟩
  have c : Transcendental k (e s) := fun o => by
    have := adjoin.finiteDimensional o.isIntegral
    exact tu (isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨u, a.le fun φ => f φ.1 φ.2⟩ : k⟮e s⟯)))
  refine ⟨e s, Subtype.mem _, c, fun φ => ⟨fun o => ?_, b φ⟩⟩
  have := isGalois_adjoin_of_transcendental_mem d (B := {e s}) rfl c
  let Δ := Γ.comap (AlgEquiv.restrictScalarsHom k (S := k⟮e s⟯) (A := Ω))
  have g := InfiniteGalois.fixingSubgroup_fixedField ⟨Δ, Δ.isClosed_of_isOpen (Subgroup.isOpen_mono (H₁ := stabilizer _ x) (fun _ m => h m) (stabilizer_isOpen_of_isIntegral x))⟩
  obtain ⟨ψ, rfl⟩ := exists_restrictScalars_eq_of_fixes (B := {e s}) (φ := φ) (by rintro _ rfl; exact o)
  refine g.le (show ψ ∈ (fixedField Δ).fixingSubgroup from fun y => ψ.commutes ⟨y.1, a.le fun γ => ?_⟩)
  obtain ⟨γ, m⟩ := γ
  obtain ⟨γ, rfl⟩ := exists_restrictScalars_eq_of_fixes (B := {e s}) (φ := γ) (by rintro _ rfl; exact b γ m)
  exact y.2 ⟨γ, m⟩
end
theorem finiteSetStabilizer_holds : FiniteSetStabilizerStatement := by
  rintro k Ω k' Ω' _ _ _ _ _ _ _ _ _ _ _ _ A d d' S S' ⟨x, m, tx⟩ ⟨x', m', tx'⟩ h
  obtain ⟨t', tt, ht⟩ := exists_transcendental_fixed_of_relIndex_ne_zero ((stabilizer _ x).map A.toMonoidHom) tx' ((Subgroup.relIndex_comap _ _ _).symm.trans_ne (relIndex_stabilizer_ne_zero d tx S fun φ o => (h φ).1 o x' m'))
  obtain ⟨u, tu, hu⟩ := exists_transcendental_fixed_of_relIndex_ne_zero ((stabilizer _ t').map A.symm.toMonoidHom) tx ((Subgroup.relIndex_comap _ _ _).symm.trans_ne (relIndex_stabilizer_ne_zero d' tt S' fun φ o =>
    (h (A.symm φ)).2 (by rwa [A.apply_symm_apply]) x m))
  obtain ⟨t, a, b, c⟩ := exists_transcendental_stabilizer_eq d tx tu ((stabilizer _ t').comap A.toMonoidHom) (fun φ o => ht _ ⟨φ, o, rfl⟩) fun φ o => hu _ ⟨A φ, o, A.symm_apply_apply φ⟩
  exact ⟨t, adjoin.mono _ _ _ (Set.singleton_subset_iff.2 m) a, t', mem_adjoin_of_forall_fixes d' m' tx' fun φ o => ht _ ⟨A.symm φ, (h _).2 (by rwa [A.apply_symm_apply]) x m, A.apply_symm_apply φ⟩, b, tt, c⟩
end ProPGrothendieck.Birational₂
