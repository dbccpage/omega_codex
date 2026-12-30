import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.ModelsAndCentres
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {k Ω E : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} [Algebra.IsAlgebraic L Ω]
  {C : Set (ValuationSubring L)} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : (Ω ≃ₐ[L] Ω) →* E}
variable (p P C j) in
structure fgD : Prop where
  p2 : p ≠ 2
  pP : p ∈ P
  sp : ProPGrothendieck.IsSubPadic p k
  fg : L.FG
  tr : Algebra.trdeg k L = 1
  fin : C.Finite
  jc : Continuous j
  js : Function.Surjective j
  jk : j.ker = (NuS L C P).map (ProPGrothendieck.Ge L).subtype
  ab : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}
  ct : ∀ u ∈ ProPGrothendieck.Ge L, (∀ v ∈ ProPGrothendieck.Ge L, j v * j u = j u * j v) → j u = 1
theorem fg_hs (H : fgD p P C j) {M : IntermediateField k Ω} (h : L ≤ M) (f : M.FG) (φ : (Ω ≃ₐ[M] Ω) →* E) (c : Continuous φ) (o : IsOpen (φ.range : Set E))
    (un : ∀ s, j (hsC 1 h s) = 1 → φ s = 1) (r : ∀ s, ∃ t, φ s = j t ∧ (hsC 1 h s)⁻¹ * t ∈ ProPGrothendieck.Ge L) :
    ∃! f : L →ₐ[k] M, ∃ θ : Ω →ₐ[k] Ω, (∀ x : algebraicClosure k Ω, θ x = x) ∧ (∀ z : L, θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  classical
  have := hs_alg h
  obtain ⟨A, a1, a2⟩ := dn_mod H.fg H.fin
  obtain ⟨S, m⟩ := f
  refine hs_main p P k Ω Ω E M L C (A ∪ S) .refl φ j H.p2 H.pP H.sp ?_ H.fg H.tr H.fin H.jc H.js H.jk H.ab c o
    (fun V v1 v2 s i => un s (H.jk.ge (a2 P V v1 ((Finset.coe_subset.2 Finset.subset_union_left).trans v2) _ i))) fun s t e x y w => w.trans ?_
  · rw [Finset.coe_union, adjoin_union, ← a1, m, sup_eq_right.2 h]
  · obtain ⟨u, u1, u2⟩ := r s
    obtain ⟨n, -, e⟩ := H.jk.le (show u⁻¹ * t ∈ j.ker by rw [MonoidHom.mem_ker, map_mul, map_inv, ← u1, e, inv_mul_cancel])
    have g : (hsC 1 h s)⁻¹ * t ∈ ProPGrothendieck.Ge L := by simpa using mul_mem u2 (show u⁻¹ * t ∈ ProPGrothendieck.Ge L from e ▸ n.2)
    exact (hsC 1 h s).symm_apply_eq.1 ((hs_mem _).1 g x (mem_algebraicClosure_iff.1 x.2))
theorem fg_op (H : fgD p P C j) (U : Subgroup (Ω ≃ₐ[L] Ω)) (o : IsOpen (U : Set (Ω ≃ₐ[L] Ω))) : IsOpen (U.map j : Set E) := by
  have := hs_gal L
  have : CompactSpace E := ⟨by rw [← H.js.range_eq]; exact isCompact_range H.jc⟩
  exact hs_map j H.jc (by rw [MonoidHom.range_eq_top.2 H.js]; exact isOpen_univ) U o
theorem fg_rig (H : fgD p P C j) (η : Ω ≃ₐ[k] Ω) (a : ∀ x, IsAlgebraic k x → η x = x) (b : ∀ u ∈ ProPGrothendieck.Ge L, ∃ w : Ω ≃ₐ[L] Ω, (∀ x, η (w x) = u (η x)) ∧ j w = j u) : ∀ z ∈ L, η z = z := by
  classical
  obtain ⟨M, h, f, h'⟩ : ∃ M, L ≤ M ∧ M.FG ∧ ∀ z : L, η z ∈ M := ⟨L ⊔ L.map η, le_sup_left, fg_sup H.fg (let ⟨S, m⟩ := H.fg; ⟨S.image η, by
    rw [← m, adjoin_map, Finset.coe_image]; rfl⟩), fun z => (le_sup_right : _ ≤ L ⊔ L.map η) ⟨z, z.2, rfl⟩⟩
  have := hs_alg h
  have := Ge_normal₃ L
  obtain ⟨U, o, u⟩ := klO (L := L) f
  have q := (fg_hs H h f (j.comp (hsC 1 h)) (H.jc.comp (hsC_cont _ _)) (Subgroup.isOpen_mono (by
    rintro _ ⟨s, m, rfl⟩
    exact ⟨hsU s (u s m), rfl⟩) (fg_op H U o)) (fun _ e => e) fun s => ⟨_, rfl, by simp⟩).unique
    (y₁ := ((η : Ω →ₐ[k] Ω).comp L.val).codRestrict M.toSubalgebra h') (y₂ := inclusion h)
    ⟨η, fun x => a _ (mem_algebraicClosure_iff.1 x.2), fun _ => rfl, fun s t e => ?_⟩ ⟨.id k Ω, fun _ => rfl, fun _ => rfl, fun s t e => congrArg j (AlgEquiv.ext e)⟩
  · exact fun z m => (congrArg Subtype.val (DFunLike.congr_fun q (⟨z, m⟩ : L)) :)
  change j t = j (hsC 1 h s)
  replace e : ∀ x, η (t x) = hsC 1 h s (η x) := e
  generalize hsC 1 h s = s at e
  refine (inv_mul_eq_one.1 ?_).symm
  rw [← map_inv, ← map_mul]
  refine H.ct _ ((hs_mem _).2 fun x m => s.symm_apply_eq.2 ?_) fun v m => ?_
  · exact (a _ (m.algHom (t.restrictScalars k).toAlgHom)).symm.trans ((e x).trans (congrArg s (a x m)))
  · obtain ⟨w, w1, w2⟩ := b v m
    obtain ⟨w', w3, w4⟩ := b _ (this.conj_mem v m s)
    have : w' * t = t * w := AlgEquiv.ext fun x => η.injective (by
      simp only [AlgEquiv.mul_apply, e, w1, w3]
      exact congrArg (fun y => s (v y)) (s.symm_apply_apply _))
    have := congrArg j this
    simp only [map_mul, map_inv, w2, w4] at this ⊢
    rw [mul_assoc, ← this]
    group
theorem fg_cl {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group X] [TopologicalSpace X] (N : Subgroup G) [N.Normal] (c : IsClosed (N : Set G)) (a b : X →* G)
    (ha : Continuous a) (hb : Continuous b) : ∃ R : Subgroup X, IsClosed (R : Set X) ∧ ∀ x, x ∈ R ↔ (a x)⁻¹ * b x ∈ N := by
  refine ⟨((QuotientGroup.mk' N).comp a).eqLocus ((QuotientGroup.mk' N).comp b), ?_, fun x => QuotientGroup.eq⟩
  convert c.preimage (ha.inv.mul hb) using 1
  exact Set.ext fun x => QuotientGroup.eq
end ProPGrothendieck.HyperbolicCurves
