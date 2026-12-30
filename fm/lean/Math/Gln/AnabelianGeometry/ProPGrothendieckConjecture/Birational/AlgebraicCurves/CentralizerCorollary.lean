import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricIsomorphism.Stabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.Reflection

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Polynomial
theorem z2_end {k Ω T : Type} [Field k] [Field Ω] [CharZero Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field T] (d : Algebra.trdeg k Ω = 1) (i : T →+* Ω) (c : T ≃+* T)
    (al : ∀ z, IsAlgebraic k z → ∀ ψ : Ω ≃ₐ[k] Ω, ψ z = z) (h : ∀ (ψ : Ω ≃ₐ[k] Ω) z z', ψ (i z) = i z' → ψ (i (c z)) = i (c z')) {t : T} (ht : Transcendental k (i t)) (z : T) : c z = z := by
  have ad : ∀ {a b : Ω}, Transcendental k a → IsAlgebraic k b → Transcendental k (a + b) := fun u v w => u (by simpa using w.sub v)
  have key : ∀ t, Transcendental k (i t) → c t = t := fun t ht => by
    have a : IsAlgebraic k (i (c t) - i t) := by_contra fun n => by
      have a := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self k _) n).2
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => i t + m) (fun _ _ e => Nat.cast_injective (add_left_cancel e)) (fun m => ?_) ((minpoly k⟮i (c t) - i t⟯ (i t)).rootSet_finite Ω)
      obtain ⟨φ, e⟩ := HyperbolicCurves.exists_algEquiv_map_transcendental_eq d ht (ad ht (isAlgebraic_nat m))
      have := h φ t (t + m) (by simpa using e)
      obtain ⟨ψ, rfl⟩ := exists_restrictScalars_eq_of_fixes (B := {i (c t) - i t}) (φ := φ) (by rintro _ rfl; rw [map_sub, this, e]; simp)
      rw [← e]
      exact mem_rootSet.2 ⟨minpoly.ne_zero (a.1 _).isIntegral, minpoly.aeval_algHom _ ψ.toAlgHom _⟩
    obtain ⟨φ, e⟩ := HyperbolicCurves.exists_algEquiv_map_transcendental_eq d ht (u := -i t) fun o => ht (by simpa using o.neg)
    have b := al _ a φ
    rw [map_sub, h φ t (-t) (by simpa using e), e, map_neg, map_neg] at b
    exact i.injective (mul_left_cancel₀ two_ne_zero (by linear_combination -b))
  refine (em _).elim (fun a => ?_) (key z)
  have := key (t + z) (by rw [map_add]; exact ad ht a)
  rwa [map_add, key t ht, add_right_inj] at this
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem z2_of (w0 : W0) (z1 : Z1) (o : TowerImagesDirected) : Z2 := by
  rintro X c gt ⟨S, hS⟩
  classical
  obtain ⟨-, kb, -, w⟩ := w0 X
  have ag : ∀ {A B : Type} [Field A] [Field B] (f : A →+* B) {z}, IsAlgebraic ℤ z → IsAlgebraic ℤ (f z) := fun f _ a => a.algHom f.toIntAlgHom
  have cm : ∀ (μ : ConstantFixingEndomorphisms X.T) z, c (μ.1 z) = μ.1 (c z) := fun μ z => by
    obtain ⟨-, U, r, -, -, e⟩ := w μ
    obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 U.mem_nhds_one
    let b := Module.finBasis X.F E
    refine c.symm_apply_eq.1 (DFunLike.congr_fun (congrArg Subtype.val (z1 X μ ⟨c.symm.toRingHom.comp (μ.1.comp c.toRingHom), fun y a => c.symm_apply_eq.2 (μ.2 _ (ag c.toRingHom a))⟩ gt
      ⟨S ∪ S.image μ.1 ∪ Finset.univ.image fun j => (b j).1, fun g m f => ?_⟩)) z).symm |>.symm
    have u : g ∈ U := hE fun y => LinearMap.congr_fun (b.ext (f₁ := g.toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun j => m _ (by simp)) y
    have a := hS (r ⟨g, u⟩) (fun x s => μ.1.injective ((e _ x).trans (m _ (by simp [Finset.mem_image_of_mem _ s])))) fun x s => μ.1.injective ((e _ x).trans (f _ (ag _ s)))
    refine ⟨r ⟨g, u⟩, fun y => ⟨e _ y, c.symm_apply_eq.2 ?_⟩⟩
    rw [hS g (fun x s => m x (by simp [s])) f]
    exact (congrArg μ.1 (a y)).trans ((e _ _).trans (congrArg g (c.apply_symm_apply _).symm))
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L _).injective
  have d : Algebra.trdeg X.kb X.Ω = 1 := by
    have := trdeg_add_eq X.L X.kb (A := X.Ω)
    rwa [← trdeg_add_eq X.L X.F (A := X.Ω), X.one, trdeg_eq_zero (R := X.F), trdeg_eq_zero (R := X.L), add_zero, zero_add] at this
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 X.tr).transcendental
  refine z2_end d X.T.subtype c (fun z a ψ => ψ.commutes ⟨z, mem_algebraicClosure_iff.2 (a.restrictScalars X.L)⟩) (fun ψ z z' e => ?_) (t := algebraMap X.F X.T t)
    fun a => ht (isAlgebraic_iff.2 (a.restrictScalars X.L))
  obtain ⟨ρ, -, h⟩ := o X 1 ψ 0
  have en : ∀ φ : X.A, (∀ z ∈ X.T, φ z ∈ X.T) → ∃ μ : ConstantFixingEndomorphisms X.T, ∀ z, (μ.1 z).1 = φ z.1 := fun φ a =>
    ⟨⟨(φ.toRingEquiv.toRingHom.comp X.T.subtype).codRestrict X.T fun z => a z z.2, fun z s => Subtype.ext (φ.commutes ⟨z, (kb _).1.1 (ag X.T.subtype s)⟩)⟩, fun _ => rfl⟩
  obtain ⟨μ, a⟩ := en ρ fun z m => (h z m).1
  obtain ⟨ν, b⟩ := en (ρ * ψ) fun z m => (h z m).2
  refine ρ.injective ((b _).symm.trans (.trans ?_ (a _)))
  rw [← cm, ← cm, show ν.1 z = μ.1 z' from Subtype.ext ((b z).trans ((congrArg ρ e).trans (a z').symm))]
end ProPGrothendieck.Birational₂
