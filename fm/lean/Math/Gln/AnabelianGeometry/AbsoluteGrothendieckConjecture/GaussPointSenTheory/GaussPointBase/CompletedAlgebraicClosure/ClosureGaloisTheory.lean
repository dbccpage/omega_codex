import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedAlgebraicClosure.Orbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedAlgebraicClosure.PrimitiveElement

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.GaussPointSenTheory.Stmt UniformSpace

noncomputable section

section GalM

variable (H : Type) [NontriviallyNormedField H] [IsUltrametricDist H] [CompleteSpace H]
  [CharZero H]

theorem mem_rangeR (y : ultrametricAlgClosureCompletion H)
    (hy : IsAlgebraic (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).fieldRange y) :
    ∃ z : ultrametricAlgClosure H, (z : ultrametricAlgClosureCompletion H) = y := by
  have : IsAlgClosed (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).fieldRange :=
    IsAlgClosed.of_ringEquiv (ultrametricAlgClosure H) _
      (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).rangeRestrictFieldEquiv
  have hdeg : (minpoly (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).fieldRange y).natDegree
      = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hy.isIntegral))
  obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.1 hdeg
  obtain ⟨z, hz⟩ := r.2
  exact ⟨z, hz.trans hr⟩

theorem eval_algEquiv_eq_zero_of_coeff_mem {C : Type} [Field C] (F' : Subfield C) (L : IntermediateField F' C)
    (e : L ≃ₐ[F'] L) (p : Polynomial C) (hp : ∀ i, p.coeff i ∈ F') (y : L)
    (hy : p.eval (y : C) = 0) : p.eval ((e y : L) : C) = 0 := by
  obtain ⟨pF, hpF⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap F' C) p).2 fun n => Set.mem_range.2 ⟨(⟨p.coeff n, hp n⟩ : F'), rfl⟩)
  have key : ∀ z : L, p.eval (z : C) = ((Polynomial.aeval z pF : L) : C) := fun z => by
    rw [← hpF, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact Polynomial.aeval_algHom_apply L.val z pF
  rw [key] at hy ⊢
  have h0 : Polynomial.aeval y pF = 0 := by exact_mod_cast hy
  have h2 : Polynomial.aeval (e y) pF = e (Polynomial.aeval y pF) :=
    Polynomial.aeval_algHom_apply e.toAlgHom y pF
  rw [h2, h0, map_zero]
  rfl

theorem exists_absGalois_fix_smul_eq_algEquiv (M : Subfield (ultrametricAlgClosureCompletion H)) (hM : (toCompletedAlgClosure H).fieldRange ≤ M)
    (halg : ∀ x ∈ M, IsAlgebraic (toCompletedAlgClosure H).fieldRange x)
    (F' : Subfield (ultrametricAlgClosureCompletion H)) (hF : (F' : Set (ultrametricAlgClosureCompletion H)) = closure (M : Set (ultrametricAlgClosureCompletion H)))
    (L : IntermediateField F' (ultrametricAlgClosureCompletion H)) (hfd : FiniteDimensional F' L) (_hgal : IsGalois F' L)
    (e : L ≃ₐ[F'] L) : ∃ σ : ultrametricAbsGaloisGroup H, (∀ x ∈ M, σ • x = x) ∧
      ∀ y : L, σ • (y : ultrametricAlgClosureCompletion H) = (e y : ultrametricAlgClosureCompletion H) := by
  classical
  have h1 : ∃ a ∈ M, 1 < ‖a‖ := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := H)
    exact ⟨toCompletedAlgClosure H x, hM (RingHom.mem_fieldRange.2 ⟨x, rfl⟩), by rw [toCompletedAlgClosure_norm]; exact hx⟩
  obtain ⟨β', q, hq0, hqM, hqβ, hL⟩ := exists_primitive_element_algebraic_over_dense M F' h1 hF L hfd
  have hMF : ∀ x ∈ M, x ∈ F' := fun x hx => by
    rw [← SetLike.mem_coe, hF]; exact subset_closure hx
  have hMR : ∀ x ∈ M, x ∈ (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).fieldRange :=
    fun x hx => by
      obtain ⟨z, hz⟩ := exists_coe_eq_of_isAlgebraic H x (halg x hx)
      exact RingHom.mem_fieldRange.2 ⟨z, hz⟩
  have hroot : ∀ y : ultrametricAlgClosureCompletion H, q.eval y = 0 → ∃ z : ultrametricAlgClosure H, (z : ultrametricAlgClosureCompletion H) = y := by
    intro y hy
    obtain ⟨qR, hqR⟩ := (Polynomial.mem_lifts q).1
      ((Polynomial.lifts_iff_coeff_lifts
        (f := algebraMap (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).fieldRange (ultrametricAlgClosureCompletion H)) q).2 fun n =>
        Set.mem_range.2
          ⟨(⟨q.coeff n, hMR _ (hqM n)⟩ : (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).fieldRange), rfl⟩)
    refine mem_rangeR H y ⟨qR, fun h => hq0 (by rw [← hqR, h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hqR, hy]
  have hβL : β' ∈ L := hL ▸ IntermediateField.mem_adjoin_simple_self F' β'
  obtain ⟨b', hb'⟩ := hroot β' hqβ
  have heβ : q.eval ((e ⟨β', hβL⟩ : L) : ultrametricAlgClosureCompletion H) = 0 :=
    eval_algEquiv_eq_zero_of_coeff_mem F' L e q (fun i => hMF _ (hqM i)) ⟨β', hβL⟩ hqβ
  obtain ⟨b'', hb''⟩ := hroot _ heβ
  let Mb : IntermediateField H (ultrametricAlgClosure H) :=
    (M.comap (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H)).toIntermediateField
      fun x => hM (RingHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have hmemMb : ∀ z : ultrametricAlgClosure H, z ∈ Mb ↔ (z : ultrametricAlgClosureCompletion H) ∈ M := fun z => Iff.rfl
  have hint : IsIntegral Mb b' := (Algebra.IsIntegral.isIntegral (R := H) b').tower_top
  have hconj : IsConjRoot Mb b' b'' := by
    refine isConjRoot_of_aeval_eq_zero hint ?_
    set m := minpoly Mb b'
    let φ : Mb →+* ultrametricAlgClosureCompletion H :=
      (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).comp (algebraMap Mb (ultrametricAlgClosure H))
    have hev : ∀ z : ultrametricAlgClosure H, (m.map φ).eval (z : ultrametricAlgClosureCompletion H) =
        ((Polynomial.aeval z m : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H) := fun z => by
      rw [Polynomial.eval_map]
      change Polynomial.eval₂ _ (Completion.coeRingHom z) m = _
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def]
      rfl
    have hcoef : ∀ i, (m.map φ).coeff i ∈ F' := fun i => by
      rw [Polynomial.coeff_map]
      exact hMF _ ((hmemMb _).1 (m.coeff i).2)
    have h0 : (m.map φ).eval β' = 0 := by
      rw [← hb', hev, minpoly.aeval, Completion.coe_zero]
    have h2 := eval_algEquiv_eq_zero_of_coeff_mem F' L e (m.map φ) hcoef ⟨β', hβL⟩ h0
    rw [← hb'', hev] at h2
    exact (Completion.coe_injective (ultrametricAlgClosure H)) (h2.trans Completion.coe_zero.symm)
  obtain ⟨τ, hτ⟩ := hconj.symm.exists_algEquiv
  let σ : ultrametricAbsGaloisGroup H := τ.restrictScalars H
  have hσM : ∀ x ∈ M, σ • x = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := exists_coe_eq_of_isAlgebraic H x (halg x hx)
    rw [completedAlgClosure_smul_coe]
    congr 1
    exact τ.commutes ⟨z, (hmemMb z).2 hx⟩
  have hσF : ∀ x ∈ F', σ • x = x := by
    have hcl : closure (M : Set (ultrametricAlgClosureCompletion H)) ⊆ {x | σ • x = x} :=
      closure_minimal (fun x hx => hσM x hx)
        (isClosed_eq (completedAlgClosure_continuous_smul H σ) continuous_id)
    intro x hx
    rw [← SetLike.mem_coe, hF] at hx
    exact hcl hx
  refine ⟨σ, hσM, ?_⟩
  let φ₁ : L →ₐ[F'] ultrametricAlgClosureCompletion H :=
    { toRingHom := (completedGaloisAction H σ).comp (L.val : L →+* ultrametricAlgClosureCompletion H)
      commutes' := fun r => hσF r r.2 }
  let φ₂ : L →ₐ[F'] ultrametricAlgClosureCompletion H := L.val.comp e.toAlgHom
  have hφ : φ₁ = φ₂ := by
    refine IntermediateField.algHom_ext_of_eq_adjoin F' hL fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    change completedGaloisAction H σ x = ((e ⟨x, _⟩ : L) : ultrametricAlgClosureCompletion H)
    have hx' : completedGaloisAction H σ x = ((b'' : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H) := by
      rw [← hb', completedGaloisAction_coe]
      congr 1
    rw [hx', hb'']
  exact fun y => DFunLike.congr_fun hφ y

end GalM

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
