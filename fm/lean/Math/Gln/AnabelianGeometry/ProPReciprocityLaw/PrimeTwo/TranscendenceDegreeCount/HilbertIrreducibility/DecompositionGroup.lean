import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Lifts
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.IntegralPoints
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.Specialisations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
open Polynomial ProP.Count ProP.Index Index.Specialise

variable {S : Set ℂ} {T : Finset ℂ}

theorem exists_primitive (hT : ↑T ⊆ algebraicOver S) :
    ∃ θ ∈ hull S, ∀ E : Subfield ℂ, S ⊆ E → θ ∈ E → ∀ c ∈ T, c ∈ E := by
  let F := IntermediateField.adjoin ℚ S
  obtain ⟨L, _, hL⟩ : ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ (T : Set ℂ) ⊆ L :=
    ⟨_, IntermediateField.finiteDimensional_adjoin (S := (T : Set ℂ)) fun c k => IsAlgebraic.isIntegral (hT k),
      IntermediateField.subset_adjoin _ _⟩
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F L
  obtain ⟨d, hd, int⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1
    ((Algebra.IsAlgebraic.isAlgebraic (R := F) θ).algHom L.val)).exists_integral_multiple
  refine ⟨d * θ, int, fun E hE h c hc => ?_⟩
  have le : F ≤ E.toIntermediateField fun q : ℚ => SubfieldClass.ratCast_mem E q := IntermediateField.adjoin_le_iff.2 hE
  have mem : (θ : ℂ) ∈ E := by
    simpa [hd] using E.div_mem h (le (IntermediateField.algebra_adjoin_le_adjoin ℚ S d.2))
  exact (IntermediateField.adjoin_simple_le_iff (K := (E.toIntermediateField fun a : F => le a.2).comap L.val)).2 mem
    (hθ.ge (IntermediateField.mem_top (x := ⟨c, hL hc⟩)))

theorem exists_apply_eq_of_irreducible {Q : ℚ[X]} (hQ : Irreducible Q) {a b : ℂ} (ha : aeval a Q = 0)
    (hb : aeval b Q = 0) : ∃ τ : ℂ ≃+* ℂ, τ a = b := by
  have := Fact.mk hQ
  have : Countable ℚ[X] := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans (by simp))
  have := (AdjoinRoot.mk_surjective (g := Q)).countable
  obtain ⟨τ, h⟩ := Forms.Prym.Embeddings.exists_conj (AdjoinRoot.lift (algebraMap ℚ ℂ) a ha)
    (AdjoinRoot.lift (algebraMap ℚ ℂ) b hb) (RingHom.injective _) (RingHom.injective _)
  exact ⟨τ, (congrArg τ (AdjoinRoot.lift_root ha).symm).trans ((h _).trans (AdjoinRoot.lift_root hb))⟩

theorem eq_of_separable_map {B : Type} [CommRing B] [IsDomain B] {f : B →+* ℂ} {P : B[X]} (h : (P.map f).Separable)
    {a b : B} (ha : P.IsRoot a) (hb : P.IsRoot b) (e : f a = f b) : a = b := by
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 ha
  refine (root_mul.1 hb).elim root_X_sub_C.1 fun k => (not_isUnit_X_sub_C (f b) (h.squarefree _ ?_)).elim
  simpa [e] using mul_dvd_mul_left (X - C (f b)) (dvd_iff_isRoot.2 (k.map (f := f)))

theorem HilbertIrreducibility.decomposition (H : HilbertIrreducibility) (K : Type) [NormedField K] [CharZero K]
    {n : ℕ} {u : Fin n → ℂ} (hu : AlgebraicIndependent ℚ u) (hT : ↑T ⊆ algebraicOver (Set.range u)) {D : ℂ}
    (hD : D ∈ hull (Set.range u)) (D0 : D ≠ 0) :
    ∃ a : Fin n → ℚ, (∀ i, ‖(a i : K)‖ ≤ 1) ∧ ∀ ψ, IsSpecialisation (Set.range u) ψ → (∀ i, ψ (u i) = a i) →
      ψ D ≠ 0 ∧ (∀ c ∈ hull (Set.range u), IsAlgebraic ℚ (ψ c)) ∧ ∀ σ : ℂ ≃+* ℂ, (∀ i, σ (u i) = u i) →
        ∃ σ' τ : ℂ ≃+* ℂ, (∀ c ∈ T, σ' c = σ c) ∧
          ∀ c ∈ hull (Set.range u), σ' c ∈ hull (Set.range u) ∧ ψ (σ' c) = τ (ψ c) := by
  let R := MvPolynomial (Fin n) ℚ
  let B := hull (Set.range u)
  let _ : Algebra R B := (toIntegralClosure₃ u).toAlgebra
  have int (b : B) : IsIntegral R b := isIntegral_toIntegralClosure u b
  obtain ⟨θ, hθ, primitive⟩ := exists_primitive hT
  obtain ⟨g, g0, dvd⟩ := (int ⟨D, hD⟩).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (by simpa))
  obtain ⟨P, monic, hP, root⟩ : ∃ P : R[X], P.Monic ∧ Irreducible P ∧ P.eval₂ (toIntegralClosure₃ u) ⟨θ, hθ⟩ = 0 :=
    ⟨_, minpoly.monic (int ⟨θ, hθ⟩), minpoly.irreducible (int _), minpoly.aeval R _⟩
  have conj (σ : ℂ ≃+* ℂ) (h : ∀ i, σ (u i) = u i) : ∃ k : σ θ ∈ B, P.eval₂ (toIntegralClosure₃ u) ⟨σ θ, k⟩ = 0 := by
    have e : (σ.toRingHom.comp B.subtype).comp (toIntegralClosure₃ u) = B.subtype.comp (toIntegralClosure₃ u) :=
      MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simpa [← coe_toIntegralClosure_X u] using h i
    have := hom_eval₂ P (toIntegralClosure₃ u) (σ.toRingHom.comp B.subtype) ⟨θ, hθ⟩
    rw [e, root, map_zero] at this
    exact ⟨mem_hull_of_forall fun V hV => mem_of_isIntegralElem ⟨P, monic, this.symm⟩ V fun r => hV _ (toIntegralClosure₃ u r).2,
      Subtype.ext ((hom_eval₂ P (toIntegralClosure₃ u) B.subtype _).trans this.symm)⟩
  obtain ⟨e, small, ne, irr⟩ := H.integral K g0 monic hP
  refine ⟨fun i => e (.X i), small, fun ψ hψ above => ?_⟩
  let f := toRingHom hψ
  have base : f.comp (toIntegralClosure₃ u) = (algebraMap ℚ ℂ).comp e := MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    fun i => (congrArg ψ (coe_toIntegralClosure_X u i)).trans (above i)
  refine ⟨ne_zero_of_dvd_ne_zero ((DFunLike.congr_fun base g).trans_ne (by simpa)) (map_dvd f dvd),
    fun c hc => ((int ⟨c, hc⟩).map_of_comp_eq e f base.symm).isAlgebraic, fun σ hσ => ?_⟩
  have roots {b : B} (h : P.eval₂ (toIntegralClosure₃ u) b = 0) : aeval (f b) (P.map e) = 0 := by
    rw [aeval_def, eval₂_map, ← base, ← hom_eval₂, h, map_zero]
  obtain ⟨τ, hτ⟩ := exists_apply_eq_of_irreducible irr (roots root) (roots (conj σ hσ).2)
  obtain ⟨σ', fix, lift⟩ := (isNormal_range hu).exists_conj (Set.finite_range u) f (τ.toRingHom.comp f) <| by
    rintro ⟨_, k⟩ ⟨i, rfl⟩
    show ψ (u i) = τ (ψ (u i))
    rw [above, map_ratCast]
  rw [Set.forall_mem_range] at fix
  have separable : ((P.map (toIntegralClosure₃ u)).map f).Separable := by
    rw [map_map, base, ← map_map]
    exact irr.separable.map
  have same := eq_of_separable_map separable ((eval_map ..).trans (conj σ' fix).2) ((eval_map ..).trans (conj σ hσ).2)
    ((lift ⟨θ, hθ⟩).2.trans hτ)
  exact ⟨σ', τ, primitive (σ'.toRingHom.eqLocusField σ) (Set.range_subset_iff.2 fun i => (fix i).trans (hσ i).symm)
    (congrArg Subtype.val same), fun c hc => ⟨(lift ⟨c, hc⟩).1, (lift ⟨c, hc⟩).2⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
