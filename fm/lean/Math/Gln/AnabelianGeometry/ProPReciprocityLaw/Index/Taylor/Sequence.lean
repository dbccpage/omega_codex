import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Shrinking
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Elimination
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Base

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Taylor
open Filter Topology MvPolynomial ProP.Count Bound.Approximate Bound.Nearby

variable {p n m D : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) {x : Fin n → ℂ_[p]} (A : Bound.Approximation x)
  {T : ℕ → Arc p}

theorem tendsto_point (i : Fin n) : Tendsto (A.point · i) A.filter (𝓝 (x i)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((A.norm_sub_le 1).mono fun j h => by simpa using h i)
    ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).comp
      A.tendsto_scale).inv_tendsto_atTop)

theorem eventually_aeval_point (hx : ∀ i, ‖x i‖ ≤ 1) (P : MvPolynomial (Fin n) ℤ) (hP : aeval x P = 0) :
    ∀ᶠ j in A.filter, aeval (A.point j) P = 0 := by
  have hint : (eval₂Hom (Int.castRingHom (MvPolynomial (Fin n) ℤ)) X).IsIntegralElem P := by
    rw [← RingHom.eq_intCast' C]
    exact RingHom.isIntegral_of_surjective _ (fun Q => ⟨Q, eval₂_eta Q⟩) P
  filter_upwards [eventually_eq_zero A hx hint, A.norm_sub_le (A.exponent + 1)] with j h hε
  refine h (aeval (A.point j)).toRingHom (funext (aeval_X _)) ?_
  simpa [hP] using norm_aeval_sub_le hx
    (fun i => norm_le_one_of_norm_sub_le (hx i) (A.norm_sub_lt_one j i).le) inv_prime_pow_pos.le hε P

theorem isAlgebraic_of_mem_algebraicOver {c : ℂ} (hc : c ∈ algebraicOver (Set.range (ι.symm ∘ x))) :
    IsAlgebraic (Algebra.adjoin ℤ (Set.range x)) (ι c) := by
  let B := Algebra.adjoin ℤ (Set.range x)
  let E := Subalgebra.algebraicClosure B ℂ_[p]
  let F : Subfield ℂ_[p] := { E.toSubring with inv_mem' := fun _ => IsAlgebraic.inv (R := B) }
  have h : IntermediateField.adjoin ℚ (Set.range (ι.symm ∘ x)) ≤
      (F.comap ι.toRingHom).toIntermediateField fun r => SubfieldClass.ratCast_mem _ r := by
    rw [IntermediateField.adjoin_le_iff, Set.range_subset_iff]
    exact fun i => Set.mem_of_eq_of_mem (s := F) (ι.apply_symm_apply (x i))
      (isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : B))
  exact ((IsAlgebraic.isIntegral hc).map_of_comp_eq
    (ι.toRingHom.restrict (IntermediateField.adjoin ℚ (Set.range (ι.symm ∘ x))) E h) ι.toRingHom
    rfl).isAlgebraic.restrictScalars B

def Arc.complexValue (T : Arc p) (c : ℂ) : ℂ := ι.symm (T.value (ι c))

theorem Arc.isSpecialisation (T : Arc p) {G : Set ℂ} (hG : ∀ c ∈ G, ι c ∈ T.domain) :
    IsSpecialisation G (T.complexValue ι) := by
  have halg {c} (hc : IsAlgebraic ℚ c) : IsAlgebraic ℚ (ι c) := hc.algHom ι.toRingHom.toRatAlgHom
  have hle : (Algebra.adjoin ℚ G).toSubring ≤ T.domain.comap ι.toRingHom := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro c (⟨r, rfl⟩ | hc)
    exacts [T.mem_domain_of_isAlgebraic (halg (isAlgebraic_algebraMap r)), hG c hc]
  have h {c} (hc : c ∈ hull G) : IsIntegral T.domain (ι c) :=
    IsIntegral.map_of_comp_eq (ι.toRingHom.restrict (Algebra.adjoin ℚ G) T.domain hle) ι.toRingHom rfl hc
  refine ⟨fun c hc => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · rw [complexValue, T.value_of_isAlgebraic (halg hc), ι.symm_apply_apply]
  · simp only [complexValue, map_add, T.value_add (h ha) (h hb)]
  · simp only [complexValue, map_mul, T.value_mul (h ha) (h hb)]

theorem Shrinks.eventually_isSpecialisation {U : Filter ℕ} (hT : Shrinks U T) (G : Finset ℂ) :
    ∀ᶠ j in U, IsSpecialisation G ((T j).complexValue ι) :=
  (G.eventually_all.2 fun c _ => hT.eventually_near (ι c) one_ne_zero).mono fun j h =>
    (T j).isSpecialisation ι fun c hc => (h c hc).1

theorem isRootOfSize_of_simple {σ : Type} {t : σ → ℂ_[p]} {c : ℂ_[p]} {P : MvPolynomial (Option σ) ℤ}
    (hD : Bound.SizeLE D P) (h : evalAt t c P = 0) (h' : evalAt t c (pderiv none P) ≠ 0) :
    IsRootOfSize t D c := by
  refine ⟨specialize t P, fun e => h' ?_, ⟨P, hD, ?_⟩, eval_specialize.trans h⟩
  · rw [← eval_specialize, specialize_pderiv, e, map_zero, Polynomial.eval_zero]
  · rw [eval₂Hom_withVariable, ← RingHom.eq_intCast' (algebraMap ℤ ℂ_[p])]
    rfl

theorem IsRootOfSize.isSmall {σ : Type} {t : σ → ℂ_[p]} {c : ℂ_[p]} (h : IsRootOfSize t D c)
    (e : Fin (m + 1) ≃ σ) : IsSmall (fun a => ι.symm (t (e a))) D (ι.symm c) := by
  obtain ⟨E, h0, hE, hc⟩ := h
  obtain ⟨P, hP, rfl⟩ := hE.rename (v' := withVariable (t ∘ e)) _ (Option.map_injective e.symm.injective)
    (by rintro (_ | i) <;> simp [withVariable])
  rw [Polynomial.IsRoot, eval_withVariable] at hc
  refine ⟨P, ne_zero_of_map h0, hP, ?_⟩
  rw [← map_zero ι.symm.toRingHom, ← hc]
  exact (map_eval₂Hom_int _ (by rintro (_ | i) <;> rfl) P).symm

variable (hT : Shrinks A.filter T) (hx : ∀ i, ∀ᶠ j in A.filter, (T j).value (x i) = A.point j i)
include hT hx

theorem eventually_isRootOfSize {c : ℂ_[p]} (hc : IsAlgebraic (Algebra.adjoin ℤ (Set.range x)) c) (C : ℕ) :
    ∀ᶠ j in A.filter, ∃ D, D ^ C ≤ A.scale j ∧ IsRootOfSize (freePart A) D ((T j).value c) := by
  obtain ⟨P, hP, hP'⟩ := exists_simple_equation hc
  obtain ⟨s, hs⟩ := exists_sizeLE P
  obtain ⟨k, hk⟩ := exists_isRootOfSize_trans (freePart A) n
  filter_upwards [hT.eventually_evalAt_eq_zero hx hP,
    (tendsto_evalAt (tendsto_point A) (hT.tendsto_value c) _).eventually_ne hP', A.sizeLE_equation,
    A.aeval_equation, A.le_norm_pderiv, mul_pow_size_le A ((s + 2) ^ (k * C)) (k * C)]
    with j h h' hsize he he' hle
  rw [← mul_pow, pow_mul] at hle
  have : s + A.size j + 2 ≤ (s + 2) * (A.size j + 1) := by nlinarith
  exact ⟨_, hle, hk _ (A.point j) _ (by omega)
    (fun i => isRootOfSize_of_simple (sizeLE_mono (hsize i) (by omega)) (he i)
      (norm_pos_iff.1 (inv_prime_pow_pos.trans_le (he' i))))
    (isRootOfSize_of_simple (sizeLE_mono hs (by omega)) h h')⟩

theorem eventually_commute_complexValue {σ : ℂ ≃+* ℂ} (hσ : IsLocal ι σ)
    (hσx : ∀ i, σ (ι.symm (x i)) = ι.symm (x i)) {c : ℂ}
    (hc : c ∈ algebraicOver (Set.range (ι.symm ∘ x))) :
    ∀ᶠ j in A.filter, σ ((T j).complexValue ι c) = (T j).complexValue ι (σ c) := by
  let τ : ℂ_[p] →+* ℂ_[p] := ((ι.symm.trans σ).trans ι).toRingHom
  have hτ : Continuous τ := (AddMonoidHomClass.isometry_of_norm τ fun c =>
    (hσ (ι.symm c)).trans (by rw [ι.apply_symm_apply])).continuous
  have hτx i : τ (x i) = x i := ι.eq_symm_apply.1 (hσx i)
  have hτy j i : τ (A.point j i) = A.point j i :=
    closure_minimal (t := {c | τ c = c})
      ((Subfield.closure_le (t := τ.eqLocusField (.id _))).2 (Set.range_subset_iff.2 hτx))
      (isClosed_eq hτ continuous_id) (A.point_mem_closure j i)
  filter_upwards [hT.eventually_commute hx τ hτ hτx hτy (isAlgebraic_of_mem_algebraicOver ι hc)] with j h
  simpa [τ, Arc.complexValue, ι.eq_symm_apply] using h

theorem exists_specialisations (halg : ∀ i, IsAlgebraic ℚ_[p] (x i)) :
    ∃ Ψ : Specialisations ι (Set.range (ι.symm ∘ x)), Ψ.filter = A.filter ∧ Ψ.scale = A.scale ∧
      Ψ.map = fun j => (T j).complexValue ι := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero A.free_nonempty.card_ne_zero
  let e := (A.free.equivFinOfCardEq hm).symm
  refine ⟨{ filter := A.filter
            scale := A.scale
            tendsto_scale := A.tendsto_scale
            map := fun j => (T j).complexValue ι
            isSpecialisation := fun G _ => hT.eventually_isSpecialisation ι G
            m := m
            free := fun a => ι.symm (x (e a))
            free_mem := fun a => isAlgebraic_algebraMap
              (R := IntermediateField.adjoin ℚ (Set.range (ι.symm ∘ x)))
              ⟨_, IntermediateField.subset_adjoin _ _ ⟨e a, rfl⟩⟩
            independent := ((algebraicIndependent_freePart A).comp e e.injective).map'
              (f := ι.symm.toRingHom.toRatAlgHom) ι.symm.injective
            map_free := eventually_all.2 fun a => (hx (e a)).mono fun j h => ?_
            isSmall := fun c hc C =>
              (eventually_isRootOfSize A hT hx (isAlgebraic_of_mem_algebraicOver ι hc) C).mono
                fun j => .imp fun D h => ⟨h.1, h.2.isSmall ι e⟩
            commute := ?_ }, rfl, rfl, rfl⟩
  · rw [Arc.complexValue, ι.apply_symm_apply, h, A.point_of_mem_free j _ (e a).2]
  have hfix i : ∀ᶠ σ in decomposition ι, σ (ι.symm (x i)) = ι.symm (x i) :=
    mem_inf_of_right (mem_iInf_of_mem (ι.symm (x i))
      (mem_iInf_of_mem (by simpa using halg i) (mem_principal_self _)))
  filter_upwards [mem_inf_of_left (mem_principal_self _), eventually_all.2 hfix] with σ hσ hσx c hc
  exact eventually_commute_complexValue ι A hT hx hσ hσx hc

end MainClauses.AnabelianReciprocity.ProP.Index.Taylor
