import Gln.AnabelianGeometry.HilbertianFields.Proofs.UltrapowerGaloisAction
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial IntermediateField Filter UltrapowerGaloisAction

theorem UltrapowerGaloisAction.mem_of_isSeparable_generic_ultrapower (hL : MonicLiftOfScaledMinpoly) {K E R : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (U : Ultrafilter (R →ₐ[K] K)) (hU : IsGenericUltrafilter K R U) (ι : R →ₐ[K] FieldUltrapower₂ U E)
    (hι : ∀ r, ι r = ultrapowerMk₂ U fun φ => algebraMap K E (φ r)) (hi : Function.Injective ι) (F : IntermediateField K (FieldUltrapower₂ U E))
    (hF : ∀ z, z ∈ F ↔ ∃ a b, z = ι a / ι b) (w : (R →ₐ[K] K) → K) (z : FieldUltrapower₂ U E)
    (hz : z = ultrapowerMk₂ U fun φ => algebraMap K E (w φ)) (hs : IsSeparable F z) : z ∈ F := by
  let ι' : R →+* F := ι.toRingHom.codRestrict F fun r => (hF _).2 ⟨r, 1, by simp⟩
  obtain ⟨h, d, d0, hm, hsep, he⟩ := hL R F (FieldUltrapower₂ U E) ι' z (fun p q e => hi (congrArg Subtype.val e))
    (fun y => by
      obtain ⟨a, b, e⟩ := (hF y).1 y.2
      exact ⟨a, b, Subtype.ext e⟩) hs
  have h0 : eval₂ ι.toRingHom (ι d * z) h = 0 := by
    have := minpoly.aeval F (algebraMap F (FieldUltrapower₂ U E) (ι' d) * z)
    rw [← he, aeval_def, eval₂_map] at this
    exact this
  let j : R →+* ((R →ₐ[K] K) → E) := Pi.ringHom fun φ => (algebraMap K E).comp φ.toRingHom
  have e1 : ι.toRingHom = (ultrapowerMk₂ U).comp j := RingHom.ext hι
  have e2 : ι d * z = ultrapowerMk₂ U fun φ => algebraMap K E (φ d * w φ) := by
    rw [hz, hι, ← map_mul]
    congr 1
    funext φ
    simp
  rw [e1, e2, ← hom_eval₂, ultrapower_eq_zero_iff] at h0
  obtain ⟨r, hr⟩ := hU.2 h (fun φ => φ d * w φ) hm hsep (h0.mono fun φ e => by
    apply (algebraMap K E).injective
    have := hom_eval₂ h j (Pi.evalRingHom (fun _ => E) φ) (fun φ => algebraMap K E (φ d * w φ))
    rw [eval_map, hom_eval₂, map_zero]
    exact this.symm.trans e)
  have e3 : ι r = ι d * z := by
    rw [e2, hι, ultrapower_eq_iff]
    exact hr.mono fun φ e => congrArg _ e
  have d1 : ι d ≠ 0 := fun e => d0 (hi (e.trans (map_zero ι).symm))
  exact (hF z).2 ⟨r, d, by rw [e3, mul_div_cancel_left₀ _ d1]⟩

theorem haranTiedRootSpecialization_of_genericUltrafilter (hS : HilbertianFields.GenericallySeparableIffSeparable) (hG : HilbertianFields.GenericUltrafilterExists) (hM : HilbertianFields.RootlessSpecializationsManyVariables) (hA : HilbertianFields.AlgebraicallyClosedInUltrapower) (hL : HilbertianFields.MonicLiftOfScaledMinpoly) (hO : HilbertianFields.MemAdjoinOfFixedByStabilizer) (hI : HilbertianFields.ConjugateCombinationsAlgebraicIndependent)
    (hB : HilbertianFields.PolynomialRootOfIndependentParameters) : HilbertianFields.HaranTiedRootSpecialization := by
  intro K E _ _ _ _ K' _ L H g hN g0 hH
  obtain ⟨inf, hR⟩ := hM K hN
  haveI : Infinite E := Infinite.of_injective _ (algebraMap K E).injective
  let b := Module.finBasis K K'
  set n := Module.finrank K K'
  obtain ⟨U, hU⟩ := hG K _ (hR n)
  obtain ⟨ι, hι⟩ : ∃ ι : MvPolynomial (Fin n) K →ₐ[K] FieldUltrapower₂ U E, ∀ r, ι r = ultrapowerMk₂ U fun φ => algebraMap K E (φ r) :=
    ⟨(Ideal.Quotient.mkₐ K (ultrafilterNullIdeal₈ U E)).comp (Pi.algHom K _ fun φ => (Algebra.ofId K E).comp φ), fun _ => rfl⟩
  have hi : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun r e => by
    by_contra r0
    rw [hι, ultrapower_eq_zero_iff] at e
    obtain ⟨φ, h1, h2⟩ := (e.and (hU.1 r r0)).exists
    exact h2 ((map_eq_zero _).1 h1)
  let s : Fin n → FieldUltrapower₂ U E := fun i => ι (MvPolynomial.X i)
  have es : MvPolynomial.aeval s = ι := MvPolynomial.algHom_ext fun i => by simp [s]
  have hs : AlgebraicIndependent K s := by
    rw [algebraicIndependent_iff_injective_aeval, es]; exact hi
  let F := adjoin K (Set.range s)
  have hF : ∀ z, z ∈ F ↔ ∃ a b, z = ι a / ι b := fun z => by
    rw [mem_adjoin_range_iff, es]
  have hF' : ∀ z ∈ F, ∃ w : _ → K, z = ultrapowerMk₂ U fun i => algebraMap K E (w i) := fun z hz => by
    obtain ⟨p, q, rfl⟩ := (hF z).1 hz
    by_cases q0 : q = 0
    · exact ⟨0, by rw [q0, map_zero, div_zero, eq_comm, ultrapower_eq_zero_iff]; simp⟩
    refine ⟨fun φ => φ p / φ q, ?_⟩
    rw [div_eq_iff (fun e => q0 (hi (e.trans (map_zero ι).symm))), hι, hι, ← map_mul, ultrapower_eq_iff]
    exact (hU.1 q q0).mono fun φ e => by
      change _ = algebraMap K E _ * algebraMap K E _
      rw [← map_mul, div_mul_cancel₀ _ e]
  obtain ⟨hT, hsp⟩ := hI K E (FieldUltrapower₂ U E) K' n b s hs
  let t : (MvPolynomial (Fin n) K →ₐ[K] K) → K' := fun φ => ∑ i, φ (MvPolynomial.X i) • b i
  have eT : ∀ σ : K' →ₐ[K] E, ∑ i, σ (b i) • s i = ultrapowerMk₂ U fun φ => σ (t φ) := fun σ => by
    have : (fun φ => σ (t φ)) = ∑ i, σ (b i) • fun φ : MvPolynomial (Fin n) K →ₐ[K] K =>
        algebraMap K E (φ (MvPolynomial.X i)) := by
      funext φ
      simp [t, Algebra.smul_def, mul_comm]
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show s i = _ from hι _]
    exact ((Ideal.Quotient.mkₐ E (ultrafilterNullIdeal₈ U E)).toLinearMap.map_smul _ _).symm
  have hE : ∀ e : E, IsSeparable F (algebraMap E (FieldUltrapower₂ U E) e) := fun e => IsSeparable.tower_top F
      ((Algebra.IsSeparable.isSeparable K e).map (IsScalarTower.toAlgHom K E _) (algebraMap E _).injective)
  have ht : IsSeparable F (∑ i, K'.val (b i) • s i) := by
    refine mem_separableClosure_iff.1 (sum_mem fun i _ => ?_)
    rw [Algebra.smul_def]
    exact mul_mem (mem_separableClosure_iff.2 (hE _))
      ((separableClosure F (FieldUltrapower₂ U E)).algebraMap_mem ⟨s i, subset_adjoin _ _ ⟨i, rfl⟩⟩)
  have tr := hT.transcendental K'.val
  by_contra hc
  have hg : ∀ᶠ φ in U, g.eval (t φ : E) ≠ 0 := Ultrafilter.eventually_not.2 fun e => by
    refine tr ⟨g, g0, ?_⟩
    rw [eT, aeval_ultrapower, ultrapower_eq_zero_iff]
    exact e
  have h1 : ∀ᶠ φ in U, ∃ h ∈ (H : Set E[X][X]), ∃ x, h.evalEval (t φ : E) x = 0 ∧
      (∀ a : Gal(E/K), (∀ y ∈ L, a y = y) → (∀ c : Gal(E/K), (∃ y ∈ K', c y ≠ y) → a (c x) = c x) → a x = x) ∧
      ¬ ∃ P : E[X], h.IsRoot P ∧ x = P.eval (t φ : E) := hg.mono fun φ e => by
    by_contra hn
    exact hc ⟨t φ, (t φ).2, e, fun h hh x r a => by_contra fun q => hn ⟨h, hh, x, r, a, q⟩⟩
  obtain ⟨h, hh, h2⟩ := (Ultrafilter.eventually_exists_mem_iff H.finite_toSet).1 h1
  obtain ⟨x, hx⟩ := h2.choice
  obtain ⟨hm, hsep, hco⟩ := hH h hh
  have hroot : aevalAeval (∑ i, K'.val (b i) • s i) (ultrapowerMk₂ U x) h = 0 := by
    rw [eT, aevalAeval_ultrapower, ultrapower_eq_zero_iff]
    exact hx.mono fun φ e => e.1
  have xs : IsSeparable F (ultrapowerMk₂ U x) := isSeparable_root_of_transcendental hS F _ _ h ht tr hsep hroot
  let Y : Set (FieldUltrapower₂ U E) := {y | ∃ c : _ → Gal(E/K), (∀ᶠ φ in U, ∃ y ∈ K', c φ y ≠ y) ∧ y = ultrapowerMk₂ U fun φ => c φ (x φ)}
  have hY : ∀ y ∈ Y, minpoly F y = minpoly F (ultrapowerMk₂ U x) := by
    rintro y ⟨c, -, rfl⟩
    obtain ⟨τ, hτ⟩ := exists_algEquiv_ultrapower_termwise U F hF' c
    rw [← hτ, minpoly.algEquiv_eq]
  have Yf : Y.Finite := ((minpoly F (ultrapowerMk₂ U x)).rootSet_finite (FieldUltrapower₂ U E)).subset fun y hy => by
    refine mem_rootSet'.2 ⟨((minpoly.monic xs.isIntegral).map _).ne_zero, ?_⟩
    rw [← hY y hy]
    exact minpoly.aeval _ _
  have h3 : ultrapowerMk₂ U x ∈ adjoin F (Y ∪ algebraMap E (FieldUltrapower₂ U E) '' L) := by
    refine hO F _ (termwiseGaloisSubgroup U F) _ _ (fun z zs zf => ?_) (Yf.union (L.finite_toSet.image _)) ?_ xs ?_
    · obtain ⟨w, hw⟩ := fixed U F hF' z zf
      exact (⊥ : IntermediateField F (FieldUltrapower₂ U E)).algebraMap_mem ⟨z, mem_of_isSeparable_generic_ultrapower hL U hU ι hι hi F hF w z hw zs⟩
    · rintro y (hy | ⟨e, -, rfl⟩)
      · rw [IsSeparable, hY y hy]; exact xs
      · exact hE e
    · rintro τ ⟨a, ha⟩ hτ
      have a1 : ∀ᶠ φ in U, ∀ y ∈ L, a φ y = y := (eventually_all_finset L).2 fun y hy => by
        have := hτ _ (.inr ⟨y, hy, rfl⟩)
        exact (ultrapower_eq_iff U _ _).1 ((ha fun _ => y).symm.trans this)
      have a2 : ∀ᶠ φ in U, ∀ c : Gal(E/K), (∃ y ∈ K', c y ≠ y) → a φ (c (x φ)) = c (x φ) := by
        by_contra hn
        have : ∀ᶠ φ in U, ∃ c : Gal(E/K), (∃ y ∈ K', c y ≠ y) ∧ a φ (c (x φ)) ≠ c (x φ) :=
          (Ultrafilter.eventually_not.2 hn).mono fun φ e => by
            by_contra q
            exact e fun c hc => by_contra fun r => q ⟨c, hc, r⟩
        obtain ⟨c, hc⟩ := this.choice
        have e := hτ _ (.inl ⟨c, hc.mono fun φ e => e.1, rfl⟩)
        rw [ha, ultrapower_eq_iff] at e
        obtain ⟨φ, e1, e2⟩ := (e.and hc).exists
        exact e2.2 e1
      rw [ha, ultrapower_eq_iff]
      filter_upwards [hx, a1, a2] with φ e1 e2 e3 using e1.2.1 _ e2 e3
  let Z := adjoin E ((Set.range fun σ : K' →ₐ[K] E => ∑ i, σ (b i) • s i) ∪ Y)
  have FZ : F ≤ Z.restrictScalars K := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact (Submodule.span_le (p := Z.toSubalgebra.toSubmodule)).2 (fun y hy => subset_adjoin _ _ (.inl hy)) (hsp i))
  have h4 : ultrapowerMk₂ U x ∈ Z := by
    refine (adjoin_le_iff (T := extendScalars FZ)).2 ?_ h3
    rintro y (hy | ⟨e, -, rfl⟩)
    · exact subset_adjoin E _ (.inr hy)
    · exact Z.algebraMap_mem e
  obtain ⟨P, hP, e⟩ := hB E (FieldUltrapower₂ U E) _ _ K'.val Y (ultrapowerMk₂ U x) h (hA _ E U) hT (by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨σ, hσ⟩ := (Ultrafilter.eventually_exists_iff (f := U)
      (P := fun (σ : K' →ₐ[K] E) φ => ∀ y : K', c φ y = σ y)).1
      (Eventually.of_forall fun φ => ⟨(c φ : E →ₐ[K] E).comp K'.val, fun _ => rfl⟩)
    obtain ⟨φ₀, ⟨y, yK, hy⟩, h0⟩ := (hc.and hσ).exists
    refine ⟨σ, fun q => hy ((h0 ⟨y, yK⟩).trans (by rw [q]; rfl)), h.map (mapRingHom (c φ₀ : E →+* E)), hm.map _, ?_⟩
    rw [eT, aevalAeval_ultrapower, ultrapower_eq_zero_iff]
    filter_upwards [hx, hσ] with φ e1 e2
    have : h.map (mapRingHom (c φ₀ : E →+* E)) = h.map (mapRingHom (c φ : E →+* E)) := by
      ext i j
      simp only [coeff_map, coe_mapRingHom]
      exact (h0 ⟨_, hco i j⟩).trans (e2 ⟨_, hco i j⟩).symm
    rw [this, ← e2]
    exact (map_mapRingHom_evalEval (c φ : E →+* E) h _ _).trans (by rw [e1.1, map_zero])) h4 hm hroot
  rw [eT, aeval_ultrapower, ultrapower_eq_iff] at e
  obtain ⟨φ, e1, e2⟩ := (e.and hx).exists
  exact e2.2.2 ⟨P, hP, e1⟩

end HilbertianFields.HilbertianProofs
