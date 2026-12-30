import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.CommonZero

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField Matrix
theorem is1_frac {R M M' : Type} [CommRing R] [Field M] [Field M'] (φ : R →+* M) (φ' : R →+* M') (hk : ∀ p, φ p = 0 ↔ φ' p = 0)
    (hs : ∀ z, ∃ a b, z = φ a / φ b) (hs' : ∀ z, ∃ a b, z = φ' a / φ' b) : ∃ θ : M ≃+* M', ∀ p, θ (φ p) = φ' p := by
  let S := R ⧸ RingHom.ker φ
  let _ : Algebra S M := (RingHom.kerLift φ).toAlgebra
  let _ : Algebra S M' := (Ideal.Quotient.lift (RingHom.ker φ) φ' fun p hp => (hk p).1 hp).toAlgebra
  have : FaithfulSMul S M := (faithfulSMul_iff_algebraMap_injective S M).2 (RingHom.kerLift_injective φ)
  have : FaithfulSMul S M' := (faithfulSMul_iff_algebraMap_injective S M').2
    (RingHom.lift_injective_of_ker_le_ideal _ _ fun p hp => (hk p).2 hp)
  have : IsFractionRing S M := IsFractionRing.of_field S M fun z => by
    obtain ⟨a, b, e⟩ := hs z
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b, e⟩
  have : IsFractionRing S M' := IsFractionRing.of_field S M' fun z => by
    obtain ⟨a, b, e⟩ := hs' z
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b, e⟩
  exact ⟨(IsLocalization.algEquiv (nonZeroDivisors S) M M').toRingEquiv, fun p =>
    (IsLocalization.algEquiv (nonZeroDivisors S) M M').commutes (Ideal.Quotient.mk _ p)⟩
theorem comp_mem_formCurvePoints_map_iff {k K m : Type} [Field k] [Field K] [Fintype m] (σ : k ≃+* K) (F : MvPolynomial (m ⊕ m) k) (y : m → k) :
    (σ ∘ y) ∈ FormCurvePoints (map (σ : k →+* K) F) ↔ y ∈ FormCurvePoints F := by
  have h1 : ∀ a : m → k, (σ ∘ a) ⬝ᵥ (σ ∘ y) = 0 ↔ a ⬝ᵥ y = 0 := fun a => by
    rw [← σ.map_eq_zero_iff (x := a ⬝ᵥ y)]
    simp [dotProduct, map_sum]
  have h2 : ∀ a b : m → k, eval (Sum.elim (σ ∘ a) (σ ∘ b)) (map (σ : k →+* K) F) = 0 ↔ eval (Sum.elim a b) F = 0 := fun a b => by
    rw [← σ.map_eq_zero_iff (x := eval _ F), ← Sum.comp_elim]
    exact Eq.congr_left (map_eval (σ : k →+* K) _ F).symm
  have hs : Function.Surjective fun a : m → k => σ ∘ a := σ.surjective.comp_left
  refine and_congr (not_congr ?_) ?_
  · simp [funext_iff]
  · rw [hs.forall₂]
    simp only [h1, h2]
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {T : BranchedGaloisCover k Q} {h : ℕ} {ω : Fin h → T.KK}
theorem is1_rel (H : placesConstantsAndValues T) (hh : 2 ≤ h) (hω : LinearIndependent k ω) (p : MvPolynomial (Fin h × Fin h) k) :
    aeval (fun x => ω x.1 / ω x.2) p = 0 ↔ ∀ y, (∃ P, Im T ω P y) → (∀ i, y i ≠ 0) → eval (fun x => y x.1 / y x.2) p = 0 := by
  have key : ∀ P y, Im T ω P y → (∀ i, y i ≠ 0) → hasValueAtPlace₂ P (aeval (fun x => ω x.1 / ω x.2) p) (eval (fun x => y x.1 / y x.2) p) := by
    rintro P y ⟨-, z, hz⟩ hy
    refine cg_aeval (fun x => ?_) p
    have h1 := valuation_eq_one_of_hasValueAtPlace (hz x.1) (hy _)
    have h0 : z ≠ 0 := by rintro rfl; simp at h1
    have := hasValueAtPlace_mul (hz x.1) (hasValueAtPlace_inv (hz x.2) (hy _))
    rwa [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ h0] at this
  refine ⟨fun e y ⟨P, hy⟩ h0 => (value_eq_zero_iff_valuation_lt_one (key P y hy h0)).2 (by simp [e]), fun hp => ?_⟩
  have hij : (⟨0, by omega⟩ : Fin h) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨P, hP⟩ := exists_place_regular_of_finite H (algebraMap_ne_div_of_linearIndependent hω hij) ((Set.finite_range fun x : Fin h × Fin h => ω x.1 / ω x.2).insert (1 / aeval (fun x => ω x.1 / ω x.2) p))
  obtain ⟨y, hy⟩ := exists_linearSystem_image_at_place H hh hω.ne_zero P
  have h0 : ∀ i, y i ≠ 0 := fun i e => by
    obtain ⟨j, hj⟩ := (dotProduct_eq_zero_iff_valuation_sum_lt hy (Pi.single i 1)).1 (by simpa using e)
    have e1 : ∑ l, (Pi.single i 1 : Fin h → k) l • ω l = ω i := by simp [Pi.single_apply]
    rw [e1] at hj
    exact ((valuation_lt_iff_eq_zero_or_div_notMem (hω.ne_zero j)).1 hj).elim (hω.ne_zero i) fun h1 => h1 (hP (Or.inr ⟨(j, i), rfl⟩))
  have h2 := (value_eq_zero_iff_valuation_lt_one (key P y hy h0)).1 (hp y ⟨P, hy⟩ h0)
  rw [← map_one P.1.valuation] at h2
  exact ((valuation_lt_iff_eq_zero_or_div_notMem one_ne_zero).1 h2).resolve_right fun h3 => h3 (hP (Or.inl rfl))
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem is1_gen {M : IntermediateField k T.KK} (e : rt T ω = M) : ∃ φ : MvPolynomial (Fin h × Fin h) k →+* M,
    (∀ p, (φ p).1 = aeval (fun x => ω x.1 / ω x.2) p) ∧ ∀ z, ∃ a b, z = φ a / φ b := by
  subst e
  have e : rt T ω = IntermediateField.adjoin k (Set.range fun x : Fin h × Fin h => ω x.1 / ω x.2) := by
    unfold rt; congr 1; ext z; simp [eq_comm]
  have hm : ∀ p : MvPolynomial (Fin h × Fin h) k, aeval (fun x => ω x.1 / ω x.2) p ∈ rt T ω := fun p => by
    rw [e, IntermediateField.mem_adjoin_range_iff]; exact ⟨p, 1, by simp⟩
  refine ⟨(aeval (R := k) fun x : Fin h × Fin h => ω x.1 / ω x.2).toRingHom.codRestrict (rt T ω) hm, fun _ => rfl, fun z => ?_⟩
  obtain ⟨a, b, h1⟩ := (IntermediateField.mem_adjoin_range_iff k _ z.1).1 (e.le z.2)
  exact ⟨a, b, Subtype.ext h1⟩
theorem is1_of : allTowerSecondProperty → allTowerFirstProperty₂ → limitTowerFirstIsomorphism := fun H HZ k _ _ _ Q _ _ _ _ _ _ T G _ _ r h ω ω' ρ ρ' F σ κ hh hL hL' e e' hρ => by
  have H := placesConstantsAndValues_of_allTower T H
  have z1 := (HZ k Q T G r h ω ρ F hh hL).1
  have z2 := (HZ k Q T G r h ω' ρ' _ hh hL').1
  obtain ⟨φ, h1, s1⟩ := is1_gen e
  obtain ⟨ψ, h2, s2⟩ := is1_gen e'
  have hs : Function.Surjective fun a : Fin h → k => σ ∘ a := σ.surjective.comp_left
  obtain ⟨θ, hθ⟩ := is1_frac φ (ψ.comp (map (σ : k →+* k))) (fun p => by
    rw [Subtype.ext_iff, Subtype.ext_iff, RingHom.comp_apply, h1, h2]
    refine (is1_rel H hh hL.1 p).trans (Iff.trans ?_ (is1_rel H hh hL'.1 _).symm)
    refine Iff.trans ?_ hs.forall.symm
    refine forall_congr' fun y => imp_congr ?_ (imp_congr (by simp) ?_)
    · exact (Set.ext_iff.1 z1 y).symm.trans ((comp_mem_formCurvePoints_map_iff σ F y).symm.trans (Set.ext_iff.1 z2 _))
    · rw [← σ.map_eq_zero_iff]
      refine Eq.congr_left ((map_eval (σ : k →+* k) _ p).trans ?_)
      congr 2
      ext x
      simp) s1 (fun z => by
    obtain ⟨a, b, h3⟩ := s2 z
    obtain ⟨a, rfl⟩ := map_surjective (σ : k →+* k) σ.surjective a
    obtain ⟨b, rfl⟩ := map_surjective (σ : k →+* k) σ.surjective b
    exact ⟨a, b, h3⟩)
  have hθ' : ∀ p, (θ (φ p)).1 = aeval (fun x => ω' x.1 / ω' x.2) (map (σ : k →+* k) p) := fun p => by rw [hθ, RingHom.comp_apply, h2]
  let Rl : T.KK → T.KK → Prop := fun x x' => ∃ z : fx k T.af r.ker, z.1 = x ∧ (θ z).1 = x'
  have rc : ∀ c, Rl (algebraMap k _ c) (algebraMap k _ (σ c)) := fun c => ⟨φ (C c), by simp [h1], by simp [hθ']⟩
  have rx : ∀ i j, Rl (ω i / ω j) (ω' i / ω' j) := fun i j => ⟨φ (X (i, j)), by simp [h1], by simp [hθ']⟩
  have ra : ∀ {a a' b b'}, Rl a a' → Rl b b' → Rl (a + b) (a' + b') := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a + b, rfl, by rw [map_add]; rfl⟩
  have rm : ∀ {a a' b b'}, Rl a a' → Rl b b' → Rl (a * b) (a' * b') := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, by rw [map_mul]; rfl⟩
  have rd : ∀ {a a' b b'}, Rl a a' → Rl b b' → Rl (a / b) (a' / b') := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a / b, rfl, by rw [map_div₀]; rfl⟩
  have ru : ∀ {a a'} (z : fx k T.af r.ker), Rl a a' → z.1 = a → (θ z).1 = a' := by
    rintro _ _ z ⟨a, rfl, rfl⟩ h3; rw [Subtype.ext h3]
  refine ⟨θ, ⟨fun c => Subtype.ext (ru _ (rc c) rfl), fun q y z hz => ru z ?_ hz⟩, fun i j z hz => ru z (rx i j) hz⟩
  have r1 : ∀ i j, Rl (T.af q (ω i) / ω j) (T.af (κ q) (ω' i) / ω' j) := fun i j => by
    rw [hL.2.1, hL'.2.1, hρ, Finset.sum_div, Finset.sum_div]
    induction (Finset.univ : Finset (Fin h)) using Finset.induction_on with
    | empty => simpa using rc 0
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl, Algebra.smul_def, Algebra.smul_def, mul_div_assoc, mul_div_assoc]
      exact ra (rm (rc _) (rx l j)) ih
  have r2 : ∀ p, Rl (T.af q (φ p)) (T.af (κ q) (θ (φ p))) := fun p => by
    rw [h1, hθ']
    induction p using MvPolynomial.induction_on with
    | C c => rw [map_C, aeval_C, aeval_C, T.lin.1, T.lin.1]; exact rc c
    | add p p' hp hp' => simp only [map_add]; exact ra hp hp'
    | mul_X p x hp =>
      simp only [map_mul, map_X, aeval_X, map_div₀]
      have := rd (r1 x.1 x.1) (r1 x.2 x.1)
      rw [div_div_div_cancel_right₀ (hL.1.ne_zero _), div_div_div_cancel_right₀ (hL'.1.ne_zero _)] at this
      exact rm hp this
  obtain ⟨a, b, rfl⟩ := s1 y
  have := rd (r2 a) (r2 b)
  rw [← map_div₀, ← map_div₀] at this
  rw [map_div₀ θ]
  exact this
end ProPGrothendieck.SurfaceActionLimitTower.C
