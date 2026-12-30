import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Polynomial AbsoluteGrothendieck
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t : Ω}
variable (K t) in
def tripodPlaces : Set (ValuationSubring K⟮t⟯) := {W | (∀ c, algebraMap K _ c ∈ W) ∧ ((AdjoinSimple.gen K t)⁻¹ ∉ W ∨ (AdjoinSimple.gen K t)⁻¹⁻¹ ∉ W ∨ (1 - AdjoinSimple.gen K t)⁻¹ ∉ W)}
theorem existsUnique_valuationSubring_inv_notMem (n : Transcendental K t) {u : K⟮t⟯} (h : AdjoinSimple.gen K t ∈ K⟮u⟯) : ∃! V : ValuationSubring K⟮t⟯, (∀ c, algebraMap K _ c ∈ V) ∧ u⁻¹ ∉ V :=
  existsUnique_place_at_zero (fun a => n (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 (adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 a) h))))
    (top_unique (.trans (b := K⟮AdjoinSimple.gen K t⟯) (lift_injective _ (by simp)).le (adjoin_simple_le_iff.2 h)))
theorem existsUnique_places_zero_one_infty (n : Transcendental K t) : (∃! V : ValuationSubring K⟮t⟯, (∀ c, algebraMap K _ c ∈ V) ∧ (AdjoinSimple.gen K t)⁻¹ ∉ V) ∧
    (∃! V : ValuationSubring K⟮t⟯, (∀ c, algebraMap K _ c ∈ V) ∧ (AdjoinSimple.gen K t)⁻¹⁻¹ ∉ V) ∧ ∃! V : ValuationSubring K⟮t⟯, (∀ c, algebraMap K _ c ∈ V) ∧ (1 - AdjoinSimple.gen K t)⁻¹ ∉ V :=
  ⟨existsUnique_valuationSubring_inv_notMem n (mem_adjoin_simple_self K _), existsUnique_valuationSubring_inv_notMem n (by simpa using inv_mem (mem_adjoin_simple_self K (AdjoinSimple.gen K t)⁻¹)),
    existsUnique_valuationSubring_inv_notMem n (by simpa using sub_mem (one_mem _) (mem_adjoin_simple_self K (1 - AdjoinSimple.gen K t)))⟩
theorem finite_tripodPlaces (n : Transcendental K t) : (tripodPlaces K t).Finite := by
  obtain ⟨⟨a, -, a'⟩, ⟨b, -, b'⟩, c, -, c'⟩ := existsUnique_places_zero_one_infty n
  exact (Set.toFinite {a, b, c}).subset fun W h => h.2.imp (fun o => a' W ⟨h.1, o⟩) (.imp (fun o => b' W ⟨h.1, o⟩) fun o => c' W ⟨h.1, o⟩)
theorem mem_and_inv_mem_of_valuation_eq_one₂ {V : ValuationSubring Ω} {x : Ω} (h : V.valuation x = 1) : x ∈ V ∧ x⁻¹ ∈ V :=
  ⟨(V.valuation_le_one_iff _).1 h.le, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
theorem valuation_mul_one_sub_eq_one_of_notMem_tripodPlaces (n : Transcendental K t) {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) (h : V.comap (algebraMap K⟮t⟯ Ω) ∉ tripodPlaces K t) : V.valuation (t * (1 - t)) = 1 := by
  have h := not_or.1 (not_and.1 h fun c => v.2 _ (isAlgebraic_algebraMap c))
  have m : t ∈ V := by simpa using (not_or.1 h.2).1
  rw [map_mul, ((V.valuation_le_one_iff _).2 m).eq_of_not_lt fun o => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V t).1 o).elim (fun z => n (z ▸ isAlgebraic_zero)) h.1,
    ((V.valuation_le_one_iff _).2 (sub_mem (one_mem _) m)).eq_of_not_lt fun o => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 o).elim (fun z => n (sub_eq_zero.1 z ▸ isAlgebraic_one)) (not_or.1 h.2).2, one_mul]
theorem exists_commutator_notMem_nuS_tripod (p : ℕ) [Fact p.Prime] [CharZero K] [IsAlgClosed Ω] (n : Transcendental K t) (d : Algebra.trdeg K Ω = 1) (e : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) :
    ∃ x y : ProPGrothendieck.Ge K⟮t⟯, x * y * x⁻¹ * y⁻¹ ∉ NuS K⟮t⟯ (tripodPlaces K t) {p} := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have a := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K t) n
  obtain ⟨⟨m, hn⟩, hA, -, -, ψ, S, -, -, -, hS, hN⟩ := geometricGroup_comparison p K Ω _ _ ⟨fg_adjoin_of_finite (by simp), a.1, algebraicClosure_adjoin_transcendental_eq_bot n, a.2, finite_tripodPlaces n⟩
  obtain ⟨⟨a, a', -⟩, ⟨b, b', -⟩, c, c', -⟩ := existsUnique_places_zero_one_infty n
  obtain ⟨a, rfl⟩ := exists_place_constantExtension_comap_eq _ a (fun o => a'.2 (o.ge trivial)) a'.1
  obtain ⟨b, rfl⟩ := exists_place_constantExtension_comap_eq _ b (fun o => b'.2 (o.ge trivial)) b'.1
  obtain ⟨c, rfl⟩ := exists_place_constantExtension_comap_eq _ c (fun o => c'.2 (o.ge trivial)) c'.1
  have ab : a ≠ b := by
    rintro rfl
    exact (ValuationSubring.mem_or_inv_mem _ _).elim a'.2 b'.2
  have ac : a ≠ c := by
    rintro rfl
    simpa using Valuation.map_add_lt _ ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr a'.2)) ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr c'.2))
  have bc : b ≠ c := by
    rintro rfl
    have := sub_mem (one_mem _) ((ValuationSubring.mem_or_inv_mem _ _).resolve_right c'.2)
    rw [sub_sub_cancel] at this
    exact b'.2 (by rwa [inv_inv])
  obtain ⟨u, v, e⟩ := exists_commutator_not_inG_of_three_le_card (Ω := Ω) (pk p) hA hn (e.map fun f => f.comp (IsAlgClosure.equiv K (algebraicClosure K Ω) (AlgebraicClosure K)).toRingHom) S
    (Finset.two_lt_card.2 ⟨a, (hS a).2 ⟨a'.1, .inl a'.2⟩, b, (hS b).2 ⟨b'.1, .inr (.inl b'.2)⟩, c, (hS c).2 ⟨c'.1, .inr (.inr c'.2)⟩, ab, ac, bc⟩)
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out]
  exact ⟨ψ u, ψ v, fun h => e ((hN _).1 (by simpa using h))⟩
theorem exists_valuationSubring_inv_sub_notMem (n : Transcendental K t) (c : K) : ∃ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) ∧ (t - algebraMap K Ω c)⁻¹ ∉ V := by
  obtain ⟨W, w, -⟩ := (existsUnique_places_zero_one_infty (t := t - algebraMap K Ω c) fun a => n (by simpa using a.add (isAlgebraic_algebraMap c))).1
  obtain ⟨V, rfl⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := Ω) W
  exact ⟨V, w⟩
theorem valuation_aeval_lt_one_iff_eval_eq_zero {V : ValuationSubring Ω} (b : ∀ c, algebraMap K Ω c ∈ V) {c : K} (h : (t - algebraMap K Ω c)⁻¹ ∉ V) : t ∈ V ∧ ∀ q : K[X], V.valuation (aeval t q) < 1 ↔ q.eval c = 0 := by
  have m : t ∈ V := by simpa using add_mem ((V.mem_or_inv_mem _).resolve_right h) (b c)
  have l : ∀ q : K[X], V.valuation (aeval t ((X - C c) * q)) < 1 := fun q => by
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C]
    refine mul_lt_one_of_lt_of_le ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).2 (.inr h)) ((V.valuation_le_one_iff _).2 ?_)
    rw [aeval_eq_sum_range]; exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (b _) (pow_mem m i)
  refine ⟨m, fun q => ⟨fun o => ?_, fun o => let ⟨r, e⟩ := dvd_iff_isRoot.2 o; e ▸ l r⟩⟩
  obtain ⟨r, e⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := c)
  have := V.valuation.map_sub_lt o (l r)
  rw [← e, ← map_sub, sub_sub_cancel, aeval_C, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀] at this
  exact this.resolve_right (· (b _))
variable [IsAlgClosed K] [CharZero K] [IsAlgClosed Ω]
theorem exists_eq_aeval_of_forall_valuationSubring_mem (d : Algebra.trdeg K Ω = 1) (n : Transcendental K t) {y : Ω} (g : ∀ g : Ω ≃+* Ω, (∀ c, g (algebraMap K Ω c) = algebraMap K Ω c) → g t = t → g y = y)
    (h : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → t ∈ V → y ∈ V) : ∃ P : K[X], y = aeval t P := by
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K t) n).2
  have := isGalois_of_isAlgClosed_of_charZero K⟮t⟯
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K⟮t⟯) y).2 fun s => g s.toRingEquiv (s.restrictScalars K).commutes (s.commutes (AdjoinSimple.gen K t))
  obtain ⟨y, rfl⟩ := (RatFunc.algEquivOfTranscendental t n).surjective y
  have e := RatFunc.algEquivOfTranscendental_apply t n y
  refine ⟨y.num, e.trans ?_⟩
  rw [y.monic_denom.degree_le_zero_iff_eq_one.1 (not_lt.1 fun o => ?_), map_one, div_one]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root _ o.ne'
  obtain ⟨V, b, v⟩ := exists_valuationSubring_inv_sub_notMem n c
  obtain ⟨m, l⟩ := valuation_aeval_lt_one_iff_eval_eq_zero b v
  refine not_isUnit_X_sub_C c (y.isCoprime_num_denom.isUnit_of_dvd' (dvd_iff_isRoot.2 ((l _).1 ?_)) (dvd_iff_isRoot.2 hc))
  rw [← div_mul_cancel₀ (aeval t y.num) (b := aeval t y.denom) fun z => n ⟨_, y.denom_ne_zero, z⟩, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le ((l _).2 hc) ((V.valuation_le_one_iff _).2 (e ▸ h V b m))
def preservesFieldAndFourPlaces (t : Ω) (a : K) (τ : Ω ≃+* Ω) : Prop := (∀ c, ∃ c', τ (algebraMap K Ω c) = algebraMap K Ω c') ∧ (∀ g : Ω ≃+* Ω, (∀ c, g (algebraMap K Ω c) = algebraMap K Ω c) → g t = t → g (τ t) = τ t) ∧
  ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (τ t ∈ V → t ∈ V) ∧ ∀ c, c = 0 ∨ c = 1 ∨ c = a → τ (t - algebraMap K Ω c)⁻¹ ∈ V → (t - algebraMap K Ω c)⁻¹ ∈ V
theorem tripodFixed_key (d : Algebra.trdeg K Ω = 1) (n : Transcendental K t) {a : K} {τ : Ω ≃+* Ω} (h : preservesFieldAndFourPlaces t a τ) (h' : preservesFieldAndFourPlaces t a τ.symm) : τ (algebraMap K Ω a) = algebraMap K Ω a := by
  have n' : Transcendental K (τ t) := fun o => by
    obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := algebraicClosure K Ω)).2 ⟨_, mem_algebraicClosure_iff.2 o⟩
    obtain ⟨c', e'⟩ := h'.1 c
    rw [show algebraMap K Ω c = τ t from congrArg Subtype.val e, τ.symm_apply_apply] at e'
    exact n (e' ▸ isAlgebraic_algebraMap c')
  obtain ⟨P, hP⟩ := exists_eq_aeval_of_forall_valuationSubring_mem d n h.2.1 fun V b m => (h'.2.2 (V.comap (τ : Ω →+* Ω)) fun c => let ⟨c', e⟩ := h.1 c; show τ _ ∈ V from e ▸ b c').1 (show τ _ ∈ V by rwa [τ.apply_symm_apply])
  obtain ⟨Q, hQ⟩ := exists_eq_aeval_of_forall_valuationSubring_mem (y := t) d n' (fun g u v => τ.symm.injective (by
    simpa using h'.2.1 ((τ.trans g).trans τ.symm) (fun c => let ⟨c', e⟩ := h.1 c; τ.symm_apply_eq.2 (show g (τ _) = τ _ by rw [e, u])) (τ.symm_apply_eq.2 v))) fun V b => (h.2.2 V b).1
  have e : Q.comp P = X := transcendental_iff_injective.1 n (by rw [aeval_comp, ← hP, ← hQ, aeval_X])
  have e1 := congrArg natDegree e
  rw [natDegree_comp, natDegree_X] at e1
  obtain ⟨α, β, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.eq_one_of_mul_eq_one_left e1).le
  have k : ∀ c, c = 0 ∨ c = 1 ∨ c = a → ∀ c', τ (algebraMap K Ω c) = algebraMap K Ω c' → α * c + β = c' := fun c hc c' e => by
    obtain ⟨V, b, v⟩ := exists_valuationSubring_inv_sub_notMem n c
    have := ((valuation_aeval_lt_one_iff_eval_eq_zero b v).2 (C α * X + C β - C c')).1 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by
      rw [map_sub, ← hP, aeval_C, ← e, ← map_sub, ← map_inv₀]; exact mt ((h.2.2 V b).2 c hc) v)))
    simpa [sub_eq_zero] using this
  obtain ⟨c', e⟩ := h.1 a
  have k0 := k 0 (.inl rfl) 0 (by simp)
  have k1 := k 1 (.inr (.inl rfl)) 1 (by simp)
  rw [e, ← k a (.inr (.inr rfl)) c' e]
  congr 1
  linear_combination a * k1 + (1 - a) * k0
end
end ProPGrothendieck.HyperbolicCurves
