import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part23
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Polynomial ProPGrothendieck.CurveTowers.S
open ProPGrothendieck.CurveTowers.W.X (IsGluedSection)
variable {p : ℕ} {Y : S.CharPTower p}
theorem mem_valuationSubring_of_ev {W : ValuationSubring Y.E} (w : IsPlaceTrivialOnConstants Y.k W) {a c} (h : Y.HasValueAtPlace₈ W a c) : a ∈ W := by
  have := add_mem ((W.valuation_le_one_iff _).1 h.le) (w.2 _ (isAlgebraic_algebraMap c))
  rwa [sub_add_cancel] at this
theorem exists_max_coordinate_valuation_section_le (hp : p.Prime) (hk : ∀ c : Y.k, ∃ n ≠ 0, c ^ p ^ n = c) {K : Type} [Field K] (κ : Y.E →+* K) (V : ValuationSubring K) {G : Set Y.E} (fG : G.Finite) {w : Y.E} (wG : w ∈ G) (w0 : w ≠ 0)
    {j h} (ag : IsGluedSection Y G j h) : ∃ y ∈ G, y ≠ 0 ∧ (∀ z ∈ G, V.valuation (κ z) ≤ V.valuation (κ y)) ∧ V.valuation (κ h) ≤ V.valuation (κ y) ^ p ^ j := by
  obtain ⟨y, yG, mx⟩ := Set.exists_max_image G (fun z => V.valuation (κ z)) fG ⟨w, wG⟩
  have y0 : y ≠ 0 := fun o => by
    have := mx w wG
    simp only [o, map_zero, le_zero_iff, map_eq_zero] at this
    exact w0 this
  have ky : 0 < V.valuation (κ y) := (Valuation.pos_iff _).2 (by simpa using y0)
  have dm : ∀ z ∈ G, z / y ∈ V.comap κ := fun z o => by
    rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ ky]; exact mx z o
  have : h / y ^ p ^ j ∈ V.comap κ := by
    by_cases o : V.comap κ = ⊤
    · exact o.ge trivial
    · exact (ag _ (isPlace_of_ne_top_of_algebraic_over_prime_field hp hk o) y yG y0 dm).1
  rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff, map_div₀, map_div₀, map_pow, map_pow, div_le_one₀ (pow_pos ky _)] at this
  exact ⟨y, yG, y0, mx, this⟩
theorem exists_section_pow_mem_productSumsSubgroup (s1 : S1) (hp : p.Prime) (hk : ∀ c : Y.k, ∃ n ≠ 0, c ^ p ^ n = c) {G : Set Y.E} (fG : G.Finite) {y' z' : Y.E} (yG : y' ∈ G) (zG : z' ∈ G) (tr : Transcendental Y.k (y' / z'))
    {j h} (ag : IsGluedSection Y G j h) : ∃ a, h ^ p ^ a ∈ productSumsSubgroup G (p ^ (j + a)) := by
  have := Fact.mk hp
  have z0 : z' ≠ 0 := fun o => tr (by simpa [o] using isAlgebraic_zero)
  obtain ⟨T, hT⟩ : ∃ T : Set Y.E[X], T = (C · * X) '' G := ⟨_, rfl⟩
  obtain ⟨A, _, _, i, ii, ai, ht, s, es⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra Y.k A) (i : A →ₐ[Y.k] Y.E[X]), Function.Injective i ∧ Algebra.adjoin Y.k (i ⁻¹' (insert (C h * X ^ p ^ j) T)) = ⊤ ∧
      (∀ z ∈ T, ∃ t, i t = z) ∧ ∃ s, i s = C h * X ^ p ^ j :=
    ⟨Algebra.adjoin Y.k (insert (C h * X ^ p ^ j) T), _, _, Subalgebra.val _, Subtype.val_injective, Algebra.adjoin_adjoin_coe_preimage, fun z o => ⟨⟨z, Algebra.subset_adjoin (.inr o)⟩, rfl⟩,
      ⟨_, Algebra.subset_adjoin (.inl rfl)⟩, rfl⟩
  subst hT
  replace ht : ∀ m ∈ G, ∃ t, i t = C m * X := fun m o => ht _ ⟨m, o, rfl⟩
  rw [show i ⁻¹' (insert (C h * X ^ p ^ j) ((C · * X) '' G)) = insert s (i ⁻¹' ((C · * X) '' G)) by ext t; simp [← es, ii.eq_iff]] at ai
  let K := FractionRing Y.E[X]
  let ι : A →+* K := (algebraMap Y.E[X] K).comp i
  have ιi : Function.Injective ι := (IsFractionRing.injective Y.E[X] K).comp ii
  let κ : Y.E →+* K := (algebraMap Y.E[X] K).comp C
  have bd : ∀ V : ValuationSubring K, ∃ t ∈ i ⁻¹' ((C · * X) '' G), V.valuation (ι s) ≤ V.valuation (ι t) ^ p ^ j := fun V => by
    obtain ⟨y, m, -, -, le⟩ := exists_max_coordinate_valuation_section_le hp hk κ V fG zG z0 ag
    obtain ⟨t, e⟩ := ht y m
    refine ⟨t, ⟨y, m, e.symm⟩, ?_⟩
    rw [show ι s = κ h * algebraMap Y.E[X] K X ^ p ^ j by simp [ι, κ, es], show ι t = κ y * algebraMap Y.E[X] K X by simp [ι, κ, e], map_mul, map_mul, mul_pow, map_pow]
    exact mul_le_mul_left le _
  have vz : ∀ F : A →ₐ[Y.k] Y.k, (∀ t ∈ i ⁻¹' ((C · * X) '' G), F t = 0) → F s = 0 := fun F c => by
    obtain ⟨V, -, a2, a3⟩ := exists_valuationSubring_over_point₂ ι ιi F
    obtain ⟨t, m, le⟩ := bd V
    by_contra n
    rw [a3 s n] at le
    exact (le.trans_lt (pow_lt_one₀ (by simp) (a2 t (c t m)) (pow_ne_zero j hp.ne_zero))).false
  obtain ⟨a, ha⟩ := exists_pow_prime_pow_mem_subring_closure s1 hk ((fG.image _).preimage ii.injOn) ai (by
      obtain ⟨Q, mo, ev⟩ := isIntegralElem_of_forall_valuationSubring_mem (ι.comp (Subring.closure (i ⁻¹' ((C · * X) '' G))).subtype) (x := ι s) fun V hV => by
        obtain ⟨t, m, le⟩ := bd V
        exact (V.valuation_le_one_iff _).1 (le.trans (pow_le_one' ((V.valuation_le_one_iff _).2 (hV ⟨t, Subring.subset_closure m⟩)) _))
      exact ⟨Q, mo, ιi (by rw [map_zero, hom_eval₂]; exact ev)⟩) fun F F' σ o => by
    by_cases c : ∀ t ∈ i ⁻¹' ((C · * X) '' G), F t = 0
    · rw [vz F c, vz F' fun t m => by rw [o t m, c t m, map_zero], map_zero]
    push Not at c
    obtain ⟨t₀, m₀, z⟩ := c
    obtain ⟨y, m, e₀⟩ := id m₀
    replace e₀ : i t₀ = C y * X := e₀.symm
    have y0 : y ≠ 0 := fun q => z (by rw [ii (e₀.trans (by simp [q]) : _ = i 0), map_zero])
    obtain ⟨m₁, mG, li⟩ : ∃ m₁ ∈ G, ∀ c : Y.k, m₁ ≠ c • y := (forall_ne_smul_or_of_transcendental_div tr y).elim (fun q => ⟨_, yG, q⟩) fun q => ⟨_, zG, q⟩
    obtain ⟨t₁, e₁⟩ := ht _ mG
    have z' : F' t₀ ≠ 0 := by rw [o t₀ m₀]; simpa using z
    obtain ⟨W, w, ev⟩ := exists_place_over_cone_point i ii F e₀ e₁ z li
    obtain ⟨W', w', ev'⟩ := exists_place_over_cone_point i ii F' e₀ e₁ z' li
    have v1 : ∀ u t, i t = C u * X → Y.HasValueAtPlace₈ W (u / y) (F t / F t₀) := fun u t e => by simpa [CharPTower.HasValueAtPlace₈] using ev u t 1 (by simpa using e)
    have v1' : ∀ u t, i t = C u * X → Y.HasValueAtPlace₈ W' (u / y) (F' t / F' t₀) := fun u t e => by simpa [CharPTower.HasValueAtPlace₈] using ev' u t 1 (by simpa using e)
    have := (ag W w y m y0 fun u q => let ⟨t, e⟩ := ht u q; mem_valuationSubring_of_ev w (v1 u t e)).2 W' σ w' (fun u q a r => by
      obtain ⟨t, e⟩ := ht u q
      rw [eq_of_value_at_place w r (v1 u t e), map_div₀, ← o t ⟨u, q, e.symm⟩, ← o t₀ m₀]
      exact v1' u t e) _ (ev h s _ es)
    have e2 := eq_of_value_at_place w' this (ev' h s _ es)
    rw [map_div₀, map_pow, ← o t₀ m₀, div_left_inj' (pow_ne_zero _ z')] at e2
    exact e2.symm
  refine ⟨a, ?_⟩
  have b : i (s ^ p ^ a) ∈ Subring.closure ((C · * X) '' G) :=
    Subring.mem_comap.1 ((Subring.closure_le (t := (Subring.closure _).comap i.toRingHom)).2 (fun _ o => Subring.mem_comap.2 (Subring.subset_closure o)) ha)
  have := coeff_mem_productSumsSubgroup_of_mem_closure b (p ^ (j + a))
  (simp only [map_pow] at this; (first | rewrite [es] at this | erw [es] at this | simp only [es] at this | skip); (first | rewrite [mul_pow] at this | erw [mul_pow] at this | simp only [mul_pow] at this | skip); (first | rewrite [← C_pow] at this | erw [← C_pow] at this | simp only [← C_pow] at this | skip); (first | rewrite [← pow_mul] at this | erw [← pow_mul] at this | simp only [← pow_mul] at this | skip); (first | rewrite [← pow_add] at this | erw [← pow_add] at this | simp only [← pow_add] at this | skip); (first | rewrite [coeff_C_mul_X_pow] at this | erw [coeff_C_mul_X_pow] at this | simp only [coeff_C_mul_X_pow] at this | skip); (first | rewrite [if_pos rfl] at this | erw [if_pos rfl] at this | simp only [if_pos rfl] at this | skip); assumption)
end ProPGrothendieck.CurveTowers.W
