import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part14

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped Pointwise IntermediateField
section
variable {k Ω C : Type} [Field k] [Field Ω] [Algebra k Ω] [NormedField C] (ι : k →+* C) {V : ValuationSubring Ω} {x y : Ω}
theorem place_algebraMap_mem (h : IsPlaceTrivialOnConstants k V) (c : k) : algebraMap k Ω c ∈ V := h.2 _ (isAlgebraic_algebraMap c)
theorem place_of_ne_top_of_isAlgClosed [IsAlgClosed k] (h : V ≠ ⊤) (g : ∀ c : k, algebraMap k Ω c ∈ V) : IsPlaceTrivialOnConstants k V := ⟨h, fun x a => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible a.isIntegral))
  exact g c⟩
theorem place_residue_unique (h : IsPlaceTrivialOnConstants k V) {c d : k} (a : V.valuation (x - algebraMap k Ω c) < 1) (b : V.valuation (x - algebraMap k Ω d) < 1) : c = d := by
  by_contra n
  have e := Valuation.map_sub_lt _ b a
  rw [sub_sub_sub_cancel_left, ← map_sub, FinitelyGeneratedFields.valuation_eq_one_of_mem_of_inv_mem₉ V ((_root_.map_ne_zero _).2 (sub_ne_zero.2 n)) (place_algebraMap_mem h _) (by rw [← map_inv₀]; exact place_algebraMap_mem h _)] at e
  exact e.false
theorem mem_place_of_valuation_sub_lt_one₃ (h : IsPlaceTrivialOnConstants k V) {c : k} (a : V.valuation (x - algebraMap k Ω c) < 1) : x ∈ V := by
  simpa using add_mem ((V.valuation_le_one_iff _).1 a.le) (place_algebraMap_mem h c)
theorem placeValue_eq_of_valuation_sub_lt_one₃ (h : IsPlaceTrivialOnConstants k V) {c : k} (a : V.valuation (x - algebraMap k Ω c) < 1) : vl ι x V = ι c := by
  have e : ∃ c : k, V.valuation (x - algebraMap k Ω c) < 1 := ⟨c, a⟩
  rw [vl, dif_pos e, place_residue_unique h e.choose_spec a]
theorem placeValue_algebraMap₄ (h : IsPlaceTrivialOnConstants k V) (c : k) : vl ι (algebraMap k Ω c) V = ι c := placeValue_eq_of_valuation_sub_lt_one₃ ι h (by simp)
theorem placeValue_zero₂ (h : IsPlaceTrivialOnConstants k V) : vl ι (0 : Ω) V = 0 := by simpa using placeValue_algebraMap₄ ι h 0
theorem placeValue_one₄ (h : IsPlaceTrivialOnConstants k V) : vl ι (1 : Ω) V = 1 := by simpa using placeValue_algebraMap₄ ι h 1
theorem place_valuation_add_sub_lt_one {c d : k} (a : V.valuation (x - algebraMap k Ω c) < 1) (b : V.valuation (y - algebraMap k Ω d) < 1) :
    V.valuation (x + y - algebraMap k Ω (c + d)) < 1 := by
  rw [map_add, add_sub_add_comm]; exact Valuation.map_add_lt _ a b
theorem place_valuation_mul_sub_lt_one (h : IsPlaceTrivialOnConstants k V) {c d : k} (a : V.valuation (x - algebraMap k Ω c) < 1) (b : V.valuation (y - algebraMap k Ω d) < 1) :
    V.valuation (x * y - algebraMap k Ω (c * d)) < 1 := by
  rw [map_mul, show x * y - algebraMap k Ω c * algebraMap k Ω d = (x - algebraMap k Ω c) * y + (y - algebraMap k Ω d) * algebraMap k Ω c by ring]
  refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (mem_place_of_valuation_sub_lt_one₃ h b))).trans_lt a
  · exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (place_algebraMap_mem h c))).trans_lt b
theorem place_aeval_mem (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) (p : k[X]) : aeval x p ∈ V := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (place_algebraMap_mem h _) (pow_mem a i)
theorem smul_valuation_lt_one_iff {F : Type} [Field F] [Algebra F Ω] (s : Ω ≃ₐ[F] Ω) (V : ValuationSubring Ω) (x : Ω) : (s • V).valuation x < 1 ↔ V.valuation (s⁻¹ x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, map_inv₀, map_eq_zero]
theorem algEquiv_apply_eq_of_mem_adjoin {t : Ω} (s : Ω ≃ₐ[k⟮t⟯] Ω) (h : x ∈ k⟮t⟯) : s x = x := s.commutes (⟨x, h⟩ : k⟮t⟯)
theorem placeValue_smul {t : Ω} (s : Ω ≃ₐ[k⟮t⟯] Ω) (V : ValuationSubring Ω) (x : Ω) : vl ι x (s • V) = vl ι (s⁻¹ x) V := by
  have e : (fun c : k => (s • V).valuation (x - algebraMap k Ω c) < 1) = fun c : k => V.valuation (s⁻¹ x - algebraMap k Ω c) < 1 := by
    funext c; rw [smul_valuation_lt_one_iff, map_sub, algEquiv_apply_eq_of_mem_adjoin s⁻¹ (IntermediateField.algebraMap_mem _ c)]
  exact congrArg (fun P : k → Prop => if h : ∃ c, P c then ι h.choose else 0) e
theorem place_comap_adjoin_eq_of_same_residue {t : Ω} (ht : Transcendental k t) {W : ValuationSubring Ω} (h : IsPlaceTrivialOnConstants k V) (g : IsPlaceTrivialOnConstants k W) {c : k} (a : V.valuation (t - algebraMap k Ω c) < 1)
    (b : W.valuation (t - algebraMap k Ω c) < 1) : V.comap (algebraMap k⟮t⟯ Ω) = W.comap (algebraMap k⟮t⟯ Ω) := by
  have t0 : t - algebraMap k Ω c ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap c)
  have key : ∀ (U : ValuationSubring Ω) (p q : k[X]), IsPlaceTrivialOnConstants k U → U.valuation (t - algebraMap k Ω c) < 1 → p ≠ 0 → q ≠ 0 →
      (aeval t p / aeval t q ∈ U ↔ q.rootMultiplicity c ≤ p.rootMultiplicity c) := fun U p q u l p0 q0 => by
    have o : 0 < U.valuation (t - algebraMap k Ω c) := by simpa [pos_iff_ne_zero] using t0
    rw [← U.valuation_le_one_iff, map_div₀, FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ U t c (place_algebraMap_mem u) l p p0, FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ U t c (place_algebraMap_mem u) l q q0, div_le_one₀ (pow_pos o _),
      pow_le_pow_iff_right_of_lt_one₀ o l]
  ext ⟨z, hz⟩
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hz
  change aeval t p / aeval t q ∈ V ↔ aeval t p / aeval t q ∈ W
  by_cases p0 : p = 0
  · simp [p0]
  by_cases q0 : q = 0
  · simp [q0]
  rw [key V p q h a p0 q0, key W p q g b p0 q0]
variable [IsAlgClosed k] (t : Ω) [Algebra.IsAlgebraic k⟮t⟯ Ω]
include t
theorem place_exists_residue (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) : ∃ c : k, V.valuation (x - algebraMap k Ω c) < 1 := by
  by_contra hn
  push Not at hn
  have hp : ∀ q : k[X], q ≠ 0 → V.valuation (aeval x q) = 1 := fun q hq => by
    rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, aeval_C, map_mul, FinitelyGeneratedFields.valuation_eq_one_of_mem_of_inv_mem₉ V ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hq)) (place_algebraMap_mem h _)
      (by rw [← map_inv₀]; exact place_algebraMap_mem h _), one_mul, map_multiset_prod, map_multiset_prod]
    refine Multiset.prod_eq_one fun y hy => ?_
    simp only [Multiset.mem_map] at hy
    obtain ⟨_, ⟨_, ⟨c, -, rfl⟩, rfl⟩, rfl⟩ := hy
    simpa using le_antisymm ((V.valuation_le_one_iff _).2 (sub_mem a (place_algebraMap_mem h c))) (hn c)
  have ht : Transcendental k x := by
    rintro ⟨q, hq, e⟩
    simpa [e] using hp q hq
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set Ω)) Ω := IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have h1 : Algebra.trdeg k Ω ≤ Cardinal.mk Unit := by simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({t} : Set Ω)
  have h2 : AlgebraicIndependent k (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.2 ht
  have al := (h2.isTranscendenceBasis_of_trdeg_le_of_finite h1).isAlgebraic_field
  rw [Set.range_const] at al
  have hs : ∀ y : k⟮x⟯, (y : Ω) ∈ V := fun y => by
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 y.2
    rw [e, ← V.valuation_le_one_iff, map_div₀]
    by_cases hr : r = 0
    · simp [hr]
    by_cases hs : s = 0
    · simp [hs]
    simp [hp r hr, hp s hs]
  refine h.1 (top_unique fun y _ => ?_)
  have hi : IsIntegral V y :=
    (Algebra.IsIntegral.isIntegral (R := k⟮x⟯) y).map_of_comp_eq ((algebraMap k⟮x⟯ Ω).codRestrict V hs) (RingHom.id Ω) (by ext; rfl)
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact w.2
theorem placeValue_add₃ (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) (b : y ∈ V) : vl ι (x + y) V = vl ι x V + vl ι y V := by
  obtain ⟨c, a⟩ := place_exists_residue t h a; obtain ⟨d, b⟩ := place_exists_residue t h b
  rw [placeValue_eq_of_valuation_sub_lt_one₃ ι h a, placeValue_eq_of_valuation_sub_lt_one₃ ι h b, placeValue_eq_of_valuation_sub_lt_one₃ ι h (place_valuation_add_sub_lt_one a b), map_add]
theorem placeValue_mul₅ (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) (b : y ∈ V) : vl ι (x * y) V = vl ι x V * vl ι y V := by
  obtain ⟨c, a⟩ := place_exists_residue t h a; obtain ⟨d, b⟩ := place_exists_residue t h b
  rw [placeValue_eq_of_valuation_sub_lt_one₃ ι h a, placeValue_eq_of_valuation_sub_lt_one₃ ι h b, placeValue_eq_of_valuation_sub_lt_one₃ ι h (place_valuation_mul_sub_lt_one h a b), map_mul]
theorem placeValue_neg (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) : vl ι (-x) V = - vl ι x V := by
  rw [eq_neg_iff_add_eq_zero, ← placeValue_add₃ ι t h (neg_mem a) a, neg_add_cancel, placeValue_zero₂ ι h]
theorem placeValue_sub₃ (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) (b : y ∈ V) : vl ι (x - y) V = vl ι x V - vl ι y V := by
  rw [sub_eq_add_neg, placeValue_add₃ ι t h a (neg_mem b), placeValue_neg ι t h b, sub_eq_add_neg]
theorem placeValue_eq_zero_iff (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) : vl ι x V = 0 ↔ V.valuation x < 1 := by
  obtain ⟨c, a⟩ := place_exists_residue t h a
  rw [placeValue_eq_of_valuation_sub_lt_one₃ ι h a, map_eq_zero]
  exact ⟨fun e => by simpa [e] using a, fun e => place_residue_unique h a (by simpa using e)⟩
theorem placeValue_inv₃ (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) (n : vl ι x V ≠ 0) : x⁻¹ ∈ V ∧ vl ι x⁻¹ V = (vl ι x V)⁻¹ := by
  have o := (placeValue_eq_zero_iff ι t h a).not.1 n
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at o
  refine ⟨o.2, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← placeValue_mul₅ ι t h o.2 a, inv_mul_cancel₀ o.1, placeValue_one₄ ι h]
theorem placeValue_pow₃ (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) (n : ℕ) : vl ι (x ^ n) V = vl ι x V ^ n := by
  induction n with
  | zero => simpa using placeValue_one₄ ι h
  | succ n ih => rw [pow_succ, placeValue_mul₅ ι t h (pow_mem a n) a, ih, pow_succ]
theorem placeValue_sum₂ (h : IsPlaceTrivialOnConstants k V) {J : Type} (s : Finset J) {f : J → Ω} (a : ∀ j ∈ s, f j ∈ V) : vl ι (∑ j ∈ s, f j) V = ∑ j ∈ s, vl ι (f j) V := by
  induction s using Finset.induction_on with
  | empty => simpa using placeValue_zero₂ ι h
  | insert j s n ih =>
    have b : ∀ i ∈ s, f i ∈ V := fun i m => a i (by simp [m])
    rw [Finset.sum_insert n, Finset.sum_insert n, placeValue_add₃ ι t h (a j (by simp)) (sum_mem b), ih b]
theorem placeValue_aeval₂ (h : IsPlaceTrivialOnConstants k V) (a : x ∈ V) (p : k[X]) : vl ι (aeval x p) V = (p.map ι).eval (vl ι x V) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, placeValue_add₃ ι t h (place_aeval_mem h a p) (place_aeval_mem h a q), hp, hq, Polynomial.map_add, eval_add]
  | monomial n c => rw [aeval_monomial, placeValue_mul₅ ι t h (place_algebraMap_mem h c) (pow_mem a n), placeValue_algebraMap₄ ι h, placeValue_pow₃ ι t h a]; simp
theorem place_exists_residue_hom (h : IsPlaceTrivialOnConstants k V) : ∃ φ : V →+* k, ∀ x : V, V.valuation (x.1 - algebraMap k Ω (φ x)) < 1 := by
  choose f hf using fun x : V => place_exists_residue t h x.2
  exact ⟨⟨⟨⟨f, place_residue_unique h (hf 1) (by simp)⟩, fun x y => place_residue_unique h (hf (x * y)) (place_valuation_mul_sub_lt_one h (hf x) (hf y))⟩, place_residue_unique h (hf 0) (by simp),
    fun x y => place_residue_unique h (hf (x + y)) (place_valuation_add_sub_lt_one (hf x) (hf y))⟩, hf⟩
omit [IsAlgClosed k] in
theorem isGalois_adjoin_simple_of_isAlgClosed [CharZero k] [IsAlgClosed Ω] : IsGalois k⟮t⟯ Ω := by
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : IsAlgClosure k⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  infer_instance
end
theorem valuesAtPlaces_holds : ValuesAtPlaces := by
  intro p _ C _ _ _ _ _ hp k Ω _ _ _ _ ι t _ _ B d ht
  have : CharZero k := ι.charZero
  have := isGalois_adjoin_simple_of_isAlgClosed (k := k) t
  have ex : ∀ c : k, ∃ V : ValuationSubring Ω, IsPlaceTrivialOnConstants k V ∧ V.valuation (t - algebraMap k Ω c) < 1 := fun c => by
    obtain ⟨V, a, b, e⟩ := FinitelyGeneratedFields.exists_valuationSubring_valuation_sub_const_lt_one t ht c; exact ⟨V, place_of_ne_top_of_isAlgClosed a b, e⟩
  refine ⟨fun V h => ?_, fun V h x c a => ⟨mem_place_of_valuation_sub_lt_one₃ h a, placeValue_eq_of_valuation_sub_lt_one₃ ι h a⟩, ex, fun s V => ?_, fun V a W b e => ?_, ?_⟩
  · obtain ⟨φ, e⟩ := place_exists_residue_hom t h; exact ⟨φ, fun x => ⟨e x, placeValue_eq_of_valuation_sub_lt_one₃ ι h (e x)⟩⟩
  · have m : ∀ f, f ∈ s • V ↔ s⁻¹ f ∈ V := fun f => ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
    have ft := algEquiv_apply_eq_of_mem_adjoin s⁻¹ (IntermediateField.mem_adjoin_simple_self k t)
    have a : IsPlaceTrivialOnConstants k V → IsPlaceTrivialOnConstants k (s • V) := fun h => place_of_ne_top_of_isAlgClosed (fun e => h.1 (top_unique fun z _ => by
      have := (m (s z)).1 (e ▸ ValuationSubring.mem_top _); simpa using this))
      fun c => by rw [m, algEquiv_apply_eq_of_mem_adjoin s⁻¹ (IntermediateField.algebraMap_mem _ c)]; exact place_algebraMap_mem h c
    have b : vl ι t (s • V) = vl ι t V := by rw [placeValue_smul, ft]
    exact ⟨a, fun h => ⟨a h.1, by rw [m, ft]; exact h.2.1, by rw [b]; exact h.2.2⟩, b, fun f => ⟨m f, placeValue_smul ι s V f⟩⟩
  · obtain ⟨c, hc⟩ := place_exists_residue t a.1 a.2.1
    obtain ⟨c', hd⟩ := place_exists_residue t b.1 b.2.1
    rw [placeValue_eq_of_valuation_sub_lt_one₃ ι a.1 hc, placeValue_eq_of_valuation_sub_lt_one₃ ι b.1 hd] at e
    obtain rfl := ι.injective e
    obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ V W (place_comap_adjoin_eq_of_same_residue ht a.1 b.1 hc hd)
    refine ⟨g, SetLike.ext fun z => ?_⟩
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hg, AlgEquiv.smul_def]; simp
  · refine (dense_diff (ac_small p hp) d B.finite_toSet).mono ?_
    rintro _ ⟨⟨c, rfl⟩, n⟩
    obtain ⟨V, h, a⟩ := ex c
    exact ⟨V, ⟨h, mem_place_of_valuation_sub_lt_one₃ h a, by rw [placeValue_eq_of_valuation_sub_lt_one₃ ι h a]; exact n⟩, placeValue_eq_of_valuation_sub_lt_one₃ ι h a⟩
end ProPGrothendieck.SurfaceActionLimitTower.A
