import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Polynomial
variable {k F : Type} [Field k] [Field F] [Algebra k F] {V W : ValuationSubring F} {x : F}

theorem valuation_algebraMap_eq_one_of_mem (v : ∀ c, algebraMap k F c ∈ V) {c : k} (h : c ≠ 0) : V.valuation (algebraMap k F c) = 1 := by
  have a := (V.valuation_le_one_iff _).2 (v c)
  have b := (V.valuation_le_one_iff _).2 (v c⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h))] at b
  exact le_antisymm a b

theorem valuation_aeval_eq_pow_rootMultiplicity₂ (v : ∀ c, algebraMap k F c ∈ V) {c : k} (l : V.valuation (x - algebraMap k F c) < 1) {Q : k[X]} (h : Q ≠ 0) :
    V.valuation (aeval x Q) = V.valuation (x - algebraMap k F c) ^ Q.rootMultiplicity c := by
  have m : x ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 l.le) (v c)
  have q : ∀ R : k[X], aeval x R ∈ V := fun R => R.induction_on' (fun _ _ a b => by simpa using add_mem a b)
    fun n a => by rw [aeval_monomial]; exact mul_mem (v a) (pow_mem m n)
  obtain ⟨R, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q h c
  obtain ⟨T, t⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := R)
  have u := valuation_algebraMap_eq_one_of_mem v (mt dvd_iff_isRoot.2 n)
  have : V.valuation (aeval x R) = 1 := by
    rw [sub_eq_iff_eq_add'.1 t, map_add, aeval_C, Valuation.map_add_eq_of_lt_left, u]
    rw [u, map_mul, map_mul, map_sub, aeval_X, aeval_C]
    exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (q T))).trans_lt l
  conv_lhs => rw [e]
  simp [this]

theorem mem_valuationSubring_iff_of_same_value (v : ∀ c, algebraMap k F c ∈ V) (w : ∀ c, algebraMap k F c ∈ W) {c : k} (l : V.valuation (x - algebraMap k F c) < 1)
    (l' : W.valuation (x - algebraMap k F c) < 1) (n : x ≠ algebraMap k F c) {z : F} (m : z ∈ k⟮x⟯) : z ∈ V ↔ z ∈ W := by
  obtain ⟨Q, R, rfl⟩ := (mem_adjoin_simple_iff k z).1 m
  by_cases q : Q = 0
  · simp [q]
  by_cases r : R = 0
  · simp [r]
  have a : 0 < V.valuation (x - algebraMap k F c) := zero_lt_iff.2 (by simpa [sub_eq_zero] using n)
  have b : 0 < W.valuation (x - algebraMap k F c) := zero_lt_iff.2 (by simpa [sub_eq_zero] using n)
  rw [← V.valuation_le_one_iff, ← W.valuation_le_one_iff, map_div₀, map_div₀, valuation_aeval_eq_pow_rootMultiplicity₂ v l q, valuation_aeval_eq_pow_rootMultiplicity₂ v l r, valuation_aeval_eq_pow_rootMultiplicity₂ w l' q, valuation_aeval_eq_pow_rootMultiplicity₂ w l' r,
    div_le_one₀ (pow_pos a _), div_le_one₀ (pow_pos b _), pow_le_pow_iff_right_of_lt_one₀ a l, pow_le_pow_iff_right_of_lt_one₀ b l']

theorem valuation_ringAut_lt_one_iff (γ : RingAut F) (e : ∀ z, γ z ∈ W ↔ z ∈ V) (z : F) : W.valuation (γ z) < 1 ↔ V.valuation z < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, e, EmbeddingLike.map_eq_zero_iff]

theorem inertial_conj_iff (γ : RingAut F) (e : ∀ z, γ z ∈ W ↔ z ∈ V) {s t : F → F} (h : ∀ z, t (γ z) = γ (s z)) :
    (∀ z ∈ W, W.valuation (t z - z) < 1) ↔ ∀ z ∈ V, V.valuation (s z - z) < 1 := by
  rw [γ.surjective.forall]
  exact forall_congr' fun z => by rw [e, h, ← map_sub, valuation_ringAut_lt_one_iff γ e]

variable [IsAlgClosed k] {M : IntermediateField k F}
theorem isAlgebraic_iff_exists_algebraMap_eq {z : F} : IsAlgebraic k z ↔ ∃ c, algebraMap k F c = z :=
  ⟨fun h => minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)),
    fun ⟨c, e⟩ => e ▸ isAlgebraic_algebraMap c⟩
theorem algEquiv_mem_geometric (s : F ≃ₐ[M] F) : s ∈ Ge M := (hs_mem s).2 fun z h => by
  obtain ⟨c, rfl⟩ := isAlgebraic_iff_exists_algebraMap_eq.1 h
  exact s.commutes ⟨_, M.algebraMap_mem c⟩
theorem pl_iff_ne_top_and_algebraMap_mem : IsPlaceTrivialOnConstants k V ↔ V ≠ ⊤ ∧ ∀ c, algebraMap k F c ∈ V := by simp [IsPlaceTrivialOnConstants, isAlgebraic_iff_exists_algebraMap_eq]
theorem exists_place_transport_ringAut {γ : RingAut F} {g : RingAut k} (o : Og γ g) (v : IsPlaceTrivialOnConstants k V) : ∃ W, IsPlaceTrivialOnConstants k W ∧ ∀ z, γ z ∈ W ↔ z ∈ V := by
  rw [pl_iff_ne_top_and_algebraMap_mem] at v
  refine ⟨V.comap (γ.symm : F →+* F), pl_iff_ne_top_and_algebraMap_mem.2 ⟨fun e => v.1 (eq_top_iff.2 fun z _ => ?_), fun c => ?_⟩, fun z => by simp⟩
  · simpa using (e.ge (ValuationSubring.mem_top (γ z)))
  · obtain ⟨c, rfl⟩ := g.surjective c
    rw [← o]; simpa using v.2 c
theorem exists_continuous_conj_geometric [Algebra.IsAlgebraic M F] (γ : RingAut F) (m : ∀ z, γ z ∈ M ↔ z ∈ M) :
    ∃ c : Ge M →* Ge M, Continuous c ∧ ∀ s z, (c s).1 (γ z) = γ (s.1 z) := by
  classical
  let c : (F ≃ₐ[M] F) →* (F ≃ₐ[M] F) := MonoidHom.mk' (fun t => AlgEquiv.ofRingEquiv (f := (γ.symm.trans t.toRingEquiv).trans γ) fun z =>
    γ.eq_symm_apply.1 (t.commutes ⟨γ.symm z, (m _).1 (by simp)⟩)) fun s t => AlgEquiv.ext fun z =>
      show γ (s (t (γ.symm z))) = γ (s (γ.symm (γ (t (γ.symm z))))) by rw [γ.symm_apply_apply]
  have a : ∀ t z, c t z = γ (t (γ.symm z)) := fun _ _ => rfl
  have : Continuous c := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one] at hU
    obtain ⟨B, hB⟩ := hs_fin hU
    refine Filter.mem_map.2 (Filter.mem_of_superset ((isOpen_fixing_finset (B.image γ.symm)).mem_nhds fun _ _ => rfl) fun t ht => hB _ fun x hx => ?_)
    rw [a, ht _ (Finset.mem_image_of_mem _ hx), γ.apply_symm_apply]
  exact ⟨(c.comp (Ge M).subtype).codRestrict _ fun _ => algEquiv_mem_geometric _, (this.comp continuous_subtype_val).subtype_mk _,
    fun s z => (a _ _).trans (by rw [γ.symm_apply_apply]; rfl)⟩
end ProPGrothendieck.AbsoluteGenusZero
