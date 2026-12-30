import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Polynomial ProPGrothendieck.CurveTowers.S
theorem isIntegralElem_of_forall_valuationSubring_mem {R K : Type} [CommRing R] [Field K] (f : R →+* K) {x : K} (h : ∀ V : ValuationSubring K, (∀ r, f r ∈ V) → x ∈ V) : f.IsIntegralElem x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · exact f.isIntegralElem_zero
  have := f.domain_nontrivial
  let _ := f.toAlgebra
  let := invertibleOfNonzero hx0
  let B := Algebra.adjoin R {x⁻¹}
  let xinv : B.toSubring := ⟨x⁻¹, Algebra.subset_adjoin rfl⟩
  by_contra n
  have : Ideal.span {xinv} ≠ ⊤ := fun eq => n <|
    have ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top _
      (⊥ : Ideal R) bot_ne_top (top_unique <| eq.ge.trans le_add_self)
    ⟨p, by simpa [Monic, sub_eq_zero] using hp, hpx⟩
  have ⟨V, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ this
  exact (V.inv_mem_nonunits_iff.mp <| hV.2 ⟨_, Ideal.subset_span rfl, rfl⟩).resolve_left hx0 (h V fun r => hV.1 (B.algebraMap_mem r))
theorem exists_pow_prime_pow_mem_subring_closure (s1 : S1) {p : ℕ} [hp : Fact p.Prime] {k A : Type} [Field k] [CharP k p] [IsAlgClosed k] [CommRing A] [Algebra k A] (hk : ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c)
    {T : Set A} (fT : T.Finite) {s : A} (aT : Algebra.adjoin k (insert s T) = ⊤) (is : (Subring.closure T).subtype.IsIntegralElem s)
    (h : ∀ (F G : A →ₐ[k] k) (σ : k ≃+* k), (∀ t ∈ T, G t = σ (F t)) → G s = σ (F s)) : ∃ a, s ^ p ^ a ∈ Subring.closure T := by
  let _ : Algebra (ZMod p) A := ((algebraMap k A).comp (ZMod.castHom dvd_rfl k)).toAlgebra
  have it : ∀ (R B : Type) [CommRing R] [CommRing B] (f : R →+* B) (g : k →+* B) c, f.IsIntegralElem (g c) := fun R B _ _ f g c => by
    obtain ⟨n, n0, e⟩ := hk c
    exact p6_int f (Nat.one_lt_pow n0 hp.out.one_lt) 1 (by rw [← map_pow, e, map_one, one_mul])
  let R := Algebra.adjoin (ZMod p) T
  have : Algebra.FiniteType (ZMod p) R := .adjoin_of_finite fT
  let B := Algebra.adjoin R {s}
  have tB : ∀ u ∈ T, u ∈ B := fun u o => B.algebraMap_mem (⟨u, Algebra.subset_adjoin o⟩ : R)
  have sB : s ∈ B := Algebra.subset_adjoin rfl
  have ib : B.val.toRingHom.IsIntegral := fun z => by
    have o : z ∈ Algebra.adjoin k (insert s T) := aT.ge trivial
    induction o using Algebra.adjoin_induction with
    | mem x o => exact B.val.toRingHom.isIntegralElem_map (x := ⟨x, o.elim (· ▸ sB) (tB x)⟩)
    | algebraMap c => exact it _ _ _ _ c
    | add x y _ _ a b => exact a.add _ b
    | mul x y _ _ a b => exact a.mul _ b
  have ex : ∀ f : B →+* k, ∃ (F : A →ₐ[k] k) (σ : k ≃+* k), ∀ b : B, σ (F b) = f b := fun f => by
    obtain ⟨ψ, e⟩ := SurfaceActionLimitTower.M.exists_extension_of_isIntegral_of_ker_le _ ib f (by rw [(RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective]; exact bot_le)
    let σ := RingEquiv.ofBijective _ (IsAlgClosed.ringHom_bijective_of_isIntegral (ψ.comp (algebraMap k A)) (it _ _ _ (RingHom.id k)))
    exact ⟨⟨σ.symm.toRingHom.comp ψ, σ.symm_apply_apply⟩, σ, fun b => (σ.apply_symm_apply _).trans (e b)⟩
  obtain ⟨Q, mo, ev⟩ := is
  let i : Subring.closure T →+* R := Subring.inclusion (S := Subring.closure T) (T := R.toSubring) (Subring.closure_le.2 fun _ o => Algebra.subset_adjoin o)
  obtain ⟨a, r, e⟩ := s1 p R B k ⟨s, sB⟩ ⟨Q.map i, mo.map i, Subtype.ext (by
      rw [eval₂_map]
      change B.val.toRingHom _ = 0
      rw [hom_eval₂]
      exact ev)⟩
    (by rw [← Algebra.adjoin_adjoin_coe_preimage]; congr 1; ext z; simp [Subtype.ext_iff]) fun f g e => by
      obtain ⟨F, σ, a⟩ := ex f
      obtain ⟨G, τ, b⟩ := ex g
      have w : ∀ u ∈ T, τ (G u) = σ (F u) := fun u o => (b ⟨u, tB u o⟩).trans ((RingHom.congr_fun e ⟨u, Algebra.subset_adjoin o⟩).symm.trans (a ⟨u, tB u o⟩).symm)
      rw [← a, ← b, h F G (σ.trans τ.symm) (fun u o => by simp [← w u o])]
      simp
  refine ⟨a, ?_⟩
  rw [show s ^ p ^ a = r.1 from congrArg Subtype.val e]
  obtain ⟨r, o⟩ := r
  clear e
  induction o using Algebra.adjoin_induction with
  | mem x o => exact Subring.subset_closure o
  | algebraMap c =>
    obtain ⟨c, rfl⟩ := ZMod.natCast_zmod_surjective c
    simpa only [map_natCast] using natCast_mem _ c
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b => exact mul_mem a b
theorem exists_valuationSubring_over_point₂ {k A K : Type} [Field k] [CommRing A] [Algebra k A] [Field K] (ι : A →+* K) (ii : Function.Injective ι) (F : A →ₐ[k] k) :
    ∃ V : ValuationSubring K, (∀ a, V.valuation (ι a) ≤ 1) ∧ (∀ a, F a = 0 → V.valuation (ι a) < 1) ∧ ∀ a, F a ≠ 0 → V.valuation (ι a) = 1 := by
  let e := RingEquiv.ofBijective ι.rangeRestrict ⟨fun _ _ h => ii (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  obtain ⟨V, v1, v2⟩ := (RingHom.ker (F.toRingHom.comp e.symm.toRingHom)).image_subset_nonunits_valuationSubring (RingHom.ker_ne_top _)
  have a1 : ∀ a, V.valuation (ι a) ≤ 1 := fun a => (V.valuation_le_one_iff _).2 (v1 ⟨a, rfl⟩)
  have a2 : ∀ a, F a = 0 → V.valuation (ι a) < 1 := fun a o => v2 ⟨e a, by simpa using o, rfl⟩
  refine ⟨V, a1, a2, fun a o => (a1 a).eq_of_not_lt fun l => ?_⟩
  have b := a2 (a * algebraMap k A (F a)⁻¹ - 1) (by simp [o])
  have c : V.valuation (ι (a * algebraMap k A (F a)⁻¹)) < 1 := by
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_right' (a1 _)).trans_lt l
  simpa using V.valuation.map_sub_lt c b
theorem exists_place_over_cone_point {k E A : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [CommRing A] [Algebra k A] (j : A →ₐ[k] E[X]) (ji : Function.Injective j) (F : A →ₐ[k] k)
    {m₀ m₁ : E} {t₀ t₁ : A} (e₀ : j t₀ = C m₀ * X) (e₁ : j t₁ = C m₁ * X) (z : F t₀ ≠ 0) (li : ∀ c : k, m₁ ≠ c • m₀) :
    ∃ W, IsPlaceTrivialOnConstants k W ∧ ∀ m t n, j t = C m * X ^ n → W.valuation (m / m₀ ^ n - algebraMap k E (F t / F t₀ ^ n)) < 1 := by
  let K := FractionRing E[X]
  let ι : A →+* K := (algebraMap E[X] K).comp j
  have ii : Function.Injective ι := (IsFractionRing.injective E[X] K).comp ji
  obtain ⟨V, a1, a2, a3⟩ := exists_valuationSubring_over_point₂ ι ii F
  let κ : E →+* K := (algebraMap E[X] K).comp C
  have kc : ∀ c, κ (algebraMap k E c) = ι (algebraMap k A c) := fun c => congrArg (algebraMap E[X] K) (j.commutes c).symm
  have m0 : m₀ ≠ 0 := fun o => z (by rw [ji (e₀.trans (by simp [o]) : _ = j 0), map_zero])
  have key : ∀ m t n, j t = C m * X ^ n → (V.comap κ).valuation (m / m₀ ^ n - algebraMap k E (F t / F t₀ ^ n)) < 1 := fun m t n o => by
    have b := a2 (t - algebraMap k A (F t / F t₀ ^ n) * t₀ ^ n) (by simp [div_mul_cancel₀ _ (pow_ne_zero n z)])
    have c : ι (t - algebraMap k A (F t / F t₀ ^ n) * t₀ ^ n) = κ (m / m₀ ^ n - algebraMap k E (F t / F t₀ ^ n)) * ι t₀ ^ n := by
      rw [map_sub, map_sub, map_mul, kc, sub_mul, map_pow]
      congr 1
      change algebraMap E[X] K (j t) = algebraMap E[X] K (C _) * algebraMap E[X] K (j t₀) ^ n
      rw [← map_pow, ← map_mul, o, e₀, mul_pow, ← mul_assoc, ← C_pow, ← C_mul, div_mul_cancel₀ _ (pow_ne_zero n m0)]
    rw [c, map_mul, map_pow, a3 _ z, one_pow, mul_one, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀] at b
    exact (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 b
  refine ⟨V.comap κ, ⟨fun o => li (F t₁ / F t₀) ?_, fun x a => ?_⟩, key⟩
  · have := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (key _ _ 1 (by simpa using e₁))).resolve_right (not_not.2 (o.ge trivial))
    rw [pow_one, pow_one] at this
    rw [Algebra.smul_def, ← sub_eq_zero.1 this, div_mul_cancel₀ _ m0]
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible a.isIntegral))
    rw [ValuationSubring.mem_comap, kc]
    exact (V.valuation_le_one_iff _).1 (a1 _)
section
variable {E : Type} [Field E]
def productSumsSubgroup (G : Set E) (n : ℕ) : AddSubgroup E := AddSubgroup.closure {a | ∃ m : Fin n → E, (∀ i, m i ∈ G) ∧ a = ∏ i, m i}
variable {G : Set E}
theorem mul_mem_productSumsSubgroup {i j a b} (u : a ∈ productSumsSubgroup G i) (v : b ∈ productSumsSubgroup G j) : a * b ∈ productSumsSubgroup G (i + j) := by
  refine (AddSubgroup.closure_le ((productSumsSubgroup G (i + j)).comap (AddMonoidHom.mulRight b))).2 ?_ u
  rintro _ ⟨m, x, rfl⟩
  refine (AddSubgroup.closure_le ((productSumsSubgroup G (i + j)).comap (AddMonoidHom.mulLeft (∏ i, m i)))).2 ?_ v
  rintro _ ⟨m', x', rfl⟩
  exact AddSubgroup.subset_closure ⟨Fin.append m m', Fin.addCases (by simpa using x) (by simpa using x'), by simp [Fin.prod_univ_add]⟩
theorem pow_mem_productSumsSubgroup {i a} (u : a ∈ productSumsSubgroup G i) : ∀ j, a ^ j ∈ productSumsSubgroup G (i * j)
  | 0 => AddSubgroup.subset_closure ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | j + 1 => pow_succ a j ▸ mul_mem_productSumsSubgroup (pow_mem_productSumsSubgroup u j) u
theorem mem_productSumsSubgroup_one {a} (u : a ∈ G) : a ∈ productSumsSubgroup G 1 := AddSubgroup.subset_closure ⟨fun _ => a, fun _ => u, by simp⟩
theorem coeff_mem_productSumsSubgroup_of_mem_closure {r : E[X]} (h : r ∈ Subring.closure ((C · * X) '' G)) : ∀ n, r.coeff n ∈ productSumsSubgroup G n := by
  induction h using Subring.closure_induction with
  | mem x o =>
    obtain ⟨m, m1, rfl⟩ := o
    intro n
    rw [coeff_C_mul_X]
    split_ifs with e
    · subst e
      exact mem_productSumsSubgroup_one m1
    · exact zero_mem _
  | zero => exact fun _ => zero_mem _
  | one =>
    intro n
    rw [coeff_one]
    split_ifs with e
    · subst e
      exact AddSubgroup.subset_closure ⟨Fin.elim0, fun i => i.elim0, by simp⟩
    · exact zero_mem _
  | add x y _ _ a b => exact fun n => coeff_add x y n ▸ add_mem (a n) (b n)
  | neg x _ a => exact fun n => coeff_neg x n ▸ neg_mem (a n)
  | mul x y _ _ a b =>
    intro n
    rw [coeff_mul]
    exact sum_mem fun c o => Finset.HasAntidiagonal.mem_antidiagonal.1 o ▸ mul_mem_productSumsSubgroup (a _) (b _)
end
end ProPGrothendieck.CurveTowers.W
