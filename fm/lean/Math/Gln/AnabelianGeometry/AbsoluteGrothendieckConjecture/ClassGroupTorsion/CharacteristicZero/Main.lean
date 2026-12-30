import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.SpecialisedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial Filter
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus gen)
open scoped IntermediateField
noncomputable section
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {θ : M} (hθ : (RatFunc k)⟮θ⟯ = ⊤)
include hθ

theorem deg_θ : (minpoly (RatFunc k) (algebraMap M (AlgebraicClosure M) θ)).natDegree =
    Module.finrank (RatFunc k) M := by
  rw [minpoly.algebraMap_eq (algebraMap M (AlgebraicClosure M)).injective]
  exact (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 hθ

theorem kummer_eventually_specialization_ne_pow {g : M} (hg : ∀ z : M, z ^ p ≠ g) :
    ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k, ∀ z : pcK θ s,
      s.φ (algebraMap M (AlgebraicClosure M) g) ≠ (z : pcO s.l) ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) g) hp.pos
  have hint : IsIntegral M y := Algebra.IsIntegral.isIntegral y
  have hmin : minpoly M y = X ^ p - C g :=
    (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp hg) (by simp [hy])
      (monic_X_pow_sub_C g hp.ne_zero)).symm
  have := IntermediateField.adjoin.finiteDimensional hint
  have h1 : Module.finrank M M⟮y⟯ = p := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  have : FiniteDimensional (RatFunc k) M⟮y⟯ := Module.Finite.trans M _
  have : IsScalarTower (RatFunc k) M⟮y⟯ (AlgebraicClosure M) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨w, hw⟩ := Field.exists_primitive_element (RatFunc k) M⟮y⟯
  have h2 := (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 hw
  rw [← Module.finrank_mul_finrank (RatFunc k) M M⟮y⟯, h1,
    ← minpoly.algebraMap_eq (algebraMap M⟮y⟯ (AlgebraicClosure M)).injective] at h2
  have h3 : ∀ z ∈ M⟮y⟯, z ∈ IntermediateField.adjoin (RatFunc k) {algebraMap M (AlgebraicClosure M) θ, y} := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
    | algebraMap c => exact IntermediateField.adjoin.mono _ _ _ (by simp) (algebraMap_mem_adjoin_generator k hθ c)
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy
  filter_upwards [eventually_specialization_mem_adjoin k _ (h3 w w.2), eventually_good_specialization k (w : AlgebraicClosure M), eventually_mem_specialization_subring k y,
    eventually_good_specialization k (algebraMap M (AlgebraicClosure M) θ)] with s h4 h5 h6 h7 z hz
  rw [Set.image_pair] at h4
  have h8 := natDegree_minpoly_le_of_pow_eq (L := Fb s.l) hp.ne_zero z.2 (by rw [← hz, ← hy, specialization_map_pow s h6]) h4
  rw [h5.2.2.1, h7.2.2.1, deg_θ k hθ] at h8
  have h9 : (minpoly (RatFunc k) (w : AlgebraicClosure M)).natDegree = Module.finrank (RatFunc k) M * p := h2
  have h10 : 0 < Module.finrank (RatFunc k) M := Module.finrank_pos
  have := hp.one_lt
  nlinarith

theorem eventually_pthPower_independent_specialization {r : ℕ} {f : Fin r → M} (hf : Ind p f) :
    ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k, Ind p fun i : Fin r => pcψ θ s (f i) := by
  have hp : p.Prime := Fact.out
  have key : ∀ a : Fin r → Fin p, ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k,
      (∃ z : pcK θ s, ∏ i : Fin r, pcψ θ s (f i) ^ (a i : ℕ) = z ^ p) → ∀ i : Fin r, p ∣ (a i : ℕ) := by
    intro a
    by_cases ha : ∀ i : Fin r, p ∣ (a i : ℕ)
    · exact Eventually.of_forall fun _ _ => ha
    filter_upwards [kummer_eventually_specialization_ne_pow p k hθ (g := ∏ i : Fin r, f i ^ (a i : ℕ)) fun z hz => ha (hf.2 _ ⟨z, hz.symm⟩),
      eventually_all.2 fun i : Fin r => eventually_coe_specializedMap_eq k hθ (f i)] with s h1 h2
    rintro ⟨z, hz⟩
    refine absurd ?_ (h1 z)
    rw [← IntermediateField.coe_pow, ← hz, IntermediateField.coe_prod, map_prod,
      specialization_map_prod s _ _ fun i _ => by rw [map_pow]; exact pow_mem (h2 i).1 _]
    exact Finset.prod_congr rfl fun i _ => by
      rw [map_pow, specialization_map_pow s (h2 i).1, IntermediateField.coe_pow, (h2 i).2]
  filter_upwards [eventually_all.2 key, eventually_all.2 fun i : Fin r => eventually_specializedMap_ne_zero k hθ (hf.1 i)] with s h1 h2
  refine ⟨h2, fun a ⟨z, hz⟩ i => ?_⟩
  have h3 := h1 (fun j => ⟨a j % p, Nat.mod_lt _ hp.pos⟩) ⟨z / ∏ j : Fin r, pcψ θ s (f j) ^ (a j / p), ?_⟩ i
  · exact (Nat.dvd_mod_iff dvd_rfl).1 h3
  rw [div_pow, ← hz, eq_div_iff (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h2 j))),
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul, ← pow_add, Nat.mod_add_div']

theorem eventually_finrank_eq_and_linearIndependent (b : Fin (Module.finrank (RatFunc k) M) → M) (hb : LinearIndependent (RatFunc k) b) :
    ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k,
      Module.finrank (RatFunc k) M = Module.finrank (RatFunc (Fb s.l)) (pcK θ s) ∧
      LinearIndependent (RatFunc (Fb s.l)) fun i => pcψ θ s (b i) := by
  have hsp : ∀ y : M, algebraMap M (AlgebraicClosure M) y ∈
      Submodule.span (RatFunc k) (Set.range fun i => algebraMap M (AlgebraicClosure M) (b i)) := by
    intro y
    have h : y ∈ Submodule.span (RatFunc k) (Set.range b) := by
      rw [hb.span_eq_top_of_card_eq_finrank' (by simp)]; trivial
    have h2 := Submodule.mem_map_of_mem
      (f := (IsScalarTower.toAlgHom (RatFunc k) M (AlgebraicClosure M)).toLinearMap) h
    rwa [Submodule.map_span, ← Set.range_comp] at h2
  filter_upwards [eventually_all.2 fun e : Fin (Module.finrank (RatFunc k) M) => eventually_specialization_mem_span k _ (hsp (θ ^ (e : ℕ))),
    eventually_good_specialization k (algebraMap M (AlgebraicClosure M) θ), eventually_all.2 fun i => eventually_coe_specializedMap_eq k hθ (b i)] with s h1 h2 h3
  have ht : IsIntegral (RatFunc (Fb s.l)) (s.φ (algebraMap M (AlgebraicClosure M) θ)) :=
    Algebra.IsIntegral.isIntegral _
  have hd := h2.2.2.1.trans (deg_θ k hθ)
  have hN : Module.finrank (RatFunc k) M = Module.finrank (RatFunc (Fb s.l)) (pcK θ s) := by
    rw [IntermediateField.adjoin.finrank ht, hd]
  refine ⟨hN, linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by rw [Fintype.card_fin, hN])⟩
  rw [← (IntermediateField.adjoin.powerBasis ht).basis.span_eq, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  have h4 := h1 ⟨e, by rw [← hd]; exact e.2⟩
  rw [map_pow, specialization_map_pow s h2.2.1, ← Set.range_comp] at h4
  have h5 : (s.φ ∘ fun i => algebraMap M (AlgebraicClosure M) (b i)) =
      (pcK θ s).val.toLinearMap ∘ fun i => pcψ θ s (b i) := funext fun i => (h3 i).2.symm
  rw [h5, Set.range_comp, ← Submodule.map_span] at h4
  obtain ⟨z, hz, hz2⟩ := h4
  have h6 : z = (IntermediateField.adjoin.powerBasis ht).basis e := by
    apply Subtype.ext
    rw [PowerBasis.coe_basis]
    exact hz2
  rwa [← h6]

omit hθ in
variable (M) in
theorem pc (hS : DegreePreservingSpecialization) (hF : PicardPRankBoundFiniteFieldClosure) (hN : AdaptedBasisExists₂ k M) (hL : EigenbasisWeightCount p k M) : PicardGroupStatement p k M := by
  intro r f hf hd
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element (RatFunc k) M
  have := specialization_filter_neBot (Ω := AlgebraicClosure M) k hS
  obtain ⟨b, d, hb, hs, hi⟩ := hN
  have hx : Transcendental k (algebraMap (RatFunc k) M RatFunc.X) := C.trans_X
  have hx' : Transcendental k (algebraMap (RatFunc k) M RatFunc.X)⁻¹ := fun h => hx (by simpa using h.inv)
  choose m1 a1 c1 h1 using fun i : Fin r => hL _ (f i) hx (hf.1 i) (hd i)
  choose m2 a2 c2 h2 using fun i : Fin r => hL _ (f i) hx' (hf.1 i) (hd i)
  obtain ⟨s, ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9, e10⟩ :=
    ((((((((eventually_pthPower_independent_specialization p k hθ hf).and (eventually_finrank_eq_and_linearIndependent k hθ b hb)).and (eventually_specializedMap_X k hθ)).and
    (eventually_all.2 fun i => eventually_dvd_ord_specializedMap k hθ p (hf.1 i) _ _ (h1 i).1 (h1 i).2)).and
    (eventually_all.2 fun i => eventually_dvd_ord_specializedMap k hθ p (hf.1 i) _ _ (h2 i).1 (h2 i).2)).and
    (eventually_all.2 fun i => eventually_specializedMap_integral k hθ (hi i).1)).and
    (eventually_all.2 fun i => eventually_specializedMap_integral k hθ (hi i).2)).and
    (eventually_all.2 fun i => eventually_specializedMap_pow_div_pow k hθ (b i) (algebraMap (RatFunc k) M RatFunc.X) 1 (d i))).and
    ((eventually_specializedMap_mul k hθ (algebraMap (RatFunc k) M RatFunc.X) (algebraMap (RatFunc k) M RatFunc.X)⁻¹).and
      (eventually_sum_specializedMap_eq_one k hθ (fun _ : Fin 1 => (1 : M)) (by simp))) |>.exists
  have e11 : pcψ θ s (algebraMap (RatFunc k) M RatFunc.X)⁻¹ =
      (algebraMap (RatFunc (Fb s.l)) (pcK θ s) RatFunc.X)⁻¹ := by
    rw [mul_inv_cancel₀ (C.ne_zero_of_transcendental₄ hx), e3] at e9
    rw [Fin.sum_univ_one] at e10
    exact eq_inv_of_mul_eq_one_right (e9.symm.trans e10)
  simp only [pow_one] at e8
  simp only [e3, e11, e8] at e4 e5 e6 e7
  obtain ⟨g, hg, -⟩ := C.rrs (Fb s.l) (pcK θ s)
  have h3 := hF p s.l (pcK θ s) g r _ hg e1 fun i V =>
    (V.1.mem_or_inv_mem _).elim (e4 i V) (e5 i V)
  have h4 := genus_add_le_sum_add_one hg e2.1 _ d e2.2 fun i => ⟨e6 i, e7 i⟩
  have h5 : ((∑ i, d i : ℕ) : ℤ) = ∑ i, (d i : ℤ) := by push_cast; rfl
  omega

end
end AbsoluteGrothendieck.ClassGroupPTorsion
