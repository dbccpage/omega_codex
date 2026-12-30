import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Polynomial
theorem no_common_zero_spreads_out {K A₀ σ : Type} [Field K] [IsAlgClosed K] [CommRing A₀] [Finite σ] (v : A₀ →+* K) (E : Set (MvPolynomial σ A₀)) (h : ∀ w, ¬ ∀ e ∈ E, MvPolynomial.eval₂Hom v w e = 0) :
    ∃ c : Finset K, ∀ A : Subring K, (c : Set K) ⊆ A → ∀ u : A₀ →+* A, A.subtype.comp u = v → ∀ (k : Type) [Field k] (φ : A →+* k) w, ¬ ∀ e ∈ E, MvPolynomial.eval₂Hom (φ.comp u) w e = 0 := by
  classical
  have o : (1 : MvPolynomial σ K) ∈ Ideal.span (MvPolynomial.map v '' E) := by
    by_contra n
    obtain ⟨m, hm, l⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 n)
    obtain ⟨w, rfl⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 hm
    refine h w fun e k => ?_
    simpa [MvPolynomial.eval_map] using (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).1 (l (Ideal.subset_span ⟨e, k, rfl⟩))
  obtain ⟨t, ht, g, hg⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 o
  refine ⟨Finset.univ.biUnion fun i => (g i).coeffs, fun A hA u e k _ φ w z => ?_⟩
  choose g' hg' using fun i => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := A.subtype) (x := g i)).2 fun a m =>
    ⟨⟨a, hA (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩))⟩, rfl⟩
  have : ∑ i : t, g' i * MvPolynomial.map u i = 1 := MvPolynomial.map_injective A.subtype Subtype.val_injective (by
    simp only [map_sum, map_mul, hg', MvPolynomial.map_map, e, map_one]; exact hg)
  have := congrArg (MvPolynomial.eval₂Hom φ w) this
  rw [map_sum, map_one, Finset.sum_eq_zero fun i _ => by rw [map_mul, MvPolynomial.eval₂Hom_map_hom, z i (ht i.2), mul_zero]] at this
  exact zero_ne_one this

variable {S T : Type} [CommRing S] [CommRing T] {d N : ℕ}
def boundedMonicPolynomial (w : Fin d × Fin N → S) : S[X][X] := X ^ d + ∑ x, monomial x.1 (monomial x.2 (w x))

theorem boundedMonicPolynomial_map (ψ : S →+* T) (w : Fin d × Fin N → S) : (boundedMonicPolynomial w).map (mapRingHom ψ) = boundedMonicPolynomial (ψ ∘ w) := by
  simp [boundedMonicPolynomial, Polynomial.map_sum]

theorem isMonicOfDegree_boundedMonicPolynomial [Nontrivial S] (w : Fin d × Fin N → S) : IsMonicOfDegree (boundedMonicPolynomial w) d := by
  have l : (∑ x : Fin d × Fin N, monomial x.1 (monomial x.2 (w x)) : S[X][X]).degree < d :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun x _ => (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.2 x.1.2))
  exact ⟨natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])).trans (degree_X_pow d)), monic_X_pow_add l⟩

theorem exists_boundedMonicPolynomial_eq {f : S[X][X]} (m : f.Monic) (h : ∀ i, (f.coeff i).natDegree < N) : ∃ w : Fin f.natDegree × Fin N → S, boundedMonicPolynomial w = f := by
  refine ⟨fun x => (f.coeff x.1).coeff x.2, ?_⟩
  rw [boundedMonicPolynomial, Fintype.sum_prod_type]
  conv_rhs => rw [m.as_sum, Finset.sum_range]
  congr 2
  ext1 i
  dsimp only
  rw [← map_sum, C_mul_X_pow_eq_monomial]
  congr 1
  conv_rhs => rw [as_sum_range' _ _ (h i), Finset.sum_range]

theorem coeff_coeff_bivariate_swap (f : S[X][X]) (i j : ℕ) : ((Bivariate.swap f).coeff j).coeff i = (f.coeff i).coeff j := by
  induction f using Polynomial.induction_on' with
  | add a b s t => simp only [map_add, coeff_add, s, t]
  | monomial n g =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

theorem natDegree_swap_le_iff (f : S[X][X]) : (Bivariate.swap f).natDegree ≤ N ↔ ∀ i, (f.coeff i).natDegree ≤ N := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h i j l => by rw [← coeff_coeff_bivariate_swap, h j l, coeff_zero], fun h j l => Polynomial.ext fun i => by rw [coeff_coeff_bivariate_swap, h i j l, coeff_zero]⟩

theorem irreducibilitySpreadsOut_holds : ProPGrothendieck.MarkedExtensions₂.M.IrreducibilitySpreadsOut := by
  intro K _ _ P m ir
  classical
  let c₀ : Finset K := P.coeffs.biUnion coeffs
  let A₀ := Subring.closure (c₀ : Set K)
  obtain ⟨P₀, e₀, d₀, m₀⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeffs_subset_range (f := mapRingHom A₀.subtype) P).2 fun q hq =>
    (lifts_iff_coeffs_subset_range (f := A₀.subtype) q).2 fun a ha => ⟨⟨a, Subring.subset_closure (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨q, hq, ha⟩))⟩, rfl⟩) m
  let N := (Bivariate.swap P₀).natDegree + 1
  let E : ∀ d e : ℕ, Set (MvPolynomial (Fin d × Fin N ⊕ Fin e × Fin N) A₀) := fun d e => Set.range fun x : ℕ × ℕ =>
    ((boundedMonicPolynomial (MvPolynomial.X ∘ Sum.inl) * boundedMonicPolynomial (MvPolynomial.X ∘ Sum.inr) - P₀.map (mapRingHom MvPolynomial.C)).coeff x.1).coeff x.2
  have hE : ∀ d e (k : Type) [Field k] (v : A₀ →+* k) w, (∀ x ∈ E d e, MvPolynomial.eval₂Hom v w x = 0) ↔ boundedMonicPolynomial (w ∘ Sum.inl) * boundedMonicPolynomial (w ∘ Sum.inr) = P₀.map (mapRingHom v) := fun d e k _ v w => by
    have : (boundedMonicPolynomial (MvPolynomial.X ∘ Sum.inl) * boundedMonicPolynomial (MvPolynomial.X ∘ Sum.inr) - P₀.map (mapRingHom MvPolynomial.C)).map (mapRingHom (MvPolynomial.eval₂Hom v w)) =
        boundedMonicPolynomial (w ∘ Sum.inl) * boundedMonicPolynomial (w ∘ Sum.inr) - P₀.map (mapRingHom v) := by
      rw [Polynomial.map_sub, Polynomial.map_mul, boundedMonicPolynomial_map, boundedMonicPolynomial_map, Polynomial.map_map, mapRingHom_comp, MvPolynomial.eval₂Hom_comp_C]
      congr 3 <;> exact funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _
    rw [← sub_eq_zero, ← this]
    simp only [E, Set.forall_mem_range, Prod.forall, Polynomial.ext_iff (q := 0), coeff_zero, coeff_map, coe_mapRingHom]
  obtain ⟨p1, hP⟩ := m.irreducible_iff_natDegree.1 ir
  choose c hc using fun d e => no_common_zero_spreads_out A₀.subtype (E (d + 1) (e + 1)) fun w h => by
    have := hP _ _ (isMonicOfDegree_boundedMonicPolynomial _).monic (isMonicOfDegree_boundedMonicPolynomial _).monic (((hE _ _ K _ w).1 h).trans e₀)
    rw [(isMonicOfDegree_boundedMonicPolynomial _).natDegree_eq, (isMonicOfDegree_boundedMonicPolynomial _).natDegree_eq] at this
    omega
  refine ⟨c₀ ∪ (Finset.range P₀.natDegree ×ˢ Finset.range P₀.natDegree).biUnion fun x => c x.1 x.2, fun A hA => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at hA
  let u := Subring.inclusion (Subring.closure_le.2 hA.1 : A₀ ≤ A)
  refine ⟨P₀.map (mapRingHom u), m₀.map _, by rw [Polynomial.map_map, mapRingHom_comp]; exact e₀, fun k _ φ => ?_⟩
  rw [Polynomial.map_map, mapRingHom_comp]
  have m₁ := m₀.map (mapRingHom (φ.comp u))
  have d₁ := m₀.natDegree_map (mapRingHom (φ.comp u))
  refine m₁.irreducible_iff_natDegree.2 ⟨fun o => p1 (m.natDegree_eq_zero.1 (by rw [← d₀, ← d₁, o, natDegree_one])), fun f g a b e => by_contra fun n => ?_⟩
  have s : ∀ f, f ∣ P₀.map (mapRingHom (φ.comp u)) → ∀ i, (f.coeff i).natDegree < N := fun f h i => Nat.lt_succ_of_le ((natDegree_swap_le_iff f).1
    ((natDegree_le_of_dvd (map_dvd Bivariate.swap h) ((map_ne_zero_iff _ Bivariate.swap.injective).2 m₁.ne_zero)).trans ((natDegree_swap_le_iff _).2 fun j => by
      rw [coeff_map]; exact natDegree_map_le.trans ((natDegree_swap_le_iff P₀).1 le_rfl j))) i)
  obtain ⟨x, hx⟩ := exists_boundedMonicPolynomial_eq a (s f ⟨g, e.symm⟩)
  obtain ⟨y, hy⟩ := exists_boundedMonicPolynomial_eq b (s g ⟨f, by rw [← e, mul_comm]⟩)
  rw [← e, a.natDegree_mul b] at d₁
  rw [← hx, ← hy] at e
  generalize f.natDegree = i at *
  generalize g.natDegree = j at *
  obtain ⟨i, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  exact hc i j A (fun z h => hA.2 (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(i, j), by simp; omega, h⟩))) u rfl k φ (Sum.elim x y) ((hE _ _ k _ _).2 e)
end ProPGrothendieck.MarkedExtensions₂.M
