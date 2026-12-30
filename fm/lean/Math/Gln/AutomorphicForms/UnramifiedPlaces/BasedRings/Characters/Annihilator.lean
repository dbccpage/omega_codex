import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Characters.FiniteDetermination
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.BasisCoefficients
set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.BasedRingCharacters
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing Br
variable {n : ℕ} {B : Br} (L : B.Lat n)
theorem pats (r : B.A) : ∃ T : Set (WeightLaurentPolynomials n), T.Finite ∧ ∀ φ α, B.IsPt φ α → ∃ f ∈ T, φ r = pu α f := by
  refine B.ind (p := fun r => ∃ T : Set (WeightLaurentPolynomials n), T.Finite ∧ ∀ φ α, B.IsPt φ α → ∃ f ∈ T, φ r = pu α f) (fun u => let ⟨_, p⟩ := dg u; (lift p).imp fun _ x => ⟨x.1, x.2.2⟩) ⟨{0}, by simp⟩
    (fun _ _ ⟨S, a, b⟩ ⟨T, c, d⟩ => ⟨_, a.image2 (· + ·) c, fun φ α h => ?_⟩) (fun k _ ⟨S, a, b⟩ => ⟨_, a.image (k • ·), fun φ α h => ?_⟩) r
  · obtain ⟨⟨f, x, y⟩, g, z, w⟩ := And.intro (b φ α h) (d φ α h)
    exact ⟨_, Set.mem_image2_of_mem x z, by rw [map_add, map_add, y, w]⟩
  obtain ⟨f, x, y⟩ := b φ α h
  exact ⟨_, ⟨f, x, rfl⟩, by rw [map_zsmul, map_zsmul, y]⟩
open MvPolynomial in
theorem ringHom_map_aeval_int₅ {σ R S : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (θ : R →+* S) (v : σ → R) (Q : MvPolynomial σ ℤ) : θ (aeval v Q) = aeval (fun i => θ (v i)) Q := by
  rw [map_aeval, aeval_eq_eval₂Hom, RingHom.ext_int (θ.comp _)]
open MvPolynomial in
theorem rel {κ : WeightLattice n} (o : κ ≠ 0) : ∃ δ, L.Ψ δ ≠ 0 ∧ ∀ φ α, B.IsPt φ α → mon α κ = 1 → φ δ = 0 := by
  choose! q r x y using fun c (m : c ∈ DeterminingCoefficients n) => gq L (act_eq_of_mem_coefficients m)
  let s := L.Ψ '' (q '' DeterminingCoefficients n ∪ r '' DeterminingCoefficients n)
  have a : ∀ f ∈ s, IsAlgebraic (Algebra.adjoin ℤ s) f := fun f m => isAlgebraic_algebraMap (⟨f, Algebra.subset_adjoin m⟩ : Algebra.adjoin ℤ s)
  have i := intg (Subalgebra.algebraicClosure (Algebra.adjoin ℤ s) (WeightLaurentPolynomials n)).toSubring fun c m =>
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (x c m)) (a _ ⟨_, .inl ⟨c, m, rfl⟩, rfl⟩) (a _ ⟨_, .inr ⟨c, m, rfl⟩, (y c m).trans (mul_comm ..)⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℤ s) (WeightLaurentPolynomials n) := ⟨fun f => IsIntegral.trans_isAlgebraic _ (S := Subalgebra.algebraicClosure (Algebra.adjoin ℤ s) (WeightLaurentPolynomials n)) (i.1 f)⟩
  obtain ⟨t, b, c⟩ := exists_isTranscendenceBasis_subset (R := ℤ) s
  have : Finite t := ((((Finset.finite_toSet _).image q).union ((Finset.finite_toSet _).image r)).image _).subset b
  choose v _ d using fun i : t => b i.2
  choose T e g using fun i => pats (n := n) (v i)
  have : ∀ f : t → WeightLaurentPolynomials n, ∃ Q : MvPolynomial t ℤ, Q ≠ 0 ∧ tm κ - 1 ∣ aeval f Q := fun f => by_contra fun z => by
    obtain ⟨⟨_, u⟩, w, j⟩ := (((algebraicIndependent_iff.2 fun Q u => by_contra fun w => z ⟨Q, w, u ▸ dvd_zero _⟩).isTranscendenceBasis_of_trdeg_le_of_finite c.cardinalMk_eq_trdeg.ge).isAlgebraic.1
      (tm κ - 1)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 fun u => by simpa [coeff_monomial_weight, o] using congrArg (·.coeff 0) (u.trans monomial_zero_weight.symm)))
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval ℤ f).le u
    exact z ⟨Q, by rintro rfl; exact w (Subtype.ext (map_zero _)), j⟩
  choose Q Q0 j using this
  refine ⟨∏ f ∈ (Set.Finite.pi' e).toFinset, aeval v (Q f), ?_, fun φ α h z => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ u => Q0 f (algebraicIndependent_iff.1 c.1 _ (by rwa [ringHom_map_aeval_int₅, funext d] at u))
  choose f k l using fun i => g i φ α h
  obtain ⟨w, u⟩ := j f
  rw [map_prod]
  exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 k) (by rw [ringHom_map_aeval_int₅, funext l, ← ringHom_map_aeval_int₅, u, map_mul, map_sub, tm, pushforward_single₃, z, map_one, ← MonoidAlgebra.one_def, sub_self, zero_mul])
theorem pushforward_act (α : Fin n → Circle) (w : CoordinatePermutations n) (f) : pu α ((gl n).act w f) = pu (α ∘ w) f := laurent_addHom_ext (f := ((pu α).comp ((gl n).act w)).toAddMonoidHom) (g := (pu _).toAddMonoidHom) (fun η =>
  (congrArg (pu α) (act_monomial_eq w η)).trans ((pushforward_single₃ ..).trans ((congrArg (single · 1) (Fintype.prod_equiv w.symm _ _ (by simp))).trans (pushforward_single₃ ..).symm))) f
theorem far (T : Finset B.A) : ∃ h, ∀ φ α, B.IsPt φ α → NoRel α h → ∃ w : CoordinatePermutations n, ∀ r ∈ T, φ r = pu (α ∘ w) (L.Ψ r) := by_contra fun z => by
  push Not at z
  choose φ α a b c using z
  obtain ⟨Φ, g, e⟩ := pat n B (hyperfilter ℕ) φ α a fun h => ((eventually_ge_atTop h).filter_mono Nat.hyperfilter_le_atTop).mono fun k i κ x y u => b k κ x y fun j => (u j).trans (Nat.cast_le.2 i)
  obtain ⟨w, f⟩ := L.all Φ g
  obtain ⟨k, y⟩ := ((eventually_all_finset T).2 fun r _ => e r).exists
  obtain ⟨r, m, o⟩ := c k w
  exact o (by rw [y r m, f, pushforward_act])
theorem de : BasedRingDensityStatement := fun n B L => by
  obtain ⟨T, δ, a, b⟩ := fg L
  obtain ⟨h, c⟩ := far L T
  choose! γ d e using fun κ (o : κ ≠ 0) => rel L o
  refine ⟨δ * ∏ κ ∈ (Finset.Icc (-h : WeightLattice n) h).erase 0, γ κ, ?_, fun φ α p o => ?_⟩
  · rw [map_mul, map_prod]; exact mul_ne_zero a (Finset.prod_ne_zero_iff.2 fun κ m => d κ (Finset.ne_of_mem_erase m))
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at o
  exact (c φ α p fun κ x _ y z => o.2 κ (Finset.mem_erase.2 ⟨x, Finset.mem_Icc.2 ⟨fun i => (abs_le.1 (y i)).1, fun i => (abs_le.1 (y i)).2⟩⟩) (by rw [e κ x φ α p z, map_zero])).imp
    fun w f => b (tr.comp φ) _ o.1 fun r m => congrArg tr (f r m)
theorem zer (D : BasedRingWithPoints n) {y : D.A} (h : ∀ p ∈ D.Pt, tr (p.1 y) = 0) : y = 0 :=
  D.eq_zero_of_trace_mul_star_eq_zero (le_antisymm (by simpa [ε] using D.nn (-(y * D.s y)) fun p m => by simp [h p m]) (D.basedInner_self_nonneg₂ y))
theorem basedRingOmegaBound_holds : BasedRingOmegaStatement := fun n D L ⟨δ, a, b⟩ => by
  obtain ⟨q, r, x, y⟩ := gq L (c := tm 1) fun w => act_monomial_eq ..
  have o : L.Ψ (δ * q) ≠ 0 := map_mul L.Ψ .. ▸ mul_ne_zero a x
  have e : ∀ p ∈ D.Pt, tr (p.1 (δ * r)) - (∏ i, p.2 i : Circle) * tr (p.1 (δ * q)) = 0 := fun p m => by
    by_cases z : tr (p.1 δ) = 0
    · simp [z]
    obtain ⟨w, f⟩ := b _ _ (D.pt p m) z
    rw [f, f, map_mul, y, mul_left_comm, ← map_mul, map_mul, eval_monomial_circle, show mon (p.2 ∘ w) 1 = ∏ i, p.2 i by simpa [mon] using Equiv.prod_comp w p.2, sub_self]
  obtain ⟨u, -, -, -, -, -, f⟩ := D.om (δ * q) (δ * r) 0 (fun z => o (by rw [z, map_zero])) one_pos fun p m => by rw [e p m, norm_zero]
  have i : D.b u * D.s (D.b u) = 1 := sub_eq_zero.1 (zer D fun p m => by rw [map_sub, map_mul, (D.pt p m).2.1, f p m]; simp [ad, tr, -map_prod])
  refine ⟨_, i, fun v => ?_, mul_right_cancel₀ o ?_⟩
  · obtain ⟨w, z | z⟩ := D.eq_basis_or_neg_of_inner_self_eq_one₂ (v := D.b u * D.b v) (by rw [basedInner_mul_left, ← mul_assoc, mul_comm (D.s _), i, one_mul, inner_basis_basis, if_pos rfl])
    · exact ⟨w, z⟩
    simpa [z] using D.pos u v w
  rw [← map_mul, ← sub_eq_zero.1 (zer D (y := δ * r - D.b u * (δ * q)) fun p m => by rw [map_sub, map_sub, map_mul _ (D.b u), f p m, ← e p m]; simp [tr, -map_prod]; exact .inl rfl), map_mul, map_mul, y, mul_left_comm]
end UnramifiedPlaces.BasedRingRigidity.BasedRingCharacters
