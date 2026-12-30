import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.BasisSurjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.FunctionsBaseChange

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open Module Function TensorProduct ProPGrothendieck.AbsoluteGenusZero.N Polynomial
theorem a4_den {k K V Y Γ : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup Y] [Module K Y] [Module k Y] [IsScalarTower k K Y]
    {Φ : k[X]} (ir : Irreducible Φ) (g : Γ → End k V) (x : End k V) (hΦ : aeval x Φ = 0) (cm : ∀ γ, Commute (g γ) x) (si : ∀ W : Submodule k V, (∀ γ, ∀ v ∈ W, g γ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (ce : ∀ e : End k V, (∀ γ, Commute e (g γ)) → ∃ c : k[X], e = aeval x c) {n : ℕ} (rk : finrank k V = Φ.natDegree * n) (r : V →ₗ[k] Y) (r0 : r ≠ 0) {θ : K} (hx : ∀ v, r (x v) = θ • r v)
    (η : Γ → End K Y) (hη : ∀ γ v, r (g γ v) = η γ (r v)) : finrank K (Submodule.span K (Set.range r)) = n ∧
      ∀ D ≤ Submodule.span K (Set.range r), (∀ γ, ∀ y ∈ D, η γ y ∈ D) → D = ⊥ ∨ D = Submodule.span K (Set.range r) := by
  classical
  have : Fact (Irreducible Φ) := ⟨ir⟩
  let F := AdjoinRoot Φ
  let ρ : F →ₐ[k] End k V := Ideal.Quotient.liftₐ (Ideal.span {Φ}) (aeval x) fun a h => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 h
    rw [map_mul, hΦ, zero_mul]
  let _ : Module F V := Module.compHom V ρ.toRingHom
  have hs : ∀ (c : k[X]) (v : V), (AdjoinRoot.mk _ c : F) • v = aeval x c v := fun c x => rfl
  have : IsScalarTower k F V := ⟨fun a b x => by
    change ρ (a • b) x = a • ρ b x
    rw [map_smul]; rfl⟩
  have : FiniteDimensional F V := Module.Finite.of_restrictScalars_finite k F V
  have hn : finrank F V = n := by
    have := Module.finrank_mul_finrank k F V
    rw [(AdjoinRoot.powerBasis ir.ne_zero).finrank, AdjoinRoot.powerBasis_dim, rk] at this
    exact Nat.eq_of_mul_eq_mul_left ir.natDegree_pos this
  have ae : ∀ (c : k[X]) γ, Commute (g γ) (aeval x c) := fun c γ => by
    induction c using Polynomial.induction_on' with
    | add a b h1 h2 => rw [map_add]; exact h1.add_right h2
    | monomial e a => rw [aeval_monomial]; exact Commute.mul_right (Algebra.commutes a _).symm ((cm γ).pow_right e)
  have sl : ∀ c : F, ∃ t : K, ∀ v, r (c • v) = t • r v := fun c => by
    obtain ⟨c, rfl⟩ := AdjoinRoot.mk_surjective c
    refine ⟨aeval θ c, fun v => ?_⟩
    rw [hs]
    induction c using Polynomial.induction_on generalizing v with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add a b h1 h2 => simp [h1, h2, add_smul]
    | monomial e a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, End.mul_apply, h, hx, mul_smul]
  let g' : Γ → End F V := fun γ => ⟨(g γ).toAddHom, fun c v => by
    obtain ⟨c, rfl⟩ := AdjoinRoot.mk_surjective c
    exact LinearMap.congr_fun (ae c γ).eq v⟩
  have dn := j0_dn g' (fun W h => by simpa using si (W.restrictScalars k) h) fun e h => by
    obtain ⟨c, hc⟩ := ce (e.restrictScalars k) fun γ => LinearMap.ext fun v => LinearMap.congr_fun (h γ).eq v
    exact ⟨AdjoinRoot.mk _ c, LinearMap.ext fun v => LinearMap.congr_fun hc v⟩
  let b := finBasisOfFinrankEq F V hn
  have sp : Submodule.span K (Set.range r) = Submodule.span K (Set.range fun i => r (b i)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono fun _ ⟨i, h⟩ => ⟨_, h⟩)
    rintro _ ⟨v, rfl⟩
    rw [← b.sum_repr v, map_sum]
    exact sum_mem fun i _ => (sl _).elim fun t h => h _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have key : ∀ D : Submodule K Y, (∀ γ, ∀ y ∈ D, η γ y ∈ D) → ∀ (c : Fin n → K) i, ∑ i, c i • r (b i) ∈ D → c i ≠ 0 → ∀ v, r v ∈ D := fun D h c i m c0 v => by
    have k : ∀ f ∈ Algebra.adjoin F (Set.range g'), ∃ A : End K Y, (∀ y ∈ D, A y ∈ D) ∧ ∀ v, r (f v) = A (r v) := fun f hf => by
      induction hf using Algebra.adjoin_induction with
      | mem _ m => obtain ⟨e, rfl⟩ := m; exact ⟨_, h e, hη e⟩
      | algebraMap x => exact (sl x).elim fun t o => ⟨t • 1, fun y => D.smul_mem t, o⟩
      | add _ _ _ _ s t => obtain ⟨s, m, hs⟩ := s; obtain ⟨t, n, ht⟩ := t; exact ⟨s + t, fun y o => add_mem (m y o) (n y o), fun v => by simp [hs, ht]⟩
      | mul _ _ _ _ s t => obtain ⟨s, m, hs⟩ := s; obtain ⟨t, n, ht⟩ := t; exact ⟨s * t, fun y o => m _ (n y o), fun v => by simp [hs, ht]⟩
    obtain ⟨A, a1, a2⟩ := k _ (dn ((b.coord i).smulRight v))
    have := a1 _ m
    rw [map_sum, Finset.sum_eq_single i (fun j _ n => by rw [map_smul, ← a2]; simp [n]) (by simp), map_smul, ← a2] at this
    simpa using (D.smul_mem_iff c0).1 this
  refine ⟨?_, fun D le h => or_iff_not_imp_left.2 fun o => le.antisymm (Submodule.span_le.2 ?_)⟩
  · rw [sp, finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun c o i => by_contra fun n => r0 (LinearMap.ext (key ⊥ (by simp) c i o n))), Fintype.card_fin]
  obtain ⟨y, m, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot o
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (sp.le (le m))
  obtain ⟨i, -, c0⟩ := Finset.exists_ne_zero_of_sum_ne_zero y0
  rintro _ ⟨v, rfl⟩
  exact key D h c i m (left_ne_zero_of_smul c0) v
theorem a4_sep {k K V Z : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z] {L : Set (V →ₗ[k] Z)} (h : ∀ x, (∀ j ∈ L, j x = 0) → x = 0)
    (u : K ⊗[k] V) (o : ∀ j ∈ L, j.baseChange K u = 0) : u = 0 := by
  classical
  let b := Basis.ofVectorSpace k K
  have n : ∀ (j : V →ₗ[k] Z) (u : K ⊗[k] V) i, equivFinsuppOfBasisLeft b (j.baseChange K u) i = j (equivFinsuppOfBasisLeft b u i) := fun j u i => by
    induction u with
    | zero => simp
    | add x y a c => simp only [map_add, Finsupp.add_apply, a, c]
    | tmul x y => simp
  exact (equivFinsuppOfBasisLeft b).map_eq_zero_iff.1 (Finsupp.ext fun i => h _ fun j m => by rw [← n, o j m]; simp)
section
variable {K : Type} [Field K] [CharZero K] {E : Subfield K} (nf : NumberField E)
include nf
theorem a4_ind {η : K} (h : E = Subfield.closure {η}) (P : E → Prop) (h1 : P 1) (hη : ∀ e : E, e.1 = η → P e) (ha : ∀ x y, P x → P y → P (x + y)) (hm : ∀ x y, P x → P y → P (x * y))
    (hq : ∀ (q : ℚ) x, P x → P (q • x)) (x : E) : P x := by
  subst h
  let S : Subalgebra ℚ (Subfield.closure {η}) := { carrier := {x | P x}, mul_mem' := hm _ _, add_mem' := ha _ _, algebraMap_mem' := fun q => Algebra.algebraMap_eq_smul_one (A := Subfield.closure {η}) q ▸ hq q _ h1 }
  obtain ⟨x, m⟩ := x
  induction m using Subfield.closure_induction with
  | mem x m => exact hη _ m
  | one => exact h1
  | add _ _ _ _ a b => exact ha _ _ a b
  | mul _ _ _ _ a b => exact hm _ _ a b
  | neg _ _ a => exact S.neg_mem a
  | inv _ _ a => exact S.inv_mem_of_algebraic (x := ⟨_, a⟩) (Algebra.IsAlgebraic.isAlgebraic _)
theorem a4_deg {θ : K} {N : ℕ} (t : IsPrimitiveRoot θ N) (N0 : 0 < N) (ne : θ ≠ θ⁻¹) (h : E = Subfield.closure {θ + θ⁻¹}) : 2 * finrank ℚ E ≤ N.totient := by
  have pw : ∀ {z : K}, IsPrimitiveRoot z N → z ^ (N - 1) = z⁻¹ := fun t => eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel N0, t.1])
  have n : θ ∉ E := fun m => by
    obtain ⟨f, a, b⟩ := a4_ind nf h (fun x => ∃ f : ℚ[X], aeval θ f = x ∧ aeval θ⁻¹ f = x) ⟨1, map_one _, map_one _⟩
      (fun e o => ⟨X + X ^ (N - 1), by simp [o, pw t], by rw [o, map_add, map_pow, aeval_X, pw t.inv, inv_inv, add_comm]⟩)
      (fun _ _ ⟨f, a, b⟩ ⟨f', a', b'⟩ => ⟨f + f', by simp [a, a'], by simp [b, b']⟩) (fun _ _ ⟨f, a, b⟩ ⟨f', a', b'⟩ => ⟨f * f', by simp [a, a'], by simp [b, b']⟩)
      (fun q _ ⟨f, a, b⟩ => ⟨q • f, by simp [a], by simp [b]⟩) ⟨θ, m⟩
    have := minpoly.dvd ℚ θ (p := f - X) (by simp [a])
    rw [← cyclotomic_eq_minpoly_rat t N0, cyclotomic_eq_minpoly_rat t.inv N0, minpoly.dvd_iff, map_sub, b, aeval_X] at this
    exact ne (sub_eq_zero.1 this)
  have it : IsIntegral ℚ θ := (t.isIntegral N0).tower_top
  have := IntermediateField.adjoin.finiteDimensional it
  have m := IntermediateField.mem_adjoin_simple_self ℚ θ
  have le : E ≤ (IntermediateField.adjoin ℚ {θ}).toSubfield := h ▸ Subfield.closure_le.2 (Set.singleton_subset_iff.2 (add_mem m (inv_mem m)))
  let f : E × E →+ IntermediateField.adjoin ℚ {θ} := AddMonoidHom.mk' (fun x => ⟨x.1 + x.2 * θ, add_mem (le x.1.2) (mul_mem (le x.2.2) m)⟩) fun x y => Subtype.ext (by simp; ring)
  have := LinearMap.finrank_le_finrank_of_injective (f := f.toRatLinearMap) ((injective_iff_map_eq_zero f).2 fun x o => by
    have o : x.1.1 + x.2 * θ = 0 := congrArg Subtype.val o
    have z : x.2.1 = 0 := by_contra fun z => n (by rw [show θ = -x.1 / x.2 by field_simp; linear_combination o]; exact div_mem (neg_mem x.1.2) x.2.2)
    exact Prod.ext (Subtype.ext (by simpa [z] using o)) (Subtype.ext z))
  rwa [finrank_prod, IntermediateField.adjoin.finrank it, ← cyclotomic_eq_minpoly_rat t N0, natDegree_cyclotomic, ← two_mul] at this
end
end ProPGrothendieck.FourPuncturedLine.A
