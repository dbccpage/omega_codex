import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.MeasureStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O]
def g1E (K : Subgroup O) (f : O → ℤ_[p]) : ℤ_[p] := ∑ᶠ Z : O ⧸ K, f Z.out
def g1R (K : Subgroup O) (f : O → ℤ_[p]) : Prop := ∀ x, ∀ v ∈ K, f (x * v) = f x

theorem eq_of_coset_eq_of_coset_constant {K : Subgroup O} {f : O → ℤ_[p]} (hf : g1R K f) {a b : O} (h : (a : O ⧸ K) = b) : f a = f b := by
  have h2 := hf a _ (QuotientGroup.eq.1 h)
  rw [mul_inv_cancel_left] at h2
  exact h2.symm

theorem cosetSum_eq_finsum_fibers {N K : Subgroup O} (h : N ≤ K) [N.FiniteIndex] {f : O → ℤ_[p]} (hf : g1R N f) :
    g1E N f = ∑ᶠ Z : O ⧸ K, ∑ᶠ w : K ⧸ N.subgroupOf K, f (Z.out * w.out) := by
  have : Finite ((O ⧸ K) × K ⧸ N.subgroupOf K) := Finite.of_equiv _ (Subgroup.quotientEquivProdOfLE h)
  rw [g1E, ← finsum_comp_equiv (Subgroup.quotientEquivProdOfLE h).symm, finsum_curry _ (Set.toFinite _)]
  refine finsum_congr fun Z => finsum_congr fun w => eq_of_coset_eq_of_coset_constant hf ?_
  rw [QuotientGroup.out_eq']
  conv_lhs => rw [← QuotientGroup.out_eq' w]
  rfl

theorem cosetSum_const (K : Subgroup O) [K.FiniteIndex] (d : ℤ_[p]) : g1E K (fun _ => d) = K.index * d := by
  have := Fintype.ofFinite (O ⧸ K)
  rw [g1E, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Subgroup.index,
    Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem cosetSum_linear (K : Subgroup O) [K.FiniteIndex] (a b : ℤ_[p]) (f f' : O → ℤ_[p]) :
    g1E K (fun x => a * f x - b * f' x) = a * g1E K f - b * g1E K f' := by
  have := Fintype.ofFinite (O ⧸ K)
  simp only [g1E, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.mul_sum]

theorem cosetSum_inv (K : Subgroup O) [K.Normal] {f : O → ℤ_[p]} (hf : g1R K f) :
    g1E K (fun x => f x⁻¹) = g1E K f := by
  rw [g1E, g1E, ← finsum_comp_equiv (Equiv.inv (O ⧸ K))]
  refine finsum_congr fun Z => eq_of_coset_eq_of_coset_constant hf ?_
  simp

theorem cosetSum_comap_mulAut (K : Subgroup O) (s : MulAut O) {f : O → ℤ_[p]} (hf : g1R K f) :
    g1E (K.comap s.toMonoidHom) (fun x => f (s x)) = g1E K f := by
  refine finsum_eq_of_bijective (fun Z : O ⧸ K.comap s.toMonoidHom => ((s Z.out : O) : O ⧸ K)) ⟨?_, ?_⟩ ?_
  · intro a b hab
    have h1 := QuotientGroup.eq.1 hab
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b]
    refine QuotientGroup.eq.2 ?_
    show s (a.out⁻¹ * b.out) ∈ K
    rwa [map_mul, map_inv]
  · intro W
    refine ⟨((s⁻¹ W.out : O) : O ⧸ K.comap s.toMonoidHom), ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (K.comap s.toMonoidHom) (s⁻¹ W.out)
    show ((s (Quotient.out ((s⁻¹ W.out : O) : O ⧸ K.comap s.toMonoidHom)) : O) : O ⧸ K) = W
    rw [hu, map_mul, MulAut.apply_inv_self]
    conv_rhs => rw [← QuotientGroup.out_eq' W]
    refine QuotientGroup.eq.2 ?_
    have : s (u : O) ∈ K := u.2
    simpa using K.inv_mem this
  · intro Z
    exact eq_of_coset_eq_of_coset_constant hf (QuotientGroup.out_eq' _).symm

theorem cosetSum_eq_relIndex_mul {N K : Subgroup O} (h : N ≤ K) [N.FiniteIndex] {f : O → ℤ_[p]} (hf : g1R K f) :
    g1E N f = N.relIndex K * g1E K f := by
  rw [cosetSum_eq_finsum_fibers h fun x v hv => hf x v (h hv), g1E, mul_finsum]
  refine finsum_congr fun Z => ?_
  have := Fintype.ofFinite (K ⧸ N.subgroupOf K)
  rw [finsum_congr fun w : K ⧸ N.subgroupOf K => hf Z.out _ w.out.2, finsum_eq_sum_of_fintype,
    Finset.sum_const, Finset.card_univ, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem cosetSum_comp_mulAut (N : Subgroup O) [N.FiniteIndex] (s : MulAut O) {f : O → ℤ_[p]} (hf : g1R N f)
    (hs : g1R N fun x => f (s x)) : g1E N (fun x => f (s x)) = g1E N f := by
  let St : Subgroup O :=
    { carrier := {u | ∀ x, f (x * u) = f x}
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc, hb, ha]
      one_mem' := fun x => by rw [mul_one]
      inv_mem' := fun {a} ha x => by rw [← ha (x * a⁻¹), inv_mul_cancel_right] }
  have h1 : N ≤ St := fun v hv x => hf x v hv
  have h2 : N ≤ St.comap s.toMonoidHom := fun v hv x => by
    have := hs (s⁻¹ x) v hv
    simpa using this
  have hSt : g1R St f := fun x v hv => hv x
  have hSt' : g1R (St.comap s.toMonoidHom) fun x => f (s x) := fun x v hv => by
    show f (s (x * v)) = f (s x)
    rw [map_mul]; exact hv _
  have : St.FiniteIndex := Subgroup.finiteIndex_of_le h1
  have e1 := Subgroup.relIndex_mul_index h1
  have e2 := Subgroup.relIndex_mul_index h2
  rw [Subgroup.index_comap_of_surjective St (f := s.toMonoidHom) s.surjective, ← e1] at e2
  have e3 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) e2
  rw [cosetSum_eq_relIndex_mul h1 hSt, cosetSum_eq_relIndex_mul h2 hSt', cosetSum_comap_mulAut St s hSt, e3]

variable {V : ℕ → Subgroup O}
theorem isChainMeasure_add [∀ i, (V i).FiniteIndex] {μ ν : ℕ → O → ℤ_[p]} (h : IsChainMeasure₂ V μ) (h' : IsChainMeasure₂ V ν) :
    IsChainMeasure₂ V fun i x => μ i x + ν i x := fun i x =>
  ⟨fun v hv => by
    show μ i (x * v) + ν i (x * v) = μ i x + ν i x
    rw [(h i x).1 v hv, (h' i x).1 v hv], fun j hj => by
    show μ i x + ν i x = ∑ᶠ v : V i ⧸ (V j).subgroupOf (V i), (μ j (x * v.out) + ν j (x * v.out))
    rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), ← (h i x).2 j hj, ← (h' i x).2 j hj]⟩

theorem cosetSum_eq_of_isChainMeasure [∀ i, (V i).FiniteIndex] (hV : Antitone V) {μ : ℕ → O → ℤ_[p]} (h : IsChainMeasure₂ V μ) {i j : ℕ} (hj : i ≤ j) :
    g1E (V j) (μ j) = g1E (V i) (μ i) := by
  rw [cosetSum_eq_finsum_fibers (hV hj) fun x v hv => (h j x).1 v hv]
  exact finsum_congr fun Z => ((h i Z.out).2 j hj).symm

theorem g1Z [∀ i, (V i).FiniteIndex] (hV : Antitone V) (hF : ∀ μ : ℕ → O → ℤ_[p], IsChainMeasure₂ V μ → (∀ y i x, μ i (y * x) = μ i x) → μ = 0)
    {ν : ℕ → O → ℤ_[p]} (hc : ∀ i x, ν i x = ν i 1) {m : ℤ_[p]} (hm : ∀ i, g1E (V i) (ν i) = m) (i : ℕ) (x : O) : ν i x = 0 := by
  have h1 : ∀ i, ((V i).index : ℤ_[p]) * ν i 1 = m := fun i => by
    rw [← hm i, ← cosetSum_const]; congr 1; funext x; exact (hc i x).symm
  have h2 : IsChainMeasure₂ V fun i _ => ν i 1 := fun i x => ⟨fun _ _ => rfl, fun j hj => by
    have := Fintype.ofFinite (V i ⧸ (V j).subgroupOf (V i))
    have e1 := Subgroup.relIndex_mul_index (hV hj)
    have e2 := (h1 i).trans (h1 j).symm
    rw [← e1] at e2
    push_cast at e2
    have e3 : ((V i).index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    refine mul_left_cancel₀ e3 ?_
    rw [e2]; simp only [Subgroup.relIndex, Subgroup.index]; ring⟩
  have h3 := hF _ h2 fun _ _ _ => rfl
  rw [hc i x]
  exact congrFun (congrFun h3 i) 1
end
end ProPGrothendieck.SO.A.B
