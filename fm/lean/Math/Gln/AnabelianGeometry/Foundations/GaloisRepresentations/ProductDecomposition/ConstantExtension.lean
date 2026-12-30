import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.Main
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.ConstantBaseChange
noncomputable section
open Classical MvPolynomial TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ProductConstantExtension
open HE FrobeniusElementExistence₄ GeometricSubgroupClosure CliffordClosureAutomorphism
theorem desc {L O ι : Type} [Field L] (F : L →+* L) (θ : O → O) (hθ : Function.Surjective θ) (g : ι → O → L) (hg : ∀ i y, g i (θ y) = F (g i y)) (s : Finset ι) :
    ∀ c : ι → L, (∃ i ∈ s, c i ≠ 0) → (∀ y, ∑ i ∈ s, c i * g i y = 0) → ∃ c : ι → L, (∃ i ∈ s, c i ≠ 0) ∧ (∀ i ∈ s, F (c i) = c i) ∧ ∀ y, ∑ i ∈ s, c i * g i y = 0 := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rintro c ⟨i, hi, hc⟩ h
  have h1 : ∀ y, ∑ j ∈ s, c j / c i * g j y = 0 := fun y => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, h, zero_div]
  by_cases h2 : ∀ j ∈ s, F (c j / c i) = c j / c i
  · exact ⟨_, ⟨i, hi, div_ne_zero hc hc⟩, h2, h1⟩
  push Not at h2
  obtain ⟨j, hj, h2⟩ := h2
  obtain ⟨d, ⟨k, hk, d1⟩, d2, d3⟩ := ih _ (Finset.erase_ssubset hi) (fun j => F (c j / c i) - c j / c i)
    ⟨j, Finset.mem_erase.2 ⟨by rintro rfl; simp [hc] at h2, hj⟩, sub_ne_zero.2 h2⟩ fun y => by
      rw [Finset.sum_erase _ (by simp [hc])]
      obtain ⟨y, rfl⟩ := hθ y
      simp only [sub_mul, Finset.sum_sub_distrib, h1, sub_zero]
      simp only [hg, ← map_mul, ← map_sum, h1, map_zero]
  refine ⟨Function.update d i 0, ⟨k, Finset.mem_of_mem_erase hk, by rwa [Function.update_of_ne (Finset.ne_of_mem_erase hk)]⟩, fun j hj => ?_, fun y => ?_⟩
  · by_cases e : j = i
    · simp [e]
    · simpa [e] using d2 j (Finset.mem_erase.2 ⟨e, hj⟩)
  · rw [← Finset.sum_erase _ (a := i) (by simp), ← d3 y]
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
variable (k : Type) [Field k] {kb : Type} [Field kb] [Algebra k kb] {σ : Type} {l : ℕ}
theorem fixed [Finite k] {x : kb} (h : x ^ Nat.card k = x) : ∃ y, algebraMap k kb y = x := by
  have := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at h
  have h0 := FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card (p := Fintype.card k)
  refine Polynomial.Splits.mem_range_of_isRoot (Polynomial.splits_iff_card_roots.2 ?_) h0 (by simp [h])
  rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]; rfl
theorem ex_fr [Finite k] (R : Type) [CommRing R] [Algebra k R] (n : ℕ) : ∃ F : R →ₐ[k] R, ∀ x, F x = x ^ Nat.card k ^ n := by
  have := Fintype.ofFinite k
  exact ⟨FiniteField.frobeniusAlgHom k R ^ n, fun y => by simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]⟩
theorem ev_pow [Finite k] (n : ℕ) (y : σ → kb) (p : MvPolynomial σ k) : aeval (fun u => y u ^ Nat.card k ^ n) p = aeval y p ^ Nat.card k ^ n := by
  obtain ⟨F, hF⟩ := ex_fr k kb n
  simp only [← hF]
  exact (comp_aeval_apply y F p).symm
abbrev V (Z : Set (σ → kb)) := MvPolynomial σ k ⧸ vanishingIdeal k Z
def pt {Z : Set (σ → kb)} (y : Z) : V k Z →ₐ[k] kb := Ideal.Quotient.liftₐ _ (aeval y.1) fun _ hp => hp _ y.2
def IsFrobeniusStableSet (Z : Set (σ → kb)) : Prop := ∀ y ∈ Z, (fun u => y u ^ Nat.card k) ∈ Z
variable {k} {Z : Set (σ → kb)}
theorem pt_mk (y : Z) (p) : pt k y (Ideal.Quotient.mk _ p) = aeval y.1 p := rfl
theorem sep {a : V k Z} (h : ∀ y, pt k y a = 0) : a = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.2 fun y hy => h ⟨y, hy⟩
omit [Field k] [Algebra k kb] in
theorem IsFrobeniusStableSet.it (h : IsFrobeniusStableSet k Z) {y} (hy : y ∈ Z) (n : ℕ) : (fun u => y u ^ Nat.card k ^ n) ∈ Z := by
  induction n with
  | zero => simpa using hy
  | succ n ih => simpa only [pow_succ, pow_mul] using h _ ih
theorem per [Finite σ] (hb : Base k kb l) (y : σ → kb) : ∃ n, 1 ≤ n ∧ ∀ u, y u ^ Nat.card k ^ n = y u := by
  obtain ⟨n, hn, h⟩ := ex_rat hb (aeval y : MvPolynomial σ k →ₐ[k] kb)
  exact ⟨n, hn, fun u => by simpa using h (X u)⟩
theorem tens [Finite σ] (hb : Base k kb l) (h : IsFrobeniusStableSet k Z) {M : Type} [CommRing M] [Algebra k M] (P : Set (M →ₐ[k] kb)) (hP : ∀ m, (∀ z ∈ P, z m = 0) → m = 0)
    (t : M ⊗[k] V k Z) (ht : ∀ z ∈ P, ∀ y, Algebra.TensorProduct.productMap z (pt k y) t = 0) : t = 0 := by
  have := hb.1
  let b := Module.Free.chooseBasis k (V k Z)
  obtain ⟨m, rfl⟩ := TensorProduct.eq_repr_basis_right b t
  suffices m = 0 by simp [this]
  ext i
  refine hP _ fun z hz => ?_
  by_contra h0
  obtain ⟨F, hF⟩ := ex_fr k kb 1
  obtain ⟨c, ⟨j, hj, c1⟩, c2, c3⟩ := desc F.toRingHom (fun y : Z => ⟨_, h.it y.2 1⟩) (fun y => by
      obtain ⟨n, hn, hy⟩ := per hb y.1
      refine ⟨⟨_, h.it y.2 (n - 1)⟩, Subtype.ext (funext fun u => ?_)⟩
      simp only [← pow_mul, ← pow_add, Nat.sub_add_cancel hn, hy])
    (fun i y => pt k y (b i)) (fun i y => by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (b i)
      rw [← hp]; exact (ev_pow k 1 _ p).trans (hF _).symm) m.support (fun i => z (m i))
    ⟨i, Finsupp.mem_support_iff.2 fun e => h0 (by rw [e, map_zero]), h0⟩ fun y => by simpa [Finsupp.sum] using ht z hz y
  choose! d hd using fun i hi => fixed k (x := c i) (by simpa using (hF _).symm.trans (c2 i hi))
  have := linearIndependent_iff'.1 b.linearIndependent m.support d (sep fun y => by
    rw [← c3 y, map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul, Algebra.smul_def, hd i hi]) j hj
  exact c1 (by rw [← hd j hj, this, map_zero])
variable (k) (k' : Type) [Field k'] [Algebra k k'] [Algebra k' kb] [IsScalarTower k k' kb] (Z)
def up : V k Z →ₐ[k] V k' Z := Ideal.quotientMapₐ _ (mapAlgHom (Algebra.ofId k k')) fun p hp y hy => (aeval_map_algebraMap k' y p).trans (hp y hy)
variable {k k' Z}
theorem pt_up (y : Z) (a) : pt k' y (up k Z k' a) = pt k y a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact aeval_map_algebraMap k' y.1 a
theorem bc [Finite σ] (hb : Base k kb l) (h : IsFrobeniusStableSet k Z) : ∃ e : k' ⊗[k] V k Z ≃ₐ[k'] V k' Z, ∀ x, e (1 ⊗ₜ x) = up k Z k' x := by
  let f : k' ⊗[k] V k Z →ₐ[k'] V k' Z := Algebra.TensorProduct.lift (Algebra.ofId _ _) (up k Z k') fun _ _ => .all _ _
  refine ⟨.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun t ht => tens hb h {IsScalarTower.toAlgHom k k' kb} (fun m hm => by simpa using hm) t ?_, fun a => ?_⟩,
    fun x => (by simp [f] : f (1 ⊗ₜ x) = up k Z k' x)⟩
  · rintro _ rfl y
    rw [← map_zero (pt k' y), ← ht]
    clear ht
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [f, pt_up]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨aeval (fun u => 1 ⊗ₜ Ideal.Quotient.mk _ (X u)) a, ?_⟩
    have : f.comp (aeval fun u => 1 ⊗ₜ Ideal.Quotient.mk _ (X u)) = Ideal.Quotient.mkₐ k' _ := by
      ext u; simp [f]; exact congrArg (Ideal.Quotient.mk _) (map_X _ u)
    exact DFunLike.congr_fun this a
theorem deg1 (hb : Base k kb l) {B : Type} [CommRing B] [IsDomain B] [Algebra k B] [IsDomain (B ⊗[k] kb)] : ∃ g : FractionFieldGaloisGroup B, Deg k g 1 := by
  obtain ⟨h1, h2, -⟩ := hb
  have := h2.isAlgebraic
  have := h2.isAlgClosed
  have := Fintype.ofFinite k
  have : FaithfulSMul B (FractionFieldClosure B) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_fractionFieldClosure_injective B)
  have : Algebra.IsAlgebraic B (FractionFieldClosure B) := (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).2 inferInstance
  let ψ : B ⊗[k] kb →ₐ[B] FractionFieldClosure B := IsAlgClosed.lift
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower B (B ⊗[k] kb) (FractionFieldClosure B) := .of_algebraMap_eq fun x => (ψ.commutes x).symm
  have : FaithfulSMul (B ⊗[k] kb) (FractionFieldClosure B) := (faithfulSMul_iff_algebraMap_injective _ _).2 (Algebra.IsAlgebraic.injective_tower_top _ (algebraMap_fractionFieldClosure_injective B))
  have : Algebra.IsAlgebraic (B ⊗[k] kb) (FractionFieldClosure B) := .extendScalars (R := B) (FaithfulSMul.algebraMap_injective _ _)
  have : IsAlgClosure (B ⊗[k] kb) (FractionFieldClosure B) := ⟨inferInstance, inferInstance⟩
  let τ : B ⊗[k] kb ≃ₐ[B] B ⊗[k] kb := Algebra.TensorProduct.congr .refl (FiniteField.frobeniusAlgEquivOfAlgebraic k kb)
  let s := IsAlgClosure.equivOfEquiv (FractionFieldClosure B) (FractionFieldClosure B) τ.toRingEquiv
  have hs : ∀ p, s (ψ p) = ψ (τ p) := IsAlgClosure.equivOfEquiv_algebraMap (FractionFieldClosure B) (FractionFieldClosure B) τ.toRingEquiv
  refine ⟨mkG s fun y => by rw [← ψ.commutes, hs, τ.commutes], fun x hx => ?_⟩
  obtain ⟨M, hM, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  let i : kb →+* FractionFieldClosure B := ψ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k) (A := B)).toRingHom
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero hM (1 : kb)) (i := i) (x := x) (by simp [h])
  rw [← map_pow, pow_one, Nat.card_eq_fintype_card]
  exact hs _
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ProductConstantExtension
