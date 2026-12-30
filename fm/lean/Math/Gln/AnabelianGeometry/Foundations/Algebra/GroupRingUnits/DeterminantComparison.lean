import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.IntegralLogarithm
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.AugmentationDecomposition PadicSections.G.IntegralLogarithm
namespace PadicSections.G.TraceDivisibility
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O} {Γ T : Type} [Group Γ] [Ring T] [Algebra O T]
theorem part {m : Γ →* Tˣ} {n : ℕ} (hT : IsTruncatedGroupRing O m n) {r : Fin 2 → ℕ} (x : ∀ i, Fin (r i) → Γ)
    (hx : Subgroup.closure (Set.range fun p : Σ i, Fin (r i) => x p.1 p.2) = ⊤) (i : Fin 2) (f : T →ₐ[O] T)
    (hf : ∀ j k, i ≠ j → f (m (x j k)) = m (x j k)) (t : T) :
    ∃ (c : Fin (r i) → O) (z : T), z ∈ AugmentationPower O m 2 ∧ f t - t = ∑ k, c k • (f (m (x i k)) - m (x i k)) + (f z - z) := by
  obtain ⟨c₀, c, z, hz, rfl⟩ := decomp hT _ hx t
  refine ⟨fun k => c ⟨i, k⟩, z, hz, ?_⟩
  have : ∑ p : Σ i, Fin (r i), c p • (f (m (x p.1 p.2)) - m (x p.1 p.2)) = ∑ k, c ⟨i, k⟩ • (f (m (x i k)) - m (x i k)) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · intro j _ hj; simp [hf j _ hj.symm]
    · simp
  rw [← this]
  simp only [map_add, map_smul, map_sum, map_sub, map_one, smul_sub, Finset.sum_sub_distrib]
  abel
theorem tr_dvd (c : ℕ) (a : O) : (l : ℤ_[l]) ^ c ∣ Algebra.trace ℤ_[l] O ((l : O) ^ c * a) := by
  refine ⟨Algebra.trace ℤ_[l] O a, ?_⟩
  rw [← smul_eq_mul ((l : ℤ_[l]) ^ c), ← map_smul, Algebra.smul_def]; simp
theorem lift_one (hN : UnramifiedGroupAlgebraFact) (h : IsUnramifiedWithFrobenius l O si) {m : Γ →* Tˣ} {n : ℕ} (hT : IsTruncatedGroupRing O m n) {γ : T → T ⧸ CommutatorSubmodule O T} (hγ : Gam O si l m γ)
    (h3 : ∀ (a : Γ →₀ O) (y : T), (∀ g, Algebra.trace ℤ_[l] O (a g) = 0) → y - (a.sum fun g c => c • ((m g : T) - 1)) ∈ AugmentationPower O m 2 →
      ∃ v, v - 1 ∈ AugmentationPower O m 1 ∧ γ v = (CommutatorSubmodule O T).mkQ y) {r : ℕ} (x : Fin r → Γ) (φ : Γ →* Γ) (f : T →ₐ[O] T) (hf : ∀ g, f (m g) = m (φ g))
    {e' : ℕ} {b : O} (hb : Algebra.trace ℤ_[l] O b = (l : ℤ_[l]) ^ e') (c₂ : ℕ) (c : Fin r → O) {z : T} (hz : z ∈ AugmentationPower O m 2)
    (hc : ∀ k, (l : ℤ_[l]) ^ (c₂ + e') ∣ Algebra.trace ℤ_[l] O (c k)) :
    ∃ v, v - 1 ∈ AugmentationPower O m 1 ∧ f v - 1 ∈ AugmentationPower O m 1 ∧ ∃ w, γ (f v) - γ v -
      (CommutatorSubmodule O T).mkQ (∑ k, c k • (f (m (x k)) - m (x k)) + (f z - z)) = (l : O) ^ c₂ • w := by
  choose s hs using hc
  let c' : Fin r → O := fun k => c k - (l : O) ^ c₂ * (s k • b)
  have hc' : ∀ k, Algebra.trace ℤ_[l] O (c' k) = 0 := by
    intro k
    have : (l : O) ^ c₂ * (s k • b) = ((l : ℤ_[l]) ^ c₂ * s k) • b := by simp [Algebra.smul_def, mul_assoc]
    simp only [c', map_sub, this, map_smul, hb, hs, smul_eq_mul]; ring
  obtain ⟨v, hv, hy⟩ := h3 (∑ k, Finsupp.single (x k) (c' k)) (∑ k, c' k • ((m (x k) : T) - 1) + z) (fun g => by
    rw [Finsupp.finset_sum_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finsupp.single_apply]; split_ifs <;> simp [hc']) (by
    rw [← Finsupp.linearCombination_apply, map_sum]; simpa using hz)
  obtain ⟨h1, w, hw⟩ := gam_phi hN h hT hγ φ f hf c₂ hv hy
  refine ⟨v, hv, h1, w - (CommutatorSubmodule O T).mkQ (∑ k, (s k • b) • (f (m (x k)) - m (x k))), ?_⟩
  rw [smul_sub, ← hw, hy, ← map_smul, sub_sub, sub_sub, ← map_add, ← map_add]
  congr 2
  simp only [c', map_add, map_smul, map_sum, map_sub, map_one, smul_sub, Finset.sum_sub_distrib, sub_smul, mul_smul, Finset.smul_sum]
  abel
theorem tr_coef (h : IsUnramifiedWithFrobenius l O si) {m : Γ →* Tˣ} {n : ℕ} (hT : IsTruncatedGroupRing O m n) {r : ℕ} (x : Fin r → Γ) (φ ψ : Γ →* Γ) (f f' : T →ₐ[O] T)
    (hf : ∀ g, f (m g) = m (φ g)) (hf' : ∀ g, f' (m g) = m (ψ g)) (c₁ e : ℕ) (k : Fin r) (χ : Γ →* Multiplicative ℤ_[l])
    (h1 : ∀ j, (l : ℤ_[l]) ^ (c₁ + e) ∣ (χ (φ (x j))).toAdd - (χ (x j)).toAdd - if j = k then (l : ℤ_[l]) ^ e else 0)
    (h2 : ∀ g, χ (ψ g) = χ g) {j : ℕ} {u u' a a' : MonoidAlgebra O Γ} (hu : mp O m u - 1 ∈ AugmentationPower O m 1) (hu' : mp O m u' - 1 ∈ AugmentationPower O m 1)
    (ha : IsFrobeniusPowerQuotient O si l j u a) (ha' : IsFrobeniusPowerQuotient O si l j u' a') (c : Fin r → O) {z : T} (hz : z ∈ AugmentationPower O m 2) (t w : T)
    (H : mp O m a - mp O m a' - ((∑ k, c k • (f (m (x k)) - m (x k)) + (f z - z)) + (f' t - t)) - (l : O) ^ (c₁ + e) • w ∈ CommutatorSubmodule O T) :
    (l : ℤ_[l]) ^ c₁ ∣ Algebra.trace ℤ_[l] O (c k) := by
  obtain ⟨L, L1, L2, L3, L4⟩ := lam h hT χ
  have e1 : L (f' t) = L t := by
    clear H
    obtain ⟨y, rfl⟩ := surj hT t
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g c => simp [hf', L1, h2]
  have e2 : L (f z) = 0 := by
    apply L2
    apply ik_comp_hom_le m φ
    rw [← map_augmentationPower f hf]; exact ⟨_, hz, rfl⟩
  have e3 := congrArg (Algebra.trace ℤ_[l] O) (L3 _ H)
  have e4 : ∀ (a : O) (s : ℤ_[l]), Algebra.trace ℤ_[l] O (a * algebraMap _ _ s) = Algebra.trace ℤ_[l] O a * s := by
    intro a s; rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  simp only [map_sub, map_add, map_sum, map_smul, e1, e2, L2 z hz, L4 j u a hu ha, L4 j u' a' hu' ha', hf, L1, smul_eq_mul,
    mul_sub, e4, map_zero] at e3
  have e5 := Finset.dvd_sum (s := Finset.univ) fun j _ => (h1 j).mul_left (Algebra.trace ℤ_[l] O (c j))
  simp only [mul_sub, mul_ite, mul_zero] at e5
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at e5
  have e6 := (e5.add (tr_dvd (c₁ + e) (L w))).neg_right
  have hl : (l : ℤ_[l]) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  rw [← mul_dvd_mul_iff_right hl, ← pow_add]
  convert e6 using 1
  linear_combination -e3
theorem core (hN : UnramifiedGroupAlgebraFact) (hG1 : G1) (hG3 : G3) (h : IsUnramifiedWithFrobenius l O si) {m : Γ →* Tˣ} {n : ℕ} (hT : IsTruncatedGroupRing O m n) {r : Fin 2 → ℕ} (x : ∀ i, Fin (r i) → Γ)
    (hx : Subgroup.closure (Set.range fun p : Σ i, Fin (r i) => x p.1 p.2) = ⊤) (c e : ℕ) : ∃ c' : ℕ,
    ∀ (φ : Fin 2 → Γ →* Γ) (f : Fin 2 → T →ₐ[O] T), (∀ i g, f i (m g) = m (φ i g)) → (∀ i j k, i ≠ j → φ i (x j k) = x j k) →
    ∀ χ : ∀ i, Fin (r i) → Γ →* Multiplicative ℤ_[l],
    (∀ i k j, (l : ℤ_[l]) ^ c' ∣ (χ i k (φ i (x i j))).toAdd - (χ i k (x i j)).toAdd - if j = k then (l : ℤ_[l]) ^ e else 0) →
    (∀ i j k g, i ≠ j → χ i k (φ j g) = χ i k g) → ∀ u u' : MonoidAlgebra O Γ, mp O m u - 1 ∈ AugmentationPower O m 1 → mp O m u' - 1 ∈ AugmentationPower O m 1 →
    (∃ j₀, ∀ j ≥ j₀, ∀ a a', IsFrobeniusPowerQuotient O si l j u a → IsFrobeniusPowerQuotient O si l j u' a' → ∃ t₀ t₁ z : T,
      mp O m a - mp O m a' - ((f 0 t₀ - t₀) + (f 1 t₁ - t₁)) - (l : O) ^ c' • z ∈ CommutatorSubmodule O T) →
    ∀ (C : Type) [CommMonoid C] (D : T →* C), (∀ y, D (1 + (l : O) ^ c • y) = 1) → (∀ i v, D (f i v) = D v) →
    ∃ g, D (mp O m u) = D (mp O m u') * D (m g) := by
  obtain ⟨γ, hγ, g1⟩ := hG1 l O si h Γ T m n hT
  obtain ⟨g3, g3'⟩ := hG3 l O si h Γ T m n hT γ hγ
  obtain ⟨c₂, g4⟩ := g3' c
  obtain ⟨e', b, hb⟩ := tr_pow h
  refine ⟨c₂ + e' + e, ?_⟩
  rintro φ f hf hφ χ χ1 χ2 u u' hu hu' ⟨j₀, hj⟩ C _ D D1 D2
  obtain ⟨j₁, hj₁⟩ := hγ c₂
  obtain ⟨a, ha⟩ := hN l O si h Γ (max j₀ j₁) u
  obtain ⟨a', ha'⟩ := hN l O si h Γ (max j₀ j₁) u'
  obtain ⟨t₀, t₁, z, H⟩ := hj _ (le_max_left _ _) a a' ha ha'
  obtain ⟨p, hp⟩ := hj₁ _ (le_max_right _ _) u a hu ha
  obtain ⟨p', hp'⟩ := hj₁ _ (le_max_right _ _) u' a' hu' ha'
  obtain ⟨c0, z0, hz0, E0⟩ := part hT x hx 0 (f 0) (fun j k hj => by rw [hf, hφ _ _ _ hj]) t₀
  obtain ⟨c1, z1, hz1, E1⟩ := part hT x hx 1 (f 1) (fun j k hj => by rw [hf, hφ _ _ _ hj]) t₁
  obtain ⟨v0, hv0, fv0, w0, hw0⟩ := lift_one hN h hT hγ g3 (x 0) (φ 0) (f 0) (hf 0) hb c₂ c0 hz0 fun k =>
    tr_coef h hT (x 0) (φ 0) (φ 1) (f 0) (f 1) (hf 0) (hf 1) _ e k (χ 0 k) (χ1 0 k) (fun g => χ2 0 1 k g (by decide))
      hu hu' ha ha' c0 hz0 t₁ z (by rw [← E0]; exact H)
  obtain ⟨v1, hv1, fv1, w1, hw1⟩ := lift_one hN h hT hγ g3 (x 1) (φ 1) (f 1) (hf 1) hb c₂ c1 hz1 fun k =>
    tr_coef h hT (x 1) (φ 1) (φ 0) (f 1) (f 0) (hf 1) (hf 0) _ e k (χ 1 k) (χ1 1 k) (fun g => χ2 1 0 k g (by decide))
      hu hu' ha ha' c1 hz1 t₀ z (by rw [← E1, add_comm (f 1 t₁ - t₁)]; exact H)
  rw [← E0] at hw0; rw [← E1] at hw1
  have hV := one_mul_mem hT hv0 hv1
  have hV' := one_mul_mem hT fv0 fv1
  have hU := one_mul_mem hT hu hV
  have hU' := one_mul_mem hT hu' hV'
  obtain ⟨U, eU, -⟩ := unit_of hT hU
  obtain ⟨U', eU', iU⟩ := unit_of hT hU'
  obtain ⟨V, eV, -⟩ := unit_of hT hV
  have hW : (U * U'⁻¹).1 - 1 ∈ AugmentationPower O m 1 := by rw [Units.val_mul, eU]; exact one_mul_mem hT hU iU
  have eW : (U * U'⁻¹).1 * (mp O m u' * (f 0 v0 * f 1 v1)) = mp O m u * (v0 * v1) := by rw [← eU, ← eU']; simp
  have k1 := (g1 _ _ hW hU').1
  rw [eW, (g1 _ _ hu hV).1, (g1 _ _ hu' hV').1, (g1 _ _ hv0 hv1).1, (g1 _ _ fv0 fv1).1] at k1
  have k2 : (CommutatorSubmodule O T).mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero _).2 H
  rw [map_sub, map_sub, map_sub, map_add, map_smul, add_assoc, pow_add, mul_smul] at k2
  obtain ⟨g, w, y, hw, -, E⟩ := g4 (U * U'⁻¹) hW ⟨p - p' - w0 - w1 + (l : O) ^ (e' + e) • (CommutatorSubmodule O T).mkQ z, by
    rw [smul_add, smul_sub, smul_sub, smul_sub, ← hp, ← hp', ← hw0, ← hw1, ← sub_eq_zero.1 k2, eq_sub_of_add_eq k1.symm]; abel⟩
  refine ⟨g, ?_⟩
  have k3 : D w = 1 := by
    have := Abelianization.commutator_subset_ker (Units.map D) hw
    exact congrArg Units.val this
  have k4 := congrArg D eW
  rw [E] at k4
  simp only [map_mul, k3, D1, D2, mul_one] at k4
  rw [← map_mul D v0 v1, ← eV, ← mul_assoc] at k4
  rw [mul_comm]
  exact ((V.isUnit.map D).mul_left_inj.1 k4).symm
end PadicSections.G.TraceDivisibility
