import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Integrality.GaloisCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Algebra
open Filter Topology Function Bornology
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm.VolumeFormIntegrality
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S A α : Type} [NormedCommRing R] [Algebra (Unr p) R] [cR : Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [cS : Coef p S] [CommRing A] {m c : ℕ}
open StrictBoundaryNorm (big principalUnits₄)

@[elab_as_elim] theorem padicInt_dense_induction {P : Multiplicative ℤ_[p] → Prop} (a) (h : IsClosed {a | P a}) (k : ∀ n : ℕ, P (.ofAdd 1 ^ n)) : P a :=
  PadicInt.denseRange_natCast.induction_on (p := fun a => P (.ofAdd a)) a.toAdd h fun n => by rw [← nsmul_one]; exact k n

theorem exists_zpow {R : Type} [NormedCommRing R] [CompleteSpace R] [Algebra ℤ_[p] R] (h : ∀ a, ‖algebraMap ℤ_[p] R a‖ ≤ 1) (hp : ‖(p : R)‖ < 1)
    {t : R} (ht : ‖t‖ < 1) : ∃ κ : Multiplicative ℤ_[p] →* R, Continuous κ ∧ κ (.ofAdd 1) = 1 + t := by
  have c0 : Continuous (algebraMap ℤ_[p] R) := continuous_of_tendsto_nhds_zero _ (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => by
    obtain ⟨j, hj⟩ := (NormedAddGroup.tendsto_nhds_zero.1 (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp) ε hε).exists
    filter_upwards [(IsFiniteZpModule.isClopen_dvd (p := p) j).isOpen.mem_nhds (dvd_zero _)]
    rintro _ ⟨a, rfl⟩
    exact hj.trans_le' (by simpa using norm_mul_le_of_le (le_refl ‖(p : R) ^ j‖) (h a)))
  obtain ⟨f, cf, hf⟩ : ∃ f : ℤ_[p] → R, Continuous f ∧ ∀ n : ℕ, f n = (t + 1) ^ n := by
    refine ⟨fun a => ∑' n, t ^ n * algebraMap _ R (Ring.choose a n), continuous_tsum (fun n => continuous_const.mul (c0.comp (PadicInt.continuous_choose n)))
      (summable_norm_geometric_of_norm_lt_one ht) fun n a => (norm_mul_le_of_le le_rfl (h _)).trans_eq (mul_one _), fun n => ?_⟩
    simp only [Ring.choose_natCast, map_natCast, add_pow, one_pow, mul_one]
    exact tsum_eq_sum fun i h => by simp [Nat.choose_eq_zero_of_lt (show n < i by simpa using h)]
  have add (a b) : f (a + b) = f a * f b := PadicInt.denseRange_natCast.induction_on₂ (p := fun a b => f (a + b) = f a * f b)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => by simp only [← Nat.cast_add, hf, pow_add]) a b
  exact ⟨⟨⟨(f ·.toAdd), by simpa using hf 0⟩, add⟩, cf, show f 1 = _ by simpa [add_comm] using hf 1⟩

theorem exists_split {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (l : G →ₜ* Multiplicative ℚ_[p]) {g} (h : l g ≠ 1) :
    ∃ (ℓ : G →ₜ* Multiplicative ℤ_[p]) (s : Multiplicative ℤ_[p] →ₜ* G) (e : ℕ), (∀ a, ℓ (s a) = a) ∧ (∀ x, ℓ x = 1 ↔ l x = 1) ∧
      ℓ g = .ofAdd 1 ^ p ^ e := by
  obtain ⟨ℓ, γ, h1, h2⟩ : ∃ (ℓ : G →ₜ* Multiplicative ℤ_[p]) (γ : G), ℓ γ = .ofAdd 1 ∧ ∀ x, ℓ x = 1 ↔ l x = 1 :=
    let E := Edge.of l ⊤ (.subgroup ⊤ isClosed_univ) ⟨g, trivial, h⟩; ⟨_, _, E.ℓ₁_γ rfl, fun _ => E.ℓ₁_eq_one rfl⟩
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_zpow γ
  have sec (a) : ℓ (s a) = a := padicInt_dense_induction a (isClosed_eq (by fun_prop) continuous_id) fun n => by rw [map_pow, map_pow, hs, h1]
  obtain ⟨w, e, he⟩ : ∃ (w : ℤ_[p]ˣ) (e : ℕ), (ℓ g).toAdd = w * (p : ℤ_[p]) ^ e := ⟨_, _, PadicInt.unitCoeff_spec (x := (ℓ g).toAdd) (mt (h2 g).1 h)⟩
  have (w : ℤ_[p]) : ∃ f : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p], ∀ a, f a = .ofAdd (w * a.toAdd) :=
    ⟨⟨(AddMonoidHom.mulLeft w).toMultiplicative, IsFiniteZpModule.continuous (p := p) _⟩, fun _ => rfl⟩
  choose f hf using this
  exact ⟨(f w⁻¹.1).comp ℓ, s.comp (f w), e, by simp [hf, sec], by simp [hf, h2], by simp [hf, he, ← ofAdd_nsmul]⟩

variable (K) in
structure Split where
  ℓ : Kˣ →ₜ* Multiplicative ℤ_[p]
  s : Multiplicative ℤ_[p] →ₜ* Kˣ
  e : ℕ
  sec : ∀ a, ℓ (s a) = a
  mem : ∀ a, s a ∈ principalUnits₄ K
  ker : ∀ d ∈ principalUnits₄ K, ℓ d = 1 ↔ Algebra.norm ℚ_[p] (d : K) = 1
  gen : ℓ (StrictBoundaryNorm.gen K) = .ofAdd 1 ^ p ^ e

variable (K) in
theorem nonempty_split (hp : p ≠ 2) : Nonempty (Split K) := by
  have := Vec.CoefficientExtension₂.zpFinite p K
  obtain ⟨π, hπ⟩ := Vec.CoefficientExtension₂.exists_retract p K
  obtain ⟨l, -, hl⟩ := Vec.CoefficientExtension₂.exists_ℓ p K
  have ker (d) : l d = 1 ↔ Algebra.norm ℚ_[p] d.1.1 = 1 := by
    rw [← toAdd_eq_zero, hl, ← norm_eq_zero, StrictBoundaryNorm.norm_padicLog hp (x := Algebra.norm ℚ_[p] d.1.1) (BlockBoundary.size_lt d.2), norm_sub_eq_zero_iff]
  obtain ⟨ℓ, s, e, h1, h2, h3⟩ := exists_split l (g := ⟨StrictBoundaryNorm.gen K, StrictBoundaryNorm.gen_lt⟩) (mt (ker _).1 (norm_sub_pos_iff.1 (BlockBoundary.cyc_gen (K := K)).pos))
  exact ⟨ℓ.comp π, (Vec.CoefficientExtension₂.incl K).comp s, e, fun a => (congrArg ℓ (hπ _)).trans (h1 a), fun a => (s a).2,
    fun d h => (congrArg ℓ (hπ ⟨d, h⟩)).congr_left.trans ((h2 _).trans (ker _)), (congrArg ℓ (hπ ⟨StrictBoundaryNorm.gen K, StrictBoundaryNorm.gen_lt⟩)).trans h3⟩

def gens (η : Kˣ →* A) : Set A := insert (p : A) ((η · - 1) '' {d | d ∈ principalUnits₄ K ∧ Algebra.norm ℚ_[p] (d : K) = 1})

theorem gens_map {B : Type} [CommRing B] (f : A →+* B) {η : Kˣ →* A} {ξ : Kˣ →* B} (h : ∀ x, f (η x) = ξ x) : gens ξ = f '' gens η := by
  simp only [gens, Set.image_insert_eq, Set.image_image, map_sub, map_one, map_natCast, h]

def IsUniformlyPowerBoundedQuotient (k : ℕ) (X : Set R) (t : R) : Prop := ∃ τ, τ * t = 1 ∧ ∀ᶠ O in big R, ∀ x ∈ X, τ ^ k * x ∈ O

theorem IsUniformlyPowerBoundedQuotient.perturb [IsUltrametricDist R] [CompleteSpace R] {X : Set R} {t t' x y : R} (h : IsUniformlyPowerBoundedQuotient (c + 2) X t) (nil : IsTopologicallyNilpotent t)
    (hx : x ∈ X) (hy : y ∈ X) (a b) (bd : ∀ᶠ O in big R, t ∈ O ∧ a ∈ O ∧ b ∈ O) (e : t' = t - x * a - y * b) : IsUniformlyPowerBoundedQuotient (c + 2) X t' := by
  obtain ⟨τ, h1, h2⟩ := h
  obtain ⟨v, h3, h4⟩ := StrictBoundaryNorm.big_inv nil (x := t ^ c * (τ ^ (c + 2) * x * a + τ ^ (c + 2) * y * b)) <| (h2.and bd).mono fun O ⟨h, t, a, b⟩ =>
    mul_mem (pow_mem t _) (add_mem (mul_mem (h _ hx) a) (mul_mem (h _ hy) b))
  refine ⟨v * τ, ?_, (h2.and h4).mono fun O h x k => by rw [mul_pow, mul_assoc]; exact mul_mem (pow_mem h.2 _) (h.1 x k)⟩
  have : (τ * t) ^ (c + 1) = 1 := by simp [h1]
  rw [e]; linear_combination h3 + v * h1 + v * τ * (x * a + y * b) * this

namespace Split
variable (Z : Split K) {η : Kˣ →* R} {δ : Kˣ →ₜ* Rˣ} {t : R}

def u : Kˣ := Z.s (.ofAdd 1)

structure Has (δ : Kˣ →ₜ* Rˣ) (η : Kˣ →* R) (t : R) : Prop where
  ker : ∀ x, Z.ℓ x = 1 → (δ x).1 = η x
  eq : (δ Z.u).1 - 1 = t

theorem near_iff : Near (c + 2) δ ↔ IsUniformlyPowerBoundedQuotient (p ^ Z.e * (c + 2)) (gens (vl δ)) ((δ Z.u).1 - 1) := by
  have := cR.ultra
  have := cR.complete
  have hu : Z.u ∈ principalUnits₄ K := Z.mem _
  obtain ⟨d, hd, e⟩ : ∃ d, (δ d).1 - 1 ∈ gens (vl δ) ∧ tOf δ = δ d * (δ Z.u).1 ^ p ^ Z.e - 1 :=
    have m : StrictBoundaryNorm.gen K / Z.u ^ p ^ Z.e ∈ principalUnits₄ K := div_mem StrictBoundaryNorm.gen_lt (pow_mem hu _)
    ⟨_, .inr ⟨_, ⟨m, (Z.ker _ m).1 (by simp [u, Z.sec, Z.gen])⟩, rfl⟩, by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← map_pow, ← map_mul, div_mul_cancel]; rfl⟩
  have nil : IsTopologicallyNilpotent _ := StrictBoundaryNorm.nil δ hu
  have bd : ∀ᶠ O in big R, (δ Z.u).1 - 1 ∈ O ∧ tOf δ ∈ O :=
    (StrictBoundaryNorm.big_char δ).mono fun O h => ⟨sub_mem (h _ hu) O.one_mem, sub_mem (h _ StrictBoundaryNorm.gen_lt) O.one_mem⟩
  rw [← sub_add_cancel (δ Z.u).1 1] at e
  generalize (δ Z.u).1 - 1 = t at e nil bd ⊢
  obtain ⟨a, ha, f⟩ : ∃ a, (∀ O : Subring R, t ∈ O → a ∈ O) ∧ (t + 1) ^ p ^ Z.e = t ^ p ^ Z.e + 1 + p * a := by
    obtain ⟨a, h⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (⟨t, Subring.subset_closure rfl⟩ : Subring.closure {t}) 1 Z.e
    exact ⟨t * a, fun O k => mul_mem k (Subring.closure_le.2 (by simpa) a.2), by simpa [mul_assoc] using congrArg Subtype.val h⟩
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ Z.e))
  rw [hq] at e f ⊢
  calc Near (c + 2) δ ↔ IsUniformlyPowerBoundedQuotient (c + 2) (gens (vl δ)) (tOf δ) := by
        simp only [StrictBoundaryNorm.near_iff, IsUniformlyPowerBoundedQuotient, gens, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_setOf, and_imp, characterValue_apply]
    _ ↔ IsUniformlyPowerBoundedQuotient (c + 2) (gens (vl δ)) (t ^ (q + 1)) :=
      ⟨fun h => h.perturb (StrictBoundaryNorm.nil δ StrictBoundaryNorm.gen_lt) (.inl rfl) hd a ((t + 1) ^ (q + 1))
        (bd.mono fun O h => ⟨h.2, ha O h.1, pow_mem (add_mem h.1 O.one_mem) _⟩) (by linear_combination -e - f),
      fun h => h.perturb (by simpa [IsTopologicallyNilpotent, pow_right_comm t (q + 1)] using Tendsto.pow nil (q + 1)) (.inl rfl) hd (-a) (-(t + 1) ^ (q + 1))
        (bd.mono fun O h => ⟨pow_mem h.1 _, neg_mem (ha O h.1), neg_mem (pow_mem (add_mem h.1 O.one_mem) _)⟩) (by linear_combination e + f)⟩
    _ ↔ _ := by
      simp only [IsUniformlyPowerBoundedQuotient, pow_mul]
      refine ⟨fun ⟨τ, h, k⟩ => ?_, fun ⟨τ, h, k⟩ => ⟨_, pow_mul_pow_eq_one _ h, k⟩⟩
      have : τ * t ^ q * t = 1 := by linear_combination h
      exact ⟨_, this, by rwa [left_inv_eq_right_inv (pow_mul_pow_eq_one (q + 1) this) ((mul_comm ..).trans h)]⟩

theorem exists_has (h : Lev m η) (hm : m ≠ 0) (ht : ‖t‖ < 1) : ∃ δ, IsGal δ ∧ Z.Has δ η t := by
  have := cR.ultra
  have := cR.complete
  obtain ⟨κ, cont, e⟩ : ∃ κ : Multiplicative ℤ_[p] →* R, Continuous κ ∧ κ (.ofAdd 1) = 1 + t := by
    let _ := ((algebraMap (Unr p) R).comp ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict (Unr p) (Subalgebra.algebraMap_mem _))).toAlgebra
    exact exists_zpow (fun _ => cR.norm_le _) cR.norm_p ht
  obtain ⟨r, r1, h⟩ := h
  have le (a) : ‖κ a - 1‖ ≤ ‖t‖ := padicInt_dense_induction a (isClosed_le (by fun_prop) continuous_const) fun n => by
    rw [map_pow, e]; exact Pow.pow_sub_one_le ht.le (by simp) n
  obtain ⟨δ, h1, h2⟩ := Lev.gal (η := η.comp (.id _ / (Z.s.comp Z.ℓ).toMonoidHom) * κ.comp Z.ℓ.toMonoidHom) ⟨_, max_lt r1 ht, fun x => by
    rw [MonoidHom.mul_apply, mul_pow]
    exact Pow.mul_sub_one_le (max_lt r1 ht).le (le_sup_of_le_left (h _)) (le_sup_of_le_right (Pow.pow_sub_one_le ht.le (le _) m))⟩ hm
  replace h2 (x) : (δ x).1 = η (x / Z.s (Z.ℓ x)) * κ (Z.ℓ x) := DFunLike.congr_fun h2 x
  exact ⟨δ, h1, fun x h => by simp [h2, h], by simp [h2, u, Z.sec, e]⟩

theorem exists_val : ∃ (v : Kˣ →* Multiplicative ℤ) (x : Kˣ) (n : ℕ), 0 < n ∧ Z.ℓ x = 1 ∧ v x = .ofAdd (n : ℤ) := by
  have ne (x : Kˣ) : Algebra.norm ℚ_[p] x.1 ≠ 0 := (x.isUnit.map _).ne_zero
  obtain ⟨v, hv⟩ : ∃ v : Kˣ →* Multiplicative ℤ, ∀ x, v x = .ofAdd (Algebra.norm ℚ_[p] x.1).valuation :=
    ⟨.mk' (fun x => .ofAdd (Algebra.norm ℚ_[p] x.1).valuation) fun x y => by rw [← ofAdd_add, ← Padic.valuation_mul (ne x) (ne y), ← map_mul]; rfl, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := (NeZero.ne (p : ℚ_[p])).isUnit.map (algebraMap _ K)
  have one (d) (h : d ∈ principalUnits₄ K) : v d = 1 := by
    have := (Padic.norm_eq_zpow_neg_valuation (ne d)).symm.trans (Pow.norm_of_sub_one (BlockBoundary.size_lt h))
    rw [zpow_eq_one_iff_right₀ p.cast_nonneg (mod_cast (Fact.out : p.Prime).ne_one), neg_eq_zero] at this
    rw [hv, this]; rfl
  refine ⟨v, x / Z.s (Z.ℓ x), Module.finrank ℚ_[p] K, Module.finrank_pos, by simp [Z.sec], ?_⟩
  rw [map_div, one _ (Z.mem _), hv, hx, Algebra.norm_algebraMap]; simp

variable {Z}
theorem Has.near_iff (h : Z.Has δ η t) : Near (c + 2) δ ↔ IsUniformlyPowerBoundedQuotient (p ^ Z.e * (c + 2)) (gens η) t := by
  rw [Z.near_iff, h.eq, show gens (vl δ) = gens η from
    congrArg (insert _) (Set.image_congr fun d k => by rw [← h.ker d ((Z.ker d k.1).2 k.2)]; rfl)]

theorem Has.map (h : Z.Has δ η t) (f : R →+* S) (hf : Continuous f) {δ' ξ t'} (k : Z.Has δ' ξ t') (e : ∀ x, f (η x) = ξ x) (et : f t = t') (x) :
    f (δ x) = δ' x := by
  replace et : f (δ (Z.s (.ofAdd 1))) = δ' (Z.s (.ofAdd 1)) := by simpa [← h.eq, ← k.eq, u] using et
  have h1 (a) : f (δ (Z.s a)) = δ' (Z.s a) := padicInt_dense_induction a (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [et])
  obtain ⟨y, a, hy, rfl⟩ : ∃ y a, Z.ℓ y = 1 ∧ x = y * Z.s a := ⟨x / Z.s (Z.ℓ x), Z.ℓ x, by simp [Z.sec]⟩
  simp [h1, h.ker y hy, k.ker y hy, e]

end Split

end ArtinSoluble.L.Blk.BlockVolumeForm.VolumeFormIntegrality
