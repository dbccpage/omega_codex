import Mathlib
namespace ArtinSoluble.R.Divides
variable {R : Type} [CommRing R]

def sat (y : Ideal R) [y.IsPrime] (I : Ideal R) : Ideal R :=
  (I.map (algebraMap R (Localization.AtPrime y))).comap (algebraMap R (Localization.AtPrime y))

theorem mem_sat {y : Ideal R} [y.IsPrime] {I : Ideal R} {z : R} :
    z ∈ sat y I ↔ ∃ t ∉ y, t * z ∈ I :=
  IsLocalization.algebraMap_mem_map_algebraMap_iff y.primeCompl _ I z

theorem mem_of_forall_mem_sup_pow [IsNoetherianRing R] [IsLocalRing R] {I n : Ideal R} (hn : n ≠ ⊤)
    {z : R} (h : ∀ k : ℕ, z ∈ I ⊔ n ^ k) : z ∈ I := by
  have h0 := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ I) n hn
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R, ← h0, Submodule.mem_iInf]
  intro k
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h k)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
  have : Ideal.Quotient.mk I b = b • (1 : R ⧸ I) := Algebra.algebraMap_eq_smul_one (A := R ⧸ I) b
  rw [this]
  exact Submodule.smul_mem_smul hb trivial

theorem mem_sat_of_forall [IsNoetherianRing R] {y I : Ideal R} [y.IsPrime] {z : R}
    (h : ∀ k : ℕ, z ∈ sat y (I ⊔ y ^ k)) : z ∈ sat y I := by
  rw [sat, Ideal.mem_comap]
  refine mem_of_forall_mem_sup_pow (R := Localization.AtPrime y)
    (n := y.map (algebraMap R _)) ?_ fun k => ?_
  · rw [Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.IsPrime.ne_top'
  · rw [← Ideal.map_pow, ← Ideal.map_sup]
    exact h k

theorem limit [IsNoetherianRing R] [IsLocalRing R] {y n : Ideal R} [y.IsPrime] (hn : n ≠ ⊤)
    {θ D z : R}
    (h : ∀ k m : ℕ, ∃ f : R, z - f ∈ y ^ k ⊔ n ^ m ∧ ∃ t ∉ y, t * (D * f) ∈ Ideal.span {θ} ⊔ y ^ k) :
    ∃ t ∉ y, θ ∣ t * (D * z) := by
  simp_rw [← Ideal.mem_span_singleton]
  refine mem_sat.1 (mem_sat_of_forall fun k => mem_of_forall_mem_sup_pow hn fun m => ?_)
  obtain ⟨f, h1, h2⟩ := h k m
  rw [show D * z = D * f + D * (z - f) by ring]
  refine add_mem (Ideal.mem_sup_left (mem_sat.2 h2)) (Ideal.mul_mem_left _ _ ?_)
  have : y ^ k ≤ sat y (Ideal.span {θ} ⊔ y ^ k) := le_sup_right.trans Ideal.le_comap_map
  exact sup_le_sup_right this (n ^ m) h1

theorem linear_mem_of_mem_map {C : Type} [CommRing C] [Algebra R C] (ℓ : C →ₗ[R] R) {I : Ideal R}
    {c : C} (h : c ∈ I.map (algebraMap R C)) : ℓ c ∈ I := by
  have h' : c ∈ I • (⊤ : Submodule R C) := by rwa [Ideal.smul_top_eq_map]
  refine Submodule.smul_induction_on h' (fun r hr x _ => ?_) fun a b ha hb => ?_
  · rw [map_smul]; exact I.mul_mem_right _ hr
  · rw [map_add]; exact add_mem ha hb

def Kills (θ : R) (q : Ideal R) : Prop := ∃ z, ¬ θ ∣ z ∧ ∀ a ∈ q, θ ∣ a * z

theorem dvd_of_forall_kills [IsNoetherianRing R] {θ z : R}
    (h : ∀ q : Ideal R, q.IsPrime → θ ∈ q → Kills θ q → ∃ t ∉ q, θ ∣ t * z) : θ ∣ z := by
  by_contra hz
  have key : ∀ a w : R, a ∈ (⊥ : Submodule R (R ⧸ Ideal.span {θ})).colon {Ideal.Quotient.mk _ w} ↔
      θ ∣ a * w := fun a w => by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_dvd]; rfl
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
    (Ideal.Quotient.mk (Ideal.span {θ}) z) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_dvd])
  obtain ⟨hp, w, rfl⟩ := isAssociatedPrime_iff.1 hq
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨t, ht, hd⟩ := h _ hp ((key _ _).2 (dvd_mul_right _ _))
    ⟨w, fun hw => hp.one_notMem ((key _ _).2 (by simpa)), fun a ha => (key _ _).1 ha⟩
  exact ht (hle ((key _ _).2 hd))

theorem exists_between [IsNoetherianRing R] {θ u z : R} {q y : Ideal R} [y.IsPrime]
    (hreg : ∀ a, θ ∣ u * a → θ ∣ a) (hu : u ∈ y) (hq : ∀ a ∈ q, θ ∣ a * z)
    (hz : z ∉ sat y (Ideal.span {θ})) :
    ∃ x : Ideal R, x.IsPrime ∧ q ≤ x ∧ x ≤ y ∧
      ∃ w, ∀ a, a ∈ x ↔ a * w ∈ Ideal.span {θ} ⊔ Ideal.span {u} := by
  set I := Ideal.span {θ} ⊔ Ideal.span {u}
  have h1 : ∃ w, (∀ a ∈ q, θ ∣ a * w) ∧ w ∉ sat y I := by
    by_contra! hc
    have h2 : ∀ k : ℕ, ∃ w, (∀ a ∈ q, θ ∣ a * w) ∧ ∃ t ∉ y, θ ∣ t * z - u ^ k * w := by
      intro k
      induction k with
      | zero => exact ⟨z, hq, 1, Ideal.IsPrime.one_notMem ‹_›, by simp⟩
      | succ k ih =>
        obtain ⟨w, hw, t, ht, e, he⟩ := ih
        obtain ⟨s, hs, h⟩ := mem_sat.1 (hc w hw)
        obtain ⟨b, hb, c, hc', h⟩ := Submodule.mem_sup.1 h
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hb
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hc'
        refine ⟨c, fun a ha => hreg _ ?_, s * t, Ideal.IsPrime.mul_notMem ‹_› hs ht,
          s * e + u ^ k * b, by linear_combination s * he - u ^ k * h⟩
        obtain ⟨d, hd⟩ := hw a ha
        exact ⟨s * d - a * b, by linear_combination a * h + s * hd⟩
    refine hz (mem_sat_of_forall fun k => ?_)
    obtain ⟨w, -, t, ht, h⟩ := h2 k
    exact mem_sat.2 ⟨t, ht, Submodule.mem_sup.2 ⟨_, Ideal.mem_span_singleton.2 h, u ^ k * w,
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu k), by ring⟩⟩
  obtain ⟨w, hw, hwy⟩ := h1
  have hle : I.colon {w} ≤ y := fun a ha => by
    by_contra h
    exact hwy (mem_sat.2 ⟨a, h, by simpa using ha⟩)
  obtain ⟨x, hx, hxy⟩ := Ideal.exists_minimalPrimes_le hle
  obtain ⟨w', hw'⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hx
  refine ⟨x, hx.1.1, fun a ha => hx.1.2 ?_, hxy, w', fun a => by simp [hw']⟩
  rw [Submodule.mem_colon_singleton]
  exact Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (hw a ha))

end ArtinSoluble.R.Divides
