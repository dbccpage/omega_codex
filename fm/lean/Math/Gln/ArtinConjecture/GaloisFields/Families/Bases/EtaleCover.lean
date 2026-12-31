import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_64

section Normal
variable {A S : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing S] [Algebra A S] [Algebra.Etale A S]

theorem artinian_generic : IsArtinianRing (S ⊗[A] FractionRing A) := by
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] S) :=
    Algebra.FormallyUnramified.finite_of_free _ _
  have : IsArtinianRing (FractionRing A ⊗[A] S) := IsArtinianRing.of_finite (FractionRing A) _
  exact Function.Surjective.isArtinianRing (f := (Algebra.TensorProduct.comm A (FractionRing A) S).toRingHom)
    (Algebra.TensorProduct.comm A (FractionRing A) S).surjective

theorem idem_lift (e : S ⊗[A] FractionRing A) (he : e * e = e) : ∃ x : S, x ⊗ₜ[A] (1 : FractionRing A) = e := by
  have hi : IsIntegral S e := ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1), Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1),
    by simp [mul_sub, he]⟩
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := S) (B := FractionRing A)).2 ⟨e, hi⟩
  have hw' : (Algebra.TensorProduct.map (.id S S) (integralClosure A (FractionRing A)).val) w = e :=
    congrArg Subtype.val hw
  rw [← hw']
  clear hw hw'
  induction w with
  | zero => exact ⟨0, by simp⟩
  | add u v hu hv =>
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hv
    exact ⟨x + y, by rw [add_tmul, hx, hy, map_add]⟩
  | tmul s y =>
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 y.2
    refine ⟨a • s, ?_⟩
    rw [Algebra.TensorProduct.map_tmul, smul_tmul, ← Algebra.algebraMap_eq_smul_one, ha]
    rfl

variable (A) in
theorem unique_min [IsDomain A] {P Q₁ Q₂ : Ideal S} [P.IsPrime] (h₁ : Q₁ ∈ minimalPrimes S) (h₂ : Q₂ ∈ minimalPrimes S)
    (l₁ : Q₁ ≤ P) (l₂ : Q₂ ≤ P) : Q₁ = Q₂ := by
  let M := Algebra.algebraMapSubmonoid S (nonZeroDivisors A)
  let E := S ⊗[A] FractionRing A
  have : IsLocalization M E := inferInstance
  have hd : ∀ Q ∈ minimalPrimes S, Disjoint (M : Set S) (Q : Set S) := fun Q hQ => by
    refine (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ).symm.mono_left ?_
    rintro _ ⟨a, ha, rfl⟩
    refine mem_nonZeroDivisors_iff_right.2 fun x hx => ?_
    have : IsSMulRegular S a := Module.Flat.isSMulRegular_of_nonZeroDivisors ha
    exact this (show a • x = a • (0 : S) by rw [smul_zero, Algebra.smul_def, mul_comm, hx])
  have := h₁.1.1
  have := h₂.1.1
  have p₁ := IsLocalization.isPrime_of_isPrime_disjoint M E Q₁ inferInstance (hd _ h₁)
  have p₂ := IsLocalization.isPrime_of_isPrime_disjoint M E Q₂ inferInstance (hd _ h₂)
  have c₁ : (Q₁.map (algebraMap S E)).comap (algebraMap S E) = Q₁ :=
    IsLocalization.under_map_of_isPrime_disjoint M E inferInstance (hd _ h₁)
  have c₂ : (Q₂.map (algebraMap S E)).comap (algebraMap S E) = Q₂ :=
    IsLocalization.under_map_of_isPrime_disjoint M E inferInstance (hd _ h₂)
  have : IsArtinianRing E := artinian_generic
  by_contra hne
  have hne' : ¬ Q₁ ≤ Q₂ := fun h => hne (le_antisymm h (h₂.2 h₁.1 h))
  obtain ⟨a, ha₁, ha₂⟩ := SetLike.not_le_iff_exists.1 hne'
  obtain ⟨n, b, hb⟩ := IsArtinian.exists_pow_succ_smul_dvd (algebraMap S E a) (1 : E)
  simp only [smul_eq_mul, Nat.succ_eq_add_one, mul_one] at hb
  generalize hα : algebraMap S E a = α at hb
  have hk : ∀ k : ℕ, α ^ n * (α * b) ^ k = α ^ n := fun k => by
    induction k with
    | zero => simp
    | succ k ih => linear_combination α * b * ih + hb
  have he : (α * b) ^ (n + 1) * (α * b) ^ (n + 1) = (α * b) ^ (n + 1) := by
    linear_combination α * b ^ (n + 1) * hk (n + 1)
  obtain ⟨x, hx⟩ := idem_lift ((α * b) ^ (n + 1)) he
  have hx' : algebraMap S E x = (α * b) ^ (n + 1) := hx
  have hinj : Function.Injective (algebraMap S E) :=
    Algebra.TensorProduct.includeLeft_injective (S := S) (IsFractionRing.injective A (FractionRing A))
  have hxx : x * (1 - x) = 0 := hinj (by rw [map_mul, map_sub, map_one, map_zero, hx', mul_sub, mul_one, he, sub_self])
  have x₁ : x ∈ Q₁ := by
    rw [← c₁, Ideal.mem_comap, hx']
    refine Ideal.pow_mem_of_mem _ (Ideal.mul_mem_right _ _ ?_) _ n.succ_pos
    rw [← hα]; exact Ideal.mem_map_of_mem _ ha₁
  have x₂ : x ∉ Q₂ := fun h => by
    rw [← c₂, Ideal.mem_comap, hx'] at h
    have h' := hk (n + 1) ▸ Ideal.mul_mem_left _ (α ^ n) h
    refine ha₂ ?_
    rw [← c₂, Ideal.mem_comap, hα]
    exact p₂.mem_of_pow_mem _ h'
  have : 1 - x ∈ P := l₂ ((Ideal.IsPrime.mem_or_mem inferInstance (hxx ▸ zero_mem Q₂)).resolve_left x₂)
  exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one P).2 (by simpa using add_mem this (l₁ x₁)))

theorem inj_etale [Nontrivial S] : Function.Injective (algebraMap A S) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h
  have hr : IsSMulRegular S a := Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h)
  exact one_ne_zero (hr (show a • (1 : S) = a • (0 : S) by rw [smul_zero, Algebra.smul_def, ha, zero_mul]))

end Normal

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

theorem unique_away [IsDomain A] [IsIntegrallyClosed A] {g : R} [Algebra.Etale A (Localization.Away g)] {P : Ideal R}
    [hP : P.IsPrime] (hg : g ∉ P) {Q₁ Q₂ : Ideal R} (h₁ : Q₁ ∈ minimalPrimes R) (h₂ : Q₂ ∈ minimalPrimes R)
    (l₁ : Q₁ ≤ P) (l₂ : Q₂ ≤ P) : Q₁ = Q₂ := by
  let S := Localization.Away g
  let f := algebraMap R S
  have hd : ∀ {Q : Ideal R}, Q.IsPrime → g ∉ Q → Disjoint (Submonoid.powers g : Set R) Q := fun hQ hgQ =>
    (Ideal.disjoint_powers_iff_notMem g hQ.isRadical).2 hgQ
  have pp : ∀ {Q : Ideal R}, Q.IsPrime → g ∉ Q → (Q.map f).IsPrime := fun hQ hgQ =>
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) S _ hQ (hd hQ hgQ)
  have cc : ∀ {Q : Ideal R}, Q.IsPrime → g ∉ Q → (Q.map f).comap f = Q := fun hQ hgQ =>
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) S hQ (hd hQ hgQ)
  have mm : ∀ {Q : Ideal R}, Q ∈ minimalPrimes R → g ∉ Q → Q.map f ∈ minimalPrimes S := fun {Q} hQ hgQ => by
    refine ⟨⟨pp hQ.1.1 hgQ, bot_le⟩, fun Q' hQ' h => ?_⟩
    have := hQ'.1
    rw [Ideal.map_le_iff_le_comap]
    refine hQ.2 ⟨Ideal.IsPrime.comap f, bot_le⟩ ?_
    exact (Ideal.comap_mono h).trans (cc hQ.1.1 hgQ).le
  have := pp hP hg
  have e := unique_min A (P := P.map f) (mm h₁ fun h => hg (l₁ h)) (mm h₂ fun h => hg (l₂ h))
    (Ideal.map_mono l₁) (Ideal.map_mono l₂)
  rw [← cc h₁.1.1 fun h => hg (l₁ h), e, cc h₂.1.1 fun h => hg (l₂ h)]

theorem exists_killer [IsNoetherianRing R] [IsReduced R] {P Q : Ideal R} [hP : P.IsPrime]
    (hQ : ∀ Q' ∈ minimalPrimes R, Q' ≤ P → Q' = Q) : ∃ h ∉ P, ∀ x ∈ Q, h * x = 0 := by
  classical
  have hf := minimalPrimes.finite_of_isNoetherianRing R
  let s := hf.toFinset.filter (· ≠ Q)
  have : ∀ Q' ∈ s, ∃ x ∈ Q', x ∉ P := fun Q' h => by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset] at h
    exact SetLike.not_le_iff_exists.1 fun hle => h.2 (hQ Q' h.1 hle)
  choose! x hx hxP using this
  refine ⟨∏ Q' ∈ s, x Q', fun h => ?_, fun y hy => ?_⟩
  · obtain ⟨Q', hQ', hm⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hxP Q' hQ' hm
  · refine IsReduced.eq_zero _ (mem_nilradical.1 ?_)
    rw [nilradical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q' hQ'
    by_cases hE : Q' = Q
    · exact Ideal.mul_mem_left _ _ (hE ▸ hy)
    · have hs : Q' ∈ s := by simp [s, hE]; exact hQ'
      exact Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem x hs) (hx Q' hs))

theorem etale_image [Algebra.FinitePresentation A R] {Z : Type} [CommRing Z] [Algebra A Z] (φ : R →ₐ[A] Z) (hs : Function.Surjective φ) {g h : R}
    [Algebra.Etale A (Localization.Away g)] (hk : ∀ x, φ x = 0 → h * x = 0) {u : R} (hu : g * h ∣ u) :
    Algebra.Etale A (Localization.Away (φ u)) := by
  have hu' : Algebra.Etale A (Localization.Away u) := by
    rw [← Algebra.basicOpen_subset_etaleLocus_iff_etale]
    refine subset_trans ?_ (Algebra.basicOpen_subset_etaleLocus_iff_etale.2 ‹Algebra.Etale A (Localization.Away g)›)
    intro p hp hg
    exact hp (p.asIdeal.mem_of_dvd ((dvd_mul_right g h).trans hu) hg)
  let m := Localization.awayMapₐ φ u
  have hbij : Function.Bijective m := by
    refine ⟨(injective_iff_map_eq_zero m).2 fun z hz => ?_, fun z => ?_⟩
    · obtain ⟨x, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers u) z
      have hz' : IsLocalization.mk' (Localization.Away (φ u)) (φ x)
          (⟨φ u ^ n, n, rfl⟩ : Submonoid.powers (φ u)) = 0 := by
        rw [← hz]
        simp [m, Localization.awayMapₐ, IsLocalization.Away.map, IsLocalization.map_mk']
      obtain ⟨⟨_, k, rfl⟩, hk'⟩ := (IsLocalization.mk'_eq_zero_iff _ _).1 hz'
      have h0 := hk (u ^ k * x) (by simpa using hk')
      refine (IsLocalization.mk'_eq_zero_iff _ _).2 ⟨⟨u ^ (k + 1), k + 1, rfl⟩, ?_⟩
      obtain ⟨v, hv⟩ := hu
      show u ^ (k + 1) * x = 0
      linear_combination g * v * h0 + u ^ k * x * hv
    · obtain ⟨y, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (φ u)) z
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨IsLocalization.mk' _ x (⟨u ^ n, n, rfl⟩ : Submonoid.powers u),
        by simp [m, Localization.awayMapₐ, IsLocalization.Away.map, IsLocalization.map_mk']⟩
  exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective m hbij)

theorem etale_cover [Algebra.FinitePresentation A R] (s : Set R) (h : ∀ u ∈ s, Algebra.Etale A (Localization.Away u))
    {a : R} (ha : a ∈ Ideal.span s) : Algebra.Etale A (Localization.Away a) := by
  rw [← Algebra.basicOpen_subset_etaleLocus_iff_etale]
  intro p hp
  obtain ⟨u, hu, hup⟩ : ∃ u ∈ s, u ∉ p.asIdeal := by
    by_contra hc
    push Not at hc
    exact hp (Ideal.span_le.2 hc ha)
  exact Algebra.basicOpen_subset_etaleLocus_iff_etale.2 (h u hu) hup

end ArtinGaloisProofs.f6_64
