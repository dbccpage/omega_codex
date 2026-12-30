module
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.Charts
public import Gln.AbcConjecture.NumberFields.Preliminaries.Fibre.ArtinRees

@[expose] public section

noncomputable section

namespace AbcNumberFields.Projective

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem exists_isIdempotentElem_lift_map {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) (x : A)
    (hx : x * x - x ∈ I.map (algebraMap B A)) :
    ∃ x' : A, x' - x ∈ I.map (algebraMap B A) ∧ x' * x' - x' ∈ (I ^ n).map (algebraMap B A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x, by simp, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    exact Submodule.mem_top
  have hle : (I ^ n).map (algebraMap B A) ≤ I.map (algebraMap B A) :=
    Ideal.map_mono (Ideal.pow_le_self hn.ne')
  have hker : ∀ z ∈ RingHom.ker (Ideal.Quotient.factor hle), IsNilpotent z := by
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow hz n
  obtain ⟨e', he', hfe'⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ hker
    (Ideal.Quotient.mk (I.map (algebraMap B A)) x) ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.factor_mk _ _⟩
    (by rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx)
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨x', ?_, ?_⟩
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at hfe'
  · rwa [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq] at he'

theorem sub_mem_map_pow_of_idempotent {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) {x x' : A}
    (hx : x * x - x ∈ (I ^ n).map (algebraMap B A)) (hx' : x' * x' - x' ∈ (I ^ n).map (algebraMap B A))
    (h : x - x' ∈ I.map (algebraMap B A)) : x - x' ∈ (I ^ n).map (algebraMap B A) := by
  rw [← Ideal.Quotient.eq]
  refine eq_of_isNilpotent_sub_of_isIdempotentElem ?_ ?_ ⟨n, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx'
  · rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow h n

theorem exists_idempotent_lift {y : ι → K} (𝔪 : Ideal B) (n : ℕ) (e : ι → K) (he : ∀ c, e c ∈ chart B y c)
    (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (chart B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (chart B y c ⊔ chart B y c').toSubmodule) :
    ∃ e' : ι → K, (∀ c, e' c ∈ chart B y c) ∧ (∀ c, e' c - e c ∈ 𝔪 • (chart B y c).toSubmodule) ∧
      (∀ c, e' c * e' c - e' c ∈ 𝔪 ^ n • (chart B y c).toSubmodule) ∧
      ∀ c c', e' c - e' c' ∈ 𝔪 ^ n • (chart B y c ⊔ chart B y c').toSubmodule := by
  have key : ∀ c, ∃ x : chart B y c, ((x : K) - e c ∈ 𝔪 • (chart B y c).toSubmodule) ∧
      (x : K) * x - x ∈ 𝔪 ^ n • (chart B y c).toSubmodule := by
    intro c
    obtain ⟨x, h1, h2⟩ := exists_isIdempotentElem_lift_map 𝔪 n (⟨e c, he c⟩ : chart B y c)
      ((coe_mem_smul_toSubmodule_iff _ _ _).mp (hi c))
    exact ⟨x, (coe_mem_smul_toSubmodule_iff _ _ (x - ⟨e c, he c⟩)).mpr h1,
      (coe_mem_smul_toSubmodule_iff _ _ (x * x - x)).mpr h2⟩
  choose x hx1 hx2 using key
  refine ⟨fun c => x c, fun c => (x c).2, hx1, hx2, fun c c' => ?_⟩
  have mono : ∀ (I : Ideal B) {D D' : Subalgebra B K}, D ≤ D' →
      I • D.toSubmodule ≤ I • D'.toSubmodule := fun I _ _ h => Submodule.smul_mono le_rfl fun _ hz => h hz
  have hl : chart B y c ≤ chart B y c ⊔ chart B y c' := le_sup_left
  have hr : chart B y c' ≤ chart B y c ⊔ chart B y c' := le_sup_right
  let u : ↥(chart B y c ⊔ chart B y c') := ⟨x c, hl (x c).2⟩
  let u' : ↥(chart B y c ⊔ chart B y c') := ⟨x c', hr (x c').2⟩
  have h3 : (x c : K) - x c' = ((x c : K) - e c) - ((x c' : K) - e c') + (e c - e c') := by ring
  have h4 : (u : K) - u' ∈ 𝔪 • (chart B y c ⊔ chart B y c').toSubmodule := by
    show (x c : K) - x c' ∈ _
    rw [h3]
    exact add_mem (sub_mem (mono _ hl (hx1 c)) (mono _ hr (hx1 c'))) (hc c c')
  exact (coe_mem_smul_toSubmodule_iff _ _ (u - u')).mpr (sub_mem_map_pow_of_idempotent 𝔪 n
    ((coe_mem_smul_toSubmodule_iff _ _ (u * u - u)).mp (mono _ hl (hx2 c)))
    ((coe_mem_smul_toSubmodule_iff _ _ (u' * u' - u')).mp (mono _ hr (hx2 c')))
    ((coe_mem_smul_toSubmodule_iff _ _ (u - u')).mp h4))

theorem mem_adjoin_of_mem_piece {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ piece B y m) :
    s ∈ Algebra.adjoin B (Set.range y) := by
  obtain ⟨G, -, rfl⟩ := mem_piece_iff.mp hs
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, rfl⟩

theorem div_pow_mem_smul_chart {y : ι → K} {m : ℕ} (I : Ideal B) {s : K} (hs : s ∈ I • piece B y m) (c : ι) :
    s / y c ^ m ∈ I • (chart B y c).toSubmodule := by
  refine Submodule.smul_induction_on hs (fun r hr t ht => ?_) (fun a b ha hb => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (div_pow_mem_chart ht c)
  · rw [add_div]
    exact add_mem ha hb

theorem mul_mem_smul_toSubmodule (A : Subalgebra B K) (I : Ideal B) {t x : K} (ht : t ∈ A)
    (hx : x ∈ I • A.toSubmodule) : t * x ∈ I • A.toSubmodule := by
  have hxA : x ∈ A := Submodule.smul_le_right hx
  exact (coe_mem_smul_toSubmodule_iff A I (⟨t, ht⟩ * ⟨x, hxA⟩)).mpr
    (Ideal.mul_mem_left _ _ ((coe_mem_smul_toSubmodule_iff A I ⟨x, hxA⟩).mp hx))

theorem map_mem_map_algebraMap {A L : Type*} [CommRing A] [CommRing L] [Algebra B A] [Algebra B L]
    (φ : A →ₐ[B] L) (I : Ideal B) {x : A} (hx : x ∈ I.map (algebraMap B A)) :
    φ x ∈ I.map (algebraMap B L) := by
  have := Ideal.mem_map_of_mem (φ : A →+* L) hx
  rwa [Ideal.map_map, AlgHom.comp_algebraMap] at this

theorem eq_zero_of_mem_map_algebraMap {A : Type*} [CommRing A] [Algebra B A] {I : Ideal B}
    (hI : ∀ r ∈ I, algebraMap B A r = 0) {z : A} (hz : z ∈ I.map (algebraMap B A)) : z = 0 := by
  have hle : I.map (algebraMap B A) ≤ ⊥ := Ideal.map_le_iff_le_comap.mpr fun r hr => by
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact hI r hr
  exact Ideal.mem_bot.mp (hle hz)

theorem mem_smul_of_idempotent [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B)
    [𝔪.IsMaximal] {m : ℕ} (hs : ∀ n, ChartSurjective B y (𝔪 ^ n) m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : chart B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, div_mem_chart y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    (e : ι → K) (he : ∀ c, e c ∈ chart B y c) (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (chart B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (chart B y c ⊔ chart B y c').toSubmodule) (he₀ : ψ ⟨e c₀, he c₀⟩ = 0) (c : ι) :
    e c ∈ 𝔪 • (chart B y c).toSubmodule := by
  classical
  let AA := Algebra.adjoin B (Set.range y)
  have : Nontrivial B := (Ideal.Quotient.mk 𝔪).domain_nontrivial
  have : Algebra.FiniteType B AA :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨(Set.finite_range y).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : IsNoetherianRing AA := Algebra.FiniteType.isNoetherianRing B AA
  let G : Submodule B AA := (piece B y m).comap AA.val.toLinearMap
  have hGmap : G.map AA.val.toLinearMap = piece B y m :=
    le_antisymm (Submodule.map_comap_le _ _) fun t ht => ⟨⟨t, mem_adjoin_of_mem_piece ht⟩, ht, rfl⟩
  have hGfg : G.FG := Submodule.fg_of_fg_map_injective AA.val.toLinearMap Subtype.val_injective
    (hGmap ▸ fg_piece y m)
  obtain ⟨ν, Q, hQ1, hQ2, hQ3⟩ := AbcNumberFields.Preliminaries₃.exists_ideal_disjoint_of_section s G hGfg
  have : Module.Finite B (AA ⧸ Q) := AbcNumberFields.Preliminaries₃.finite_quotient_of_ker_pow_le s hQ1
  let φ : G →ₗ[B] AA ⧸ Q := (Ideal.Quotient.mkₐ B Q).toLinearMap ∘ₗ G.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hQ3 _ x.2 (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨n₀, hn₀⟩ := AbcNumberFields.Preliminaries₃.exists_mem_smul_top_of_map_mem φ hφ 𝔪
  obtain ⟨n, hn⟩ : ∃ n, n = n₀ + 1 := ⟨_, rfl⟩
  have hn1 : n ≠ 0 := by omega
  obtain ⟨e', he'1, he'2, he'3, he'4⟩ := exists_idempotent_lift 𝔪 n e he hi hc
  obtain ⟨b, hb, hbt⟩ := hs n (fun c' => e' c' * (y c / y c') ^ m)
    (fun c' => Subalgebra.mul_mem _ (he'1 c') (Subalgebra.pow_mem _ (div_mem_chart y c c') m))
    (fun c₁ c₂ => by
      have h1 := hy c₁
      have h2 := hy c₂
      have hk : (y c₂ / y c₁) ^ m * (y c / y c₂) ^ m = (y c / y c₁) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp
      have heq : e' c₁ * (y c / y c₁) ^ m - (y c₂ / y c₁) ^ m * (e' c₂ * (y c / y c₂) ^ m) =
          (y c / y c₁) ^ m * (e' c₁ - e' c₂) := by
        linear_combination (-e' c₂) * hk
      rw [heq]
      exact mul_mem_smul_toSubmodule _ _
        ((le_sup_left : chart B y c₁ ≤ _) (Subalgebra.pow_mem _ (div_mem_chart y c c₁) m)) (he'4 c₁ c₂))
  let Iq : Ideal AA := Q ⊔ (𝔪 ^ n).map (algebraMap B AA)
  have hsIq : ∀ a ∈ Iq, ((Ideal.Quotient.mkₐ B 𝔪).comp s) a = 0 := by
    intro a ha
    obtain ⟨q, hq, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
    have hsx : s x ∈ 𝔪 := by
      have := map_mem_map_algebraMap s (𝔪 ^ n) hx
      rw [Algebra.algebraMap_self, Ideal.map_id] at this
      exact Ideal.pow_le_self hn1 this
    rw [AlgHom.comp_apply, map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.add_mem _ (by rw [RingHom.mem_ker.mp (hQ2 hq)]; exact Ideal.zero_mem _) hsx
  let σ : AA ⧸ Iq →ₐ[B] B ⧸ 𝔪 := Ideal.Quotient.liftₐ Iq ((Ideal.Quotient.mkₐ B 𝔪).comp s) hsIq
  have hσ : ∀ a, σ (Ideal.Quotient.mk Iq a) = Ideal.Quotient.mk 𝔪 (s a) := fun a => rfl
  have hnil : ∀ z, σ z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hσ, Ideal.Quotient.eq_zero_iff_mem] at hz
    have ha : a ∈ RingHom.ker s ⊔ 𝔪.map (algebraMap B AA) := by
      have : a = (a - algebraMap B AA (s a)) + algebraMap B AA (s a) := by ring
      rw [this]
      refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem _ hz)
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    refine ⟨ν + n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine (sup_le_sup hQ1 (Ideal.map_pow _ _ _).ge) (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow ha _))
  have hL0 : ∀ z ∈ (𝔪 ^ n).map (algebraMap B (AA ⧸ Iq)), z = 0 := fun z hz =>
    eq_zero_of_mem_map_algebraMap (fun r hr => by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)) hz
  let y₀ : AA := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  have hy₀K : IsUnit (AA.val y₀) := (hy c₀).isUnit
  have hne : Ideal.Quotient.mk 𝔪 (s y₀) ≠ 0 := fun h => h₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hy₀L : IsUnit (Ideal.Quotient.mkₐ B Iq y₀) := by
    obtain ⟨v, hv⟩ := Ideal.Quotient.exists_inv hne
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 : IsNilpotent (1 - Ideal.Quotient.mk Iq y₀ * algebraMap B (AA ⧸ Iq) w) := by
      refine hnil _ ?_
      rw [map_sub, map_one, map_mul, hσ, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hv, sub_self]
    have h2 : IsUnit (Ideal.Quotient.mk Iq y₀ * algebraMap B (AA ⧸ Iq) w) := by
      have := h1.isUnit_sub_one.neg
      rwa [neg_sub, sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left h2
  let S := Localization.Away y₀
  let fK : S →ₐ[B] K := IsLocalization.Away.liftAlgHom y₀ hy₀K
  have hfKa : ∀ a : AA, fK (algebraMap AA S a) = a := fun a => IsLocalization.Away.lift_eq y₀ hy₀K a
  have hfK : Function.Injective fK := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers y₀) (fK : S →+* K)).mpr
      fun a a' => ⟨fun h => by rw [h], fun h => ?_⟩
    change fK (algebraMap AA S a) = fK (algebraMap AA S a') at h
    rw [hfKa, hfKa] at h
    rw [Subtype.ext h]
  have hfKinv : fK (IsLocalization.Away.invSelf y₀) = (y c₀)⁻¹ := by
    have := congrArg fK (IsLocalization.Away.mul_invSelf (S := S) y₀)
    rw [map_mul, map_one, hfKa] at this
    exact eq_inv_of_mul_eq_one_right this
  have hle : chart B y c₀ ≤ fK.range := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    refine ⟨algebraMap AA S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀, ?_⟩
    change fK (algebraMap AA S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀) =
      y a / y c₀
    rw [map_mul, hfKa, hfKinv, div_eq_mul_inv])
  let ρS : S →ₐ[B] AA ⧸ Iq := IsLocalization.Away.liftAlgHom y₀ hy₀L
  have hρSa : ∀ a : AA, ρS (algebraMap AA S a) = Ideal.Quotient.mk Iq a := fun a =>
    IsLocalization.Away.lift_eq y₀ hy₀L a
  let ρ : chart B y c₀ →ₐ[B] AA ⧸ Iq :=
    ρS.comp ((AlgEquiv.ofInjective fK hfK).symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hρ : ∀ (t : chart B y c₀) (a : AA) (k : ℕ), (t : K) * y c₀ ^ k = a →
      ρ t * Ideal.Quotient.mk Iq y₀ ^ k = Ideal.Quotient.mk Iq a := by
    intro t a k h
    have hfz : fK ((AlgEquiv.ofInjective fK hfK).symm (Subalgebra.inclusion hle t)) = t := by
      have := congrArg Subtype.val
        ((AlgEquiv.ofInjective fK hfK).apply_symm_apply (Subalgebra.inclusion hle t))
      rwa [AlgEquiv.ofInjective_apply] at this
    have h2 : (AlgEquiv.ofInjective fK hfK).symm (Subalgebra.inclusion hle t) * algebraMap AA S y₀ ^ k =
        algebraMap AA S a := hfK (by rw [map_mul, map_pow, hfKa, hfKa, hfz]; exact h)
    have h3 := congrArg ρS h2
    rw [map_mul, map_pow, hρSa, hρSa] at h3
    exact h3
  have hP2 : ∀ t : chart B y c₀, σ (ρ t) = ψ t := by
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 := hρ ⟨y a / y c₀, div_mem_chart y a c₀⟩ ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ 1
        (by rw [pow_one]; exact div_mul_cancel₀ _ (hy c₀))
      have h2 := congrArg σ h1
      rw [map_mul, map_pow, pow_one, hσ, hσ] at h2
      exact mul_right_cancel₀ hne (h2.trans (hψ a).symm)
    | algebraMap r =>
      show σ (ρ (algebraMap B _ r)) = ψ (algebraMap B _ r)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add x x' hx hx' ihx ihx' =>
      show σ (ρ (⟨x, hx⟩ + ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ + ⟨x', hx'⟩)
      rw [map_add, map_add, map_add, ihx, ihx']
    | mul x x' hx hx' ihx ihx' =>
      show σ (ρ (⟨x, hx⟩ * ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ * ⟨x', hx'⟩)
      rw [map_mul, map_mul, map_mul, ihx, ihx']
  let E : chart B y c₀ := ⟨e' c₀, he'1 c₀⟩
  have hE : ρ E = 0 := by
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ (hnil _ ?_)
    · rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact hL0 _ (map_mem_map_algebraMap ρ _ ((coe_mem_smul_toSubmodule_iff _ _ (E * E - E)).mp (he'3 c₀)))
    · have h1 : ψ E = ψ ⟨e c₀, he c₀⟩ + ψ (E - ⟨e c₀, he c₀⟩) := by
        rw [← map_add]
        congr 1
        abel
      rw [hP2, h1, he₀, zero_add]
      exact eq_zero_of_mem_map_algebraMap (fun r hr => by
          rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hr)
        (map_mem_map_algebraMap ψ 𝔪 ((coe_mem_smul_toSubmodule_iff _ _ (E - ⟨e c₀, he c₀⟩)).mp (he'2 c₀)))
  have hbAA : b ∈ AA := mem_adjoin_of_mem_piece hb
  let T : chart B y c₀ := ⟨b / y c₀ ^ m, div_pow_mem_chart hb c₀⟩
  let Tt : chart B y c₀ := E * ⟨(y c / y c₀) ^ m, Subalgebra.pow_mem _ (div_mem_chart y c c₀) m⟩
  have hT : ρ T = 0 := by
    have h1 : T - Tt ∈ (𝔪 ^ n).map (algebraMap B (chart B y c₀)) :=
      (coe_mem_smul_toSubmodule_iff _ _ (T - Tt)).mp (hbt c₀)
    have h2 := hL0 _ (map_mem_map_algebraMap ρ _ h1)
    rwa [map_sub, map_mul, hE, zero_mul, sub_zero] at h2
  have hbL : Ideal.Quotient.mk Iq ⟨b, hbAA⟩ = 0 := by
    rw [← hρ T ⟨b, hbAA⟩ m (div_mul_cancel₀ _ (pow_ne_zero _ (hy c₀))), hT, zero_mul]
  have hbIq : (⟨b, hbAA⟩ : AA) ∈ Iq := Ideal.Quotient.eq_zero_iff_mem.mp hbL
  have hbG : (⟨b, hbAA⟩ : AA) ∈ G := hb
  have hφb : φ ⟨⟨b, hbAA⟩, hbG⟩ ∈ 𝔪 ^ n₀ • (⊤ : Submodule B (AA ⧸ Q)) := by
    obtain ⟨q, hq, x, hx, hqx⟩ := Submodule.mem_sup.mp hbIq
    have hx' : x ∈ 𝔪 ^ n • (⊤ : Submodule B AA) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h1 : φ ⟨⟨b, hbAA⟩, hbG⟩ = (Ideal.Quotient.mkₐ B Q).toLinearMap x := by
      change Ideal.Quotient.mk Q (⟨b, hbAA⟩ : AA) = Ideal.Quotient.mk Q x
      rw [← hqx, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add]
    rw [h1]
    have h2 := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ B Q).toLinearMap) hx'
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_top h2
  have hbm : b ∈ 𝔪 • piece B y m := by
    have h1 := Submodule.mem_map_of_mem (f := AA.val.toLinearMap ∘ₗ G.subtype) (hn₀ _ hφb)
    rw [Submodule.map_smul''] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have htc : e' c * (y c / y c) ^ m = e' c := by rw [div_self (hy c), one_pow, mul_one]
  have hbc : b / y c ^ m - e' c ∈ 𝔪 • (chart B y c).toSubmodule := by
    have h1 := hbt c
    simp only [htc] at h1
    exact Submodule.smul_mono (Ideal.pow_le_self hn1) le_rfl h1
  have heq : e c = b / y c ^ m - (b / y c ^ m - e' c) - (e' c - e c) := by ring
  rw [heq]
  exact sub_mem (sub_mem (div_pow_mem_smul_chart 𝔪 hbm c) hbc) (he'2 c)

end AbcNumberFields.Projective
