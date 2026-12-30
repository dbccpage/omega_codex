import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.HilbertTheorem94.HerbrandQuotient
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.UnitModule

open Complex Matrix
open scoped NumberField Pointwise nonZeroDivisors

namespace MumfordTateTateForms

variable {g n : ℕ}

section CH94

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L]

theorem ringOfIntegers_coe_galois_smul (τ : L ≃ₐ[F] L) (x : 𝓞 L) : ((τ • x : 𝓞 L) : L) = τ (x : L) := by
  first
  | rfl
  | simp [algebraMap.coe_smul']

theorem formallyUnramified_of_inertia_trivial
    (unr : ∀ (P : Ideal (𝓞 L)), P.IsMaximal → ∀ τ : L ≃ₐ[F] L,
      (∀ x y : 𝓞 L, (y : L) = τ x → y - x ∈ P) → τ = 1) :
    Algebra.FormallyUnramified (𝓞 F) (𝓞 L) := by
  have : Ring.HasFiniteQuotients (𝓞 F) := .of_module_finite ℤ _
  have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) F L
  rw [← Algebra.unramifiedLocus_eq_univ_iff]
  refine Set.eq_univ_of_forall fun Q => ?_
  obtain ⟨Q, hQ⟩ := Q
  show Algebra.IsUnramifiedAt (𝓞 F) Q
  rcases eq_or_ne Q ⊥ with rfl | hne
  · exact Algebra.isUnramifiedAt_bot
  have hmax : Q.IsMaximal := hQ.isMaximal hne
  rw [Algebra.isUnramifiedAt_iff_of_isDedekindDomain,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 F)) Q (L ≃ₐ[F] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) (Q.under (𝓞 F)) Q]
  have hbot : Q.inertia (L ≃ₐ[F] L) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro τ hτ
    apply unr Q hmax τ
    intro x y hy
    have hyx : y = τ • x := by
      apply NumberField.RingOfIntegers.ext
      rw [hy, ringOfIntegers_coe_galois_smul]
    rw [hyx]
    exact Ideal.mem_inertia.1 hτ x
  rw [hbot]
  simp

theorem exists_ideal_map_eq_of_galois_invariant [Algebra.FormallyUnramified (𝓞 F) (𝓞 L)] (J : Ideal (𝓞 L)) :
    J ≠ ⊥ → (∀ g : L ≃ₐ[F] L, g • J = J) →
      ∃ I : Ideal (𝓞 F), I.map (algebraMap (𝓞 F) (𝓞 L)) = J := by
  have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) F L
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro hJ hst
  by_cases htop : J = ⊤
  · exact ⟨⊤, by rw [Ideal.map_top, htop]⟩
  obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J htop
  haveI : (P.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under (𝓞 F) P
  set p := P.under (𝓞 F) with hp
  have hrad := Algebra.FormallyUnramified.isRadical_map_isMaximal (𝓞 F) (𝓞 L) p
  have hle : J ≤ p.map (algebraMap (𝓞 F) (𝓞 L)) := by
    refine le_trans ?_ hrad
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro Q ⟨hpQ, hQ⟩
    have h1 : p ≤ Q.under (𝓞 F) := Ideal.map_le_iff_le_comap.mp hpQ
    have h2 : Q.under (𝓞 F) ≠ ⊤ := Ideal.comap_ne_top _ hQ.ne_top
    have hQP : P.under (𝓞 F) = Q.under (𝓞 F) := ‹(P.under (𝓞 F)).IsMaximal›.eq_of_le h2 h1
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 L) (L ≃ₐ[F] L) P Q hQP
    rw [hg, ← hst g]
    exact Ideal.pointwise_smul_le_pointwise_smul_iff.mpr hJP
  have hp0 : p.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ := by
    intro h
    apply hJ
    rw [h] at hle
    exact le_bot_iff.mp hle
  obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ'0 : J' ≠ ⊥ := by
    rintro rfl
    apply hJ
    rw [hJ', Ideal.mul_bot]
  have hlt : J < J' := by
    refine lt_of_le_of_ne ?_ ?_
    · exact Ideal.le_of_dvd (Dvd.intro_left _ hJ'.symm)
    · intro heq
      have h2 : p.map (algebraMap (𝓞 F) (𝓞 L)) * J' = 1 * J' := by
        rw [one_mul, ← hJ', heq]
      have h3 := mul_right_cancel₀ hJ'0 h2
      apply hPmax.ne_top
      rw [Ideal.one_eq_top] at h3
      rw [eq_top_iff, ← h3]
      exact Ideal.map_comap_le
  have hst' : ∀ g : L ≃ₐ[F] L, g • J' = J' := by
    intro g
    have hpg : g • p.map (algebraMap (𝓞 F) (𝓞 L)) = p.map (algebraMap (𝓞 F) (𝓞 L)) := by
      rw [Ideal.pointwise_smul_def, Ideal.map_map]
      congr 1
      refine RingHom.ext fun r => ?_
      rw [RingHom.comp_apply, MulSemiringAction.toRingHom_apply]
      exact smul_algebraMap g r
    have h4 : p.map (algebraMap (𝓞 F) (𝓞 L)) * (g • J') =
        p.map (algebraMap (𝓞 F) (𝓞 L)) * J' := by
      rw [← hJ']
      conv_lhs => rw [← hpg]
      rw [← smul_mul', ← hJ', hst g]
    exact mul_left_cancel₀ hp0 h4
  obtain ⟨I', hI'⟩ := ih J' hlt hJ'0 hst'
  exact ⟨p * I', by rw [Ideal.map_mul, hI', ← hJ']⟩

theorem algebraMap_norm_eq_prod_generator_pow (τ : L ≃ₐ[F] L) (hτ : ∀ x, x ∈ Subgroup.zpowers τ) (x : L) :
    algebraMap F L (Algebra.norm F x) = ∏ i ∈ Finset.range (Module.finrank F L), (τ ^ i) x := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms]
  have hord : orderOf τ = Module.finrank F L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hτ, IsGalois.card_aut_eq_finrank]
  rw [← hord]
  have himg : (Finset.range (orderOf τ)).image (τ ^ ·) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun g => ?_
    rw [← mem_powers_iff_mem_range_orderOf, mem_powers_iff_mem_zpowers]
    exact hτ g
  rw [← himg, Finset.prod_image]
  intro i hi j hj hij
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij

end CH94

theorem finrank_le_classNumber {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    [NumberField.IsTotallyComplex F] [IsCyclic (L ≃ₐ[F] L)]
    (unr : ∀ (P : Ideal (𝓞 L)), P.IsMaximal → ∀ τ : L ≃ₐ[F] L,
      (∀ x y : 𝓞 L, (y : L) = τ x → y - x ∈ P) → τ = 1) :
    Module.finrank F L ≤ NumberField.classNumber F := by
  classical
  have hm1 : 1 ≤ Module.finrank F L := Module.finrank_pos
  rcases eq_or_lt_of_le hm1 with h1 | h1
  · rw [← h1, NumberField.classNumber]
    exact Fintype.card_pos
  set m := Module.finrank F L with hm
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[F] L)
  haveI := formallyUnramified_of_inertia_trivial unr
  set τ' := galRestrict (𝓞 F) F L (𝓞 L) τ with hτ'
  let σ : Module.End ℤ (Additive (𝓞 L)ˣ) :=
    (MonoidHom.toAdditive (Units.map τ'.toRingEquiv.toMonoidHom)).toIntLinearMap
  have hσ0 : ∀ x : Additive (𝓞 L)ˣ, ((σ x).toMul : 𝓞 L) = τ' (x.toMul : 𝓞 L) := fun x => rfl
  have hσ : ∀ x, (((σ x).toMul : 𝓞 L) : L) = τ ((x.toMul : 𝓞 L) : L) := fun x => by
    rw [hσ0]
    exact algebraMap_galRestrict_apply (𝓞 F) τ _
  have hσpow : ∀ (k : ℕ) (x : Additive (𝓞 L)ˣ),
      ((((σ ^ k) x).toMul : 𝓞 L) : L) = (τ ^ k) ((x.toMul : 𝓞 L) : L) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, hσ, ih, pow_succ', AlgEquiv.mul_apply]
  have hτm : τ ^ m = 1 := by
    rw [hm, ← IsGalois.card_aut_eq_finrank, ← orderOf_eq_card_of_forall_mem_zpowers hτ]
    exact pow_orderOf_eq_one τ
  have hσm : σ ^ m = 1 := by
    refine LinearMap.ext fun x => ?_
    apply Additive.toMul.injective
    apply Units.ext
    apply NumberField.RingOfIntegers.ext
    rw [hσpow, hτm]
    rfl
  obtain ⟨π, ρ, heqv, hfi, hρ, hker⟩ := exists_unit_module τ hτ σ hσ hm h1
  refine le_trans (herbrand_le σ hσm π heqv hfi ρ hρ hker) ?_
  have hnorm : ∀ a : Additive (𝓞 L)ˣ, (∑ i ∈ Finset.range m, σ ^ i) a = 0 →
      Algebra.norm F (algebraMap (𝓞 L) L (a.toMul : 𝓞 L)) = 1 := by
    intro a ha
    apply (algebraMap F L).injective
    rw [map_one, algebraMap_norm_eq_prod_generator_pow τ hτ]
    have h2 : ∏ i ∈ Finset.range m, (((σ ^ i) a).toMul : (𝓞 L)ˣ) = 1 := by
      rw [← toMul_sum, ← LinearMap.sum_apply, ha, toMul_zero]
    have h3 := congrArg (fun u : (𝓞 L)ˣ => algebraMap (𝓞 L) L (u : 𝓞 L)) h2
    simp only [Units.coe_prod, map_prod, Units.val_one, map_one] at h3
    rw [← h3]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (hσpow i a).symm
  have hH90 : ∀ a : Additive (𝓞 L)ˣ, (∑ i ∈ Finset.range m, σ ^ i) a = 0 →
      ∃ ε : 𝓞 L, ε ≠ 0 ∧ (a.toMul : 𝓞 L) * τ' ε = ε := fun a ha =>
    groupCohomology.exists_mul_galRestrict_of_norm_eq_one (A := 𝓞 F) hτ (hnorm a ha)
  have hdesc : ∀ (u : (𝓞 L)ˣ) (ε : 𝓞 L), ε ≠ 0 → (u : 𝓞 L) * τ' ε = ε →
      ∃ I : Ideal (𝓞 F), I.map (algebraMap (𝓞 F) (𝓞 L)) = Ideal.span {ε} := by
    intro u ε hε hu
    have hsm : τ • ε = τ' ε := NumberField.RingOfIntegers.ext (by
      rw [ringOfIntegers_coe_galois_smul]
      exact (algebraMap_galRestrict_apply (𝓞 F) τ ε).symm)
    have h1 : τ • Ideal.span {ε} = Ideal.span {ε} := by
      rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton,
        MulSemiringAction.toRingHom_apply, hsm]
      conv_rhs => rw [← hu]
      exact (Ideal.span_singleton_mul_left_unit u.isUnit _).symm
    apply exists_ideal_map_eq_of_galois_invariant (F := F)
    · rwa [Ne, Ideal.span_singleton_eq_bot]
    · intro g
      have hg : g ∈ Submonoid.powers τ := mem_powers_iff_mem_zpowers.mpr (hτ g)
      obtain ⟨k, rfl⟩ := hg
      dsimp only
      induction k with
      | zero => rw [pow_zero, one_smul]
      | succ k ih => rw [pow_succ, mul_smul, h1, ih]
  have hsep : ∀ (a b : Additive (𝓞 L)ˣ) (εa εb : 𝓞 L) (Ia Ib : Ideal (𝓞 F)), εa ≠ 0 →
      (a.toMul : 𝓞 L) * τ' εa = εa → (b.toMul : 𝓞 L) * τ' εb = εb →
      Ia.map (algebraMap (𝓞 F) (𝓞 L)) = Ideal.span {εa} →
      Ib.map (algebraMap (𝓞 F) (𝓞 L)) = Ideal.span {εb} →
      ∀ x y : 𝓞 F, x ≠ 0 → Ideal.span {x} * Ia = Ideal.span {y} * Ib →
      a - b ∈ (LinearMap.range (σ - 1)).toAddSubgroup := by
    intro a b εa εb Ia Ib hεa ha hb hIa hIb x y hx hxy
    have h1 := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 L))) hxy
    simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hIa, hIb,
      Ideal.span_singleton_mul_span_singleton] at h1
    obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp h1
    have hw' : algebraMap (𝓞 F) (𝓞 L) x * τ' εa * τ' (w : 𝓞 L) =
        algebraMap (𝓞 F) (𝓞 L) y * τ' εb := by
      have := congrArg τ' hw
      simpa only [map_mul, AlgEquiv.commutes] using this
    refine ⟨Additive.ofMul w, ?_⟩
    apply Additive.toMul.injective
    rw [LinearMap.sub_apply, Module.End.one_apply, toMul_sub, toMul_sub, div_eq_div_iff_mul_eq_mul]
    apply Units.ext
    have hx' : algebraMap (𝓞 F) (𝓞 L) x * εa ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))).mpr hx) hεa
    apply mul_left_cancel₀ hx'
    have e : (((σ (Additive.ofMul w)).toMul : (𝓞 L)ˣ) : 𝓞 L) = τ' (w : 𝓞 L) := rfl
    simp only [Units.val_mul, toMul_ofMul, e]
    linear_combination (-(algebraMap (𝓞 F) (𝓞 L) x * τ' (w : 𝓞 L) * (b.toMul : 𝓞 L))) * ha +
      ((a.toMul : 𝓞 L) * (b.toMul : 𝓞 L)) * hw' +
      ((a.toMul : 𝓞 L) * algebraMap (𝓞 F) (𝓞 L) y) * hb - (a.toMul : 𝓞 L) * hw
  set N := ∑ i ∈ Finset.range m, σ ^ i with hN
  have ex : ∀ a : (LinearMap.ker N).toAddSubgroup, ∃ q : 𝓞 L × Ideal (𝓞 F), q.1 ≠ 0 ∧
      ((a : Additive (𝓞 L)ˣ).toMul : 𝓞 L) * τ' q.1 = q.1 ∧
      q.2.map (algebraMap (𝓞 F) (𝓞 L)) = Ideal.span {q.1} := by
    intro a
    obtain ⟨ε, hε, hu⟩ := hH90 a (LinearMap.mem_ker.mp a.2)
    obtain ⟨I, hI⟩ := hdesc _ ε hε hu
    exact ⟨(ε, I), hε, hu, hI⟩
  choose q hq using ex
  have hI0 : ∀ a, (q a).2 ∈ (Ideal (𝓞 F))⁰ := by
    intro a
    apply mem_nonZeroDivisors_of_ne_zero
    intro h
    apply (hq a).1
    have h2 := (hq a).2.2
    rw [h, Ideal.zero_eq_bot, Ideal.map_bot] at h2
    exact Ideal.span_singleton_eq_bot.mp h2.symm
  let f : (LinearMap.ker N).toAddSubgroup → ClassGroup (𝓞 F) :=
    fun a => ClassGroup.mk0 ⟨(q a).2, hI0 a⟩
  have hf : ∀ a b, f a = f b →
      ((a : Additive (𝓞 L)ˣ) - b) ∈ (LinearMap.range (σ - 1)).toAddSubgroup := by
    intro a b hab
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hab
    exact hsep a b _ _ _ _ (hq a).1 (hq a).2.1 (hq b).2.1 (hq a).2.2 (hq b).2.2 x y hx hxy
  rw [AddSubgroup.relIndex, AddSubgroup.index]
  let Φ : (LinearMap.ker N).toAddSubgroup ⧸
      ((LinearMap.range (σ - 1)).toAddSubgroup.addSubgroupOf (LinearMap.ker N).toAddSubgroup) →
      ClassGroup (𝓞 F) := fun c => f c.out
  have hΦ : Function.Injective Φ := by
    intro c1 c2 h
    rw [← QuotientAddGroup.out_eq' c1, ← QuotientAddGroup.out_eq' c2, QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf]
    have := hf _ _ h.symm
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, neg_add_eq_sub]
    exact this
  calc Nat.card _ ≤ Nat.card (ClassGroup (𝓞 F)) := Nat.card_le_card_of_injective Φ hΦ
    _ = NumberField.classNumber F := by rw [NumberField.classNumber, Nat.card_eq_fintype_card]

end MumfordTateTateForms
