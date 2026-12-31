import Gln.ForMathlib.NumberTheory.ArtinLemma
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.LowerBound
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.RemoveUnramified
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.UpperBound
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Reciprocity.CyclotomicTower

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory GroupIndex
open scoped Classical IsMulCommutative

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem ker_artinMap_inf_eq_normGroup_of_rayIdeals_le [IsAbelianGalois K L] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hr : UnramifiedOutside L m) (hP : rayIdeals m ≤ (artinMap L).ker) : (artinMap L).ker ⊓ coprimeIdeals m = normGroup L m := by
  have hN : normGroup L m ≤ (artinMap L).ker ⊓ coprimeIdeals m :=
    le_inf (sup_le hP (map_idealNorm_le_ker_artinMap m hr)) (normGroup_le_coprimeIdeals m)
  exact (le_of_relIndex_le_relIndex hN inf_le_right (relIndex_normGroup_le_and_ne_zero m m hm dvd_rfl).2
    ((relIndex_normGroup_le_finrank m hm).trans (relIndex_ker_artinMap m hm).ge)).antisymm hN

theorem ker_artinMap_inf_le_normGroup_of_subcyclotomic {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsAbelianGalois K L] [IsCyclic Gal(L/K)] (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} K M]
    (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) (hk : Ideal.span {(k : 𝓞 K)} ∣ c) : (artinMap L).ker ⊓ coprimeIdeals c ≤ normGroup L c := by
  have : IsAbelianGalois K M := IsCyclotomicExtension.isAbelianGalois {k} K M
  have hM : UnramifiedOutside M (Ideal.span {(k : 𝓞 K)}) := unramifiedOutside_cyclotomic k
  have hL : UnramifiedOutside L c := fun v hv => unramifiedOutside_tower_bot _ hM v fun h => hv (h.trans hk)
  have hP : rayIdeals c ≤ (artinMap L).ker := by
    intro d hd
    have h1 := rayIdeals_anti _ _ hk hd
    have h2 : artinMap M d = 1 := MonoidHom.mem_ker.mp (rayIdeals_le_ker_artinMap_cyclotomic k h1)
    rw [MonoidHom.mem_ker, artinMap_eq_restrictNormalHom (L := L) _ hM d (rayIdeals_le_coprimeIdeals _ h1), h2, map_one]
  exact (ker_artinMap_inf_eq_normGroup_of_rayIdeals_le c hc hL hP).le

theorem exists_rayIdeals_le_ker_artinMap_of_ker_le [IsAbelianGalois K L] [IsCyclic Gal(L/K)]
    (h : ∀ m : Ideal (𝓞 K), m ≠ ⊥ → UnramifiedOutside L m → (artinMap L).ker ⊓ coprimeIdeals m ≤ normGroup L m) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ v : NonzeroPrime K, v.asIdeal ∣ m₀ ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧ rayIdeals m₀ ≤ (artinMap L).ker := by
  obtain ⟨m, hm, hram, hidx⟩ := exists_ramified_modulus_finrank_le_relIndex (K := K) (L := L) exists_finrank_le_relIndex_normGroup
  refine ⟨m, hm, hram, ?_⟩
  have hr : UnramifiedOutside L m := fun v hv => not_not.mp fun hu => hv ((hram v).mpr hu)
  have hn : normGroup L m ≤ (artinMap L).ker ⊓ coprimeIdeals m :=
    le_of_relIndex_le_relIndex (h m hm hr) (normGroup_le_coprimeIdeals m) ((relIndex_ker_artinMap m hm).trans_ne Module.finrank_pos.ne')
      ((relIndex_ker_artinMap m hm).trans_le hidx)
  exact le_sup_left.trans (hn.trans inf_le_left)

theorem idealNorm_mem_normGroup_of_compositum {E E' M : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field M] [NumberField M]
    [Algebra K E] [Algebra K E'] [Algebra E E'] [Algebra L E'] [IsScalarTower K E E'] [IsScalarTower K L E']
    [Algebra E M] [Algebra E' M] [IsScalarTower E E' M]
    [IsAbelianGalois K L] [IsCyclic Gal(L/K)] [IsAbelianGalois E E']
    (hinj : ∀ g : Gal(E'/E), (∀ x : L, g (algebraMap L E' x) = algebraMap L E' x) → g = 1)
    (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} E M]
    (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) (hr : UnramifiedOutside L c) (hk : Ideal.span {(k : 𝓞 K)} ∣ c)
    (d : IdealGroup E) (hd : d ∈ coprimeIdeals (extendIdeal E c)) (h : artinMap L (idealNorm K E d) = 1) : idealNorm K E d ∈ normGroup L c := by
  have hcyc : IsCyclic Gal(E'/E) := by
    let f : Gal(E'/E) →* Gal(L/K) := (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
    apply isCyclic_of_injective f
    rw [injective_iff_map_eq_one]
    intro g hg
    apply hinj
    intro x
    have h1 := AlgEquiv.restrictNormal_commutes (g.restrictScalars K) L x
    have h2 : (g.restrictScalars K).restrictNormal L = 1 := hg
    rw [h2] at h1
    exact h1.symm
  have h1 : artinMap E' d = 1 := by
    apply hinj
    intro x
    rw [← algebraMap_artinMap_idealNorm c hr d hd x, h]; rfl
  have hk' : Ideal.span {(k : 𝓞 E)} ∣ extendIdeal E c := by
    obtain ⟨t, rfl⟩ := hk
    rw [extendIdeal, Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_natCast]
    exact dvd_mul_right _ _
  have h2 := ker_artinMap_inf_le_normGroup_of_subcyclotomic (K := E) (L := E') (M := M) k (extendIdeal E c) (extendIdeal_ne_bot c hc) hk' ⟨h1, hd⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := Subgroup.mem_sup.mp h2
  obtain ⟨x, hx, rfl⟩ := hq
  rw [map_mul]
  apply Subgroup.mul_mem_sup
  · exact map_idealNorm_rayIdeals_le c hc ⟨p, hp, rfl⟩
  · rw [idealNorm_idealNorm, ← idealNorm_idealNorm (L := L)]
    refine ⟨_, idealNorm_mem_coprimeIdeals _ _ ?_, rfl⟩
    have hx' : x ∈ coprimeIdeals (extendIdeal E' (extendIdeal E c)) := hx
    rw [mem_coprimeIdeals] at hx' ⊢
    intro w hw
    apply hx'
    rw [dvd_extendIdeal_iff, dvd_extendIdeal_iff, under_under_eq] at hw ⊢
    exact hw

theorem idealNorm_mem_normGroup_of_cyclotomic {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Algebra K E] [Algebra K M] [Algebra E M] [Algebra L M] [IsScalarTower K E M] [IsScalarTower K L M]
    [IsAbelianGalois K L] [IsCyclic Gal(L/K)]
    (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} E M]
    (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) (hr : UnramifiedOutside L c) (hk : Ideal.span {(k : 𝓞 K)} ∣ c)
    (d : IdealGroup E) (hd : d ∈ coprimeIdeals (extendIdeal E c)) (h : artinMap L (idealNorm K E d) = 1) : idealNorm K E d ∈ normGroup L c := by
  have hab : IsAbelianGalois E M := IsCyclotomicExtension.isAbelianGalois {k} E M
  let E' : IntermediateField E M := IntermediateField.adjoin E (Set.range (algebraMap L M))
  let _ : Algebra L E' := ((algebraMap L M).codRestrict E'.toSubfield
    (fun x => IntermediateField.subset_adjoin E _ ⟨x, rfl⟩)).toAlgebra
  have hL : ∀ x : L, ((algebraMap L E' x : E') : M) = algebraMap L M x := fun _ => rfl
  have : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun x => by
    apply Subtype.ext
    rw [hL, ← IsScalarTower.algebraMap_apply]
    rfl
  refine idealNorm_mem_normGroup_of_compositum (E' := E') (M := M) ?_ k c hc hr hk d hd h
  intro g hg
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext
  rintro x ⟨y, rfl⟩
  exact hg y

section
variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

theorem infinite_isFrobeniusAbove_of_cyclotomic [Algebra K M] [IsGalois K M] (k : ℕ) [NeZero k] (ζ : M) (hζ : IsPrimitiveRoot ζ k)
    (ρ : Gal(M/K)) (h : ∀ g ∈ Subgroup.zpowers ρ, g ζ = ζ → g = 1) :
    {v : NonzeroPrime K | Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ∧ IsFrobeniusAbove v ρ}.Infinite := by
  have hc := isCyclotomicExtension_fixedField k ζ hζ _ h
  have hab : IsAbelianGalois (IntermediateField.fixedField (Subgroup.zpowers ρ)) M :=
    IsCyclotomicExtension.isAbelianGalois {k} _ M
  obtain ⟨τ, hτ, hgen⟩ := exists_generator_fixedField_zpowers ρ
  have hd := hasBoundedErrorDensity_of_rayIdeals_le_ker (L := M) _ (by simpa using NeZero.ne k) (unramifiedOutside_cyclotomic k) (rayIdeals_le_ker_artinMap_cyclotomic k) τ
  have h2 := hasBoundedErrorDensity_of_cyclic (K := K) τ hgen hd
  rw [hτ] at h2
  refine HasBoundedErrorDensity.infinite _ _ ?_ h2
  have : Nonempty {ρ' : Gal(M/K) // IsConj ρ ρ'} := ⟨⟨ρ, IsConj.refl ρ⟩⟩
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

variable [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem ofPrime_div_pow_mem_normGroup [IsAbelianGalois K L] [IsCyclic Gal(L/K)] [IsAbelianGalois K M] (k : ℕ) [NeZero k]
    (ζ : M) (hζ : IsPrimitiveRoot ζ k) (ρ Φ : Gal(M/K))
    (h : ∀ g ∈ Subgroup.zpowers ρ ⊔ Subgroup.zpowers Φ, g ζ = ζ → g = 1)
    (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) (hr : UnramifiedOutside L c) (hk : Ideal.span {(k : 𝓞 K)} ∣ c)
    (v b : NonzeroPrime K) (hv : ¬ v.asIdeal ∣ c) (hb : ¬ b.asIdeal ∣ c) (hΦ : IsFrobeniusAbove v Φ) (hρ : IsFrobeniusAbove b ρ)
    (d : ℕ) (hd : artinMap L (ofPrime v) = artinMap L (ofPrime b) ^ d) : ofPrime v / ofPrime b ^ d ∈ normGroup L c := by
  have hcy := isCyclotomicExtension_fixedField k ζ hζ _ h
  obtain ⟨τ, hτ⟩ := exists_restrictScalars_eq_of_mem (Subgroup.zpowers ρ ⊔ Subgroup.zpowers Φ) ρ
    (Subgroup.mem_sup_left (Subgroup.mem_zpowers ρ))
  obtain ⟨φ, hφ⟩ := exists_restrictScalars_eq_of_mem (Subgroup.zpowers ρ ⊔ Subgroup.zpowers Φ) Φ
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers Φ))
  obtain ⟨B, hB1, hB2, -⟩ := exists_isFrobeniusAbove_of_restrictScalars b τ (by rw [hτ]; exact hρ)
  obtain ⟨V, hV1, hV2, -⟩ := exists_isFrobeniusAbove_of_restrictScalars v φ (by rw [hφ]; exact hΦ)
  have e : idealNorm K _ (ofPrime V / ofPrime B ^ d) = ofPrime v / ofPrime b ^ d := by
    rw [map_div, map_pow, idealNorm_ofPrime, idealNorm_ofPrime, hV2, hB2, pow_one, pow_one, hB1, hV1]
  rw [← e]
  apply idealNorm_mem_normGroup_of_cyclotomic (M := M) k c hc hr hk
  · apply div_mem _ (pow_mem _ _)
    · apply ofPrime_mem_coprimeIdeals; rwa [dvd_extendIdeal_iff, hV1]
    · apply ofPrime_mem_coprimeIdeals; rwa [dvd_extendIdeal_iff, hB1]
  · rw [e, map_div, map_pow, hd, div_self']

theorem exists_prime_div_pow_mem_normGroup_of_cyclotomic [IsAbelianGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hr : UnramifiedOutside L m) (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} L M]
    (hk : IsCoprime (k : ℤ) (discr L)) (t : ℕ) (ht : t.Coprime k) (S : Set (NonzeroPrime K)) (hS : S.Nonempty)
    (h : ∀ v ∈ S, ¬ v.asIdeal ∣ m ∧ k.Coprime (Ideal.absNorm v.asIdeal) ∧
      ∀ x y x' y' : ℕ, t ^ x * (Ideal.absNorm v.asIdeal) ^ y ≡ t ^ x' * (Ideal.absNorm v.asIdeal) ^ y' [MOD k] →
      x ≡ x' [MOD Nat.card Gal(L/K)] ∧ y ≡ y' [MOD Nat.card Gal(L/K)]) :
    ∃ b : NonzeroPrime K, ¬ b.asIdeal ∣ m ∧ artinMap L (ofPrime b) = σ ∧ ∀ v ∈ S, ∀ d : ℕ,
      artinMap L (ofPrime v) = σ ^ d → ofPrime v / ofPrime b ^ d ∈ normGroup L m := by
  have hab := isAbelianGalois_of_isCyclotomicExtension_tower (K := K) (L := L) (M := M) k
  have hcyc : IsCyclic Gal(L/K) := ⟨⟨σ, hσ⟩⟩
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot L M (Set.mem_singleton k) (NeZero.ne k)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_restrictNormal_eq_and_apply_eq_pow k hk ζ hζ σ t ht
  have key : ∀ v ∈ S, ∀ g ∈ Subgroup.zpowers ρ ⊔ Subgroup.zpowers (frobeniusElement M v), g ζ = ζ → g = 1 := by
    intro v hv
    obtain ⟨-, h2, h3⟩ := h v hv
    exact eq_one_of_mem_zpowers_sup_of_apply_eq (L := L) k ζ hζ ρ _ t _ hρ2
      (IsFrobeniusAbove.apply_of_pow_eq_one k v (not_asIdeal_dvd_span_natCast_of_coprime k v h2) _ (isFrobeniusAbove_frobeniusElement v) ζ hζ.pow_eq_one) h3
  obtain ⟨v₀, hv₀⟩ := hS
  have hinf := infinite_isFrobeniusAbove_of_cyclotomic k ζ hζ ρ fun g hg => key v₀ hv₀ g (Subgroup.mem_sup_left hg)
  have hc : m * Ideal.span {(k : 𝓞 K)} ≠ ⊥ := mul_ne_zero hm (by simpa using NeZero.ne k)
  obtain ⟨b, ⟨-, hb⟩, hbc⟩ := hinf.exists_notMem_finite (Ideal.finite_factors hc)
  have hbm : ¬ b.asIdeal ∣ m := fun h => hbc (h.mul_right _)
  have hart : artinMap L (ofPrime b) = σ := (artinMap_ofPrime b).trans
    ((isFrobeniusAbove_iff_frobeniusElement_eq b (hr b hbm) σ).1 (hρ1 ▸ IsFrobeniusAbove.restrictNormal b ρ hb))
  refine ⟨b, hbm, hart, fun v hv d hd => ?_⟩
  apply normGroup_anti m _ (dvd_mul_right m (Ideal.span {(k : 𝓞 K)}))
  refine ofPrime_div_pow_mem_normGroup k ζ hζ ρ (frobeniusElement M v) (key v hv) _ hc (UnramifiedOutside.mul_right m _ hr) (dvd_mul_left _ _) v b ?_ hbc
    (isFrobeniusAbove_frobeniusElement v) hb d (by rw [hart, hd])
  intro hdv
  rcases v.prime.dvd_or_dvd hdv with h1 | h1
  · exact (h v hv).1 h1
  · exact not_asIdeal_dvd_span_natCast_of_coprime k v (h v hv).2.1 h1

end

theorem exists_prime_div_pow_mem_normGroup_pair [IsAbelianGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hr : UnramifiedOutside L m) (v₁ v₂ : NonzeroPrime K) (h₁ : ¬ v₁.asIdeal ∣ m) (h₂ : ¬ v₂.asIdeal ∣ m) :
    ∃ b : NonzeroPrime K, ¬ b.asIdeal ∣ m ∧ artinMap L (ofPrime b) = σ ∧ ∀ v ∈ ({v₁, v₂} : Set (NonzeroPrime K)), ∀ d : ℕ,
      artinMap L (ofPrime v) = σ ^ d → ofPrime v / ofPrime b ^ d ∈ normGroup L m := by
  have hn : ∀ v : NonzeroPrime K, 2 ≤ Ideal.absNorm v.asIdeal := fun v => HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨k, hk0, hkD, hka, hkb, t, ht, ha, hb⟩ := artin_lemma (Nat.card Gal(L/K))
    (Ideal.absNorm v₁.asIdeal) (Ideal.absNorm v₂.asIdeal) (discr L).natAbs Nat.card_pos (hn v₁) (hn v₂)
    (Int.natAbs_pos.mpr (discr_ne_zero L))
  have : NeZero k := ⟨hk0.ne'⟩
  refine exists_prime_div_pow_mem_normGroup_of_cyclotomic (M := CyclotomicField k L) σ hσ m hm hr k ?_ t ht _ ⟨v₁, by simp⟩ ?_
  · rw [Int.isCoprime_iff_gcd_eq_one]
    exact hkD
  · rintro v (rfl | rfl)
    · exact ⟨h₁, hka, ha⟩
    · exact ⟨h₂, hkb, hb⟩

theorem ker_artinMap_inf_le_normGroup [IsAbelianGalois K L] [IsCyclic Gal(L/K)] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hr : UnramifiedOutside L m) :
    (artinMap L).ker ⊓ coprimeIdeals m ≤ normGroup L m := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  by_cases hex : ∃ v : NonzeroPrime K, ¬ v.asIdeal ∣ m
  swap
  · rintro d ⟨-, hd⟩
    have : coprimeIdeals m ≤ normGroup L m := by
      rw [coprimeIdeals, Subgroup.closure_le]
      rintro x ⟨v, hv, -⟩
      exact absurd ⟨v, hv⟩ hex
    exact this hd
  obtain ⟨v₀, hv₀⟩ := hex
  obtain ⟨b₀, hb₀, hσ₀, -⟩ := exists_prime_div_pow_mem_normGroup_pair σ hσ m hm hr v₀ v₀ hv₀ hv₀
  let q := QuotientGroup.mk' (normGroup L m)
  have hq : ∀ x y : IdealGroup K, x / y ∈ normGroup L m → q x = q y := fun x y h =>
    QuotientGroup.eq_iff_div_mem.mpr h
  have h1 : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ∀ d : ℕ, artinMap L (ofPrime v) = σ ^ d → q (ofPrime v) = q (ofPrime b₀) ^ d := by
    intro v hv d hd
    obtain ⟨b, -, -, hb⟩ := exists_prime_div_pow_mem_normGroup_pair σ hσ m hm hr b₀ v hb₀ hv
    have e1 := hq _ _ (hb b₀ (by simp) 1 (by rw [hσ₀, pow_one]))
    have e2 := hq _ _ (hb v (by simp) d hd)
    rw [e2, e1, pow_one, map_pow]
  have h2 : q (ofPrime b₀) ^ orderOf σ = 1 := by
    have := h1 b₀ hb₀ (orderOf σ + 1) (by rw [hσ₀, pow_succ, pow_orderOf_eq_one, one_mul])
    rw [pow_succ] at this
    exact (mul_eq_right.mp this.symm)
  have h3 : ∀ d ∈ coprimeIdeals m, ∃ e : ℤ, artinMap L d = σ ^ e ∧ q d = q (ofPrime b₀) ^ e := by
    intro d hd
    induction hd using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨e, he⟩ := (mem_powers_iff_mem_zpowers.mpr (hσ (artinMap L (ofPrime v))) : _ ∈ Submonoid.powers σ)
      exact ⟨e, by rw [zpow_natCast]; exact he.symm, by rw [zpow_natCast]; exact h1 v hv e he.symm⟩
    | one => exact ⟨0, by simp, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨a + b, by rw [map_mul, ha, hb, zpow_add], by rw [map_mul, ha', hb', zpow_add]⟩
    | inv x _ hx =>
      obtain ⟨a, ha, ha'⟩ := hx
      exact ⟨-a, by rw [map_inv, ha, zpow_neg], by rw [map_inv, ha', zpow_neg]⟩
  rintro d ⟨hk, hd⟩
  obtain ⟨e, he, he'⟩ := h3 d hd
  have hk' : artinMap L d = 1 := hk
  rw [hk'] at he
  obtain ⟨c, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.mpr he.symm
  rw [zpow_mul, zpow_natCast, h2, one_zpow] at he'
  exact (QuotientGroup.eq_one_iff d).mp he'

end ClassFieldTheory
