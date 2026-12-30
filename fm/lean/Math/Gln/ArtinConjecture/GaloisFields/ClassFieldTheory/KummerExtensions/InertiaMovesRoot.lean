import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.KummerInertia
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly IsDedekindDomain
open scoped NumberField
namespace ArtinGaloisProofs.KummerCharacter

theorem intAt_iff {k : FrobeniusInertiaGalois₂.Fld} [NumberField k] {v : QPlace} [v.ideal.IsMaximal] (z : k) :
    IntAt v (z : Qb) ↔ (FrobeniusInertiaGalois₂.placeUnder₆ k v.ideal).valuation k z ≤ 1 := by
  set w := FrobeniusInertiaGalois₂.placeUnder₆ k v.ideal with hw
  have memw : ∀ s : 𝓞 k, s ∈ w.asIdeal ↔ algebraMap (𝓞 k) AlgebraicIntegers₃ s ∈ v.ideal := fun s => Iff.rfl
  have coe : ∀ s : 𝓞 k, ((algebraMap (𝓞 k) AlgebraicIntegers₃ s : AlgebraicIntegers₃) : Qb) = (((algebraMap (𝓞 k) k s) : k) : Qb) :=
    fun s => rfl
  have hP : v.ideal.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have vone : ∀ s : 𝓞 k, s ∉ w.asIdeal → w.valuation k (algebraMap (𝓞 k) k s) = 1 := by
    intro s hs
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hs
  have vle : ∀ s : 𝓞 k, w.valuation k (algebraMap (𝓞 k) k s) ≤ 1 := fun s =>
    HeightOneSpectrum.valuation_le_one w s
  have vlt : ∀ s : 𝓞 k, w.valuation k (algebraMap (𝓞 k) k s) < 1 ↔ s ∈ w.asIdeal := fun s =>
    HeightOneSpectrum.valuation_lt_one_iff_mem w s
  obtain ⟨n, d, h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq (K := k) z
  have hd : (d : 𝓞 k) ∉ w.asIdeal := d.2
  have hQb : ∀ {A B : k}, A = B → (A : Qb) = (B : Qb) := fun h => by rw [h]
  constructor
  · rintro ⟨a, b, hb, hab⟩
    by_contra hv
    push Not at hv
    rcases h with h | h
    · have := congrArg (w.valuation k) h
      rw [map_mul, vone _ hd, mul_one] at this
      exact absurd (this ▸ vle n) (not_le.2 hv)
    · have e := congrArg (w.valuation k) h
      rw [map_mul, vone _ hd] at e
      have hn : n ∈ w.asIdeal := by
        rw [← vlt]
        by_contra hn
        push Not at hn
        have h1 : w.valuation k (algebraMap (𝓞 k) k n) = 1 := le_antisymm (vle n) hn
        rw [h1, mul_one] at e
        exact absurd e (ne_of_gt hv)
      have e2 : b * algebraMap (𝓞 k) AlgebraicIntegers₃ d = a * algebraMap (𝓞 k) AlgebraicIntegers₃ n := by
        apply Subtype.ext
        show (b : Qb) * ((algebraMap (𝓞 k) AlgebraicIntegers₃ d : AlgebraicIntegers₃) : Qb) = (a : Qb) * ((algebraMap (𝓞 k) AlgebraicIntegers₃ n : AlgebraicIntegers₃) : Qb)
        rw [coe, coe, ← hab, ← hQb h]
        push_cast; ring
      have : b * algebraMap (𝓞 k) AlgebraicIntegers₃ d ∈ v.ideal := e2 ▸ v.ideal.mul_mem_left a ((memw n).1 hn)
      rcases hP.mem_or_mem this with h3 | h3
      · exact hb h3
      · exact hd ((memw _).2 h3)
  · intro hv
    rcases h with h | h
    · exact ⟨algebraMap (𝓞 k) AlgebraicIntegers₃ n, algebraMap (𝓞 k) AlgebraicIntegers₃ d, fun h' => hd ((memw _).2 h'),
        by rw [coe, coe, ← hQb h]; push_cast; ring⟩
    · by_cases hn : n ∈ w.asIdeal
      · exfalso
        have e := congrArg (w.valuation k) h
        rw [map_mul, vone _ hd] at e
        have : w.valuation k z * w.valuation k (algebraMap (𝓞 k) k n) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hv) ((vlt n).2 hn)
        exact absurd e (ne_of_lt this)
      · exact ⟨algebraMap (𝓞 k) AlgebraicIntegers₃ d, algebraMap (𝓞 k) AlgebraicIntegers₃ n, fun h' => hn ((memw _).2 h'),
          by rw [coe, coe, ← hQb h]; push_cast; ring⟩

theorem ord_eq_one {k : FrobeniusInertiaGalois₂.Fld} [NumberField k] {v : QPlace} [v.ideal.IsMaximal] (x : kˣ)
    (h1 : IntAt v ((x : k) : Qb)) (h2 : ¬ UnitAt v ((x : k) : Qb))
    (h3 : ∀ y : Qb, y ∈ k → IntAt v y → ¬ UnitAt v y → IntAt v (y / ((x : k) : Qb))) :
    FrobeniusInertiaGalois₂.ord (FrobeniusInertiaGalois₂.placeUnder₆ k v.ideal) x = 1 := by
  set w := FrobeniusInertiaGalois₂.placeUnder₆ k v.ideal with hw
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer' (K := k) (v := w)
  set πk : k := algebraMap (𝓞 k) k π with hπk
  have hx0 : w.valuation k (x : k) ≠ 0 := by simp
  have hπint : IntAt v (πk : Qb) := (intAt_iff πk).2 (by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
  have hπnu : ¬ UnitAt v (πk : Qb) := by
    rintro ⟨-, -, hinv⟩
    have e : ((πk : Qb))⁻¹ = ((πk⁻¹ : k) : Qb) := by push_cast; rfl
    rw [e, intAt_iff, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at hinv
    norm_num at hinv
  have hq := h3 (πk : Qb) πk.2 hπint hπnu
  have e : (πk : Qb) / ((x : k) : Qb) = ((πk / (x : k) : k) : Qb) := by push_cast; rfl
  rw [e, intAt_iff, map_div₀, hπ] at hq
  have hle := (intAt_iff (x : k)).1 h1
  have hne : w.valuation k (x : k) ≠ 1 := by
    intro h
    refine h2 ⟨by simp, h1, ?_⟩
    have e : ((x : k) : Qb)⁻¹ = (((x : k)⁻¹ : k) : Qb) := by push_cast; rfl
    rw [e, intAt_iff, map_inv₀, h, inv_one]
  rw [← WithZero.exp_log hx0] at hq hle hne
  rw [div_le_one₀ (by first | exact zero_lt_iff.2 hx0 | exact zero_lt_iff.2 (WithZero.exp_ne_zero)), WithZero.exp_le_exp] at hq
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  rw [← WithZero.exp_zero, Ne, WithZero.exp_inj] at hne
  have hn : WithZero.log (w.valuation k (x : k)) = -1 := by omega
  show - WithZero.log (w.valuation k (x : k)) = 1
  rw [hn]; rfl

theorem mem_Gal_adjoin_set {T : Set Qb} {g : GQ} :
    g ∈ FrobeniusInertiaGalois₂.Gal (IntermediateField.adjoin ℚ T) ↔ ∀ t ∈ T, g t = t := by
  refine ⟨fun h t ht => FrobeniusInertiaGalois₂.mem_Gal.1 h t (IntermediateField.subset_adjoin ℚ T ht), fun h => ?_⟩
  have : IntermediateField.adjoin ℚ T ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_le_iff]
    intro t ht
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer GQ t) (h t ht)) hf
  exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers g)

theorem exists_move {p : ℕ} (hp : p.Prime) {k : FrobeniusInertiaGalois₂.Fld} [NumberField k] {v : QPlace} [v.ideal.IsMaximal]
    (x : kˣ) (hord : FrobeniusInertiaGalois₂.ord (FrobeniusInertiaGalois₂.placeUnder₆ k v.ideal) x = 1) :
    ∃ σ ∈ FrobeniusInertiaGalois₂.Ine v.ideal ⊓ FrobeniusInertiaGalois₂.Gal k, ∃ y : Qb, y ^ p = ((x : k) : Qb) ∧ σ y ≠ y := by
  classical
  by_contra hcon
  push Not at hcon
  set T : Set Qb := {y | y ^ p = ((x : k) : Qb)} with hT
  have hTfin : T.Finite := by
    refine (Polynomial.nthRoots p ((x : k) : Qb)).toFinset.finite_toSet.subset ?_
    intro y hy
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots hp.pos).2 hy
  set A := IntermediateField.adjoin ℚ T with hA
  have := hTfin.to_subtype
  haveI : FiniteDimensional ℚ A :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => Algebra.IsIntegral.isIntegral y)
  haveI : FiniteDimensional ℚ k := inferInstance
  set N := k ⊔ A with hN
  haveI : FiniteDimensional ℚ N := IntermediateField.finiteDimensional_sup k A
  have hxk : ∀ g ∈ FrobeniusInertiaGalois₂.Gal k, g ((x : k) : Qb) = ((x : k) : Qb) :=
    fun g hg => FrobeniusInertiaGalois₂.mem_Gal.1 hg _ (x : k).2
  have hGal : FrobeniusInertiaGalois₂.GalOver k N := by
    refine ⟨le_sup_left, fun g hg h hh => ?_⟩
    rw [hN, FrobeniusInertiaGalois₂.Gal_sup, Subgroup.mem_inf] at hh ⊢
    refine ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), ?_⟩
    rw [mem_Gal_adjoin_set]
    intro t ht
    have hgt : g⁻¹ t ∈ T := by
      show (g⁻¹ t) ^ p = _
      rw [← map_pow, ht]
      have := hxk g⁻¹ (inv_mem hg)
      exact this
    simp only [AlgEquiv.mul_apply]
    rw [(mem_Gal_adjoin_set.1 hh.2) _ hgt, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have hI : FrobeniusInertiaGalois₂.Ine v.ideal ⊓ FrobeniusInertiaGalois₂.Gal k ≤ FrobeniusInertiaGalois₂.Gal N := by
    intro σ hσ
    rw [hN, FrobeniusInertiaGalois₂.Gal_sup]
    exact ⟨hσ.2, mem_Gal_adjoin_set.2 fun t ht => hcon σ hσ t ht⟩
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq ((x : k) : Qb) hp.pos
  have hy0N : y0 ∈ N := (le_sup_right : A ≤ N) (IntermediateField.subset_adjoin ℚ T hy0)
  have hd := FrobeniusInertiaGalois₂.dvd_ord hGal hI x hy0N hy0
  rw [hord] at hd
  have : (p : ℤ) ∣ 1 := hd
  have h1 := Int.eq_one_of_dvd_one (by positivity) this
  exact hp.one_lt.ne' (by exact_mod_cast h1)
end ArtinGaloisProofs.KummerCharacter
