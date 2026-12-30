import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.TowerIntegers
import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CyclotomicExtensions

open NumberField IsDedekindDomain RamanujanSelberg Filter

noncomputable section
namespace GeneralLinearForms.Proofs₂.FrobeniusKernel
open GeneralLinearForms.SatakeSystemBackground

theorem card_le (F : Type) [Field F] [Finite F] (n : ℕ) (hn : 1 < n) (h : ∀ y : F, y ^ n = y) : Nat.card F ≤ n := by
  classical
  have := Fintype.ofFinite F
  have hp := FiniteField.X_pow_card_sub_X_ne_zero (K' := F) hn
  have hsub : (Finset.univ : Finset F) ⊆ (Polynomial.X ^ n - Polynomial.X : Polynomial F).roots.toFinset := by
    intro y _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    simp [h y]
  calc Nat.card F = (Finset.univ : Finset F).card := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ (Polynomial.X ^ n - Polynomial.X : Polynomial F).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (Polynomial.X ^ n - Polynomial.X : Polynomial F).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Polynomial.X ^ n - Polynomial.X : Polynomial F).natDegree := Polynomial.card_roots' _
    _ = n := FiniteField.X_pow_card_sub_X_natDegree_eq F hn

theorem good {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L]
    (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (hup : GeneralLinearForms.NumberFieldPlaces.St_up) (K : IntermediateField k L) (W' : Pl K)
    (hP : ∀ (W : Pl L) (σ : Gal(L/k)), W.under (𝓞 k) = W'.under (𝓞 k) → IsArithFrobAt (𝓞 k) σ W.asIdeal →
      ∀ x ∈ K, σ x = x) :
    W'.asIdeal.inertiaDeg (𝓞 k) = 1 := by
  obtain ⟨W, hW⟩ := (hup K L).2.1 W'
  obtain ⟨σ, hσ⟩ := GeneralLinearForms.Proofs₂.TowerIntegers.frob_exists (k := k) W
  have hunder : W.under (𝓞 k) = W'.under (𝓞 k) := by
    rw [← hW, GeneralLinearForms.Proofs₂.TowerIntegers.under_under']
  have hfix := hP W σ hunder hσ
  have hq := (hq1 k).1
  have := W'.isMaximal
  set n := Nat.card (𝓞 k ⧸ W.asIdeal.under (𝓞 k)) with hn
  have hnv : (n : ℝ) = q (W'.under (𝓞 k)) := by
    rw [hn, ← GeneralLinearForms.Proofs₂.TowerIntegers.card_q, ← hunder]
    rfl
  have hn2 : (2 : ℝ) ≤ n := by rw [hnv]; exact hq _
  have hn1 : 1 < n := by exact_mod_cast (by linarith : (1 : ℝ) < n)
  have hpow : ∀ y : 𝓞 K ⧸ W'.asIdeal, y ^ n = y := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, Ideal.Quotient.eq]
    have h := hσ (algebraMap (𝓞 K) (𝓞 L) y)
    have hsy : σ • (algebraMap (𝓞 K) (𝓞 L) y) = algebraMap (𝓞 K) (𝓞 L) y := by
      apply NumberField.RingOfIntegers.ext
      rw [GeneralLinearForms.Proofs₂.TowerIntegers.coe_smul, GeneralLinearForms.Proofs₂.TowerIntegers.coe_algebraMap]
      exact hfix _ (y : K).2
    have hsy' : MulSemiringAction.toAlgHom (𝓞 k) (𝓞 L) σ (algebraMap (𝓞 K) (𝓞 L) y) = algebraMap (𝓞 K) (𝓞 L) y := hsy
    rw [hsy'] at h
    rw [← hW]
    show y ^ n - y ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) W.asIdeal
    rw [Ideal.mem_comap, map_sub, map_pow]
    have := W.asIdeal.neg_mem h
    simpa using this
  have : Finite (𝓞 K ⧸ W'.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ W'.ne_bot
  letI : Field (𝓞 K ⧸ W'.asIdeal) := Ideal.Quotient.field _
  have hcard := card_le (𝓞 K ⧸ W'.asIdeal) n hn1 hpow
  obtain ⟨hf0, hqf⟩ := (hup k K).2.2 W'
  have hcardR : (Nat.card (𝓞 K ⧸ W'.asIdeal) : ℝ) = (n : ℝ) ^ W'.asIdeal.inertiaDeg (𝓞 k) := by
    rw [GeneralLinearForms.Proofs₂.TowerIntegers.card_q, hqf, hnv]
  by_contra hf1
  have hf2 : 2 ≤ W'.asIdeal.inertiaDeg (𝓞 k) := by omega
  have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ W'.asIdeal.inertiaDeg (𝓞 k) := pow_le_pow_right₀ (by linarith) hf2
  have h2 : (Nat.card (𝓞 K ⧸ W'.asIdeal) : ℝ) ≤ n := by exact_mod_cast hcard
  nlinarith

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.NumberFieldPlaces.St_unr → GeneralLinearForms.PrimeOrderCharacters.St_cheb → GeneralLinearForms.PrimeOrderCharacters.St_dirKer := by
  intro hq1 hup _ hcheb Θ hΘ k L _ _ _ _ _ _ ψ hψ
  have hfin := Filter.eventually_cofinite.1 hψ
  obtain ⟨S', hS'⟩ := (hup k (IntermediateField.fixedField ψ.ker)).1 hfin.toFinset
  have hf : ∀ᶠ W' : Pl (IntermediateField.fixedField ψ.ker) in cofinite, W'.asIdeal.inertiaDeg (𝓞 k) = 1 := by
    apply Filter.eventually_cofinite.2
    apply S'.finite_toSet.subset
    intro W' hW'
    simp only [Set.mem_ofPred_eq] at hW'
    rw [Finset.mem_coe, hS', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro hP
    apply hW'
    apply good hq1 hup _ W'
    intro W σ hu hσ x hx
    have := hP W σ hu hσ
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx σ (MonoidHom.mem_ker.2 this)
  have h1 := hcheb Θ hΘ k (IntermediateField.fixedField ψ.ker) hf
  have hbot := IntermediateField.finrank_eq_one_iff.1 h1
  have hH : ψ.ker = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField ψ.ker, hbot, IntermediateField.fixingSubgroup_bot]
  exact MonoidHom.ext fun σ => by
    have : σ ∈ ψ.ker := hH ▸ Subgroup.mem_top σ
    simpa using MonoidHom.mem_ker.1 this

end GeneralLinearForms.Proofs₂.FrobeniusKernel
