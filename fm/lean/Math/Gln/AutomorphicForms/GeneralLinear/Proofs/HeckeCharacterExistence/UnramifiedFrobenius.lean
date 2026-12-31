import Gln.AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.TowerIntegers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeGaloisPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.Hk GeneralLinearForms.Proofs₂.TowerIntegers

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K]

theorem gal_one (w : Pl K) : gal (1 : Gal(K/k)) w = w := by
  ext1; simp [gal]

theorem gal_mul (σ τ : Gal(K/k)) (w : Pl K) : gal (σ * τ) w = gal σ (gal τ w) := by
  ext1; simp [gal, mul_smul]

theorem gal_under (σ : Gal(K/k)) (w : Pl K) :
    (gal σ w).under (𝓞 k) = w.under (𝓞 k) ∧ fd k (gal σ w) = fd k w ∧ ed k (gal σ w) = ed k w := by
  refine ⟨?_, ?_, ?_⟩
  · ext1
    exact Ideal.under_smul (𝓞 k) w.asIdeal σ
  · exact Ideal.inertiaDeg_smul (q := w.asIdeal) (R := 𝓞 k) σ
  · exact Ideal.ramificationIdx_smul (q := w.asIdeal) (R := 𝓞 k) σ

theorem gal_trans (w w' : Pl K) (h : w.under (𝓞 k) = w'.under (𝓞 k)) : ∃ σ : Gal(K/k), gal σ w = w' := by
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 k) (𝓞 K) Gal(K/k) w.asIdeal w'.asIdeal
    (congrArg HeightOneSpectrum.asIdeal h)
  exact ⟨g, HeightOneSpectrum.ext hg.symm⟩

theorem card_stab (w : Pl K) :
    Nat.card (MulAction.stabilizer Gal(K/k) w.asIdeal) = ed k w * fd k w := by
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(K/k)) (w.asIdeal.under (𝓞 k)) w.asIdeal
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/k)) (w.asIdeal.under (𝓞 k)) w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx (w.asIdeal.under (𝓞 k)) w.asIdeal Gal(K/k)] at h
  exact h

theorem gal_split (w : Pl K) (he : ed k w = 1) :
    fd k w = 1 ↔ Function.Injective fun σ : Gal(K/k) => gal σ w := by
  have hc := card_stab (k := k) w
  rw [he, one_mul] at hc
  constructor
  · intro hf σ τ h
    have h1 : Nat.card (MulAction.stabilizer Gal(K/k) w.asIdeal) = 1 := by rw [hc, hf]
    have hmem : τ⁻¹ * σ ∈ MulAction.stabilizer Gal(K/k) w.asIdeal := by
      rw [MulAction.mem_stabilizer_iff, mul_smul]
      have h2 := congrArg HeightOneSpectrum.asIdeal h
      simp only [gal] at h2
      rw [h2, inv_smul_smul]
    have h3 := (Subgroup.eq_bot_of_card_eq _ h1) ▸ hmem
    rw [Subgroup.mem_bot, inv_mul_eq_one] at h3
    exact h3.symm
  · intro hinj
    rw [← hc]
    refine (Subgroup.card_eq_one).mpr ?_
    ext σ
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
    constructor
    · intro hs
      exact hinj (show gal σ w = gal 1 w from HeightOneSpectrum.ext (by simp [gal, hs]))
    · rintro rfl; exact one_smul _ _

theorem card_res (w : Pl K) :
    Nat.card (𝓞 K ⧸ w.asIdeal) = Nat.card (𝓞 k ⧸ w.asIdeal.under (𝓞 k)) ^ fd k w := by
  have hw := w.isMaximal
  haveI : (w.asIdeal.under (𝓞 k)).IsMaximal := Ideal.IsMaximal.under (𝓞 k) w.asIdeal
  letI : Field (𝓞 k ⧸ w.asIdeal.under (𝓞 k)) := Ideal.Quotient.field _
  letI : Field (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.field _
  rw [fd, Ideal.inertiaDeg_eq_of_isMaximal (w.asIdeal.under (𝓞 k)) w.asIdeal]
  exact Module.natCard_eq_pow_finrank (K := 𝓞 k ⧸ w.asIdeal.under (𝓞 k)) (V := 𝓞 K ⧸ w.asIdeal)

theorem gal_frob (w : Pl K) (hi : w.asIdeal.inertia Gal(K/k) = ⊥) :
    ed k w = 1 ∧ ∃ σ : Gal(K/k), IsArithFrobAt (𝓞 k) σ w.asIdeal ∧ orderOf σ = fd k w := by
  have hcardI : Nat.card (w.asIdeal.inertia Gal(K/k)) = ed k w := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/k)) (w.asIdeal.under (𝓞 k)) w.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (w.asIdeal.under (𝓞 k)) w.asIdeal Gal(K/k)]
  have he : ed k w = 1 := by rw [← hcardI, hi, Subgroup.card_bot]
  refine ⟨he, ?_⟩
  obtain ⟨σ, hσ⟩ := frob_exists (k := k) w
  refine ⟨σ, hσ, ?_⟩
  have hst : σ ∈ MulAction.stabilizer Gal(K/k) w.asIdeal := hσ.mem_stabilizer
  have hcs := card_stab (k := k) w
  rw [he, one_mul] at hcs
  have hdvd : orderOf σ ∣ fd k w := by
    rw [← hcs, ← Subgroup.orderOf_mk σ hst]
    exact orderOf_dvd_natCard _
  have hf0 : 0 < fd k w := by rw [← hcs]; exact Nat.card_pos
  set n := orderOf σ with harderNarasimhan_def
  have hn0 : 0 < n := orderOf_pos σ
  have hσn : σ ^ n = 1 := pow_orderOf_eq_one σ
  set Nq := Nat.card (𝓞 k ⧸ w.asIdeal.under (𝓞 k)) with hNq
  have hNqne : Nq ≠ 0 := by
    rw [hNq, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    intro h0
    exact (w.under (𝓞 k)).ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
  haveI : Finite (𝓞 k ⧸ w.asIdeal.under (𝓞 k)) := Nat.finite_of_card_ne_zero hNqne
  have hw := w.isMaximal
  haveI : (w.asIdeal.under (𝓞 k)).IsMaximal := Ideal.IsMaximal.under (𝓞 k) w.asIdeal
  letI : Field (𝓞 k ⧸ w.asIdeal.under (𝓞 k)) := Ideal.Quotient.field _
  have hNq2 : 1 < Nq := Finite.one_lt_card
  have hcr := card_res (k := k) w
  have hFne : Nat.card (𝓞 K ⧸ w.asIdeal) ≠ 0 := by rw [hcr]; exact pow_ne_zero _ hNqne
  haveI : Finite (𝓞 K ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero hFne
  letI : Field (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.field _
  haveI : Fintype (𝓞 K ⧸ w.asIdeal) := Fintype.ofFinite _
  set Qn := Nq ^ n
  have hQ1 : 1 < Qn := Nat.one_lt_pow hn0.ne' hNq2
  have hroot : ∀ y : 𝓞 K ⧸ w.asIdeal, y ^ Qn = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := frob_pow hσ n x
    rw [hσn, one_smul] at h
    rw [← map_pow, eq_comm]
    exact Ideal.Quotient.eq.mpr h
  have hle : Nat.card (𝓞 K ⧸ w.asIdeal) ≤ Qn := by
    classical
    let P : Polynomial (𝓞 K ⧸ w.asIdeal) := Polynomial.X ^ Qn - Polynomial.X
    have hdeg : P.natDegree = Qn := FiniteField.X_pow_card_sub_X_natDegree_eq _ hQ1
    have hP0 : P ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
    have hsub : (Finset.univ : Finset (𝓞 K ⧸ w.asIdeal)) ⊆ P.roots.toFinset := by
      intro y _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      simp [P, hroot y]
    calc Nat.card (𝓞 K ⧸ w.asIdeal) = (Finset.univ : Finset (𝓞 K ⧸ w.asIdeal)).card := by
          rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = Qn := hdeg
  rw [hcr] at hle
  have hfn : fd k w ≤ n := (Nat.pow_le_pow_iff_right hNq2).mp hle
  exact le_antisymm (Nat.le_of_dvd hf0 hdvd) hfn

end GeneralLinearForms.Proofs₂.HeckeGaloisPlaces
