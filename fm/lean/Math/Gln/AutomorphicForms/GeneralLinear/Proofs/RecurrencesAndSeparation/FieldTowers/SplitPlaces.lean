import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldTowerEmbeddings
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation

variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra F M]

theorem tw (hpt : St_pt) [Algebra K M] [IsScalarTower F K M] (u : Pl M)
    (h : u.asIdeal.inertiaDeg (𝓞 F) = 1) :
    (u.under (𝓞 K)).under (𝓞 F) = u.under (𝓞 F) ∧ (u.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) = 1 ∧
      u.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  obtain ⟨h1, h2⟩ := (hpt F K).2.2.2 M u
  rw [h] at h2
  exact ⟨h1, Nat.eq_one_of_mul_eq_one_right h2.symm, Nat.eq_one_of_mul_eq_one_left h2.symm⟩

theorem place_over_split_place_degree_one (hpt : St_pt) (hem : St_em1) [IsGalois F M] [Algebra K M] [IsScalarTower F K M]
    (N : ℕ) (S : Finset (Pl M)) (hS : OvN N S) (u : Pl M) (hu : u ∉ S)
    (h : u.asIdeal.inertiaDeg (𝓞 F) = 1) (w : Pl K) (hw : w.under (𝓞 F) = u.under (𝓞 F)) :
    w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1 ∧
      ∃ σ : M ≃ₐ[F] M, ∀ x : 𝓞 K, x ∈ w.asIdeal ↔ σ • (algebraMap (𝓞 K) (𝓞 M) x) ∈ u.asIdeal := by
  obtain ⟨u', rfl⟩ := (hpt K M).1 w
  have h1 := ((hpt F K).2.2.2 M u').1
  rw [hw] at h1
  obtain ⟨he, hf⟩ := hem F M N S hS u hu u' h1.symm
  rw [h] at hf
  refine ⟨?_, (tw hpt u' hf).2.1, ?_⟩
  · have : u'.asIdeal.LiesOver (u'.under (𝓞 K)).asIdeal := ⟨rfl⟩
    have := Ideal.ramificationIdx_tower (R := 𝓞 F) (u'.under (𝓞 K)).asIdeal u'.asIdeal
    rw [he] at this
    exact Nat.eq_one_of_mul_eq_one_right this.symm
  · have : u.asIdeal.LiesOver (u.under (𝓞 F)).asIdeal := ⟨rfl⟩
    have : u'.asIdeal.LiesOver (u.under (𝓞 F)).asIdeal := ⟨by rw [h1]; rfl⟩
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (u.under (𝓞 F)).asIdeal u'.asIdeal u.asIdeal
      (M ≃ₐ[F] M)
    refine ⟨σ, fun x => ?_⟩
    rw [← hσ, Ideal.smul_mem_pointwise_smul_iff]
    rfl

theorem cnt (P : Pl F) (h : ∀ w : Pl K, w.under (𝓞 F) = P →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1)
    [Finite {w : Pl K // w.under (𝓞 F) = P}] :
    Module.finrank F K ≤ Nat.card {w : Pl K // w.under (𝓞 F) = P} := by
  have hb : ∀ q : P.asIdeal.primesOver (𝓞 K), q.1 ≠ ⊥ := fun q hq => by
    have := q.2.2.over
    rw [hq] at this
    exact P.ne_bot (by rw [this]; exact Ideal.under_bot _ _)
  let e : P.asIdeal.primesOver (𝓞 K) → {w : Pl K // w.under (𝓞 F) = P} := fun q =>
    ⟨⟨q.1, q.2.1, hb q⟩, HeightOneSpectrum.ext q.2.2.over.symm⟩
  have he : Function.Injective e := fun a b hab => by
    apply Subtype.ext
    exact congrArg (fun z => z.1.asIdeal) hab
  have h1 := Ideal.sum_ramification_inertia_eq_finrank P.asIdeal (𝓞 K)
  rw [Finset.sum_congr rfl (fun q _ => by
    obtain ⟨a, b⟩ := h (e q).1 (e q).2
    show _ = 1
    have a' : q.1.ramificationIdx (𝓞 F) = 1 := a
    have b' : q.1.inertiaDeg (𝓞 F) = 1 := b
    rw [a', b'])] at h1
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← h1]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_le_card_of_injective e he

end GeneralLinearForms.Proofs₂.FieldTowerEmbeddings
