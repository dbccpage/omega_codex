import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.CompletionExtensions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.rks_rho
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam (Base Datum PlaceLiesAbove EOv Lies NatHyperfilter₂)
open LocalCorrespondence (lf)

def HRn {B : Base} (D D' : Datum B) (hF : D.F ≤ D'.F) (ρ : Fin D'.r → Fin D.r) (n : ℕ) : Prop :=
  (∀ i', PlaceLiesAbove (D'.q i' n) (D.q (ρ i') n) ∧ PlaceLiesAbove (D'.qt i' n) (D.qt (ρ i') n)) ∧
    (∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', ρ i' = i ∧ v' = D'.q i' n) ∧
    (∀ i P, Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F) ∧
    (∀ i' (e : LocalCorrespondence.Ext (lf (D.q (ρ i') n)) (lf (D'.q i' n))), EOv hF e → e.f (D.unif (ρ i') n) = D'.unif i' n) ∧
    ∀ i' (y : 𝓞 D.F) (y' : 𝓞 D'.F)
      (t : (𝓞 D.F ⧸ (D.q (ρ i') n).asIdeal)ˣ)
      (t' : (𝓞 D'.F ⧸ (D'.q i' n).asIdeal)ˣ),
      ((y' : D'.F) : Qb) = ((y : D.F) : Qb) →
      (t : 𝓞 D.F ⧸ (D.q (ρ i') n).asIdeal) = Ideal.Quotient.mk _ y →
      (t' : 𝓞 D'.F ⧸ (D'.q i' n).asIdeal) = Ideal.Quotient.mk _ y' → D'.lg i' n t' = D.lg (ρ i') n t

theorem hr_iff_eventually {B : Base} (D D' : Datum B) (hF : D.F ≤ D'.F) (ρ : Fin D'.r → Fin D.r) :
    ArtinGaloisProofs.rk_sk.LimitPrimesCompatible D D' hF ρ ↔ ∀ᶠ n in NatHyperfilter₂, HRn D D' hF ρ n := Iff.rfl

theorem choose_n {B : Base} {D₀ D D' : Datum B} {h : D₀.F ≤ D.F} {h' : D₀.F ≤ D'.F}
    {ρ : Fin D.r → Fin D₀.r} {ρ' : Fin D'.r → Fin D₀.r} {n : ℕ}
    (H1 : HRn D₀ D h ρ n) (H2 : HRn D₀ D' h' ρ' n) :
    ∀ i', ∃ i, ρ i = ρ' i' ∧ PlaceLiesAbove (D'.q i' n) (D.q i n) := by
  intro i'
  obtain ⟨P, hPm, hP', hP0⟩ := (H2.1 i').1
  obtain ⟨v, hv⟩ := exists_place_under_eq_of_le h P hPm _ hP0
  obtain ⟨i, hi, rfl⟩ := H1.2.1 (ρ' i') v ⟨P, hPm, hv, hP0⟩
  exact ⟨i, hi, P, hPm, hP', hv⟩

theorem exists_unit_log_eq_log {B : Base} (D₀ : Datum B) (n : ℕ) {j k : Fin D₀.r} (hjk : j = k) (y₀ : 𝓞 D₀.F)
    (t₀ : (𝓞 D₀.F ⧸ (D₀.q k n).asIdeal)ˣ) (ht₀ : (t₀ : 𝓞 D₀.F ⧸ (D₀.q k n).asIdeal) = Ideal.Quotient.mk _ y₀) :
    ∃ t₁ : (𝓞 D₀.F ⧸ (D₀.q j n).asIdeal)ˣ, (t₁ : 𝓞 D₀.F ⧸ (D₀.q j n).asIdeal) = Ideal.Quotient.mk _ y₀ ∧
      D₀.lg j n t₁ = D₀.lg k n t₀ := by
  subst hjk
  exact ⟨t₀, ht₀, rfl⟩

theorem step {B : Base} {D₀ D D' : Datum B} {h : D₀.F ≤ D.F} {h' : D₀.F ≤ D'.F} (hF : D.F ≤ D'.F)
    {ρ : Fin D.r → Fin D₀.r} {ρ' : Fin D'.r → Fin D₀.r} {c : Fin D'.r → Fin D.r} {n : ℕ}
    (H1 : HRn D₀ D h ρ n) (H2 : HRn D₀ D' h' ρ' n)
    (hc : ∀ i', ρ (c i') = ρ' i' ∧ PlaceLiesAbove (D'.q i' n) (D.q (c i') n)) : HRn D D' hF c n := by
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := H1
  obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := H2
  refine ⟨fun i' => ⟨(hc i').2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hj, P2, -, hP2', hP2⟩ := hc i'
    obtain ⟨P, hPm, hP1, hP0⟩ := (h2a i').2
    obtain ⟨Q, hQm, hQ1, hQ0⟩ := (h1a (c i')).2
    rw [hj] at hQ0
    have := hPm.isPrime
    have := hQm.isPrime
    obtain ⟨g, hg, hgQ⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F (B.E ⊔ D₀.F) P Q (hP0.trans hQ0.symm)
    have hPD : P.under (𝓞 D.F) = (D.q (c i') n).asIdeal := by
      obtain ⟨P3, -, hP3q, hP3⟩ := D'.hqt i' n
      have e1 : P.under (𝓞 D'.F) = (D'.q i' n).asIdeal :=
        (under_mono le_sup_right (hP1.trans hP3q.symm)).trans hP3
      rw [← hP2]
      exact under_mono hF (e1.trans hP2'.symm)
    have hQD : Q.under (𝓞 D.F) = (D.q (c i') n).asIdeal := by
      obtain ⟨P3, -, hP3q, hP3⟩ := D.hqt (c i') n
      exact (under_mono le_sup_right (hQ1.trans hP3q.symm)).trans hP3
    obtain ⟨τ, hτ, hτQ⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F D.F P Q (hPD.trans hQD.symm)
    have hP0' : P.under (𝓞 D₀.F) = (D₀.q (ρ' i') n).asIdeal := by
      obtain ⟨P3, -, hP3q, hP3⟩ := D₀.hqt (ρ' i') n
      exact (under_mono le_sup_right (hP0.trans hP3q.symm)).trans hP3
    have hdec : τ⁻¹ * g ∈ DecompositionGroupAt P ⊓ Gal D₀.F := by
      refine ⟨?_, (Gal D₀.F).mul_mem ((Gal D₀.F).inv_mem (gal_anti h hτ)) (gal_anti le_sup_right hg)⟩
      show (τ⁻¹ * g) • P = P
      rw [mul_smul, ← hgQ, hτQ, inv_smul_smul]
    have hgD : g ∈ Gal D.F := by
      have := mul_mem hτ (h1c (ρ' i') P ⟨hPm, hP0'⟩ hdec)
      simpa using this
    have hgE : g ∈ Gal (B.E ⊔ D.F) := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨(ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.1 hg).1, hgD⟩
    refine ⟨P, hPm, hP1, ?_⟩
    rw [← hQ1, hgQ, under_smul hgE]
  · intro i v' hv'
    obtain ⟨P, hPm, hP', hPD⟩ := hv'
    obtain ⟨Q, -, hQD, hQ0⟩ := (h1a i).1
    have hP0 : P.under (𝓞 D₀.F) = (D₀.q (ρ i) n).asIdeal := (under_mono h (hPD.trans hQD.symm)).trans hQ0
    obtain ⟨i', -, rfl⟩ := h2b (ρ i) v' ⟨P, hPm, hP', hP0⟩
    refine ⟨i', ?_, rfl⟩
    obtain ⟨-, P2, -, hP2', hP2⟩ := hc i'
    have : D.q (c i') n = D.q i n := by
      ext1
      rw [← hP2, ← hPD]
      exact under_mono hF (hP2'.trans hP'.symm)
    exact congrArg Prod.fst (D.hq (a₁ := (c i', n)) (a₂ := (i, n)) this)
  · intro i P hP
    obtain ⟨Q, -, hQD, hQ0⟩ := (h1a i).1
    have hP0 : P.under (𝓞 D₀.F) = (D₀.q (ρ i) n).asIdeal := (under_mono h (hP.2.trans hQD.symm)).trans hQ0
    exact fun g hg => h2c (ρ i) P ⟨hP.1, hP0⟩ ⟨hg.1, gal_anti h hg.2⟩
  · intro i' e he
    obtain ⟨hj, -⟩ := hc i'
    obtain ⟨Q, -, hQD, hQ0⟩ := (h1a (c i')).1
    have H01 := h1d (c i')
    rw [hj] at hQ0 H01
    obtain ⟨e₀, he₀⟩ := ext_exists h _ _ Q hQ0 hQD
    exact unif_comp h hF h' _ _ _ H01 (h2d i') e₀ he₀ e he
  · intro i' y y' t t' hy ht ht'
    obtain ⟨hj, P2, -, hP2', hP2⟩ := hc i'
    obtain ⟨Q, hQm, hQD, hQ0⟩ := (h1a (c i')).1
    have H15 := h1e (c i')
    rw [hj] at hQ0
    have := hQm
    have hspl : DecompositionGroupAt Q ⊓ Gal D₀.F ≤ Gal D.F := h1c (ρ' i') Q ⟨hQm, hQ0⟩
    obtain ⟨y₀, hy₀⟩ := ArtinGaloisProofs.NebentypusDeterminant.res_exists D₀.F D.F Q (by rw [hQ0]; exact (D₀.q _ n).ne_bot) hspl y
    have hyQ : y - ringOfIntegersInclusion h y₀ ∈ (D.q (c i') n).asIdeal := by
      rw [← hQD, mem_under, map_sub, algebraMap_ringOfIntegersInclusion]
      exact hy₀
    have hyn : y ∉ (D.q (c i') n).asIdeal := by
      intro hm
      apply t.ne_zero
      rw [ht, Ideal.Quotient.eq_zero_iff_mem]
      exact hm
    have hy0n : Ideal.Quotient.mk (D₀.q (ρ' i') n).asIdeal y₀ ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      intro hm
      apply hyn
      have : ringOfIntegersInclusion h y₀ ∈ (D.q (c i') n).asIdeal := by
        rw [← hQD, mem_under, algebraMap_ringOfIntegersInclusion, ← mem_under, hQ0]
        exact hm
      simpa using add_mem hyQ this
    have := (D₀.q (ρ' i') n).isMaximal
    let _ := Ideal.Quotient.field (D₀.q (ρ' i') n).asIdeal
    let t₀ : (𝓞 D₀.F ⧸ (D₀.q (ρ' i') n).asIdeal)ˣ := (isUnit_iff_ne_zero.2 hy0n).unit
    obtain ⟨t₁, ht₁, hl₁⟩ := exists_unit_log_eq_log D₀ n hj y₀ t₀ rfl
    have e1 := H15 y₀ (ringOfIntegersInclusion h y₀) t₁ t rfl ht₁ (by rw [ht]; exact Ideal.Quotient.eq.2 hyQ)
    have e2 := h2e i' y₀ (ringOfIntegersInclusion h' y₀) t₀ t' rfl rfl (by
      rw [ht']
      apply Ideal.Quotient.eq.2
      have hyy : algebraMap (𝓞 D'.F) Zb y' = algebraMap (𝓞 D.F) Zb y := RingOfIntegers.ext hy
      rw [← hP2', mem_under, map_sub, algebraMap_ringOfIntegersInclusion, hyy, ← algebraMap_ringOfIntegersInclusion h y₀, ← map_sub, ← mem_under, hP2]
      exact hyQ)
    rw [e2, e1, hl₁]

end ArtinGaloisProofs.rks_rho
