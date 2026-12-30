import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties

set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions IsDedekindDomain

noncomputable section
namespace ArtinGaloisProofs.b1_b21

lemma fd_cyc (p : ℕ) (hp : 0 < p) : FiniteDimensional ℚ (DworkFamily.St.cyc p) := by
  classical
  have hfin : ({z : Qb | z ^ p = 1}).Finite :=
    ((Polynomial.nthRoots p (1 : Qb)).toFinset.finite_toSet).subset fun z hz => by
      simpa [Polynomial.mem_nthRoots hp] using hz
  have : Finite ({z : Qb | z ^ p = 1}) := hfin.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

lemma not_both {P : Ideal Zb} (hP : P ≠ ⊤) {a b : ℕ} (h : Nat.Coprime a b) (ha : (a : Zb) ∈ P)
    (hb : (b : Zb) ∈ P) : False := by
  obtain ⟨u, v, e⟩ := Nat.Coprime.cast (R := Zb) h
  exact hP ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ hb)))

lemma unr_of (N : Fld) [FiniteDimensional ℚ N] :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ q ∣ n → ArtinGalois.Data.UnrIn N q := by
  obtain ⟨N', hN', hle, hnorm⟩ := exists_normal N
  obtain ⟨n, hn, hram⟩ := ram_finite N'
  refine ⟨n, hn, fun q hq hqn P hP hqP g hg σ x hx => ?_⟩
  have hnP : (n : Zb) ∉ P := fun h =>
    not_both hP.ne_top ((Nat.Prime.coprime_iff_not_dvd hq).2 hqn) hqP h
  have hgN : g ∈ Gal N' := hram P hnP hg
  have h1 : σ⁻¹ * g * σ⁻¹⁻¹ ∈ Gal N' := hnorm σ⁻¹ g hgN
  rw [inv_inv] at h1
  have := mem_Gal.1 h1 x (hle hx)
  simp only [AlgEquiv.mul_apply] at this
  have := congrArg σ this
  simpa using this

lemma exists_new (l : ℕ) (hl : l.Prime) (N : Fld) [FiniteDimensional ℚ N] (B : Finset ℕ)
    (Z : Finset (Ideal Zb)) (hZ : ∀ P ∈ Z, P.IsMaximal) :
    ∃ q : ℕ, q.Prime ∧ q ∉ B ∧ l ∣ q - 1 ∧ (∀ P ∈ Z, (q : Zb) ∉ P) ∧ ArtinGalois.Data.UnrIn N q := by
  classical
  obtain ⟨n, hn, hunr⟩ := unr_of N
  let pr : Ideal Zb → ℕ := fun P => if h : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P then Classical.choose h else 0
  let M := n + B.sup id + Z.sup pr
  obtain ⟨q, hq, hMq, hmod⟩ := Nat.exists_prime_gt_modEq_one M hl.ne_zero
  have hBle : ∀ b ∈ B, b ≤ M := fun b hb => by
    have := Finset.le_sup (f := id) hb; simp only [id] at this; omega
  refine ⟨q, hq, fun hb => by have := hBle q hb; omega, ?_, fun P hP hqP => ?_, hunr q hq ?_⟩
  · exact (Nat.modEq_iff_dvd' hq.one_lt.le).1 hmod.symm
  · have hmax := hZ P hP
    have hex : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := exists_prime_under P
    have hspec := Classical.choose_spec hex
    have heq := prime_unique hmax.ne_top hq hspec.1 hqP hspec.2
    have hle : pr P ≤ M := by
      have := Finset.le_sup (f := pr) hP; omega
    have : pr P = Classical.choose hex := dif_pos hex
    omega
  · intro hd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    omega

lemma psi_conj {F0 : Fld} {l : ℕ} {ψ : G → ZMod l}
    (hadd : ∀ a ∈ Gal F0, ∀ b ∈ Gal F0, ψ (a * b) = ψ a + ψ b) {τ g : G} (hτ : τ ∈ Gal F0)
    (hg : g ∈ Gal F0) : ψ (τ⁻¹ * g * τ) = ψ g := by
  have h1 : ψ 1 = 0 := by
    have := hadd 1 (Gal F0).one_mem 1 (Gal F0).one_mem
    simp only [mul_one] at this
    exact (add_eq_left.1 this.symm)
  have hi : ψ τ⁻¹ = -ψ τ := by
    have := hadd τ hτ τ⁻¹ ((Gal F0).inv_mem hτ)
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  rw [hadd _ ((Gal F0).mul_mem ((Gal F0).inv_mem hτ) hg) _ hτ, hadd _ ((Gal F0).inv_mem hτ) _ hg, hi]
  ring

lemma exists_reps (F0 : Fld) [FiniteDimensional ℚ F0] (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
    ∃ R : Finset (Ideal Zb), (∀ P ∈ R, P.IsMaximal ∧ ∃ l ∈ T, (l : Zb) ∈ P) ∧
      (∀ P ∈ R, ∀ P' ∈ R, ArtinGalois.Data.LieOverSamePlace F0 P P' → P = P') ∧
      ∀ P : Ideal Zb, P.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ P) → ∃ P' ∈ R, ArtinGalois.Data.LieOverSamePlace F0 P P' := by
  classical
  have := nf F0
  obtain ⟨S, hS⟩ := exists_places F0 T hT
  have hex : ∀ v : HeightOneSpectrum (𝓞 F0), ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 F0) = v.asIdeal :=
    fun v => by
      have := v.isMaximal
      obtain ⟨P, hP, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) v.asIdeal
      exact ⟨P, hP, h.over.symm⟩
  choose rep hrep using hex
  refine ⟨S.image rep, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨l, hl, hlv⟩ := (hS v).1 hv
    refine ⟨(hrep v).1, l, hl, ?_⟩
    rw [← nat_mem_under F0, (hrep v).2]; exact hlv
  · intro P hP P' hP' hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hP'
    have : v = v' := HeightOneSpectrum.ext (by rw [← (hrep v).2, ← (hrep v').2]; exact hs)
    rw [this]
  · intro P hP hl
    obtain ⟨l, hlT, hlP⟩ := hl
    let v := placeUnderMaximalIdeal₃ F0 P
    have hv : v ∈ S := (hS v).2 ⟨l, hlT, (nat_mem_under F0 P l).2 hlP⟩
    exact ⟨rep v, Finset.mem_image_of_mem _ hv, by
      show P.under (𝓞 F0) = (rep v).under (𝓞 F0); rw [(hrep v).2]; rfl⟩

lemma exists_inf (F0 : Fld) [FiniteDimensional ℚ F0] :
    ∃ I : Finset (Qb →+* ℂ), (∀ φ ∈ I, ∀ φ' ∈ I, (∀ x ∈ F0, φ x = φ' x) → φ = φ') ∧
      ∀ φ : Qb →+* ℂ, ∃ φ0 ∈ I, ∀ x ∈ F0, φ x = φ0 x := by
  classical
  have := nf F0
  choose e he using exists_ext F0
  refine ⟨Finset.univ.image e, ?_, fun φ => ⟨e (φ.comp (algebraMap F0 Qb)), Finset.mem_image_of_mem _
    (Finset.mem_univ _), fun x hx => by rw [he _ ⟨x, hx⟩]; rfl⟩⟩
  intro φ hφ φ' hφ' h
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hφ
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hφ'
  have : a = b := RingHom.ext fun x => by rw [← he a x, ← he b x]; exact h x x.2
  rw [this]

end ArtinGaloisProofs.b1_b21
