import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Existence
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.TotallyRealBase
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueDegree
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.ConjugateSelfDual
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.DecompositionGroupRepresentations

set_option autoImplicit false
open scoped NumberField Pointwise
open ArtinGalois.Data
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedCharacterFieldExistence

lemma new_mono {p : ℕ} {T T' : Finset ℕ} {A B : Fld} (h : A ≤ B) {l : ℕ} (hn : New p T T' B l) : New p T T' A l :=
  ⟨hn.1, hn.2.1, hn.2.2.1, fun P hP hl g hg σ x hx => hn.2.2.2 P hP hl g hg σ x (sup_le_sup_right h _ hx)⟩

lemma step_mono {p : ℕ} {T T' : Finset ℕ} {A B F F' : Fld} (h : A ≤ B) (hs : Step p T T' B F F') :
    Step p T T' A F F' := by
  obtain ⟨hc, hsp, l, hl, hr⟩ := hs
  exact ⟨hc, hsp, l, new_mono h hl, hr⟩

lemma totallyReal_kPlus {d1 : I1} (d2 : I2 d1) : TotReal d2.kp := by
  have one : ∀ a : ℚ, 0 ≤ a → TotReal (sqrtF a) := fun a ha c hc x hx =>
    CharactersWithLocalConditions.mem_Gal.1 (ArtinGaloisProofs.LargeFieldExistence.gal_adjoin (S := {ArtinGalois.Data.sq a}) (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ArtinGaloisProofs.InducedConjugateSelfDual.cc_fix_sq hc ha)) x hx
  exact ArtinGaloisProofs.LargeFieldExistence.totReal_sup (one _ (by positivity)) (one _ (by positivity))

lemma add_conj {l : ℕ} {F : Fld} {ψ : AbsGaloisRat → ZMod l} (h : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ψ (a * b) = ψ a + ψ b)
    {τ g : AbsGaloisRat} (hτ : τ ∈ Gal F) (hg : g ∈ Gal F) : ψ (τ⁻¹ * g * τ) = ψ g := by
  have h1 : ψ 1 = 0 := by simpa using h 1 (one_mem _) 1 (one_mem _)
  have hi : ψ τ⁻¹ + ψ τ = 0 := by rw [← h _ (inv_mem hτ) _ hτ, inv_mul_cancel, h1]
  rw [h _ (mul_mem (inv_mem hτ) hg) _ hτ, h _ (inv_mem hτ) _ hg]
  linear_combination hi

lemma dec_conj {τ d : AbsGaloisRat} {P : Ideal Zb} (hd : d ∈ DecompositionGroupAt (τ • P)) : τ⁻¹ * d * τ ∈ DecompositionGroupAt P := by
  show (τ⁻¹ * d * τ) • P = P
  rw [mul_smul, mul_smul, show d • τ • P = τ • P from hd, inv_smul_smul]

lemma residueCard_mem₂ {F : Fld} (hF : FiniteDimensional ℚ F) {p : ℕ} (hp : p.Prime) {P : Ideal Zb} (hP : Over p P) :
    (GaloisComparison.qq F P : Zb) ∈ P := by
  obtain ⟨f, f1, hf⟩ := AutomorphyLiftingStatement.card_pow hF hP.1 hp hP.2
  rw [show GaloisComparison.qq F P = p ^ f from hf, Nat.cast_pow]
  exact P.pow_mem_of_mem hP.2 f f1

lemma exists_unrChar {F : Fld} (hF : FiniteDimensional ℚ F) {p : ℕ} (hp : p.Prime) {P : Ideal Zb} (hP : Over p P)
    {n : ℕ} (n0 : 0 < n) : ∃ χ : AbsGaloisRat → ZMod n, LocChar n F P χ ∧ (∀ g ∈ Ine P ⊓ Gal F, χ g = 0) ∧
      ∃ φ ∈ DecompositionGroupAt P ⊓ Gal F, χ φ = 1 := by
  have := hP.1
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  obtain ⟨ρ, hρ, hA, hI, N', fN, hN⟩ := WeilDeligneTheory.exists_ext (residueCard_mem₂ hF hp hP) (M := Multiplicative (ZMod n)) hφ
    (A := Multiplicative.ofAdd (1 : ZMod n)) (f := fun _ => 1) (fun _ _ _ _ => (one_mul 1).symm)
    (fun _ _ => by simp) n0 (by rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]) ⊥
    (fun _ _ _ => rfl)
  refine ⟨fun g => Multiplicative.toAdd (ρ g), ⟨fun a ha b hb => congrArg Multiplicative.toAdd (hρ a ha b hb), N', fN,
    fun a ha h hh => ?_⟩, fun g hg => congrArg Multiplicative.toAdd (hI g hg), φ, WeilDeligneTheory.frob_loc hφ, congrArg Multiplicative.toAdd hA⟩
  show Multiplicative.toAdd (ρ (a * h)) = Multiplicative.toAdd (ρ a)
  rw [hρ a ha h hh.1, hN h hh.1 hh.2, mul_one]

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

theorem nonempty_residueExtension (h21 : ∀ Fs : Fld, LemmaB2_1 p d5.T d5.T' Fs) (d6 : I6 d5) : Nonempty (I7 d6) := by
  have hp : p.Prime := Fact.out
  have fdM := ArtinGaloisProofs.LargeFieldExistence.dihedralField_finiteDimensional d6
  have := d1.fdL
  have fdk : FiniteDimensional ℚ d2.kp := inferInstance
  have rk := totallyReal_kPlus d2
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := ArtinGaloisProofs.LargeFieldExistence.places_Z d2.kp {p} (by simp [hp])
  have hov : ∀ P ∈ Z, Over p P := fun P hP => by
    obtain ⟨hm, l, hl, hlP⟩ := hZ P hP
    rw [Finset.mem_singleton] at hl
    exact ⟨hm, hl ▸ hlP⟩
  have hT : ∀ P ∈ Z, P.IsMaximal ∧ ∀ l ∈ d5.T, (l : Zb) ∉ P := fun P hP => ⟨(hov P hP).1, fun l hl hlP => by
    have lp : l.Prime := d5.prime l (Finset.mem_union_left _ hl)
    have lne : l ≠ p := fun e => d5.pT (e ▸ hl)
    obtain ⟨a, b, e⟩ := (((Nat.coprime_primes lp hp).2 lne).isCoprime)
    have e' : (a : Zb) * (l : Zb) + (b : Zb) * (p : Zb) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
    exact (hov P hP).1.ne_top ((Ideal.eq_top_iff_one _).2
      (e' ▸ P.add_mem (P.mul_mem_left _ hlP) (P.mul_mem_left _ (hov P hP).2)))⟩
  have key : ∀ P, Over p P → ∃ P0 ∈ Z, ∃ τ ∈ Gal d2.kp, P = τ • P0 := fun P hP => by
    obtain ⟨P0, h0, hs⟩ := hZ2 P hP.1 ⟨p, Finset.mem_singleton_self p, hP.2⟩
    have := hP.1; have := (hov P0 h0).1
    exact ⟨P0, h0, ArtinSoluble.FrobeniusInertiaGalois₂.trans_primes d2.kp P0 P hs⟩
  obtain ⟨s2, ψ2, st2, e2, a2, k2, c2⟩ := (h21 (d1.L ⊔ d2.k' ⊔ d6.Mt) inferInstance d2.kp fdk rk Z hT hZ1).1
    2 Nat.prime_two (fun _ _ => 0)
    (fun P _ => ⟨fun _ _ _ _ => (add_zero 0).symm, ⊥, inferInstance, fun _ _ _ _ => rfl⟩)
  have := st2.1.2.1
  obtain ⟨n0, hn, hn0⟩ := Nat.exists_infinite_primes (p + 1)
  have hex : ∀ P : Ideal Zb, ∃ χ : AbsGaloisRat → ZMod n0, P ∈ Z → LocChar n0 d2.kp P χ ∧
      (∀ g ∈ Ine P ⊓ Gal d2.kp, χ g = 0) ∧ ∃ φ ∈ DecompositionGroupAt P ⊓ Gal d2.kp, χ φ = 1 := fun P => by
    by_cases h : P ∈ Z
    · obtain ⟨χ, hχ⟩ := exists_unrChar fdk hp (hov P h) hn0.pos
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose χ hχ using hex
  obtain ⟨s3, ψ, st3, e3, a3, k3, c3⟩ := (h21 (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ s2) inferInstance d2.kp fdk rk Z hT hZ1).1
    n0 hn0 χ (fun P hP => (hχ P hP).1)
  refine ⟨{ n0 := n0, n0p := hn0, p_lt_n0 := hn, s2 := s2, s3 := s3, st2 := step_mono le_sup_left st2,
            st3 := step_mono le_sup_left st3, deg2 := e2, deg3 := e3, fv := d3.v0, hfv := ⟨d3.o0, rfl⟩,
            split2 := ?_, inert3 := ?_, unr3 := ?_ }⟩
  · intro P hP g hg x hx
    obtain ⟨P0, h0, τ, hτ, rfl⟩ := key P hP
    have hg' : g ∈ Gal d2.kp := hg.2
    have h : ψ2 g = 0 := by
      rw [← add_conj a2 hτ hg.2]
      have hk : τ⁻¹ * g * τ ∈ Gal d2.kp := mul_mem (mul_mem (inv_mem hτ) hg') hτ
      exact c2 P0 h0 _ ⟨dec_conj hg.1, hk⟩
    exact CharactersWithLocalConditions.mem_Gal.1 ((k2 g hg.2).1 h) x hx
  · intro P hP σ hσ
    obtain ⟨P0, h0, τ, hτ, rfl⟩ := key P hP
    obtain ⟨φ, hφ, h1⟩ := (hχ P0 h0).2.2
    have : NeZero n0 := ⟨hn0.ne_zero⟩
    let d : AbsGaloisRat := φ ^ (ψ σ).val
    have hd : d ∈ DecompositionGroupAt P0 ⊓ Gal d2.kp := pow_mem hφ _
    have hψ : ∀ m : ℕ, ψ (φ ^ m) = (m : ZMod n0) := fun m => by
      induction m with
      | zero => simpa using a3 1 (one_mem _) 1 (one_mem _)
      | succ m ih => rw [pow_succ, a3 _ (pow_mem (show φ ∈ Gal d2.kp from hφ.2) _) _ hφ.2, ih, c3 P0 h0 φ hφ, h1, Nat.cast_succ]
    have hd' : d ∈ Gal d2.kp := hd.2
    have hgk : τ * d * τ⁻¹ ∈ Gal d2.kp := mul_mem (mul_mem hτ hd') (inv_mem hτ)
    have hgD : τ * d * τ⁻¹ ∈ DecompositionGroupAt (τ • P0) := by
      show (τ * d * τ⁻¹) • τ • P0 = τ • P0
      rw [← mul_smul, inv_mul_cancel_right, mul_smul, show d • P0 = P0 from hd.1]
    refine ⟨τ * d * τ⁻¹, ⟨hgD, hgk⟩, fun x hx => ?_⟩
    have e : ψ (τ * d * τ⁻¹) = ψ σ := by
      have := add_conj a3 (inv_mem hτ) hd.2
      rw [inv_inv] at this
      rw [this, hψ, ZMod.natCast_zmod_val]
    have hm : (τ * d * τ⁻¹)⁻¹ * σ ∈ Gal d2.kp := mul_mem (inv_mem hgk) hσ
    have h : ψ ((τ * d * τ⁻¹)⁻¹ * σ) = 0 := by
      have := a3 _ hgk _ hm
      rw [mul_inv_cancel_left, e] at this
      exact left_eq_add.1 this
    have := congrArg (τ * d * τ⁻¹) (CharactersWithLocalConditions.mem_Gal.1 ((k3 _ hm).1 h) x hx)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
    exact this.symm
  · intro P hP g hg x hx
    obtain ⟨P0, h0, τ, hτ, rfl⟩ := key P hP
    have hi : τ⁻¹ * g * τ ∈ Ine P0 := AutomorphyLiftingStatement.mem_Ine_smul.1 hg.1
    have hg' : g ∈ Gal d2.kp := hg.2
    have hk : τ⁻¹ * g * τ ∈ Gal d2.kp := mul_mem (mul_mem (inv_mem hτ) hg') hτ
    have h : ψ g = 0 := by
      rw [← add_conj a3 hτ hg.2, c3 P0 h0 _ ⟨CharactersWithLocalConditions.Ine_le_Dec P0 hi, hk⟩]
      exact (hχ P0 h0).2.1 _ ⟨hi, hk⟩
    exact CharactersWithLocalConditions.mem_Gal.1 ((k3 g hg.2).1 h) x hx

end ArtinGaloisProofs.UnramifiedCharacterFieldExistence

theorem ArtinGalois.BNodes13.twoStepTowerExists_holds : ArtinGalois.BNodes13.TwoStepTowerExists := by
  unfold ArtinGalois.BNodes13.TwoStepTowerExists
  intro h21 p _ d1 d2 d3 d4 d5 d6
  exact ArtinGaloisProofs.UnramifiedCharacterFieldExistence.nonempty_residueExtension (fun Fs => h21 p d5.T d5.T' Fs fun l hl => d5.prime l (Finset.mem_union_left _ hl)) d6
