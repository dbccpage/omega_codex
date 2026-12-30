import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.CharacterGlobalLocal
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.DihedralCharacterConstruction


lemma apply_sq_eq_or_eq_neg (g : AbsGaloisRat) (a : ℚ) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = - ArtinGalois.Data.sq a := by
  have : (g (ArtinGalois.Data.sq a)) ^ 2 = (ArtinGalois.Data.sq a) ^ 2 := by rw [← map_pow, sq_sq]; simp
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

lemma fix_conj_sqrt {a : ℚ} {g h : AbsGaloisRat} (hh : h ∈ Gal (sqrtF a)) :
    g * h * g⁻¹ ∈ Gal (sqrtF a) := by
  rw [mem_Gal_sqrtF] at hh ⊢
  have e : g⁻¹ (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g⁻¹ (ArtinGalois.Data.sq a) = - ArtinGalois.Data.sq a := apply_sq_eq_or_eq_neg g⁻¹ a
  have : h (g⁻¹ (ArtinGalois.Data.sq a)) = g⁻¹ (ArtinGalois.Data.sq a) := by
    rcases e with e | e <;> rw [e]
    · exact hh
    · rw [map_neg, hh]
  show g (h (g⁻¹ (ArtinGalois.Data.sq a))) = ArtinGalois.Data.sq a
  rw [this]; exact g.apply_symm_apply _

section
variable {d1 : I1} (d2 : I2 d1)

lemma k_normal {g h : AbsGaloisRat} (hh : h ∈ Gal d2.k) : g * h * g⁻¹ ∈ Gal d2.k := by
  unfold I2.k I2.E at hh ⊢
  rw [Gal_sup, Gal_sup, Subgroup.mem_inf, Subgroup.mem_inf] at hh ⊢
  exact ⟨⟨fix_conj_sqrt hh.1.1, fix_conj_sqrt hh.1.2⟩, fix_conj_sqrt hh.2⟩

lemma k'_normal {g h : AbsGaloisRat} (hh : h ∈ Gal d2.k') : g * h * g⁻¹ ∈ Gal d2.k' := by
  unfold I2.k' at hh ⊢
  rw [Gal_sup, Subgroup.mem_inf] at hh ⊢
  exact ⟨k_normal d2 hh.1, fix_conj_sqrt hh.2⟩

lemma sqrtF_le_k : sqrtF ((d2.l1 : ℚ) * d2.l2) ≤ d2.k := by
  unfold I2.k; exact le_sup_right

lemma kPlus_le_k_cocycle : d2.kp ≤ d2.k := by
  unfold I2.kp
  refine sup_le ?_ (sqrtF_le_k d2)
  refine IntermediateField.adjoin_simple_le_iff.2 ?_
  refine CharactersWithLocalConditions.mem_of_fixed fun g hg => ?_
  have hg' : g ∈ Gal d2.k := hg
  unfold I2.k I2.E at hg'
  rw [Gal_sup, Gal_sup, Subgroup.mem_inf, Subgroup.mem_inf, mem_Gal_sqrtF, mem_Gal_sqrtF] at hg'
  have e : (ArtinGalois.Data.sq ((d2.q1 : ℚ) * d2.q2)) ^ 2 = (ArtinGalois.Data.sq (-(d2.q1 : ℚ)) * ArtinGalois.Data.sq (-(d2.q2 : ℚ))) ^ 2 := by
    rw [mul_pow, sq_sq, sq_sq, sq_sq]; push_cast; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h <;> rw [h]
  · rw [map_mul, hg'.1.1, hg'.1.2]
  · rw [map_neg, map_mul, hg'.1.1, hg'.1.2]

lemma k_le_k' : d2.k ≤ d2.k' := by unfold I2.k'; exact le_sup_left

lemma le_k' : sqrtF (d2.l1 : ℚ) ≤ d2.k' := by unfold I2.k'; exact le_sup_right

lemma sq_ne_zero {a : ℚ} (ha : a ≠ 0) : ArtinGalois.Data.sq a ≠ 0 := by
  intro h
  have := sq_sq a
  rw [h] at this
  simp at this
  exact ha (by exact_mod_cast this.symm)

lemma cc_not_k {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∉ Gal d2.k := by
  intro h
  have h' : c ∈ Gal d2.k := h
  unfold I2.k I2.E at h'
  rw [Gal_sup, Gal_sup, Subgroup.mem_inf, Subgroup.mem_inf, mem_Gal_sqrtF] at h'
  obtain ⟨a, -, -, -⟩ := pos_q d2
  have e := (cc_sq hc).2 (show (-(d2.q1 : ℚ)) < 0 by linarith)
  rw [h'.1.1] at e
  have hne := sq_ne_zero (show (-(d2.q1 : ℚ)) ≠ 0 by linarith)
  exact hne (by linear_combination e / 2)

lemma exists_cc : ∃ c : AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c := by
  let j : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ := j.toRingHom.toAlgebra
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  exact ⟨c.restrictNormal Qb, j.toRingHom, fun z => AlgEquiv.restrictNormal_commutes c Qb z⟩
end

lemma Gal_anti' {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun _ hg =>
  mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

section dih
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {cy : AbsGaloisRat → ZMod p} {B : Finset (Ideal Zb)} {M₀ : Fld}
  (hD : ArtinGalois.AutomorphyLiftingGlobalData.IsDihedralCocycle d2 p cy B) (hM : ∀ g, g ∈ Gal M₀ ↔ g ∈ Gal d2.kp ∧ cy g = 0)
include hD hM

lemma fd_M0 : FiniteDimensional ℚ M₀ := by
  obtain ⟨F1, hF1, h⟩ := hD.cont
  have le : M₀ ≤ d2.kp ⊔ F1 := fun x hx => CharactersWithLocalConditions.mem_of_fixed fun g hg => by
    have hg' : g ∈ Gal (d2.kp ⊔ F1) := hg
    rw [Gal_sup] at hg'
    have h0 : cy g = 0 := by
      have := h 1 (one_mem _) g ⟨hg'.1, hg'.2⟩
      rwa [one_mul, twistedCocycle_one₂ d2 hD.cocycle₃] at this
    exact mem_Gal.1 ((hM g).2 ⟨hg'.1, h0⟩) x hx
  have : FiniteDimensional ℚ (d2.kp ⊔ F1 : Fld) := inferInstance
  exact Submodule.finiteDimensional_of_le (show Subalgebra.toSubmodule M₀.toSubalgebra ≤
    Subalgebra.toSubmodule (d2.kp ⊔ F1 : Fld).toSubalgebra from le)

lemma cc_M0 (hp : p ≠ 2) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal M₀ :=
  (hM c).2 ⟨complexConj_mem_gal_kp d2 hc, twistedCocycle_complexConj d2 hp hD.cocycle₃ hc⟩

lemma complexConj_mul_complexConj_mem_gal (hp : p ≠ 2) {c c' : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hc' : RegularReciprocity.St.IsComplexConjugationElement c') :
    c' * c ∈ Gal (d2.k ⊔ M₀) := by
  rw [Gal_sup]; exact ⟨cc_mul_k d2 hc hc', mul_mem (cc_M0 hD hM hp hc') (cc_M0 hD hM hp hc)⟩

lemma conj_K (hp : p ≠ 2) {c g : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hg : g ∈ Gal (d2.k ⊔ M₀)) :
    c * g * c ∈ Gal (d2.k ⊔ M₀) := by
  rw [Gal_sup] at hg ⊢
  exact ⟨cc_conj_k d2 hc hg.1, mul_mem (mul_mem (cc_M0 hD hM hp hc) hg.2) (cc_M0 hD hM hp hc)⟩

omit hM [Fact p.Prime] in
lemma notSame_p {P P₀ : Ideal Zb} (hP : (p : Zb) ∈ P) (h0 : P₀ ∈ B) : ¬ LieOverSamePlace d2.kp P P₀ := by
  intro e
  have h1 : (p : 𝓞 d2.kp) ∈ P.under (𝓞 d2.kp) := (CharactersWithLocalConditions.nat_mem_under _ P p).2 hP
  unfold LieOverSamePlace at e
  rw [e] at h1
  exact (hD.ram P₀ h0).2.1 ((CharactersWithLocalConditions.nat_mem_under _ P₀ p).1 h1)

lemma inertia_le_gal_sup (d3 : I3 p d1 d2) {P : Ideal Zb} (hP : Over p P) : Ine P ≤ Gal (d2.k ⊔ M₀) := by
  intro g hg
  have hk : g ∈ Gal d2.k := mem_Gal.2 fun x hx => by
    have := d3.unr P hP.1 hP.2 g hg 1 x
      (show x ∈ d1.L ⊔ d2.k' from le_sup_right (a := d1.L) (k_le_k' d2 hx))
    simpa using this
  rw [Gal_sup]
  refine ⟨hk, (hM g).2 ⟨Gal_anti' (kPlus_le_k_cocycle d2) hk, hD.unr P hP.1 (fun P₀ h => notSame_p hD hP.2 h) g ⟨hg, Gal_anti' (kPlus_le_k_cocycle d2) hk⟩⟩⟩

omit hM [Fact p.Prime] in
lemma primes_maximal_and_decomposition_le_gal : ∀ P₀ ∈ B, P₀.IsMaximal ∧ (p : Zb) ∉ P₀ ∧ DecompositionGroupAt P₀ ⊓ Gal d2.kp ≤ Gal d2.k ⊓ Gal (cyc p) := by
  intro P₀ h
  obtain ⟨m, hp, hle, -⟩ := hD.ram P₀ h
  refine ⟨m, hp, fun g hg => ?_⟩
  have := hle hg
  rw [Gal_sup] at this
  exact ⟨Gal_anti' (k_le_k' d2) this.1, this.2⟩
end dih

lemma omega_k' {d1 : I1} {d2 : I2 d1} {g : AbsGaloisRat} (hg : g ∈ Gal d2.k') : d2.ω g = 1 := by
  have : g ∈ Gal (sqrtF (d2.l1 : ℚ)) := Gal_anti' (le_k' d2) hg
  rw [mem_Gal_sqrtF] at this
  unfold I2.ω quad; rw [if_pos this]

lemma omega_eq_one_or_neg_one₂ {d1 : I1} {d2 : I2 d1} (g : AbsGaloisRat) : d2.ω g = 1 ∨ d2.ω g = -1 := by
  unfold I2.ω quad; split_ifs <;> simp


section loc
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {cy : AbsGaloisRat → ZMod p} {B : Finset (Ideal Zb)} {M₀ : Fld}
  (hD : ArtinGalois.AutomorphyLiftingGlobalData.IsDihedralCocycle d2 p cy B) (hM : ∀ g, g ∈ Gal M₀ ↔ g ∈ Gal d2.kp ∧ cy g = 0)
include hD hM

lemma local_data {P P₀ : Ideal Zb} (hPm : P.IsMaximal) (h0 : P₀ ∈ B) (hs : LieOverSamePlace d2.kp P P₀) :
    (p : Zb) ∉ P ∧ ∃ f : (DecompositionGroupAt P ⊓ Gal d2.k : Subgroup AbsGaloisRat) →* Multiplicative (ZMod p),
      (∀ g, f g = 1 ↔ (g : AbsGaloisRat) ∈ Gal (d2.k ⊔ M₀)) ∧
      ∃ g : (DecompositionGroupAt P ⊓ Gal d2.k : Subgroup AbsGaloisRat), (g : AbsGaloisRat) ∈ Ine P ∧ f g ≠ 1 := by
  obtain ⟨hm0, hp0, hle, g₀, hg₀, hc₀⟩ := hD.ram P₀ h0
  have hpP : (p : Zb) ∉ P := fun h => by
    have h1 : (p : 𝓞 d2.kp) ∈ P.under (𝓞 d2.kp) := (CharactersWithLocalConditions.nat_mem_under _ P p).2 h
    unfold LieOverSamePlace at hs
    rw [hs] at h1
    exact hp0 ((CharactersWithLocalConditions.nat_mem_under _ P₀ p).1 h1)
  have := hm0.isPrime
  have := hPm.isPrime
  obtain ⟨τ, hτ, e⟩ := CharactersWithLocalConditions.trans_primes d2.kp P₀ P hs.symm
  have hτ' : τ ∈ Gal d2.kp := hτ
  have kpk : Gal d2.k ≤ Gal d2.kp := Gal_anti' (kPlus_le_k_cocycle d2)
  have dk' : ∀ g ∈ DecompositionGroupAt P, g ∈ Gal d2.kp → g ∈ Gal d2.k' := fun g hg hgk => by
    have h1 : τ⁻¹ * g * τ ∈ DecompositionGroupAt P₀ := by
      show (τ⁻¹ * g * τ) • P₀ = P₀
      have hg' : g • P = P := hg
      rw [mul_smul, mul_smul, ← e, hg', e, inv_smul_smul]
    have h2 : τ⁻¹ * g * τ ∈ Gal d2.kp := mul_mem (mul_mem (inv_mem hτ') hgk) hτ'
    have h3 := hle ⟨h1, h2⟩
    rw [Gal_sup] at h3
    have := k'_normal d2 (g := τ) h3.1
    simpa [mul_assoc] using this
  have om : ∀ g : (DecompositionGroupAt P ⊓ Gal d2.k : Subgroup AbsGaloisRat), d2.ω g = 1 := fun g =>
    omega_k' (d2 := d2) (dk' g g.2.1 (kpk g.2.2))
  let f : (DecompositionGroupAt P ⊓ Gal d2.k : Subgroup AbsGaloisRat) →* Multiplicative (ZMod p) :=
    { toFun := fun g => Multiplicative.ofAdd (cy g)
      map_one' := by simp [twistedCocycle_one₂ d2 hD.cocycle₃]
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (cy (a * b)) = Multiplicative.ofAdd (cy a) * Multiplicative.ofAdd (cy b)
        rw [hD.cocycle₃ a (kpk a.2.2) b (kpk b.2.2), om a]
        simp [ofAdd_add] }
  refine ⟨hpP, f, fun g => ?_, ?_⟩
  · show Multiplicative.ofAdd (cy g) = 1 ↔ _
    rw [ofAdd_eq_one, Gal_sup, Subgroup.mem_inf, hM]
    exact ⟨fun h => ⟨g.2.2, kpk g.2.2, h⟩, fun h => h.2.2⟩
  · have g₀k' : g₀ ∈ Gal d2.k' := by
      have := hle ⟨Ideal.inertia_le_stabilizer _ hg₀.1, hg₀.2⟩
      rw [Gal_sup] at this; exact this.1
    have g₀k : g₀ ∈ Gal d2.k := Gal_anti' (k_le_k' d2) g₀k'
    have hI : τ * g₀ * τ⁻¹ ∈ Ine P := by
      intro x
      show _ ∈ P
      rw [e, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul, mul_smul, inv_smul_smul]
      exact hg₀.1 _
    refine ⟨⟨τ * g₀ * τ⁻¹, Ideal.inertia_le_stabilizer _ hI, k_normal d2 g₀k⟩, hI, ?_⟩
    show Multiplicative.ofAdd (cy (τ * g₀ * τ⁻¹)) ≠ 1
    rw [Ne, ofAdd_eq_one]
    have c1 := hD.cocycle₃ τ hτ' (g₀ * τ⁻¹) (mul_mem hg₀.2 (inv_mem hτ'))
    have c2 := hD.cocycle₃ g₀ hg₀.2 τ⁻¹ (inv_mem hτ')
    have c3 := hD.cocycle₃ τ hτ' τ⁻¹ (inv_mem hτ')
    rw [mul_inv_cancel, twistedCocycle_one₂ d2 hD.cocycle₃] at c3
    rw [omega_k' (d2 := d2) g₀k', Int.cast_one, one_mul] at c2
    have key : cy (τ * g₀ * τ⁻¹) = (d2.ω τ : ZMod p) * cy g₀ := by
      rw [mul_assoc, c1, c2]; linear_combination -c3
    rw [key]
    rcases omega_eq_one_or_neg_one₂ (d2 := d2) τ with h | h <;> rw [h] <;> simpa using hc₀
end loc

theorem dihedralCharacter_of_globMinus_locNonInv (hG : ArtinGalois.AutomorphyLiftingGlobalData.GlobMinus) (hL : ArtinGalois.AutomorphyLiftingGlobalData.LocNonInv) : ArtinGalois.AutomorphyLiftingGlobalData.AnticyclotomicCharacterExists := by
  intro p _ d1 d2 d3 cy B M₀ hD hM
  have hp2 : p ≠ 2 := by have := d3.ge7; omega
  have := fd_M0 hD hM
  obtain ⟨c₀, hc₀⟩ := exists_cc
  obtain ⟨χ, hR, hpow, hcc, hun, hloc⟩ := hG p hp2 d2.kp d2.k (d2.k ⊔ M₀) (kPlus_le_k_cocycle d2) le_sup_left
    (fun g _ h hh => k_normal d2 hh) c₀ hc₀ (complexConj_mem_gal_kp d2 hc₀) (cc_not_k d2 hc₀)
    (fun c' hc' => complexConj_mul_complexConj_mem_gal hD hM hp2 hc₀ hc') (fun g hg => conj_K hD hM hp2 hc₀ hg)
    (fun P hP => inertia_le_gal_sup hD hM d3 hP) B (primes_maximal_and_decomposition_le_gal hD)
  refine ⟨χ, hR, hpow, hcc, fun P hP => ⟨hun P hP, ?_⟩⟩
  rintro ⟨P₀, h0, hs⟩
  obtain ⟨hpP, f, hf, hram⟩ := local_data hD hM hP h0 hs
  have : NumberField (d2.k ⊔ M₀ : Fld) := CharactersWithLocalConditions.nf _
  have := hP
  let x : WeilDeligneTheory.Pt := ⟨d2.k ⊔ M₀, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ (d2.k ⊔ M₀) P, P, hP, rfl⟩
  obtain ⟨w, hw⟩ := hloc P₀ h0 x rfl hs
  exact hL p d2.k x χ le_sup_left hR hpP f hf hram ⟨w, hw⟩

end ArtinGaloisProofs.DihedralCharacterConstruction
