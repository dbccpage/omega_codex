import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.BrauerInduction
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinFiniteLevels
set_option linter.unusedSectionVars false
open DworkFamily.St (Qb AbsGaloisRat Fld Gal Zb)
open ArtinGalois.Aut ArtinGalois.Par

variable {F L : Fld} [FiniteDimensional ℚ L] [NumberField F] {n : ℕ}

theorem nf_of_le {E : Fld} (h : E ≤ L) : NumberField E := by
  haveI : FiniteDimensional ℚ E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
  exact NumberField.mk

def chi (ρ : AbsGaloisRat → GL (Fin n) ℂ) (g : AbsGaloisRat) : ℂ := (ρ g).val.trace

def finiteQuotientHom (hG : CharactersWithLocalConditions.GalOver F L) (ρ : AbsGaloisRat → GL (Fin n) ℂ) (hρ : ArtinRep F ρ) (h1 : ∀ g ∈ Gal L, ρ g = 1) :
    haveI := lev_normal hG
    (Gal F ⧸ lev F L) →* GL (Fin n) ℂ :=
  haveI := lev_normal hG
  QuotientGroup.lift (lev F L) (hom ρ hρ) fun x hx => h1 x hx

theorem finiteQuotientHom_mk (hG : CharactersWithLocalConditions.GalOver F L) (ρ : AbsGaloisRat → GL (Fin n) ℂ) (hρ : ArtinRep F ρ) (h1 : ∀ g ∈ Gal L, ρ g = 1) (x : Gal F) :
    finiteQuotientHom hG ρ hρ h1 x = ρ x := rfl

theorem chi_cls (ρ : AbsGaloisRat → GL (Fin n) ℂ) (hρ : ArtinRep F ρ) (hG : CharactersWithLocalConditions.GalOver F L) (h1 : ∀ g ∈ Gal L, ρ g = 1) :
    Cls F L (chi ρ) := by
  refine ⟨fun a ha l hl => ?_, fun a ha b hb => ?_⟩
  · rw [chi, hρ.1 a ha l (IntermediateField.fixingSubgroup_antitone hG.1 hl), h1 l hl, mul_one]; rfl
  · rw [chi, chi, hρ.1 _ (mul_mem hb ha) _ (inv_mem hb), hρ.1 _ hb _ ha, rho_inv ρ hρ hb, Units.val_mul, Units.val_mul,
      Matrix.trace_units_conj]

theorem cls_mul {f g : AbsGaloisRat → ℂ} (hf : Cls F L f) (hg : Cls F L g) : Cls F L (fun x => f x * g x) :=
  ⟨fun a ha l hl => by simp only [hf.1 a ha l hl, hg.1 a ha l hl], fun a ha b hb => by simp only [hf.2 a ha b hb, hg.2 a ha b hb]⟩

theorem cls_star {f : AbsGaloisRat → ℂ} (hf : Cls F L f) : Cls F L (fun x => star (f x)) :=
  ⟨fun a ha l hl => by simp only [hf.1 a ha l hl], fun a ha b hb => by simp only [hf.2 a ha b hb]⟩

theorem avg_congr {f g : AbsGaloisRat → ℂ} (h : ∀ x ∈ Gal F, f x = g x) : avg F L f = avg F L g := by
  unfold avg
  rw [finsum_congr fun x : Gal F ⧸ lev F L => h _ x.out.2]

theorem avg_lin {r : ℕ} (k : Fin r → ℂ) (f : Fin r → AbsGaloisRat → ℂ) :
    avg F L (fun g => ∑ i, k i * f i g) = ∑ i, k i * avg F L (f i) := by
  haveI := lev_fin F L
  haveI := Fintype.ofFinite (Gal F ⧸ lev F L)
  simp only [avg, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mul_div_assoc]

theorem chi_pow {ρ : AbsGaloisRat → GL (Fin 1) ℂ} (hρ : ArtinRep F ρ) {a b : AbsGaloisRat} (ha : a ∈ Gal F) (hb : b ∈ Gal F) :
    chi ρ (a * b) = chi ρ a * chi ρ b := by
  simp [chi, hρ.1 a ha b hb, Matrix.trace_fin_one, Matrix.mul_apply]

theorem chi_unit (hG : CharactersWithLocalConditions.GalOver F L) {ρ : AbsGaloisRat → GL (Fin 1) ℂ} (hρ : ArtinRep F ρ) (h1 : ∀ g ∈ Gal L, ρ g = 1)
    {a : AbsGaloisRat} (ha : a ∈ Gal F) : star (chi ρ a) = chi ρ a⁻¹ ∧ chi ρ a ≠ 0 := by
  haveI := lev_normal hG
  haveI := lev_fin F L
  have one : chi ρ 1 = 1 := by simp [chi, rho_one ρ hρ]
  have m := chi_pow hρ ha (inv_mem ha)
  rw [mul_inv_cancel, one] at m
  obtain ⟨N, hN, hpow⟩ := (isOfFinOrder_of_finite ((⟨a, ha⟩ : Gal F) : Gal F ⧸ lev F L)).exists_pow_eq_one
  have hc : chi ρ a ^ N = 1 := by
    have := congrArg (fun x => (finiteQuotientHom hG ρ hρ h1 x).val.det) hpow
    simp only [map_pow, map_one, finiteQuotientHom_mk, Units.val_pow_eq_pow_val, Matrix.det_pow, Units.val_one, Matrix.det_one] at this
    simpa [chi, Matrix.det_unique, Matrix.trace_fin_one] using this
  have hne : chi ρ a ≠ 0 := left_ne_zero_of_mul (m ▸ one_ne_zero)
  refine ⟨?_, hne⟩
  apply mul_left_cancel₀ hne
  rw [← m, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hc hN.ne']
  simp

theorem orth_one (hG : CharactersWithLocalConditions.GalOver F L) {η η' : AbsGaloisRat → GL (Fin 1) ℂ} (h : ArtinRep F η) (h' : ArtinRep F η')
    (h1 : ∀ g ∈ Gal L, η g = 1) (h1' : ∀ g ∈ Gal L, η' g = 1) :
    avg F L (fun g => chi η g * star (chi η' g)) = if ∀ g ∈ Gal F, chi η g = chi η' g then 1 else 0 := by
  haveI := lev_normal hG
  haveI := lev_fin F L
  haveI := Fintype.ofFinite (Gal F ⧸ lev F L)
  have hΓ : (Nat.card (Gal F ⧸ lev F L) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hm : ∀ g ∈ Gal F, chi η' g * star (chi η' g) = 1 := fun g hg => by
    rw [(chi_unit hG h' h1' hg).1, ← chi_pow h' hg (inv_mem hg), mul_inv_cancel]
    simp [chi, rho_one η' h']
  split_ifs with he
  · rw [avg_congr (g := fun _ => 1) fun g hg => by rw [he g hg, hm g hg]]
    simp [avg, finsum_eq_sum_of_fintype, ← Nat.card_eq_fintype_card, div_self hΓ]
  · push_neg at he
    obtain ⟨a, ha, hne⟩ := he
    let ψ : Gal F ⧸ lev F L → ℂ := fun x => chi η (x.out : AbsGaloisRat) * star (chi η' (x.out : AbsGaloisRat))
    have hψ : ∀ g : Gal F, ψ g = chi η g * star (chi η' g) := fun g => by
      obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (lev F L) g
      simp only [ψ, hl, Subgroup.coe_mul]
      rw [(chi_cls η h hG h1).1 _ g.2 _ (show ((l : Gal F) : AbsGaloisRat) ∈ Gal L from l.2),
        (chi_cls η' h' hG h1').1 _ g.2 _ (show ((l : Gal F) : AbsGaloisRat) ∈ Gal L from l.2)]
    have hsum : ∑ x, ψ x = (chi η a * star (chi η' a)) * ∑ x, ψ x := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft ((⟨a, ha⟩ : Gal F) : Gal F ⧸ lev F L)) _ ψ fun x => rfl).symm.trans ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
      show ψ (((⟨a, ha⟩ : Gal F) : Gal F ⧸ lev F L) * (b : Gal F ⧸ lev F L)) = _
      rw [← QuotientGroup.mk_mul, hψ, hψ, Subgroup.coe_mul, chi_pow h ha b.2, chi_pow h' ha b.2, star_mul]
      ring
    have h0 : chi η a * star (chi η' a) ≠ 1 := fun e => hne (by
      have := congrArg (fun z => z * chi η' a) e
      simp only [one_mul, mul_assoc] at this
      rwa [mul_comm (star _), hm a ha, mul_one] at this)
    have h2 : ∑ x, ψ x = 0 := by
      by_contra hs
      exact h0 (mul_right_cancel₀ hs ((one_mul _).trans hsum).symm)
    show (∑ᶠ x, ψ x) / _ = 0
    rw [finsum_eq_sum_of_fintype, h2, zero_div]

theorem brauer (hB : ArtinGalois.LocalGlobalCompatibilityInputs.Brauer) (hG : CharactersWithLocalConditions.GalOver F L) (ρ : AbsGaloisRat → GL (Fin n) ℂ) (hρ : ArtinRep F ρ)
    (h1 : ∀ g ∈ Gal L, ρ g = 1) :
    ∃ (r : ℕ) (k : Fin r → ℤ) (E : Fin r → Fld) (η : Fin r → AbsGaloisRat → GL (Fin 1) ℂ) (s : Fin r → Finset AbsGaloisRat),
      (∀ i, F ≤ E i ∧ E i ≤ L ∧ ArtinRep (E i) (η i) ∧ (∀ g ∈ Gal L, η i g = 1) ∧
        (∀ t ∈ s i, t ∈ Gal F) ∧ ∀ g ∈ Gal F, ∃! t, t ∈ s i ∧ t⁻¹ * g ∈ Gal (E i)) ∧
      (∀ g ∈ Gal F, chi ρ g = ∑ i, (k i : ℂ) * inducedTrace₂ (E i) (η i) (s i) g) ∧
      ∀ f, Cls F L f → avg F L (fun g => chi ρ g * f g) = ∑ i, (k i : ℂ) * avg (E i) L (fun g => chi (η i) g * f g) := by
  haveI := lev_normal hG
  haveI := lev_fin F L
  obtain ⟨r, k, H, ξ, -, hf⟩ := hB (Gal F ⧸ lev F L) n (finiteQuotientHom hG ρ hρ h1)
  choose E η s h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ using fun i => field_of hG (H i) (ξ i)
  have he : ∀ g ∈ Gal F, chi ρ g = ∑ i, (k i : ℂ) * inducedTrace₂ (E i) (η i) (s i) g := fun g hg => by
    have := hf ((⟨g, hg⟩ : Gal F) : Gal F ⧸ lev F L)
    rw [finiteQuotientHom_mk] at this
    rw [chi, ← this]
    exact Finset.sum_congr rfl fun i _ => by rw [h₇ i ⟨g, hg⟩]
  refine ⟨r, k, E, η, s, fun i => ⟨h₁ i, h₂ i, h₃ i, h₄ i, h₅ i, h₆ i⟩, he, fun f hfc => ?_⟩
  rw [avg_congr (g := fun g => ∑ i, (k i : ℂ) * (inducedTrace₂ (E i) (η i) (s i) g * f g)) fun g hg => by
    rw [he g hg, Finset.sum_mul]; simp only [mul_assoc], avg_lin]
  exact Finset.sum_congr rfl fun i _ => by rw [h₈ i f hfc]; rfl

theorem chi_star (hB : ArtinGalois.LocalGlobalCompatibilityInputs.Brauer) (hG : CharactersWithLocalConditions.GalOver F L) {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ)
    (h1 : ∀ g ∈ Gal L, ρ g = 1) {g : AbsGaloisRat} (hg : g ∈ Gal F) : star (chi ρ g) = chi ρ g⁻¹ := by
  obtain ⟨r, k, E, η, s, h, he, -⟩ := brauer hB hG ρ hρ h1
  rw [he g hg, he _ (inv_mem hg), star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul', star_intCast, inducedTrace₂, inducedTrace₂, star_sum]
  refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
  have e : t⁻¹ * g⁻¹ * t = (t⁻¹ * g * t)⁻¹ := by group
  simp only [e, inv_mem_iff]
  split_ifs with ht
  · haveI := nf_of_le (h i).2.1
    exact (chi_unit (galOver_mono (h i).1 (h i).2.1 hG) (h i).2.2.1 (h i).2.2.2.1 ht).1
  · simp

theorem norm_one (hB : ArtinGalois.LocalGlobalCompatibilityInputs.Brauer) (hG : CharactersWithLocalConditions.GalOver F L) {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ)
    (h1 : ∀ g ∈ Gal L, ρ g = 1) (hirr : ArtinIrr F ρ) : avg F L (fun g => chi ρ g * star (chi ρ g)) = 1 := by
  haveI := lev_normal hG
  haveI := lev_fin F L
  haveI := Fintype.ofFinite (Gal F ⧸ lev F L)
  have hΓ : (Nat.card (Gal F ⧸ lev F L) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  haveI := invertibleOfNonzero hΓ
  let R : Representation ℂ (Gal F ⧸ lev F L) (Fin n → ℂ) :=
    { toFun := fun x => Matrix.toLin' (finiteQuotientHom hG ρ hρ h1 x).val
      map_one' := by simp [Matrix.toLin'_one]; rfl
      map_mul' := fun x y => by rw [map_mul, Units.val_mul, Matrix.toLin'_mul]; rfl }
  have hnt : Nontrivial (Subrepresentation R) := ⟨⊥, ⊤, fun e => by
    haveI : NeZero n := ⟨hirr.1.ne'⟩
    exact bot_ne_top (α := Submodule ℂ (Fin n → ℂ)) (congrArg Subrepresentation.toSubmodule e)⟩
  haveI : R.IsIrreducible :=
    { toNontrivial := hnt
      eq_bot_or_eq_top := fun W => by
        rcases hirr.2 W.toSubmodule fun g hg x hx => by
          have := W.apply_mem_toSubmodule ((⟨g, hg⟩ : Gal F) : Gal F ⧸ lev F L) hx
          exact this with e | e
        · exact Or.inl (Subrepresentation.toSubmodule_injective e)
        · exact Or.inr (Subrepresentation.toSubmodule_injective e) }
  have := Representation.char_orthonormal R R
  rw [if_pos ⟨Representation.Equiv.refl R⟩] at this
  rw [← this, avg, finsum_eq_sum_of_fintype, div_eq_inv_mul]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  have hc : ∀ y : Gal F, R.character y = chi ρ y := fun y => by
    simp [Representation.character, R, chi, finiteQuotientHom_mk]
  rw [chi_star hB hG hρ h1 x.out.2]
  conv_rhs => rw [← x.out_eq]
  rw [← QuotientGroup.mk_inv, hc, hc]
  rfl

end ArtinGaloisProofs.ArtinFiniteLevels
end
