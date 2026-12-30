import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.LocalAlgebra
set_option autoImplicit false
open NumberField
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.CyclicStepCharacters
open DworkFamily.St (Fld AbsGaloisRat Qb)

theorem tr_scalar (u : ℂˣ) : (Matrix.GeneralLinearGroup.scalar (Fin 1) u : Matrix (Fin 1) (Fin 1) ℂ).trace = u := by
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.trace]

theorem roots_fin_one (M : Matrix (Fin 1) (Fin 1) ℂ) : M.charpoly.roots = {M.trace} := by
  have e : M = Matrix.diagonal fun _ => M 0 0 := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [e, Matrix.charpoly_diagonal, Fin.prod_univ_one, Polynomial.roots_X_sub_C]
  simp [Matrix.trace]

section chars
def chU {G : Type} [Group G] (ψ : AddChar (Additive G) ℂ) : G →* ℂˣ where
  toFun σ := Units.mk0 (ψ (Additive.ofMul σ)) (by
    intro h0
    have h := AddChar.map_add_eq_mul ψ (Additive.ofMul σ) (-Additive.ofMul σ)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at h
    exact one_ne_zero h)
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [ofMul_mul, AddChar.map_add_eq_mul])

theorem chars_exist {G : Type} [CommGroup G] [Fintype G] (n : ℕ) (hn : Fintype.card G = n) :
    ∃ χ : Fin n → (G →* ℂˣ), ∀ σ, ∑ j, (χ j σ : ℂ) = if σ = 1 then (n : ℂ) else 0 := by
  subst hn
  have hc : Fintype.card (AddChar (Additive G) ℂ) = Fintype.card G :=
    AddChar.card_eq.trans (Fintype.card_congr Additive.toMul)
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun j => chU (e.symm j), fun σ => ?_⟩
  rw [Equiv.sum_comp e.symm (fun ψ => (chU ψ σ : ℂ))]
  show ∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul σ) = _
  rw [AddChar.sum_apply_eq_ite]
  simp only [ofMul_eq_zero, Fintype.card_congr Additive.toMul]
end chars

section gal
variable {F K : Fld} [Algebra F K] (hal : ∀ x : F, ((algebraMap F K x : K) : Qb) = (x : Qb))
include hal

theorem sT : IsScalarTower F K Qb := IsScalarTower.of_algebraMap_eq fun x => (hal x).symm

theorem galois_group_le : DworkFamily.St.Gal K ≤ DworkFamily.St.Gal F := fun g hg x => by
  have := hg ⟨_, (algebraMap F K x).2⟩
  simpa [hal] using this

variable [Normal F K]

def R : F.fixingSubgroup →* (K ≃ₐ[F] K) :=
  letI := sT hal
  (AlgEquiv.restrictNormalHom K).comp (IntermediateField.fixingSubgroupEquiv F).toMonoidHom

theorem R_apply (g : F.fixingSubgroup) (x : K) : ((R hal g x : K) : Qb) = (g : AbsGaloisRat) (x : Qb) := by
  letI := sT hal
  exact AlgEquiv.restrictNormal_commutes ((IntermediateField.fixingSubgroupEquiv F) g) K x

theorem R_eq_one (g : F.fixingSubgroup) : R hal g = 1 ↔ (g : AbsGaloisRat) ∈ DworkFamily.St.Gal K := by
  constructor
  · intro h x
    have := R_apply hal g x
    rw [h] at this
    exact this.symm
  · intro h
    ext x
    rw [R_apply hal g x]
    exact h x

theorem R_surj : Function.Surjective (R hal) := by
  letI := sT hal
  intro σ
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := K) Qb σ
  exact ⟨(IntermediateField.fixingSubgroupEquiv F).symm τ, by simp [R, hτ]⟩


def rho (χ : (K ≃ₐ[F] K) →* ℂˣ) (g : AbsGaloisRat) : GL (Fin 1) ℂ :=
  if hg : g ∈ F.fixingSubgroup then Matrix.GeneralLinearGroup.scalar (Fin 1) (χ (R hal ⟨g, hg⟩)) else 1

theorem rho_tr (χ : (K ≃ₐ[F] K) →* ℂˣ) (g : AbsGaloisRat) (hg : g ∈ F.fixingSubgroup) :
    (rho hal χ g).val.trace = χ (R hal ⟨g, hg⟩) := by
  unfold rho
  rw [dif_pos hg]
  exact tr_scalar _

theorem rho_mul (χ : (K ≃ₐ[F] K) →* ℂˣ) (a : AbsGaloisRat) (ha : a ∈ F.fixingSubgroup) (b : AbsGaloisRat) (hb : b ∈ F.fixingSubgroup) :
    rho hal χ (a * b) = rho hal χ a * rho hal χ b := by
  have hab : a * b ∈ F.fixingSubgroup := F.fixingSubgroup.mul_mem ha hb
  unfold rho
  rw [dif_pos ha, dif_pos hb, dif_pos hab, ← map_mul, ← map_mul, ← map_mul]
  rfl

theorem rho_cont [NumberField K] (χ : (K ≃ₐ[F] K) →* ℂˣ) : ContinuousOn (fun g => (rho hal χ g).val) (DworkFamily.St.Gal F) := by
  intro g₀ hg₀
  have hU : IsOpen (g₀ • (K.fixingSubgroup : Set AbsGaloisRat)) := (IntermediateField.fixingSubgroup_isOpen K).leftCoset g₀
  have hmem : g₀ ∈ g₀ • (K.fixingSubgroup : Set AbsGaloisRat) := ⟨1, K.fixingSubgroup.one_mem, mul_one g₀⟩
  refine (ContinuousAt.congr (f := fun _ => (rho hal χ g₀).val) continuousAt_const ?_).continuousWithinAt
  filter_upwards [hU.mem_nhds hmem] with g hg
  obtain ⟨k, hk, rfl⟩ := hg
  have hkF : k ∈ F.fixingSubgroup := galois_group_le hal hk
  have e : rho hal χ (g₀ • k) = rho hal χ g₀ * rho hal χ k := rho_mul hal χ g₀ hg₀ k hkF
  have e1 : rho hal χ k = 1 := by
    unfold rho
    rw [dif_pos hkF, (R_eq_one hal ⟨k, hkF⟩).2 hk, map_one, map_one]
  show (rho hal χ g₀).val = (rho hal χ (g₀ • k)).val
  rw [e, e1, mul_one]

theorem rho_artin [NumberField K] (χ : (K ≃ₐ[F] K) →* ℂˣ) : ArtinGalois.Aut.ArtinRep F (rho hal χ) :=
  ⟨fun a ha b hb => rho_mul hal χ a ha b hb, rho_cont hal χ⟩

theorem trace_rho_eq_one_of_mem_fixingSubgroup (χ : (K ≃ₐ[F] K) →* ℂˣ) (g : AbsGaloisRat) (hg : g ∈ K.fixingSubgroup) : (rho hal χ g).val.trace = 1 := by
  rw [rho_tr hal χ g (galois_group_le hal hg), (R_eq_one hal ⟨g, galois_group_le hal hg⟩).2 hg, map_one, Units.val_one]


theorem fld_chars [FiniteDimensional F K] [IsGalois F K] (hc : ∀ a b : K ≃ₐ[F] K, a * b = b * a) :
    ∃ χ : Fin (Module.finrank F K) → ((K ≃ₐ[F] K) →* ℂˣ),
      ∀ σ, ∑ j, (χ j σ : ℂ) = if σ = 1 then (Module.finrank F K : ℂ) else 0 := by
  letI : CommGroup (K ≃ₐ[F] K) := { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hc }
  have hn : Fintype.card (K ≃ₐ[F] K) = Module.finrank F K := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank F K
  exact chars_exist _ hn

theorem card_gal [FiniteDimensional F K] [IsGalois F K] : Fintype.card (K ≃ₐ[F] K) = Module.finrank F K := by
  rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank F K

theorem rho_pow [FiniteDimensional F K] [IsGalois F K] (χ : (K ≃ₐ[F] K) →* ℂˣ) (g : AbsGaloisRat) (hg : g ∈ F.fixingSubgroup) :
    (rho hal χ g).val.trace ^ Module.finrank F K = 1 := by
  rw [rho_tr hal χ g hg, ← Units.val_pow_eq_pow_val, ← map_pow, ← card_gal hal, pow_card_eq_one, map_one, Units.val_one]

theorem rho_sq (χ : (K ≃ₐ[F] K) →* ℂˣ) (c : AbsGaloisRat) (hc : c ∈ F.fixingSubgroup) (h2 : c * c = 1) :
    (rho hal χ c).val.trace ^ 2 = 1 := by
  rw [rho_tr hal χ c hc, ← Units.val_pow_eq_pow_val, ← map_pow, pow_two, ← map_mul]
  have : (⟨c, hc⟩ : F.fixingSubgroup) * ⟨c, hc⟩ = 1 := Subtype.ext h2
  rw [this, map_one, map_one, Units.val_one]

theorem rho_sum [FiniteDimensional F K] [IsGalois F K] (χ : Fin (Module.finrank F K) → ((K ≃ₐ[F] K) →* ℂˣ))
    (hχ : ∀ σ, ∑ j, (χ j σ : ℂ) = if σ = 1 then (Module.finrank F K : ℂ) else 0) (g : AbsGaloisRat) (hg : g ∈ F.fixingSubgroup) :
    ∑ j, (rho hal (χ j) g).val.trace = if g ∈ K.fixingSubgroup then (Module.finrank F K : ℂ) else 0 := by
  simp only [rho_tr hal _ g hg]
  rw [hχ]
  by_cases h : g ∈ K.fixingSubgroup
  · rw [if_pos ((R_eq_one hal ⟨g, hg⟩).2 h), if_pos h]
  · rw [if_neg (fun e => h ((R_eq_one hal ⟨g, hg⟩).1 e)), if_neg h]

theorem reps [FiniteDimensional F K] [IsGalois F K] : ∃ s : Finset AbsGaloisRat, (∀ t ∈ s, t ∈ DworkFamily.St.Gal F) ∧
    (∀ g ∈ DworkFamily.St.Gal F, ∃! t, t ∈ s ∧ t⁻¹ * g ∈ DworkFamily.St.Gal K) ∧
    ∀ g ∈ DworkFamily.St.Gal F, (∑ t ∈ s, if t⁻¹ * g * t ∈ DworkFamily.St.Gal K then (1 : ℂ) else 0) =
      if g ∈ DworkFamily.St.Gal K then (Module.finrank F K : ℂ) else 0 := by
  choose L hL using R_surj hal
  have hinj : Function.Injective fun σ => ((L σ : F.fixingSubgroup) : AbsGaloisRat) := fun a b e => by
    rw [← hL a, ← hL b]; congr 1; exact Subtype.ext e
  refine ⟨Finset.univ.image fun σ => ((L σ : F.fixingSubgroup) : AbsGaloisRat), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 ht
    exact (L σ).2
  · intro g hg
    let g' : F.fixingSubgroup := ⟨g, hg⟩
    refine ⟨(L (R hal g') : AbsGaloisRat), ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have h1 : R hal ((L (R hal g'))⁻¹ * g') = 1 := by rw [map_mul, map_inv, hL, inv_mul_cancel]
      exact (R_eq_one hal _).1 h1
    · rintro t ⟨ht, htg⟩
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 ht
      have hm : ((L σ)⁻¹ * g' : F.fixingSubgroup) = ⟨_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem (L σ).2) hg⟩ := rfl
      have h1 := (R_eq_one hal ((L σ)⁻¹ * g')).2 htg
      rw [map_mul, map_inv, hL, inv_mul_eq_one] at h1
      rw [h1]
  · intro g hg
    let g' : F.fixingSubgroup := ⟨g, hg⟩
    have key : ∀ t ∈ Finset.univ.image (fun σ => ((L σ : F.fixingSubgroup) : AbsGaloisRat)),
        (t⁻¹ * g * t ∈ DworkFamily.St.Gal K ↔ g ∈ DworkFamily.St.Gal K) := by
      intro t ht
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 ht
      have e1 : (L σ : AbsGaloisRat)⁻¹ * g * (L σ : AbsGaloisRat) = (((L σ)⁻¹ * g' * L σ : F.fixingSubgroup) : AbsGaloisRat) := rfl
      rw [e1, ← (R_eq_one hal ((L σ)⁻¹ * g' * L σ)), ← R_eq_one hal g', map_mul, map_mul, map_inv]
      constructor
      · intro h
        have := congrArg (fun x => R hal (L σ) * x * (R hal (L σ))⁻¹) h
        simpa [mul_assoc] using this
      · intro h; rw [h, mul_one, inv_mul_cancel]
    rw [Finset.sum_congr rfl fun t ht => by rw [if_congr (key t ht) rfl rfl]]
    by_cases h : g ∈ DworkFamily.St.Gal K
    · simp only [if_pos h, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_gal hal]
    · simp [if_neg h]

end gal
end ArtinGaloisProofs.CyclicStepCharacters
