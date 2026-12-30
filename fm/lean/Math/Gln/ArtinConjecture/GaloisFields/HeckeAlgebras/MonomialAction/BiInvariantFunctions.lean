import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.AffineWeylProduct
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialActionDictionary
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {P : Type} {b : ℕ}

def ProductParabolicWeylGroup (P : Type) (b : ℕ) : Subgroup (P → Equiv.Perm (Fin (2 * b + 1))) :=
  Subgroup.pi Set.univ (fun _ => BlockPermutationGroup (2 * b + 1) (b + 1))

theorem mem_productParabolicWeylGroup_iff {σ : P → Equiv.Perm (Fin (2 * b + 1))} : σ ∈ ProductParabolicWeylGroup P b ↔ ∀ w, σ w ∈ BlockPermutationGroup (2 * b + 1) (b + 1) := by
  simp [ProductParabolicWeylGroup, Subgroup.mem_pi]

def pe (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) : P → Fin (2 * b + 1) → ℤ :=
  fun w a => e w ((σ w)⁻¹ a)

theorem mul_of (e e' : P → Fin (2 * b + 1) → ℤ) (σ σ' : P → Equiv.Perm (Fin (2 * b + 1))) :
    affineWeylMul (affineWeylElementOf e σ) (affineWeylElementOf e' σ') = affineWeylElementOf (e + pe e' σ) (σ * σ') := rfl

theorem invmul_of (e x : P → Fin (2 * b + 1) → ℤ) (τ σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    affineWeylMul (affineWeylInv (affineWeylElementOf e τ)) (affineWeylElementOf x σ) = affineWeylElementOf (fun w a => x w (τ w a) - e w (τ w a)) (τ⁻¹ * σ) := by
  funext w
  simp only [affineWeylMul, affineWeylInv, affineWeylElementOf, Pi.mul_apply, Pi.inv_apply, inv_inv]
  congr 1
  funext a
  simp only [Pi.add_apply]
  ring

theorem eta_of (x : MWt P b) : affineWeylElementOf (fun w => (x w).1) (fun w => (x w).2) = x := rfl

theorem permuteExponent_zero (σ : P → Equiv.Perm (Fin (2 * b + 1))) : pe (0 : P → Fin (2 * b + 1) → ℤ) σ = 0 := rfl

theorem pe_pe_eq_pe_mul (e : P → Fin (2 * b + 1) → ℤ) (σ τ : P → Equiv.Perm (Fin (2 * b + 1))) :
    pe (pe e σ) τ = pe e (τ * σ) := by
  funext w a
  simp [pe, Pi.mul_apply, mul_inv_rev, Equiv.Perm.mul_apply]

theorem permuteExponent_one (e : P → Fin (2 * b + 1) → ℤ) : pe e 1 = e := rfl

def BiInv {R : Type} (φ : MWt P b → R) : Prop :=
  ∀ (e : P → Fin (2 * b + 1) → ℤ) (σ v v' : P → Equiv.Perm (Fin (2 * b + 1))), v ∈ ProductParabolicWeylGroup P b → v' ∈ ProductParabolicWeylGroup P b →
    φ (affineWeylElementOf (pe e v) (v * σ * v')) = φ (affineWeylElementOf e σ)

theorem inLeviWeylGroup_iff (u : MWt P b) : InLeviWeylGroup u ↔ (fun w => (u w).1) = 0 ∧ (fun w => (u w).2) ∈ ProductParabolicWeylGroup P b := by
  rw [mem_productParabolicWeylGroup_iff]
  constructor
  · intro h
    exact ⟨funext fun w => (h w).1, fun w => (h w).2⟩
  · rintro ⟨h1, h2⟩ w
    exact ⟨congrFun h1 w, h2 w⟩

theorem biInvariant_iff {R : Type} (φ : MWt P b → R) :
    (∀ x u u', InLeviWeylGroup u → InLeviWeylGroup u' → φ (affineWeylMul (affineWeylMul u x) u') = φ x) ↔ BiInv φ := by
  constructor
  · intro h e σ v v' hv hv'
    have hu : InLeviWeylGroup (affineWeylElementOf (0 : P → Fin (2 * b + 1) → ℤ) v) := (inLeviWeylGroup_iff _).2 ⟨rfl, hv⟩
    have hu' : InLeviWeylGroup (affineWeylElementOf (0 : P → Fin (2 * b + 1) → ℤ) v') := (inLeviWeylGroup_iff _).2 ⟨rfl, hv'⟩
    have := h (affineWeylElementOf e σ) _ _ hu hu'
    rw [mul_of, mul_of, permuteExponent_zero, zero_add, add_zero] at this
    exact this
  · intro h x u u' hu hu'
    obtain ⟨h1, h2⟩ := (inLeviWeylGroup_iff u).1 hu
    obtain ⟨h1', h2'⟩ := (inLeviWeylGroup_iff u').1 hu'
    rw [← eta_of x, ← eta_of u, ← eta_of u', h1, h1', mul_of, mul_of, permuteExponent_zero, zero_add, add_zero]
    exact h _ _ _ _ h2 h2'

def IsTr (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) : Prop :=
  (∀ σ : P → Equiv.Perm (Fin (2 * b + 1)), ∃ τ ∈ T, τ⁻¹ * σ ∈ ProductParabolicWeylGroup P b) ∧
    (∀ τ ∈ T, ∀ τ' ∈ T, τ⁻¹ * τ' ∈ ProductParabolicWeylGroup P b → τ = τ')

theorem tr_sum {M : Type} [AddCommMonoid M] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T)
    (F : (P → Equiv.Perm (Fin (2 * b + 1))) → M) (hF : ∀ σ v, v ∈ ProductParabolicWeylGroup P b → F (σ * v) = F σ)
    (g : P → Equiv.Perm (Fin (2 * b + 1))) : ∑ τ ∈ T, F (g * τ) = ∑ τ ∈ T, F τ := by
  choose r hrT hr using hT.1
  have key : ∀ σ, F σ = F (r σ) := by
    intro σ
    have := hF (r σ) _ (hr σ)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at this
    exact this
  refine Finset.sum_nbij' (fun τ => r (g * τ)) (fun τ => r (g⁻¹ * τ)) (fun _ _ => hrT _) (fun _ _ => hrT _)
    ?_ ?_ (fun τ _ => key _)
  · intro τ hτ
    refine hT.2 _ (hrT _) _ hτ ?_
    have := (ProductParabolicWeylGroup P b).mul_mem (hr (g⁻¹ * r (g * τ))) (hr (g * τ))
    have e : (r (g⁻¹ * r (g * τ)))⁻¹ * τ =
        (r (g⁻¹ * r (g * τ)))⁻¹ * (g⁻¹ * r (g * τ)) * ((r (g * τ))⁻¹ * (g * τ)) := by group
    rw [e]; exact this
  · intro τ hτ
    refine hT.2 _ (hrT _) _ hτ ?_
    have := (ProductParabolicWeylGroup P b).mul_mem (hr (g * r (g⁻¹ * τ))) (hr (g⁻¹ * τ))
    have e : (r (g * r (g⁻¹ * τ)))⁻¹ * τ =
        (r (g * r (g⁻¹ * τ)))⁻¹ * (g * r (g⁻¹ * τ)) * ((r (g⁻¹ * τ))⁻¹ * (g⁻¹ * τ)) := by group
    rw [e]; exact this

theorem tr_exists [Finite P] : ∃ T : Finset (P → Equiv.Perm (Fin (2 * b + 1))), IsTr T := by
  haveI := Fintype.ofFinite P
  refine ⟨Finset.univ.image (fun σ => (Quotient.out (QuotientGroup.mk σ : (P → Equiv.Perm (Fin (2 * b + 1))) ⧸ ProductParabolicWeylGroup P b))), ?_, ?_⟩
  · intro σ
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ σ), ?_⟩
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' _
  · intro τ hτ τ' hτ' h
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hτ hτ'
    obtain ⟨σ, rfl⟩ := hτ
    obtain ⟨σ', rfl⟩ := hτ'
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at h
    rw [h]

theorem isTr_iff (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) (hT : IsTr T) :
    (∀ σ : P → Equiv.Perm (Fin (2 * b + 1)), ∃ τ ∈ T, ∀ w, (τ w)⁻¹ * σ w ∈ BlockPermutationGroup (2 * b + 1) (b + 1)) ∧
    (∀ τ ∈ T, ∀ τ' ∈ T, (∀ w, (τ w)⁻¹ * τ' w ∈ BlockPermutationGroup (2 * b + 1) (b + 1)) → τ = τ') := by
  refine ⟨fun σ => ?_, fun τ hτ τ' hτ' h => hT.2 τ hτ τ' hτ' (mem_productParabolicWeylGroup_iff.2 h)⟩
  obtain ⟨τ, hτ, h⟩ := hT.1 σ
  exact ⟨τ, hτ, mem_productParabolicWeylGroup_iff.1 h⟩

def Box (D : ℤ) (e : P → Fin (2 * b + 1) → ℤ) : Prop := ∀ w a, 0 ≤ e w a ∧ e w a ≤ D

def exponentBoxFinset [Fintype P] (D : ℤ) : Finset (P → Fin (2 * b + 1) → ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc 0 D

theorem mem_exponentBoxFinset [Fintype P] (D : ℤ) (e : P → Fin (2 * b + 1) → ℤ) : e ∈ exponentBoxFinset D ↔ Box D e := by
  simp [exponentBoxFinset, Box, Fintype.mem_piFinset]

def Sup {R : Type} [Zero R] (φ : MWt P b → R) (D : ℤ) : Prop := ∀ e σ, φ (affineWeylElementOf e σ) ≠ 0 → Box D e

theorem sup_mono {R : Type} [Zero R] {φ : MWt P b → R} {D D' : ℤ} (h : Sup φ D) (hD : D ≤ D') : Sup φ D' :=
  fun e σ he w a => ⟨(h e σ he w a).1, (h e σ he w a).2.trans hD⟩

theorem sup_of_adm [Finite P] {R : Type} [CommRing R] {φ : MWt P b → R} (h : biInvariantFiniteNonneg φ) : ∃ D, Sup φ D := by
  haveI := Fintype.ofFinite P
  obtain ⟨-, hS, hn⟩ := h
  refine ⟨∑ e ∈ hS.toFinset, ∑ w, ∑ a, e w a, fun e σ he w a => ⟨hn _ he w a, ?_⟩⟩
  have hmem : e ∈ hS.toFinset := by simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact ⟨σ, he⟩
  have nn : ∀ e' ∈ hS.toFinset, ∀ w' a', 0 ≤ e' w' a' := by
    intro e' he' w' a'
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at he'
    obtain ⟨σ', h'⟩ := he'
    exact hn _ h' w' a'
  have s1 : ∀ e' ∈ hS.toFinset, ∀ w', 0 ≤ ∑ a', e' w' a' := fun e' he' w' =>
    Finset.sum_nonneg (f := fun a' => e' w' a') (fun a' _ => nn e' he' w' a')
  have s2 : ∀ e' ∈ hS.toFinset, 0 ≤ ∑ w', ∑ a', e' w' a' := fun e' he' =>
    Finset.sum_nonneg (f := fun w' => ∑ a', e' w' a') (fun w' _ => s1 e' he' w')
  calc e w a ≤ ∑ a', e w a' := Finset.single_le_sum (f := fun a' => e w a') (fun a' _ => nn e hmem w a') (Finset.mem_univ a)
    _ ≤ ∑ w', ∑ a', e w' a' := Finset.single_le_sum (f := fun w' => ∑ a', e w' a') (fun w' _ => s1 e hmem w') (Finset.mem_univ w)
    _ ≤ _ := Finset.single_le_sum (f := fun e' => ∑ w', ∑ a', e' w' a') s2 hmem

theorem adm_of [Finite P] {R : Type} [CommRing R] {φ : MWt P b → R} (hb : BiInv φ) (D : ℤ) (hD : Sup φ D) :
    biInvariantFiniteNonneg φ := by
  haveI := Fintype.ofFinite P
  refine ⟨(biInvariant_iff φ).2 hb, ?_, ?_⟩
  · refine (exponentBoxFinset (b := b) D).finite_toSet.subset ?_
    rintro e ⟨σ, he⟩
    exact (mem_exponentBoxFinset D e).2 (hD e σ he)
  · intro x hx w a
    rw [← eta_of x] at hx
    exact (hD _ _ hx w a).1

end ArtinGaloisProofs.MonomialActionDictionary
