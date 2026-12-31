import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialAction.UnitElement
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialActionDictionary
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {P : Type} {b : ℕ} {R : Type} [CommRing R]

def initialSegmentFinset (b k : ℕ) : Finset (Fin (2 * b + 1)) := Finset.univ.filter fun a => a.val < k

def ind (w0 : P) (t : Finset (Fin (2 * b + 1))) : P → Fin (2 * b + 1) → ℤ :=
  fun w a => if w = w0 ∧ a ∈ t then 1 else 0

theorem lam_eq (w0 : P) (k : ℕ) : (minusculeCocharacterAt w0 k : MWt P b) = affineWeylElementOf (ind w0 (initialSegmentFinset b k)) 1 := by
  funext w
  refine Prod.ext (funext fun a => ?_) rfl
  simp [minusculeCocharacterAt, affineWeylElementOf, ind, initialSegmentFinset]

theorem permuteExponent_indicator (w0 : P) (t : Finset (Fin (2 * b + 1))) (v : P → Equiv.Perm (Fin (2 * b + 1))) :
    pe (ind w0 t) v = ind w0 (t.map (v w0).toEmbedding) := by
  funext w a
  simp only [pe, ind, Finset.mem_map_equiv]
  by_cases h : w = w0
  · subst h; rfl
  · simp [h]

def Orb (w0 : P) (k : ℕ) (e : P → Fin (2 * b + 1) → ℤ) : Prop :=
  ∃ p ∈ BlockPermutationGroup (2 * b + 1) (b + 1), e = ind w0 ((initialSegmentFinset b k).map p.toEmbedding)

theorem gen_iff (w0 : P) (k : ℕ) (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    (∃ u u', InLeviWeylGroup u ∧ InLeviWeylGroup u' ∧ affineWeylElementOf e σ = affineWeylMul (affineWeylMul u (minusculeCocharacterAt w0 k)) u') ↔
      σ ∈ ProductParabolicWeylGroup P b ∧ ∃ v ∈ ProductParabolicWeylGroup P b, e = pe (ind w0 (initialSegmentFinset b k)) v := by
  constructor
  · rintro ⟨u, u', hu, hu', h⟩
    obtain ⟨h1, h2⟩ := (inLeviWeylGroup_iff u).1 hu
    obtain ⟨h1', h2'⟩ := (inLeviWeylGroup_iff u').1 hu'
    rw [← eta_of u, ← eta_of u', h1, h1', lam_eq, mul_of, mul_of] at h
    obtain ⟨he, hσ⟩ := mwOf_injective h
    refine ⟨?_, _, h2, ?_⟩
    · rw [hσ, mul_one]; exact (ProductParabolicWeylGroup P b).mul_mem h2 h2'
    · rw [he, permuteExponent_zero, zero_add, add_zero]
  · rintro ⟨hσ, v, hv, rfl⟩
    refine ⟨affineWeylElementOf 0 v, affineWeylElementOf 0 (v⁻¹ * σ), (inLeviWeylGroup_of _ _).2 ⟨rfl, hv⟩,
      (inLeviWeylGroup_of _ _).2 ⟨rfl, (ProductParabolicWeylGroup P b).mul_mem ((ProductParabolicWeylGroup P b).inv_mem hv) hσ⟩, ?_⟩
    rw [lam_eq, mul_of, mul_of, permuteExponent_zero, zero_add, add_zero, mul_one, mul_inv_cancel_left]

theorem minusculeDoubleCosetIndicator_apply_exists (w0 : P) (k : ℕ) (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    (minusculeDoubleCosetIndicator w0 k (affineWeylElementOf e σ) : R) =
      if σ ∈ ProductParabolicWeylGroup P b ∧ ∃ v ∈ ProductParabolicWeylGroup P b, e = pe (ind w0 (initialSegmentFinset b k)) v then 1 else 0 := by
  unfold minusculeDoubleCosetIndicator
  by_cases h : σ ∈ ProductParabolicWeylGroup P b ∧ ∃ v ∈ ProductParabolicWeylGroup P b, e = pe (ind w0 (initialSegmentFinset b k)) v
  · rw [if_pos ((gen_iff w0 k e σ).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((gen_iff w0 k e σ).1 h')), if_neg h]

theorem orb_iff (w0 : P) (k : ℕ) (e : P → Fin (2 * b + 1) → ℤ) :
    (∃ v ∈ ProductParabolicWeylGroup P b, e = pe (ind w0 (initialSegmentFinset b k)) v) ↔ Orb w0 k e := by
  simp only [permuteExponent_indicator]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v w0, mem_productParabolicWeylGroup_iff.1 hv w0, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun w => if w = w0 then p else 1, mem_productParabolicWeylGroup_iff.2 fun w => ?_, by simp⟩
    by_cases h : w = w0
    · simp only [h, if_true]; exact hp
    · simp only [h, if_false]; exact (BlockPermutationGroup _ _).one_mem

theorem minusculeDoubleCosetIndicator_apply_orbit (w0 : P) (k : ℕ) (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    (minusculeDoubleCosetIndicator w0 k (affineWeylElementOf e σ) : R) = if σ ∈ ProductParabolicWeylGroup P b ∧ Orb w0 k e then 1 else 0 := by
  rw [minusculeDoubleCosetIndicator_apply_exists, orb_iff]

theorem biInvariant_minusculeDoubleCosetIndicator (w0 : P) (k : ℕ) : BiInv (minusculeDoubleCosetIndicator w0 k : MWt P b → R) := by
  intro e σ v0 v0' hv hv'
  rw [minusculeDoubleCosetIndicator_apply_exists, minusculeDoubleCosetIndicator_apply_exists, mul_mul_mem_productWeyl_iff hv hv']
  congr 2
  apply propext
  constructor
  · rintro ⟨v, hv1, h⟩
    refine ⟨v0⁻¹ * v, (ProductParabolicWeylGroup P b).mul_mem ((ProductParabolicWeylGroup P b).inv_mem hv) hv1, ?_⟩
    have := congrArg (fun f => pe f v0⁻¹) h
    simp only [pe_pe_eq_pe_mul, inv_mul_cancel, permuteExponent_one] at this
    exact this
  · rintro ⟨v, hv1, rfl⟩
    exact ⟨v0 * v, (ProductParabolicWeylGroup P b).mul_mem hv hv1, by rw [pe_pe_eq_pe_mul]⟩

theorem box_ind (w0 : P) (t : Finset (Fin (2 * b + 1))) : Box 1 (ind w0 t) := by
  intro w a
  unfold ind
  split_ifs <;> simp

theorem gen_sup (w0 : P) (k : ℕ) : Sup (minusculeDoubleCosetIndicator w0 k : MWt P b → R) 1 := by
  intro e σ h
  rw [minusculeDoubleCosetIndicator_apply_orbit] at h
  split_ifs at h with h1
  · obtain ⟨p, -, rfl⟩ := h1.2
    exact box_ind _ _
  · exact absurd rfl h

theorem ind_inj (w0 : P) : Function.Injective (ind (b := b) w0) := by
  intro t t' h
  ext a
  have := congrFun (congrFun h w0) a
  simp only [ind, true_and] at this
  by_cases h1 : a ∈ t <;> by_cases h2 : a ∈ t' <;> simp_all

theorem mon_ind [Fintype P] (w0 : P) (t : Finset (Fin (2 * b + 1))) :
    (affineWeylMonomial (ind w0 t) : MvPolynomial (P × Fin (2 * b + 1)) R) = ∏ a ∈ t, X (w0, a) := by
  rw [mon_eq, Fintype.prod_prod_type, Finset.prod_eq_single w0]
  · rw [← Fintype.prod_ite_mem t (fun a => (X (w0, a) : MvPolynomial (P × Fin (2 * b + 1)) R))]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases h : a ∈ t <;> simp [ind, h]
  · intro w _ hw
    refine Finset.prod_eq_one fun a _ => ?_
    simp [ind, hw]
  · intro h; exact absurd (Finset.mem_univ w0) h

def Fam (b k : ℕ) : Finset (Finset (Fin (2 * b + 1))) :=
  Finset.univ.filter fun t => ∃ p ∈ BlockPermutationGroup (2 * b + 1) (b + 1), t = (initialSegmentFinset b k).map p.toEmbedding

theorem gen_act [Fintype P] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T) (w0 : P) (k : ℕ)
    {y : MvPolynomial (P × Fin (2 * b + 1)) R} (hy : IsBlockWeylInvariant y) :
    affineWeylPolynomialAction T (minusculeDoubleCosetIndicator w0 k) y = (∑ t ∈ Fam b k, ∏ a ∈ t, X (w0, a)) * y := by
  rw [act_box T (gen_sup w0 k)]
  calc ∑ e ∈ exponentBoxFinset 1, ∑ τ ∈ T, (minusculeDoubleCosetIndicator w0 k (affineWeylElementOf e τ) : R) • opL e τ y
      = ∑ e ∈ exponentBoxFinset 1, (if Orb w0 k e then affineWeylMonomial e * y else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← sum_tr_one hT (fun _ => if Orb w0 k e then affineWeylMonomial e * y else 0) (fun _ _ => rfl)]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [minusculeDoubleCosetIndicator_apply_orbit]
        by_cases h1 : τ ∈ ProductParabolicWeylGroup P b <;> by_cases h2 : Orb w0 k e
        · simp only [h1, h2, and_self, if_true, one_smul, monomialOperator_apply, inv_fix hy h1]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
    _ = ∑ e ∈ (exponentBoxFinset 1).filter (Orb w0 k), affineWeylMonomial e * y := (Finset.sum_filter _ _).symm
    _ = ∑ t ∈ Fam b k, affineWeylMonomial (ind w0 t) * y := by
        have : (exponentBoxFinset 1).filter (Orb w0 k) = (Fam b k).image (ind w0) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_image, Fam, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨-, p, hp, rfl⟩
            exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          · rintro ⟨t, ⟨p, hp, rfl⟩, rfl⟩
            exact ⟨(mem_exponentBoxFinset _ _).2 (box_ind _ _), p, hp, rfl⟩
        rw [this, Finset.sum_image fun t _ t' _ h => ind_inj w0 h]
    _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by rw [mon_ind]

end ArtinGaloisProofs.MonomialActionDictionary
