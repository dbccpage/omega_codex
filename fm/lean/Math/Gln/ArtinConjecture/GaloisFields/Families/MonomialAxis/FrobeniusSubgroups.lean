import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.FrobeniusTamePlace
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly

variable {B : Base} {D : Datum B} (A : F0 D) {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} {S : Setting B.p} (f : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S)
variable {c : Coef B} (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) (hv : A.ValIn c)

omit f in
theorem xi_pow {φ : 𝔾 B.p} (hφ : φ ∈ S.K1) (b : ZMod B.p) (n : ℕ) : S.ξ b (φ ^ n) = (S.ξ b φ) ^ n := by
  have hK := (K1_facts hφ).1
  induction n with
  | zero => simp [xi_one]
  | succ n ih => rw [pow_succ, xi_mul b (pow_mem hK n) hK, act_K1 hφ, ih, pow_succ]

include f in
theorem monomialCocycle_pow {φ : 𝔾 B.p} (hφ : φ ∈ S.K1) (b : ZMod B.p) (n : ℕ) :
    monomialCocycle₂ A k hk hv b (φ ^ n) = (monomialCocycle₂ A k hk hv b φ) ^ n := by
  have hK := (K1_facts hφ).1
  induction n with
  | zero => simp [monomialCocycle_one]
  | succ n ih =>
    have h1 : toAbsoluteGalois B.p (φ ^ n) ∈ Gal D.K := toGQ_mem_gal_of_mem A f (pow_mem hK n)
    rw [pow_succ, monomialCocycle_mul A k hk hv h1 (toGQ_mem_gal_of_mem A f hK), affineIndexAction_eq_self_of_mem A f hφ, ih, pow_succ]

omit f in
theorem pow_cancel {d e : ℕ} (he : e ≠ 0) {x y : Multiplicative (Fin d → ℤ_[B.p])} (h : x ^ e = y ^ e) : x = y := by
  apply Multiplicative.toAdd.injective
  funext l
  have := congrArg (fun z : Multiplicative (Fin d → ℤ_[B.p]) => Multiplicative.toAdd z l) h
  simp only [toAdd_pow, Pi.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 he) this

omit f in
theorem decomp {w : Place B.p} {L : LimitField B.p} (hL : L ≤ S.K1) {φ φ₁ : 𝔾 B.p} (hφ : w.IsFrob L φ)
    (h1 : w.IsFrob S.K1 φ₁) : ∃ e : ℕ, e ≠ 0 ∧ ∃ τ ∈ w.I ⊓ S.K1.toSubgroup, φ = φ₁ ^ e * τ := by
  have hLs : (L : Subgroup (𝔾 B.p)) ≤ S.K1 := hL
  obtain ⟨e, he⟩ := Place.resDeg_dvd w hLs
  have hpos := Place.resDeg_pos L w
  refine ⟨e, fun h0 => by rw [h0, mul_zero] at he; omega, _, Place.Aux.of_le h1 hφ hLs he, by group⟩

include f in
theorem psi_eq_all (hS : SIn) (h11 : ConjugateFrobeniusLemma) (hF10 : ArtinGalois.Fam.AxisWeightMapUnique) :
    ∀ w φ (L : LimitField B.p), Tame w → L ≤ S.K1 → w.IsFrob L φ → ∀ i j, S.ξ i φ = S.ξ j φ →
      monomialCocycle₂ A k hk hv i φ = monomialCocycle₂ A k hk hv j φ := by
  intro w φ L hw hL hφ i j hξ
  obtain ⟨φ₁, h1⟩ := Place.exists_isFrob S.K1 w
  obtain ⟨e, he, τ, ⟨hτI, hτK⟩, rfl⟩ := decomp hL hφ h1
  have hφ1 := h1.1
  have hK := (K1_facts hφ1).1
  have hτK' := (K1_facts hτK).1
  have hx : ∀ b, S.ξ b (φ₁ ^ e * τ) = (S.ξ b φ₁) ^ e := fun b => by
    rw [xi_mul b (pow_mem hK e) hτK', S.ξ_unram b w hw.2 τ hτI hτK', mul_one, act_K1 hτK, xi_pow hφ1]
  have hp : ∀ b, monomialCocycle₂ A k hk hv b (φ₁ ^ e * τ) = (monomialCocycle₂ A k hk hv b φ₁) ^ e := fun b => by
    rw [monomialCocycle_mul A k hk hv (toGQ_mem_gal_of_mem A f (pow_mem hK e)) (toGQ_mem_gal_of_mem A f hτK'), affineIndexAction_eq_self_of_mem A f hτK,
      monomialCocycle_eq_one_of_mem_inertia A f k hk hv hS b hw.2 hτI hτK, mul_one, monomialCocycle_pow A f k hk hv hφ1]
  rw [hx, hx] at hξ
  rw [hp, hp, psi_eq_K1 A f k hk hv hS h11 hF10 hw.1 hw.2 h1 i j (pow_cancel he hξ)]

include f in
theorem dist_all (hS : SIn) (h11 : ConjugateFrobeniusLemma) (hF10 : ArtinGalois.Fam.AxisWeightMapUnique) : SplDist S := by
  intro w φ L hw hL hφ i j hξ
  obtain ⟨φ₁, h1⟩ := Place.exists_isFrob S.K1 w
  obtain ⟨e, he, τ, ⟨hτI, hτK⟩, rfl⟩ := decomp hL hφ h1
  have hφ1 := h1.1
  have hK := (K1_facts hφ1).1
  have hτK' := (K1_facts hτK).1
  have hx : ∀ b, S.ξ b (φ₁ ^ e * τ) = (S.ξ b φ₁) ^ e := fun b => by
    rw [xi_mul b (pow_mem hK e) hτK', S.ξ_unram b w hw.1.2 τ hτI hτK', mul_one, act_K1 hτK, xi_pow hφ1]
  have hξ' : S.ξ i (φ₁ ^ e * τ) = S.ξ j (φ₁ ^ e * τ) := hξ
  rw [hx, hx] at hξ'
  exact dist_K1 A f hS h11 hF10 hw.1.1 hw.1.2 hw.2 h1 i j (pow_cancel he hξ')

end ArtinGaloisProofs.rk_ax
