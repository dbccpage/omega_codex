import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP.S3PhiPsi
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

variable {k R ι : Type} [CommRing k] [CommRing R] [Finite ι]

def evY (σ : R →+* PowerSeries k) (a : ι → PowerSeries k) (ha : ∀ i, PowerSeries.constantCoeff (a i) = 0) :
    MvPowerSeries ι R →+* PowerSeries k :=
  letI : UniformSpace R := ⊥
  letI : UniformSpace k := ⊥
  haveI : DiscreteTopology R := ⟨rfl⟩
  haveI : DiscreteTopology k := ⟨rfl⟩
  MvPowerSeries.eval₂Hom (φ := σ) (a := a) continuous_of_discreteTopology
    (HasSubst.hasEval (hasSubst_of_constantCoeff_zero fun i => ha i))

variable (σ : R →+* PowerSeries k) (a : ι → PowerSeries k) (ha : ∀ i, PowerSeries.constantCoeff (a i) = 0)

theorem evY_C (r : R) : evY σ a ha (C r) = σ r := by
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace k := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : DiscreteTopology k := ⟨rfl⟩
  unfold evY; rw [coe_eval₂Hom, eval₂_C]

theorem evY_X (i : ι) : evY σ a ha (X i) = a i := by
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace k := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : DiscreteTopology k := ⟨rfl⟩
  unfold evY; rw [coe_eval₂Hom, eval₂_X]

end ArtinAllFieldsProofs.GrowthAtP.S3PhiPsi
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP.S3PhiSer
open PowerSeries

section
variable {k : Type} [CommRing k]

theorem ringHom_eq_self (ζ : PowerSeries k →+* PowerSeries k) (hC : ∀ b, ζ (C b) = C b) (hX : ζ X = X)
    (B : PowerSeries k) : ζ B = B := by
  have hpoly : ζ.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom :=
    Polynomial.ringHom_ext (fun a => by simp [hC]) (by simp [hX])
  ext m
  obtain ⟨G, hG⟩ : X ^ (m + 1) ∣ B - (trunc (m + 1) B : PowerSeries k) :=
    X_pow_dvd_iff.2 fun j hj => by simp [Polynomial.coeff_coe, coeff_trunc, hj]
  have hB : B = (trunc (m + 1) B : PowerSeries k) + X ^ (m + 1) * G := by rw [← hG]; ring
  have e1 : ζ (trunc (m + 1) B : PowerSeries k) = trunc (m + 1) B := by
    simpa using RingHom.congr_fun hpoly (trunc (m + 1) B)
  have e2 : ζ B = (trunc (m + 1) B : PowerSeries k) + X ^ (m + 1) * ζ G := by
    calc ζ B = ζ ((trunc (m + 1) B : PowerSeries k) + X ^ (m + 1) * G) := congrArg ζ hB
      _ = _ := by rw [map_add, map_mul, map_pow, hX, e1]
  rw [e2, map_add, coeff_X_pow_mul', Polynomial.coeff_coe, coeff_trunc]
  simp

theorem ringHom_eq_const {S : Type} [CommRing S] (ζ : PowerSeries k →+* S) (c : k →+* S) (hC : ∀ b, ζ (C b) = c b)
    (hX : ζ X = 0) (B : PowerSeries k) : ζ B = c (constantCoeff B) := by
  conv_lhs => rw [eq_shift_mul_X_add_const B]
  rw [map_add, map_mul, hX, mul_zero, zero_add, hC]
end


section
variable {k : Type} [CommRing k] {S τ : Type} [CommRing S] [Algebra k S]

theorem subst_C' {a : MvPowerSeries τ S} (ha : HasSubst a) (b : k) : subst a (C b) = algebraMap k _ b := by
  rw [← coe_substAlgHom ha, ← (substAlgHom ha).commutes b]
  congr 1

theorem map_subst_X_self (i : τ) (ζ : MvPowerSeries τ S →+* PowerSeries k) (hC : ∀ b, ζ (algebraMap k _ b) = C b)
    (hX : ζ (MvPowerSeries.X i) = X) (B : PowerSeries k) : ζ (subst (MvPowerSeries.X i) B) = B := by
  have ha : HasSubst (MvPowerSeries.X i : MvPowerSeries τ S) := HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X i)
  rw [← coe_substAlgHom ha]
  refine ringHom_eq_self (ζ.comp (substAlgHom ha).toRingHom) (fun b => ?_) ?_ B
  · simp [coe_substAlgHom, subst_C' ha, hC]
  · simp [coe_substAlgHom, subst_X ha, hX]

theorem map_subst_X_zero (i : τ) (ζ : MvPowerSeries τ S →+* PowerSeries k) (hC : ∀ b, ζ (algebraMap k _ b) = C b)
    (hX : ζ (MvPowerSeries.X i) = 0) (B : PowerSeries k) : ζ (subst (MvPowerSeries.X i) B) = C (constantCoeff B) := by
  have ha : HasSubst (MvPowerSeries.X i : MvPowerSeries τ S) := HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X i)
  rw [← coe_substAlgHom ha]
  refine ringHom_eq_const (ζ.comp (substAlgHom ha).toRingHom) C (fun b => ?_) ?_ B
  · simp [coe_substAlgHom, subst_C' ha, hC]
  · simp [coe_substAlgHom, subst_X ha, hX]

theorem constantCoeff_subst_zero {f : MvPowerSeries τ S} (hf : MvPowerSeries.constantCoeff f = 0) (B : PowerSeries k) :
    MvPowerSeries.constantCoeff (subst f B) = algebraMap k S (constantCoeff B) := by
  have ha : HasSubst f := HasSubst.of_constantCoeff_zero hf
  rw [← coe_substAlgHom ha]
  refine ringHom_eq_const ((MvPowerSeries.constantCoeff).comp (substAlgHom ha).toRingHom) (algebraMap k S) (fun b => ?_) ?_ B
  · simp [coe_substAlgHom, subst_C' ha, MvPowerSeries.algebraMap_apply]
  · simp [coe_substAlgHom, subst_X ha, hf]
end

section
variable {Z : Type} [CommRing Z] [BinomialRing Z] {k : Type} [Field k] (ρ : Z →+* k)

def bs (c : Z) : PowerSeries k := (binomialSeries Z c).map ρ

theorem coeff_mappedBinomialSeries (c : Z) (m : ℕ) : coeff m (bs ρ c) = ρ (Ring.choose c m) := by
  simp [bs, coeff_map, binomialSeries_coeff]

theorem constantCoeff_mappedBinomialSeries (c : Z) : constantCoeff (bs ρ c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mappedBinomialSeries, Ring.choose_zero_right, map_one]

theorem mappedBinomialSeries_zero : bs ρ 0 = 1 := by simp [bs, binomialSeries_zero]

theorem mappedBinomialSeries_add (a b : Z) : bs ρ (a + b) = bs ρ a * bs ρ b := by simp [bs, binomialSeries_add, map_mul]

theorem bs_natCast_mul (a : Z) (m : ℕ) : bs ρ ((m : Z) * a) = bs ρ a ^ m := by
  induction m with
  | zero => simp [mappedBinomialSeries_zero]
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, mappedBinomialSeries_add, ih, pow_succ]

theorem constantCoeff_bs_sub_one (c : Z) : constantCoeff (bs ρ c - 1) = 0 := by simp [constantCoeff_mappedBinomialSeries]
end

section
variable {p : ℕ} [Fact p.Prime] [BinomialRing ℤ_[p]] {k : Type} [Field k] (ρ : ℤ_[p] →+* k)

theorem exists_bs_prime_pow_mul_unit_eq (hp : ρ p = 0) (u : ℤ_[p]ˣ) (m : ℕ) : ∃ W : PowerSeries k, constantCoeff W = ρ u ∧
    bs ρ ((p : ℤ_[p]) ^ m * u) = 1 + X ^ (p ^ m) * W ^ (p ^ m) := by
  have : CharP k p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 ((map_natCast ρ p).symm.trans hp)
  have : CharP (PowerSeries k) p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 (by
    rw [← map_natCast (C (R := k)), show ((p : k)) = 0 from (map_natCast ρ p).symm.trans hp, map_zero])
  refine ⟨mk fun j => coeff (j + 1) (bs ρ (u : ℤ_[p])), ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, coeff_mappedBinomialSeries, Ring.choose_one_right]
  · have e : bs ρ (u : ℤ_[p]) = 1 + X * mk fun j => coeff (j + 1) (bs ρ (u : ℤ_[p])) := by
      conv_lhs => rw [eq_shift_mul_X_add_const (bs ρ (u : ℤ_[p])), constantCoeff_mappedBinomialSeries, map_one]
      ring
    rw [show ((p : ℤ_[p]) ^ m * u) = ((p ^ m : ℕ) : ℤ_[p]) * u by push_cast; ring, bs_natCast_mul]
    conv_lhs => rw [e]
    rw [add_pow_char_pow, one_pow, mul_pow]

theorem bs_pow_mul_ne (hp : ρ p = 0) {c : ℤ_[p]} (hc : c ≠ 0) {x y : ℕ} (hxy : x ≠ y) :
    bs ρ ((p : ℤ_[p]) ^ x * c) ≠ bs ρ ((p : ℤ_[p]) ^ y * c) := by
  wlog lt : x < y generalizing x y
  · exact fun e => this (Ne.symm hxy) (lt_of_le_of_ne (not_lt.1 lt) (Ne.symm hxy)) e.symm
  intro e
  set u := PadicInt.unitCoeff hc
  have hcu : c = (u : ℤ_[p]) * (p : ℤ_[p]) ^ c.valuation := PadicInt.unitCoeff_spec hc
  have r (z : ℕ) : (p : ℤ_[p]) ^ z * c = (p : ℤ_[p]) ^ (z + c.valuation) * u := by
    conv_lhs => rw [hcu]
    rw [pow_add]; ring
  rw [r, r] at e
  obtain ⟨W, hW0, hW⟩ := exists_bs_prime_pow_mul_unit_eq ρ hp u (x + c.valuation)
  obtain ⟨V, -, hV⟩ := exists_bs_prime_pow_mul_unit_eq ρ hp u (y + c.valuation)
  rw [hW, hV, add_right_inj] at e
  have hu : ρ u ≠ 0 := (u.isUnit.map ρ).ne_zero
  have hlt : p ^ (x + c.valuation) < p ^ (y + c.valuation) :=
    Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
  have := congrArg (coeff (p ^ (x + c.valuation))) e
  rw [coeff_X_pow_mul', coeff_X_pow_mul', if_pos le_rfl, if_neg (not_le.2 hlt), Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow, hW0] at this
  exact pow_ne_zero _ hu this
end

theorem eq_zero_of_vandermonde {k : Type} [Field k] {n : ℕ} (b : Fin (n + 1) → PowerSeries k) (hb : Function.Injective b)
    (e : Fin (n + 1) → PowerSeries k) (h : ∀ x, ∑ i, e i * b x ^ i.1 = 0) : e = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.2 hb) ?_
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
  rw [← h x]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end ArtinAllFieldsProofs.GrowthAtP.S3PhiSer
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

variable (O) in
abbrev padicIntToResidueField : ℤ_[p] →+* ResidueField O := (residue O).comp (padicIntHom p O)

theorem padicIntToResidueField_p : padicIntToResidueField O (p : ℤ_[p]) = 0 := by
  rw [RingHom.comp_apply, map_natCast, residue_eq_zero_iff]
  exact IsScal.p_mem

theorem constantCoeff_apply_fv (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv; split_ifs <;> simp

theorem constantCoeff_chr {τ : Type} (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O))
    (hf : MvPowerSeries.constantCoeff f = 0) : MvPowerSeries.constantCoeff (chr O c f) = 1 := by
  unfold chr
  rw [S3PhiSer.constantCoeff_subst_zero hf]
  exact S3PhiSer.constantCoeff_mappedBinomialSeries (padicIntToResidueField O) c

section
variable {n : ℕ} {T : Finset D.K.Prime} {R : Type} [CommRing R] [Algebra (FirstStepSeriesRing O n T) R]
  (σ : R →+* PowerSeries (ResidueField O))
  (σY : σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X none)) = PowerSeries.X)
  (σU : ∀ xv, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X (some xv))) = 0)
  (σC : ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z))
include σY σU σC

theorem map_deformedCharacter_eq_bs (s : Seeds D) (a M : ℕ) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (x : Fin (n + 1)) (g : 𝔾 p) :
    σ (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n M) T γ x g)) = S3PhiSer.bs (padicIntToResidueField O) ((p : ℤ_[p]) ^ x.1 * s.γ₁ g) := by
  have hC : ∀ b : ResidueField O, (σ.comp (algebraMap (FirstStepSeriesRing O n T) R)) (algebraMap (ResidueField O) (FirstStepSeriesRing O n T) b) = PowerSeries.C b := by
    intro b
    rw [RingHom.comp_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, σC]
    simp
  have h1 : σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (chr O (kindOf s (a + x.1) g) (fv D a n M x)))) = 1 := by
    rw [σC, constantCoeff_chr _ _ (constantCoeff_apply_fv a n M x), map_one]
  have h2 : σ (algebraMap (FirstStepSeriesRing O n T) R (oneAddPadicPow O ((p : ℤ_[p]) ^ x.1 * s.γ₁ g) (MvPowerSeries.X none))) =
      S3PhiSer.bs (padicIntToResidueField O) ((p : ℤ_[p]) ^ x.1 * s.γ₁ g) :=
    S3PhiSer.map_subst_X_self none (σ.comp (algebraMap (FirstStepSeriesRing O n T) R)) hC σY _
  have h3 : ∀ v : T, σ (algebraMap (FirstStepSeriesRing O n T) R (oneAddPadicPow O (γ v.1 g) (MvPowerSeries.X (some (x, v))))) = 1 := by
    intro v
    have := S3PhiSer.map_subst_X_zero (some (x, v)) (σ.comp (algebraMap (FirstStepSeriesRing O n T) R)) hC (σU _)
      ((PowerSeries.binomialSeries ℤ_[p] (γ v.1 g)).map (padicIntToResidueField O))
    rw [RingHom.comp_apply] at this
    unfold oneAddPadicPow
    rw [this, show PowerSeries.constantCoeff ((PowerSeries.binomialSeries ℤ_[p] (γ v.1 g)).map (padicIntToResidueField O)) = 1 from
      S3PhiSer.constantCoeff_mappedBinomialSeries (padicIntToResidueField O) (γ v.1 g), map_one]
  unfold deformedCharacter
  rw [map_mul, map_mul, map_mul, map_mul, map_prod, map_prod, h1, h2]
  simp only [h3, Finset.prod_const_one, mul_one, one_mul]

theorem map_familyChart_eq_zero (s : Seeds D) (a M : ℕ) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (v : TamePrime D.K)
    (hτ : s.γ₁ (tau v.1) = 0) (hφ : s.γ₁ (frob v.1) ≠ 0)
    (ex : ∃ η : Fin (n + 1) → R, ∀ x, deformedCharacterImage O s a n M T γ R x (tau v.1) = 1 + ∑ i, η i * (deformedCharacterImage O s a n M T γ R x (frob v.1) - 1) ^ i.1)
    (i : Fin (n + 1)) : σ (familyChart O s a n M T γ R v i) = 0 := by
  unfold familyChart
  split_ifs with hw
  · have hs := Classical.epsilon_spec ex
    set η := Classical.epsilon fun η : Fin (n + 1) → R => ∀ x, deformedCharacterImage O s a n M T γ R x (tau v.1) =
      1 + ∑ i, η i * (deformedCharacterImage O s a n M T γ R x (frob v.1) - 1) ^ i.1
    have hb : Function.Injective fun x : Fin (n + 1) => S3PhiSer.bs (padicIntToResidueField O) ((p : ℤ_[p]) ^ x.1 * s.γ₁ (frob v.1)) - 1 := by
      intro x y e
      by_contra hxy
      exact S3PhiSer.bs_pow_mul_ne (padicIntToResidueField O) padicIntToResidueField_p hφ (fun h => hxy (Fin.ext h)) (sub_left_injective e)
    have key : ∀ x : Fin (n + 1), ∑ i : Fin (n + 1), σ (η i) * (S3PhiSer.bs (padicIntToResidueField O) ((p : ℤ_[p]) ^ x.1 * s.γ₁ (frob v.1)) - 1) ^ i.1 = 0 := by
      intro x
      have e := congrArg σ (hs x)
      simp only [deformedCharacterImage, map_add, map_one, map_sum, map_mul, map_pow, map_sub] at e
      rw [map_deformedCharacter_eq_bs σ σY σU σC, hτ, mul_zero, S3PhiSer.mappedBinomialSeries_zero] at e
      simp only [map_deformedCharacter_eq_bs σ σY σU σC] at e
      exact (add_eq_left.1 e.symm)
    exact congrFun (S3PhiSer.eq_zero_of_vandermonde _ hb (fun i => σ (η i)) key) i
  · simp
end

end ArtinAllFieldsProofs.GrowthAtP
end
end
