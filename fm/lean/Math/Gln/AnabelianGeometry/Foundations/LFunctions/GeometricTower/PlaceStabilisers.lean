import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FixedPlaceCount

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPlaceStabilizer

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

theorem galois_pow_apply_constant_eq_pow (σ : HE.GK K) (q : ℕ)
    (hk : ∀ c : kk p K, σ (c : HE.Cl K) = (c : HE.Cl K) ^ q) (j : ℕ) (c : kk p K) :
    (σ ^ j) (c : HE.Cl K) = (c : HE.Cl K) ^ (q ^ j) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hk c]
    have h2 : ((c : HE.Cl K) ^ q) = ((c ^ q : kk p K) : HE.Cl K) := by simp
    rw [h2, ih, pow_succ]
    push_cast
    ring

theorem aut_apply_mem_compositum (ρ : HE.GK K) (Q : ℕ)
    (hk : ∀ c : kk p K, ρ (c : HE.Cl K) = (c : HE.Cl K) ^ Q) (a : LL p K) :
    ρ (a : HE.Cl K) ∈ LL p K := by
  have hle : LL p K ≤ (LL p K).map ρ.symm.toAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    intro c hc
    rw [SetLike.mem_coe, IntermediateField.mem_map]
    refine ⟨ρ c, ?_, by simp⟩
    rw [hk ⟨c, hc⟩]
    exact IntermediateField.subset_adjoin K _ (pow_mem hc Q)
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 (hle a.2)
  have : ρ (a : HE.Cl K) = y := by
    rw [← hyx]; simp
  rw [this]; exact hy

end FrobeniusPlaceStabilizer
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusPlaceStabilizer

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

def RestrictHomConstantExtension (ρ : HE.GK K) (hm : ∀ a : LL p K, ρ (a : HE.Cl K) ∈ LL p K) :
    LL p K →ₐ[K] LL p K where
  toFun a := ⟨ρ a, hm a⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp
  commutes' r := by apply Subtype.ext; simp

theorem restrictHomConstantExtension_bij (ρ : HE.GK K) (hm : ∀ a : LL p K, ρ (a : HE.Cl K) ∈ LL p K) :
    Function.Bijective (RestrictHomConstantExtension ρ hm) :=
  Algebra.IsAlgebraic.algHom_bijective _

def RestrictAutConstantExtension (ρ : HE.GK K) (hm : ∀ a : LL p K, ρ (a : HE.Cl K) ∈ LL p K) :
    LL p K ≃ₐ[K] LL p K :=
  AlgEquiv.ofBijective _ (restrictHomConstantExtension_bij ρ hm)

theorem restrictAutConstantExtension_pow (ρ : HE.GK K) (hm : ∀ a : LL p K, ρ (a : HE.Cl K) ∈ LL p K)
    (j : ℕ) (a : LL p K) :
    (((RestrictAutConstantExtension ρ hm ^ j) a : LL p K) : HE.Cl K) = (ρ ^ j) (a : HE.Cl K) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
    rfl

end FrobeniusPlaceStabilizer
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusPlaceStabilizer

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields Polynomial

variable {p : ℕ} {K : Type} [Field K]

theorem exists_pow_sub_self_eq_prod_sub_roots (N : ℕ) (hN : 2 ≤ N) (A : HE.Cl K) :
    ∃ M : Multiset (HE.Cl K), (∀ c ∈ M, c ^ N = c) ∧ A ^ N - A = (M.map (fun c => A - c)).prod := by
  set P : (HE.Cl K)[X] := X ^ N - X with hP
  have hmon : P.Monic := by
    apply monic_X_pow_sub
    rw [degree_X]; exact_mod_cast (by omega : 1 < N)
  have hne : P ≠ 0 := hmon.ne_zero
  refine ⟨P.roots, fun c hc => ?_, ?_⟩
  · have := (mem_roots hne).1 hc
    simp only [IsRoot, hP, eval_sub, eval_pow, eval_X] at this
    exact sub_eq_zero.1 this
  · have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon IsAlgClosed.card_roots_eq_natDegree
    have h2 := congrArg (eval A) h
    rw [eval_multiset_prod, Multiset.map_map] at h2
    simp only [Function.comp_def, eval_sub, eval_X, eval_C, hP, eval_pow] at h2
    exact h2.symm

theorem coe_algebraMap_const_compositum (c : kk p K) :
    ((algebraMap (kk p K) (LL p K) c : LL p K) : HE.Cl K) = (c : HE.Cl K) := rfl

theorem exists_const_valuation_sub_lt_one_of_pow (x : HPlace (kk p K) (LL p K)) (N : ℕ) (hN : 2 ≤ N)
    (hNk : ∀ c : HE.Cl K, c ^ N = c → c ∈ kk p K) (A : LL p K) (hA : A ∈ x.1)
    (hAN : x.1.valuation (A ^ N - A) < 1) :
    ∃ c : kk p K, (c : HE.Cl K) ^ N = c ∧
      x.1.valuation (A - algebraMap (kk p K) (LL p K) c) < 1 := by
  classical
  obtain ⟨M, hM, hprod⟩ := exists_pow_sub_self_eq_prod_sub_roots N hN (A : HE.Cl K)
  let r : HE.Cl K → LL p K := fun z =>
    if h : z ∈ kk p K then algebraMap (kk p K) (LL p K) ⟨z, h⟩ else 0
  have hr : ∀ c ∈ M, ((r c : LL p K) : HE.Cl K) = c := by
    intro c hc
    have hk : c ∈ kk p K := hNk c (hM c hc)
    simp only [r, dif_pos hk]
    rfl
  have hrx : ∀ c ∈ M, r c ∈ x.1 := by
    intro c hc
    have hk : c ∈ kk p K := hNk c (hM c hc)
    simp only [r, dif_pos hk]
    exact x.2.1 _
  have heq : A ^ N - A = (M.map (fun c => A - r c)).prod := by
    apply Subtype.ext
    have : (((M.map (fun c => A - r c)).prod : LL p K) : HE.Cl K) =
        ((M.map (fun c => A - r c)).map (fun z : LL p K => (z : HE.Cl K))).prod :=
      map_multiset_prod (LL p K).val _
    rw [this, Multiset.map_map]
    push_cast
    rw [hprod]
    congr 1
    apply Multiset.map_congr rfl
    intro c hc
    simp [hr c hc]
  by_contra hcon
  push Not at hcon
  have hall : ∀ c ∈ M, x.1.valuation (A - r c) = 1 := by
    intro c hc
    apply le_antisymm
    · exact (x.1.valuation_le_one_iff _).2 (x.1.sub_mem hA (hrx c hc))
    · have hk : c ∈ kk p K := hNk c (hM c hc)
      have := hcon ⟨c, hk⟩ (hM c hc)
      have hrc : r c = algebraMap (kk p K) (LL p K) ⟨c, hk⟩ := by simp only [r, dif_pos hk]
      rw [hrc]; exact this
  rw [heq, map_multiset_prod, Multiset.map_map] at hAN
  have : (M.map (x.1.valuation ∘ fun c => A - r c)).prod = 1 := by
    apply Multiset.prod_eq_one
    intro z hz
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hz
    exact hall c hc
  rw [this] at hAN
  exact lt_irrefl _ hAN

end FrobeniusPlaceStabilizer
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusPlaceStabilizer

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

theorem mem_nonunits_iff_of_ringEquiv_stable {F : Type} [Field F] (V : ValuationSubring F) (R : F ≃+* F)
    (hx : ∀ z, z ∈ V ↔ R z ∈ V) (z : F) : z ∈ V.nonunits ↔ R z ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    map_eq_zero_iff R R.injective, ← map_inv₀, ← hx]

theorem mem_comap_nonunits_iff {F : Type} [Field F] (V : ValuationSubring F) (f : K →+* F) (z : K) :
    z ∈ (V.comap f).nonunits ↔ f z ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_eq_zero_iff f f.injective, map_inv₀]

theorem pow_sub_self_mem_nonunits_of_stable (x : HPlace (kk p K) (LL p K)) (R : LL p K ≃ₐ[K] LL p K) (Q : ℕ)
    (hR : ∀ c : kk p K, ((R (algebraMap (kk p K) (LL p K) c) : LL p K) : HE.Cl K) = (c : HE.Cl K) ^ Q)
    (hx : ∀ z, z ∈ x.1 ↔ R z ∈ x.1) (N : ℕ) (hN : 2 ≤ N)
    (hNk : ∀ c : HE.Cl K, c ^ N = c → c ∈ kk p K) (a : K) (ha : a ∈ piK p K x)
    (haN : a ^ N - a ∈ (piK p K x).nonunits) : a ^ Q - a ∈ (piK p K x).nonunits := by
  set A := algebraMap K (LL p K) a with hAdef
  have hA : A ∈ x.1 := ha
  have hAN : x.1.valuation (A ^ N - A) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff]
    have := (mem_comap_nonunits_iff x.1 (algebraMap K (LL p K)) _).1 haN
    simpa [hAdef] using this
  obtain ⟨c, hcN, hc⟩ := exists_const_valuation_sub_lt_one_of_pow x N hN hNk A hA hAN
  set c' := algebraMap (kk p K) (LL p K) c with hc'
  rw [← ValuationSubring.mem_nonunits_iff] at hc
  have hRA : R A = A := R.commutes a
  have h1 : R (A - c') ∈ x.1.nonunits :=
    (mem_nonunits_iff_of_ringEquiv_stable x.1 R.toRingEquiv hx _).1 hc
  rw [map_sub, hRA] at h1
  have h2 : R c' - c' ∈ x.1.nonunits := by
    have := x.1.nonunits.sub_mem hc h1
    simpa using this
  have hfix : c ^ Q = c := by
    by_contra hne
    have he : c ^ Q - c ≠ 0 := sub_ne_zero.2 hne
    have heq : R c' - c' = algebraMap (kk p K) (LL p K) (c ^ Q - c) := by
      apply Subtype.ext
      have ec : ((R c' - c' : LL p K) : HE.Cl K) = ((R c' : LL p K) : HE.Cl K) - (c' : HE.Cl K) := rfl
      rw [ec, hR c, coe_algebraMap_const_compositum]
      push_cast
      rfl
    rw [heq, ValuationSubring.mem_nonunits_iff_or] at h2
    rcases h2 with h2 | h2
    · exact he ((map_eq_zero_iff _ (algebraMap (kk p K) (LL p K)).injective).1 h2)
    · exact h2 (by rw [← map_inv₀]; exact x.2.1 _)
  let a1 : x.1 := ⟨A, hA⟩
  let c1 : x.1 := ⟨c', x.2.1 c⟩
  obtain ⟨g, hg⟩ := sub_dvd_pow_sub_pow a1 c1 Q
  have hg' : A ^ Q - c' ^ Q = (A - c') * (g : LL p K) := congrArg Subtype.val hg
  have hcQ : c' ^ Q = c' := by rw [hc', ← map_pow, hfix]
  rw [hcQ] at hg'
  have h3 : A ^ Q - c' ∈ x.1.nonunits := by
    rw [hg', ValuationSubring.mem_nonunits_iff, map_mul]
    rw [ValuationSubring.mem_nonunits_iff] at hc
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((x.1.valuation_le_one_iff _).2 g.2)) hc
  have h4 : A ^ Q - A ∈ x.1.nonunits := by
    have := x.1.nonunits.sub_mem h3 hc
    simpa using this
  apply (mem_comap_nonunits_iff x.1 (algebraMap K (LL p K)) _).2
  simpa [hAdef] using h4

end FrobeniusPlaceStabilizer
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusPlaceStabilizer

variable {K : Type} [Field K]

theorem pow_card_residueField_sub_mem_nonunits (s : ValuationSubring K) [Fintype (IsLocalRing.ResidueField s)]
    (a : K) (ha : a ∈ s) :
    a ^ Fintype.card (IsLocalRing.ResidueField s) - a ∈ s.nonunits := by
  set a' : s := ⟨a, ha⟩
  have h : IsLocalRing.residue s (a' ^ Fintype.card (IsLocalRing.ResidueField s) - a') = 0 := by
    rw [map_sub, map_pow, FiniteField.pow_card, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff] at h
  have := (s.coe_mem_nonunits_iff (a := a' ^ Fintype.card (IsLocalRing.ResidueField s) - a')).2 h
  simpa using this

theorem residueField_pow_eq_self_of_mem_nonunits (s : ValuationSubring K) (Q : ℕ)
    (hQ : ∀ a : K, a ∈ s → a ^ Q - a ∈ s.nonunits) (y : IsLocalRing.ResidueField s) : y ^ Q = y := by
  obtain ⟨a', rfl⟩ := IsLocalRing.residue_surjective y
  have h := hQ a' a'.2
  have h2 : a' ^ Q - a' ∈ IsLocalRing.maximalIdeal s := by
    rw [← s.coe_mem_nonunits_iff]; simpa using h
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow] at h2
  exact sub_eq_zero.1 h2

theorem dvd_of_card_eq_pow_of_pow_eq_self (F : Type) [Field F] [Fintype F] (q d j : ℕ) (hq : 2 ≤ q)
    (hN : Fintype.card F = q ^ d) (hy : ∀ y : F, y ^ (q ^ j) = y) : d ∣ j := by
  have h1 : ∀ u : Fˣ, u ^ (q ^ j - 1) = 1 := by
    intro u
    apply Units.ext
    have hu : (u : F) ≠ 0 := u.ne_zero
    have hpos : 1 ≤ q ^ j := Nat.one_le_pow _ _ (by omega)
    have := hy u
    rw [show q ^ j = (q ^ j - 1) + 1 by omega, pow_succ] at this
    push_cast
    exact (mul_eq_right₀ hu).1 this
  have h2 := (FiniteField.forall_pow_eq_one_iff F (q ^ j - 1)).1 h1
  rw [hN] at h2
  have h3 := Nat.gcd_eq_left h2
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h3
  have hp1 : 1 ≤ q ^ Nat.gcd d j := Nat.one_le_pow _ _ (by omega)
  have hp2 : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
  have h4 : q ^ Nat.gcd d j = q ^ d := by omega
  have h5 := Nat.pow_right_injective hq h4
  exact Nat.gcd_eq_left_iff_dvd.1 h5

end FrobeniusPlaceStabilizer
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusPlaceStabilizer

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

theorem mem_constants_of_pow_pow_eq_self (z : HE.Cl K) (n : ℕ) (hn : 1 ≤ n) (hz : z ^ (p ^ n) = z) :
    z ∈ kk p K :=
  Subfield.subset_closure ⟨n, hn, hz⟩

theorem algebraMap_const_mem_place_below (ka : Type) [Field ka] [Fintype ka] [CharP ka p] [Algebra ka K]
    (x : HPlace (kk p K) (LL p K)) (c : ka) : algebraMap ka K c ∈ piK p K x := by
  obtain ⟨e, -, he⟩ := FiniteField.card ka p
  set z : HE.Cl K := ((algebraMap K (LL p K) (algebraMap ka K c) : LL p K) : HE.Cl K) with hzdef
  have hz : z ^ (p ^ (e : ℕ)) = z := by
    have h1 : z ^ (p ^ (e : ℕ)) =
        ((algebraMap K (LL p K) (algebraMap ka K (c ^ (p ^ (e : ℕ)))) : LL p K) : HE.Cl K) := by
      simp [hzdef, map_pow]
    rw [h1, ← he, FiniteField.pow_card]
  have hk := mem_constants_of_pow_pow_eq_self z e e.pos hz
  have heq : algebraMap K (LL p K) (algebraMap ka K c) = algebraMap (kk p K) (LL p K) ⟨z, hk⟩ :=
    Subtype.ext rfl
  show algebraMap K (LL p K) (algebraMap ka K c) ∈ x.1
  rw [heq]
  exact x.2.1 _

theorem exists_card_residueField_eq_card_pow (ka : Type) [Field ka] [Fintype ka] [CharP ka p] [Algebra ka K]
    (x : HPlace (kk p K) (LL p K)) [Fintype (IsLocalRing.ResidueField (piK p K x))] :
    ∃ r : ℕ, Fintype.card (IsLocalRing.ResidueField (piK p K x)) = Fintype.card ka ^ r := by
  let φ : ka →+* IsLocalRing.ResidueField (piK p K x) :=
    (IsLocalRing.residue (piK p K x)).comp
      ((algebraMap ka K).codRestrict (piK p K x) (algebraMap_const_mem_place_below ka x))
  let _ := φ.toAlgebra
  exact ⟨_, Module.card_eq_pow_finrank⟩

end FrobeniusPlaceStabilizer
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusPlaceStabilizer

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

theorem residueDegree_dvd_of_place_stable (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p]
    [Algebra ka K] (x : HPlace (kk p K) (LL p K)) (R : LL p K ≃ₐ[K] LL p K) (j : ℕ)
    (hR : ∀ c : kk p K, ((R (algebraMap (kk p K) (LL p K) c) : LL p K) : HE.Cl K) =
      (c : HE.Cl K) ^ (Nat.card ka ^ j))
    (hx : ∀ z, z ∈ x.1 ↔ R z ∈ x.1) (hd : 1 ≤ placeDegreeLog (Nat.card ka) (piK p K x)) :
    placeDegreeLog (Nat.card ka) (piK p K x) ∣ j := by
  classical
  have := Fintype.ofFinite ka
  set s := piK p K x with hs
  have hdef : placeDegreeLog (Nat.card ka) s = Nat.log (Nat.card ka) (Nat.card (IsLocalRing.ResidueField s)) :=
    rfl
  have hne : Nat.card (IsLocalRing.ResidueField s) ≠ 0 := by
    intro h0
    rw [hdef, h0, Nat.log_zero_right] at hd
    omega
  haveI : Finite (IsLocalRing.ResidueField s) := Nat.finite_of_card_ne_zero hne
  haveI := Fintype.ofFinite (IsLocalRing.ResidueField s)
  obtain ⟨r, hr⟩ := exists_card_residueField_eq_card_pow ka x
  have hq : Nat.card ka = Fintype.card ka := Nat.card_eq_fintype_card
  have hq2 : 2 ≤ Fintype.card ka := Fintype.one_lt_card
  have hdr : placeDegreeLog (Nat.card ka) s = r := by
    have hr' : Nat.card (IsLocalRing.ResidueField s) = Fintype.card ka ^ r := by
      rw [Nat.card_eq_fintype_card]; exact hr
    rw [hdef, hr', hq, Nat.log_pow (by omega)]
  rw [hdr] at hd ⊢
  obtain ⟨e, -, he⟩ := FiniteField.card ka p
  set N := Fintype.card ka ^ r with hNdef
  have hN2 : 2 ≤ N := by
    calc 2 ≤ Fintype.card ka := hq2
      _ = Fintype.card ka ^ 1 := (pow_one _).symm
      _ ≤ N := Nat.pow_le_pow_right (by omega) hd
  have hNk : ∀ c : HE.Cl K, c ^ N = c → c ∈ kk p K := by
    intro c hc
    refine mem_constants_of_pow_pow_eq_self c ((e : ℕ) * r) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero e.ne_zero (by omega))) ?_
    rw [pow_mul, ← he]; exact hc
  have hstep : ∀ a : K, a ∈ s → a ^ (Nat.card ka ^ j) - a ∈ s.nonunits := by
    intro a ha
    refine pow_sub_self_mem_nonunits_of_stable x R _ hR hx N hN2 hNk a ha ?_
    have := pow_card_residueField_sub_mem_nonunits s a ha
    rwa [show Fintype.card (IsLocalRing.ResidueField s) = N from hr] at this
  have hy := residueField_pow_eq_self_of_mem_nonunits s _ hstep
  rw [hq] at hy
  exact dvd_of_card_eq_pow_of_pow_eq_self (IsLocalRing.ResidueField s) (Fintype.card ka) r j hq2 hr hy

end FrobeniusPlaceStabilizer
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusPlaceStabilizer

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

def PlaceImageUnderAut (x : HPlace (kk p K) (LL p K)) (R : LL p K ≃ₐ[K] LL p K)
    (hRk : ∀ c : kk p K, ∃ c' : kk p K, R (algebraMap (kk p K) (LL p K) c) = algebraMap (kk p K) (LL p K) c') :
    HPlace (kk p K) (LL p K) :=
  ⟨x.1.comap R.toAlgHom.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      obtain ⟨c', hc'⟩ := hRk c
      show R (algebraMap (kk p K) (LL p K) c) ∈ x.1
      rw [hc']; exact x.2.1 c',
    fun htop => by
      apply x.2.2
      rw [eq_top_iff]
      intro w _
      have h1 : R.symm w ∈ x.1.comap R.toAlgHom.toRingHom := by rw [htop]; trivial
      rw [ValuationSubring.mem_comap] at h1
      have h2 : R.toAlgHom.toRingHom (R.symm w) = w := R.apply_symm_apply w
      rw [h2] at h1; exact h1⟩

theorem placeImageUnderAut_mem (x : HPlace (kk p K) (LL p K)) (R : LL p K ≃ₐ[K] LL p K) (hRk)
    (z : LL p K) : z ∈ (PlaceImageUnderAut x R hRk).1 ↔ R z ∈ x.1 := Iff.rfl

theorem placeImageUnderAut_below (x : HPlace (kk p K) (LL p K)) (R : LL p K ≃ₐ[K] LL p K) (hRk) :
    piK p K (PlaceImageUnderAut x R hRk) = piK p K x := by
  ext k
  show R (algebraMap K (LL p K) k) ∈ x.1 ↔ algebraMap K (LL p K) k ∈ x.1
  rw [R.commutes]

theorem fix_add (x : HPlace (kk p K) (LL p K)) (T : LL p K ≃ₐ[K] LL p K) (a b : ℕ)
    (ha : ∀ z, z ∈ x.1 ↔ (T ^ a) z ∈ x.1) (hb : ∀ z, z ∈ x.1 ↔ (T ^ b) z ∈ x.1) :
    ∀ z, z ∈ x.1 ↔ (T ^ (a + b)) z ∈ x.1 := by
  intro z
  rw [pow_add, AlgEquiv.mul_apply, ← ha, ← hb]

theorem place_stable_pow_mul (x : HPlace (kk p K) (LL p K)) (T : LL p K ≃ₐ[K] LL p K) (d : ℕ)
    (hd : ∀ z, z ∈ x.1 ↔ (T ^ d) z ∈ x.1) (t : ℕ) :
    ∀ z, z ∈ x.1 ↔ (T ^ (d * t)) z ∈ x.1 := by
  induction t with
  | zero => intro z; simp
  | succ t ih =>
    rw [Nat.mul_succ]
    exact fix_add x T _ _ ih hd

theorem place_stable_pow_sub (x : HPlace (kk p K) (LL p K)) (T : LL p K ≃ₐ[K] LL p K) (i k : ℕ)
    (hik : i ≤ k) (h : ∀ z, (T ^ i) z ∈ x.1 ↔ (T ^ k) z ∈ x.1) :
    ∀ z, z ∈ x.1 ↔ (T ^ (k - i)) z ∈ x.1 := by
  intro w
  have h1 := h ((T ^ i).symm w)
  rw [← pow_sub_mul_pow T hik, AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply] at h1
  exact h1

end FrobeniusPlaceStabilizer
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusPlaceStabilizer

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields FixedPlaceCountSplit

theorem powFixesPlaceIffDegreeDvd_of_fibre (hF1 : PlaceFibreCardEqDegree) : PowFixesPlaceIffDegreeDvd := by
  classical
  intro p hp ka K _ _ _ _ _ hF σ hk j hj x
  obtain ⟨hne, exists_place_above₆⟩ := hF1 p hp ka K hF
  obtain ⟨hfin, hcard, hd1⟩ := exists_place_above₆ (piK p K x) (hne x)
  set q := Nat.card ka with hqdef
  set d := placeDegreeLog q (piK p K x) with hddef
  have hm : ∀ a : LL p K, σ (a : HE.Cl K) ∈ LL p K := aut_apply_mem_compositum σ q hk
  set T := RestrictAutConstantExtension σ hm with hTdef
  have hT : ∀ (i : ℕ) (a : LL p K), (((T ^ i) a : LL p K) : HE.Cl K) = (σ ^ i) (a : HE.Cl K) :=
    fun i a => restrictAutConstantExtension_pow σ hm i a
  have hTk : ∀ (i : ℕ) (c : kk p K),
      (((T ^ i) (algebraMap (kk p K) (LL p K) c) : LL p K) : HE.Cl K) = (c : HE.Cl K) ^ (q ^ i) := by
    intro i c
    rw [hT, coe_algebraMap_const_compositum, galois_pow_apply_constant_eq_pow σ q hk]
  have hTk' : ∀ (i : ℕ) (c : kk p K), ∃ c' : kk p K,
      (T ^ i) (algebraMap (kk p K) (LL p K) c) = algebraMap (kk p K) (LL p K) c' := by
    intro i c
    refine ⟨c ^ (q ^ i), Subtype.ext ?_⟩
    rw [hTk, coe_algebraMap_const_compositum]
    push_cast; rfl
  have hfwd : ∀ i : ℕ, (∀ z, z ∈ x.1 ↔ (T ^ i) z ∈ x.1) → d ∣ i := fun i hi =>
    residueDegree_dvd_of_place_stable hp ka x (T ^ i) i (hTk i) hi hd1
  let y : ℕ → HPlace (kk p K) (LL p K) := fun i => PlaceImageUnderAut x (T ^ i) (hTk' i)
  have hy : ∀ i, y i ∈ hfin.toFinset := by
    intro i
    rw [Set.Finite.mem_toFinset]
    exact placeImageUnderAut_below x (T ^ i) (hTk' i)
  have hlt : hfin.toFinset.card < (Finset.range (d + 1)).card := by
    rw [Finset.card_range, ← Set.ncard_eq_toFinset_card _ hfin, hcard]
    omega
  obtain ⟨i, hi, k, hk', hne', heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := y) (fun i _ => hy i)
  rw [Finset.mem_range] at hi hk'
  have hyeq : ∀ a b : ℕ, y a = y b → a < b → b < d + 1 → ∀ z, z ∈ x.1 ↔ (T ^ d) z ∈ x.1 := by
    intro a b hab hlt2 hb
    have h1 : ∀ z, (T ^ a) z ∈ x.1 ↔ (T ^ b) z ∈ x.1 := by
      intro z
      rw [← placeImageUnderAut_mem x (T ^ a) (hTk' a), ← placeImageUnderAut_mem x (T ^ b) (hTk' b)]
      show z ∈ (y a).1 ↔ z ∈ (y b).1
      rw [hab]
    have h2 := place_stable_pow_sub x T a b hlt2.le h1
    have h3 := hfwd _ h2
    have h4 : b - a = d := by
      obtain ⟨t, ht⟩ := h3
      rcases t with _ | _ | t
      · omega
      · omega
      · have : d * (t + 1 + 1) ≥ 2 * d := by nlinarith
        omega
    rw [← h4]; exact h2
  have hdfix : ∀ z, z ∈ x.1 ↔ (T ^ d) z ∈ x.1 := by
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hyeq i k heq h hk'
    · exact hyeq k i heq.symm h hi
  have hC : (∀ a b : LL p K, (σ ^ j) (a : HE.Cl K) = (b : HE.Cl K) → (a ∈ x.1 ↔ b ∈ x.1)) ↔
      ∀ z, z ∈ x.1 ↔ (T ^ j) z ∈ x.1 := by
    constructor
    · intro h z
      exact h z ((T ^ j) z) (hT j z).symm
    · intro h a b hab
      have : b = (T ^ j) a := Subtype.ext (by rw [hT j a, hab])
      rw [this]; exact h a
  rw [hC]
  constructor
  · exact hfwd j
  · rintro ⟨t, rfl⟩
    exact place_stable_pow_mul x T d hdfix t

theorem holds_of_fib (hF1 : FixedPlaceCountSplit.PlaceFibreCardEqDegree) : FixedPlaceCountSplit.PowFixesPlaceIffDegreeDvd :=
  powFixesPlaceIffDegreeDvd_of_fibre hF1

end FrobeniusPlaceStabilizer
end G
end PadicSections
