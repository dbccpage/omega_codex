import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.FiniteResidues

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace RatFuncPlaceDegree

open Polynomial IsDedekindDomain Valuation WithZero RatFuncValuations RatFuncFinitePlaces

variable {k : Type} [Field k]

theorem res_none (a : RatFunc k) (ha : wv none a ≤ 1) :
    ∃ c : k, wv none (a - algebraMap k (RatFunc k) c) < 1 := by
  by_cases a0 : a = 0
  · exact ⟨0, by simp [a0]⟩
  set n := a.num with hn
  set d := a.denom with hdd
  have had : algebraMap k[X] (RatFunc k) n / algebraMap k[X] (RatFunc k) d = a :=
    RatFunc.num_div_denom a
  have hd0' : d ≠ 0 := RatFunc.denom_ne_zero a
  have hd0 : algebraMap k[X] (RatFunc k) d ≠ 0 := by simpa using hd0'
  have hn0 : n ≠ 0 := RatFunc.num_ne_zero a0
  have hle : n.natDegree ≤ d.natDegree := by
    rw [← had, map_div₀, wv_none_polynomial_eq_exp_natDegree hn0, wv_none_polynomial_eq_exp_natDegree hd0', ← exp_sub, ← exp_zero,
      exp_le_exp] at ha
    omega
  set c : k := if n.natDegree = d.natDegree then n.leadingCoeff else 0 with hc
  set r := n - Polynomial.C c * d with hr
  have key : a - algebraMap k (RatFunc k) c =
      algebraMap k[X] (RatFunc k) r / algebraMap k[X] (RatFunc k) d := by
    rw [eq_div_iff hd0, hr, _root_.map_sub, _root_.map_mul, sub_mul, ← had, div_mul_cancel₀ _ hd0]
    rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), Polynomial.algebraMap_apply]
    simp
  refine ⟨c, ?_⟩
  rw [key, map_div₀]
  by_cases hr0 : r = 0
  · rw [hr0]; simp
  have hlt : r.natDegree < d.natDegree := by
    by_cases he : n.natDegree = d.natDegree
    · have hcv : c = n.leadingCoeff := by simp [hc, he]
      have hc0 : c ≠ 0 := by rw [hcv]; exact leadingCoeff_ne_zero.2 hn0
      have hdeg : n.degree = (Polynomial.C c * d).degree := by
        rw [degree_C_mul hc0, degree_eq_natDegree hn0, degree_eq_natDegree hd0', he]
      have hlc : n.leadingCoeff = (Polynomial.C c * d).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_C, (RatFunc.monic_denom a).leadingCoeff, mul_one, hcv]
      have h1 := degree_sub_lt hdeg hn0 hlc
      rw [← hr] at h1
      have h2 := natDegree_lt_natDegree hr0 h1
      omega
    · have hcv : c = 0 := by simp [hc, he]
      have : r = n := by rw [hr, hcv]; simp
      rw [this]; omega
  rw [wv_none_polynomial_eq_exp_natDegree hr0, wv_none_polynomial_eq_exp_natDegree hd0', ← exp_sub, ← exp_zero, exp_lt_exp]
  omega

theorem deg_some (u : HeightOneSpectrum k[X]) : (pl (some u)).deg = (gn u).natDegree := by
  unfold B.HPlace.deg
  have hmem : ∀ p : k[X],
      (IsScalarTower.toAlgHom k k[X] (RatFunc k)).toLinearMap p ∈ (pl (some u)).ring := by
    intro p
    show algebraMap k[X] (RatFunc k) p ∈ (wv (some u)).valuationSubring
    rw [mem_valuationSubring_iff]; exact wv_some_polynomial_le_one u p
  let N := ((pl (some u)).max).comap (pl (some u)).ring.subtype
  let ψ : k[X] →ₗ[k] (pl (some u)).ring := LinearMap.codRestrict _ _ hmem
  let φ : k[X] →ₗ[k] (pl (some u)).ring ⧸ N := N.mkQ ∘ₗ ψ
  have hmN : ∀ x : (pl (some u)).ring, x ∈ N ↔ wv (some u) x.1 < 1 := fun x =>
    (pl_valuation_isEquiv_wv (some u)).lt_one_iff_lt_one
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective N q
    have ha : wv (some u) a.1 ≤ 1 := (mem_valuationSubring_iff _ _).1 a.2
    obtain ⟨p, hp⟩ := res_some u a.1 ha
    refine ⟨p, ?_⟩
    show Submodule.Quotient.mk (ψ p) = Submodule.Quotient.mk a
    rw [Submodule.Quotient.eq, hmN]
    show wv (some u) (algebraMap k[X] (RatFunc k) p - a.1) < 1
    rw [Valuation.map_sub_swap]; exact hp
  have hker : LinearMap.ker φ = (u.asIdeal).restrictScalars k := by
    ext p
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    show Submodule.Quotient.mk (ψ p) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, hmN]
    exact wv_some_polynomial_lt_one_iff u p
  rw [← (φ.quotKerEquivOfSurjective hsurj).finrank_eq,
    (Submodule.quotEquivOfEq _ _ hker).finrank_eq,
    (Submodule.Quotient.restrictScalarsEquiv k u.asIdeal).finrank_eq]
  have h := finrank_quotient_span_eq_natDegree (K := k) (f := gn u)
  rw [span_primeGenerator_eq_asIdeal] at h
  exact h

theorem deg_none : (pl (none : Option (HeightOneSpectrum k[X]))).deg = 1 := by
  unfold B.HPlace.deg
  have hmem : ∀ c : k, Algebra.linearMap k (RatFunc k) c ∈
      (pl (none : Option (HeightOneSpectrum k[X]))).ring := fun c =>
    (pl (none : Option (HeightOneSpectrum k[X]))).2.1 c
  let N := ((pl (none : Option (HeightOneSpectrum k[X]))).max).comap
    (pl (none : Option (HeightOneSpectrum k[X]))).ring.subtype
  let ψ : k →ₗ[k] (pl (none : Option (HeightOneSpectrum k[X]))).ring :=
    LinearMap.codRestrict _ _ hmem
  let φ : k →ₗ[k] (pl (none : Option (HeightOneSpectrum k[X]))).ring ⧸ N := N.mkQ ∘ₗ ψ
  have hmN : ∀ x : (pl (none : Option (HeightOneSpectrum k[X]))).ring,
      x ∈ N ↔ wv none x.1 < 1 := fun x => (pl_valuation_isEquiv_wv none).lt_one_iff_lt_one
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : wv none (algebraMap k (RatFunc k) c) < 1 :=
      (hmN _).1 ((Submodule.Quotient.mk_eq_zero N).1 hc)
    by_contra h0
    rw [wv_algebraMap_const_eq_one none c h0] at h1
    exact lt_irrefl _ h1
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective N q
    have ha : wv none a.1 ≤ 1 := (mem_valuationSubring_iff _ _).1 a.2
    obtain ⟨c, hc⟩ := res_none a.1 ha
    refine ⟨c, ?_⟩
    show Submodule.Quotient.mk (ψ c) = Submodule.Quotient.mk a
    rw [Submodule.Quotient.eq, hmN]
    show wv none (algebraMap k (RatFunc k) c - a.1) < 1
    rw [Valuation.map_sub_swap]; exact hc
  rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_self]

end RatFuncPlaceDegree
end G
end PadicSections
