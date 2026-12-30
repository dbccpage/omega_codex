import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.ResidueField
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.LieAlgebraForm
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.OrthonormalBasis
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.WeightedCorrespondence
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.BinaryQuadraticForms
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.PowerBasisFunctional
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.Herbrand
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FractionalIdeals
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteFourierExpansion
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.StableLatticesIdeals
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.KappaLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteQuotients
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FactorClasses
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.NormValuation
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.OrbitalIntegralKernel
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.SelfDualLatticeClasses
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.Products
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.UnimodularHermitianMatrices
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.NormOneIntegrality
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.TraceDual
section
open Polynomial Matrix Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices
namespace BinaryHermitianForms

section unit
variable {E : Type} [NormedField E] {q : ℕ} {p a b : E}

theorem unit_norm (hF : LF E q p) (hq : IsUnramifiedQuadratic E a b) {u : E} (hu : ‖u‖ = 1) :
    ∃ w : QuadraticBaseChange₂ a b E, QuadraticAlgebra.norm w = u := by
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField E :=
    { (inferInstance : NormedField E) with
      non_trivial := ⟨p⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  refine UnitaryTraceFormula.Fl.QuadraticNormArithmetic.exists_norm_eq_of_spectralNorm hF hq ?_
  have := spectralNorm_extends (K := E) (L := E) u
  rw [Algebra.algebraMap_self_apply] at this
  rw [this, hu]
end unit

variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}

def nK (t : K) : K := t * star t

theorem starNorm_mul (x y : K) : nK (x * y) = nK x * nK y := by
  simp only [nK, star_mul']; ring

theorem nK_ne_zero {t : K} (h : t ≠ 0) : nK t ≠ 0 :=
  mul_ne_zero h (star_ne_zero.2 h)

theorem starNorm_inv_mul {t : K} (h : t ≠ 0) : nK t⁻¹ * nK t = 1 := by
  rw [← starNorm_mul, inv_mul_cancel₀ h]; simp [nK]

theorem nK_re_add_im_mul_eq_norm (hG : Gen K F a b ω) (hfix : ∀ x : F, star (x : K) = x) (w : QuadraticBaseChange₂ a b F) :
    nK ((w.re : K) + (w.im : K) * ω) = ((QuadraticAlgebra.norm w : F) : K) := by
  obtain ⟨hq, -, h2, h3, -⟩ := hG
  simp only [nK, star_add, star_mul', hfix, h3, QuadraticAlgebra.norm_def]
  push_cast
  simp only [Algebra.algebraMap_self_apply]
  linear_combination (-(w.im : K) ^ 2) * h2

theorem exists_starNorm_eq_of_norm_eq_one (hG : Gen K F a b ω) (hfix : ∀ x : F, star (x : K) = x) {ϖ' : F} (hL : LF F q ϖ') {c : F} (hc : ‖c‖ = 1) :
    ∃ t : K, nK t = c := by
  obtain ⟨w, hw⟩ := unit_norm hL hG.1 hc
  exact ⟨_, by rw [nK_re_add_im_mul_eq_norm hG hfix, hw]⟩

theorem norm_cl (hG : Gen K F a b ω) (hfix : ∀ x : F, star (x : K) = x) {ϖ' : F} (hL : LF F q ϖ') {c : F} (hc : c ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ ((c : K) = nK t ∨ (c : K) = ϖ' * nK t) := by
  have hp0 : ϖ' ≠ 0 := hL.ne
  have hpK : (ϖ' : K) ≠ 0 := by simpa using hp0
  have hcK : (c : K) ≠ 0 := by simpa using hc
  obtain ⟨z, hz⟩ := UnitaryTraceFormula.IntegralClosureIndex.exists_val hL hc
  have key : ∀ m : ℤ, ‖c * ϖ' ^ (-m)‖ = 1 → ∃ t : K, t ≠ 0 ∧ (c : K) = (ϖ' : K) ^ m * nK t := by
    intro m hm
    obtain ⟨t, ht⟩ := exists_starNorm_eq_of_norm_eq_one hG hfix hL hm
    have hu : (((c * ϖ' ^ (-m) : F)) : K) = c * (ϖ' : K) ^ (-m) := by push_cast; rfl
    refine ⟨t, ?_, ?_⟩
    · rintro rfl
      have h0 : nK (0 : K) = 0 := by simp [nK]
      rw [h0, hu] at ht
      exact mul_ne_zero hcK (zpow_ne_zero _ hpK) ht.symm
    · rw [ht, hu, _root_.zpow_neg]
      field_simp
  have hnp : ‖ϖ'‖ ≠ 0 := by simpa using hp0
  have nm : ∀ m : ℤ, z = m → ‖c * ϖ' ^ (-m)‖ = 1 := by
    rintro m rfl
    rw [norm_mul, norm_zpow, hz, _root_.zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hnp)]
  have pw : ∀ m : ℤ, (ϖ' : K) ^ (2 * m) = nK ((ϖ' : K) ^ m) := by
    intro m
    have hs : star ((ϖ' : K) ^ m) = (ϖ' : K) ^ m := by rw [star_zpow₀, hfix]
    rw [nK, hs, two_mul, zpow_add₀ hpK]
  obtain ⟨t, ht0, ht⟩ := key z (nm z rfl)
  rcases Int.even_or_odd' z with ⟨m, rfl | rfl⟩
  · refine ⟨(ϖ' : K) ^ m * t, mul_ne_zero (zpow_ne_zero _ hpK) ht0, Or.inl ?_⟩
    rw [ht, starNorm_mul, pw]
  · refine ⟨(ϖ' : K) ^ m * t, mul_ne_zero (zpow_ne_zero _ hpK) ht0, Or.inr ?_⟩
    rw [ht, starNorm_mul, zpow_add₀ hpK, zpow_one, pw]
    ring

theorem rep_one (hG : Gen K F a b ω) (hfix : ∀ x : F, star (x : K) = x) {ϖ' : F} (hL : LF F q ϖ')
    {τ : K} (hτ : τ + star τ = 1) {c₁ c₂ : F} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    ∃ x y : K, nK x * c₁ + nK y * c₂ = 1 := by
  have hpK : (ϖ' : K) ≠ 0 := by simpa using hL.ne
  obtain ⟨t₁, n₁, e₁⟩ := norm_cl hG hfix hL h₁
  obtain ⟨t₂, n₂, e₂⟩ := norm_cl hG hfix hL h₂
  have h0 : nK (0 : K) = 0 := by simp [nK]
  rcases e₁ with e₁ | e₁
  · exact ⟨t₁⁻¹, 0, by rw [e₁, h0, zero_mul, add_zero, starNorm_inv_mul n₁]⟩
  rcases e₂ with e₂ | e₂
  · exact ⟨0, t₂⁻¹, by rw [e₂, h0, zero_mul, zero_add, starNorm_inv_mul n₂]⟩
  obtain ⟨s, hs⟩ := exists_starNorm_eq_of_norm_eq_one hG hfix hL (c := -1) (by simp)
  have hs' : nK s = -1 := by rw [hs]; simp
  set x : K := ((ϖ' : K)⁻¹ - 1) * τ with hx
  have hsx : star ((ϖ' : K)⁻¹ - 1) = (ϖ' : K)⁻¹ - 1 := by
    rw [star_sub, star_inv₀, hfix, star_one]
  have hT : x + star x = (ϖ' : K)⁻¹ - 1 := by
    rw [hx, star_mul', hsx, ← mul_add, hτ, mul_one]
  have hN : nK (x + 1) + nK (s * x) = (ϖ' : K)⁻¹ := by
    rw [starNorm_mul, hs']
    simp only [nK, star_add, star_one]
    linear_combination hT
  refine ⟨(x + 1) * t₁⁻¹, s * x * t₂⁻¹, ?_⟩
  rw [e₁, e₂, starNorm_mul, starNorm_mul (s * x)]
  have i₁ := starNorm_inv_mul n₁
  have i₂ := starNorm_inv_mul n₂
  calc _ = (ϖ' : K) * (nK (x + 1) * (nK t₁⁻¹ * nK t₁) + nK (s * x) * (nK t₂⁻¹ * nK t₂)) := by ring
    _ = _ := by rw [i₁, i₂, mul_one, mul_one, hN, mul_inv_cancel₀ hpK]

section herm
variable {V : Type} [AddCommGroup V] [Module K V] {H : V → V →ₗ[K] K}

theorem H_add (hs : ∀ x y, star (H x y) = H y x) (x y z : V) : H (x + y) z = H x z + H y z := by
  rw [← hs z, map_add, star_add, hs, hs]

theorem H_smul (hs : ∀ x y, star (H x y) = H y x) (c : K) (x z : V) : H (c • x) z = star c * H x z := by
  rw [← hs z, map_smul, smul_eq_mul, star_mul', hs]

theorem spectralExpansionFamily_aniso {τ : K} (hτ : τ + star τ = 1) (hs : ∀ x y, star (H x y) = H y x) (hn : ∀ x, (∀ y, H x y = 0) → x = 0)
    [Nontrivial V] : ∃ v, H v v ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have : ∃ y, H x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (hn x h)
  obtain ⟨y, hy⟩ := this
  have e1 : H x ((τ / H x y) • y) = τ := by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]
  have e2 : H ((τ / H x y) • y) x = star τ := by rw [← hs x, e1]
  have h1 := hc (x + (τ / H x y) • y)
  rw [H_add hs, map_add, map_add, hc x, hc ((τ / H x y) • y), e1, e2, zero_add, add_zero, hτ] at h1
  exact one_ne_zero h1

def HermitianRestriction (H : V → V →ₗ[K] K) (S : Submodule K V) : S → S →ₗ[K] K := fun x => (H x).comp S.subtype

theorem Hr_apply_eq_form (S : Submodule K V) (x y : S) : HermitianRestriction H S x y = H x y := rfl

theorem star_Hr (hs : ∀ x y, star (H x y) = H y x) (S : Submodule K V) (x y : S) : star (HermitianRestriction H S x y) = HermitianRestriction H S y x := hs _ _

theorem Hr_ker_nondegenerate (hs : ∀ x y, star (H x y) = H y x) (hn : ∀ x, (∀ y, H x y = 0) → x = 0) {v : V} (hv : H v v ≠ 0)
    (x : LinearMap.ker (H v)) (hx : ∀ y, HermitianRestriction H _ x y = 0) : x = 0 := by
  have hxv : H x v = 0 := by
    rw [← hs v x, LinearMap.mem_ker.1 x.2, star_zero]
  refine Subtype.ext (hn x fun z => ?_)
  have hm : z - (H v z / H v v) • v ∈ LinearMap.ker (H v) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  have h1 := hx ⟨_, hm⟩
  rw [Hr_apply_eq_form] at h1
  simp only [map_sub, map_smul, hxv, smul_zero, sub_zero] at h1
  exact h1

theorem fr_ker [FiniteDimensional K V] {v : V} (hv : H v v ≠ 0) : finrank K (LinearMap.ker (H v)) + 1 = finrank K V := by
  have hsurj : Function.Surjective (H v) := fun c => ⟨(c / H v v) • v, by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (H v)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_self] at h1
  omega

theorem ex_one [FiniteDimensional K V] (hG : Gen K F a b ω) (hm : ∀ x : K, x ∈ F ↔ star x = x) {ϖ' : F} (hL : LF F q ϖ')
    {τ : K} (hτ : τ + star τ = 1) (hs : ∀ x y, star (H x y) = H y x) (hn : ∀ x, (∀ y, H x y = 0) → x = 0)
    (h2 : 2 ≤ finrank K V) : ∃ v, H v v = 1 := by
  have hfix : ∀ x : F, star (x : K) = x := fun x => (hm _).1 x.2
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨v₁, h₁⟩ := spectralExpansionFamily_aniso hτ hs hn
  have hf := fr_ker h₁
  haveI : Nontrivial (LinearMap.ker (H v₁)) := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨v₂, h₂⟩ := spectralExpansionFamily_aniso hτ (star_Hr hs _) (Hr_ker_nondegenerate hs hn h₁)
  rw [Hr_apply_eq_form] at h₂
  have m₁ : H v₁ v₁ ∈ F := (hm _).2 (hs _ _)
  have m₂ : H v₂ v₂ ∈ F := (hm _).2 (hs _ _)
  obtain ⟨x, y, e⟩ := rep_one (c₁ := ⟨_, m₁⟩) (c₂ := ⟨_, m₂⟩) hG hfix hL hτ (fun h => h₁ (congrArg Subtype.val h))
    (fun h => h₂ (congrArg Subtype.val h))
  have o₁ : H v₁ v₂ = 0 := LinearMap.mem_ker.1 v₂.2
  have o₂ : H v₂ v₁ = 0 := by rw [← hs, o₁, star_zero]
  refine ⟨x • v₁ + y • (v₂ : V), ?_⟩
  rw [H_add hs, H_smul hs, H_smul hs, map_add, map_add, map_smul, map_smul, map_smul, map_smul, o₁, o₂, ← e]
  simp only [nK, smul_eq_mul]
  ring

theorem step {n : ℕ} [FiniteDimensional K V] {ϖ' : K} (hne : ϖ' ≠ 1) (hs : ∀ x y, star (H x y) = H y x) {v : V} {d : K} (hv : H v v = d) (hd0 : d ≠ 0)
    (hd : d = 1 ∨ d = ϖ') (hdn : d = ϖ' → n = 0) (e : Basis (Fin n) K (LinearMap.ker (H v))) (D : Fin n → K)
    (h1 : ∀ i j, HermitianRestriction H _ (e i) (e j) = if i = j then D i else 0) (h2 : ∀ i, D i = 1 ∨ D i = ϖ') (h3 : ∀ i j, D i = ϖ' → D j = ϖ' → i = j) :
    ∃ (e : Basis (Fin (n + 1)) K V) (D : Fin (n + 1) → K), (∀ i j, H (e i) (e j) = if i = j then D i else 0) ∧
      (∀ i, D i = 1 ∨ D i = ϖ') ∧ ∀ i j, D i = ϖ' → D j = ϖ' → i = j := by
  have hv0 : H v v ≠ 0 := hv ▸ hd0
  refine ⟨Basis.mkFinCons v e ?_ ?_, Fin.cons d D, ?_, ?_, ?_⟩
  · intro c x hx h
    have h4 := congrArg (H v) h
    rw [map_add, map_smul, LinearMap.mem_ker.1 hx, add_zero, map_zero, smul_eq_mul] at h4
    exact (mul_eq_zero.1 h4).resolve_right hv0
  · intro z
    refine ⟨-(H v z / H v v), ?_⟩
    rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hv0, add_neg_cancel]
  · intro i j
    rw [Basis.coe_mkFinCons]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hv
    · have : H v (e j) = 0 := LinearMap.mem_ker.1 (e j).2
      rw [if_neg (Fin.succ_ne_zero j).symm]
      simpa using this
    · have : H (e i) v = 0 := by rw [← hs v, LinearMap.mem_ker.1 (e i).2, star_zero]
      rw [if_neg (Fin.succ_ne_zero i)]
      simpa using this
    · have := h1 i j
      rw [Hr_apply_eq_form] at this
      simpa using this
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hd
    · simpa using h2 i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · intro hi hj
      have := hdn (by simpa using hi)
      subst this
      exact j.elim0
    · intro hi hj
      have := hdn (by simpa using hj)
      subst this
      exact i.elim0
    · intro hi hj
      have := h3 i j (by simpa using hi) (by simpa using hj)
      rw [this]

end herm

theorem cl (hG : Gen K F a b ω) (hm : ∀ x : K, x ∈ F ↔ star x = x) {ϖ' : F} (hL : LF F q ϖ') {τ : K} (hτ : τ + star τ = 1)
    (hne : (ϖ' : K) ≠ 1) (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (H : V → V →ₗ[K] K),
    finrank K V = n → (∀ x y, star (H x y) = H y x) → (∀ x, (∀ y, H x y = 0) → x = 0) →
    ∃ (e : Basis (Fin n) K V) (D : Fin n → K), (∀ i j, H (e i) (e j) = if i = j then D i else 0) ∧
      (∀ i, D i = 1 ∨ D i = (ϖ' : K)) ∧ ∀ i j, D i = (ϖ' : K) → D j = (ϖ' : K) → i = j := by
  have hfix : ∀ x : F, star (x : K) = x := fun x => (hm _).1 x.2
  have hpK : (ϖ' : K) ≠ 0 := by simpa using hL.ne
  induction n with
  | zero =>
    intro V _ _ _ H hr hs hn
    exact ⟨Module.finBasisOfFinrankEq K V hr, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ H hr hs hn
    have : ∃ v d, H v v = d ∧ d ≠ 0 ∧ (d = 1 ∨ d = (ϖ' : K)) ∧ (d = (ϖ' : K) → n = 0) := by
      by_cases h0 : n = 0
      · subst h0
        haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
        obtain ⟨v₀, h₀⟩ := spectralExpansionFamily_aniso hτ hs hn
        have m₀ : H v₀ v₀ ∈ F := (hm _).2 (hs _ _)
        obtain ⟨t, ht, e⟩ := norm_cl (c := ⟨_, m₀⟩) hG hfix hL (fun h => h₀ (congrArg Subtype.val h))
        have e' : H (t⁻¹ • v₀) (t⁻¹ • v₀) = nK t⁻¹ * H v₀ v₀ := by
          rw [H_smul hs, map_smul, smul_eq_mul, nK]; ring
        have ii := starNorm_inv_mul ht
        change H v₀ v₀ = _ ∨ H v₀ v₀ = _ at e
        rcases e with e | e
        · exact ⟨t⁻¹ • v₀, 1, by rw [e', e, ii], one_ne_zero, Or.inl rfl, fun _ => rfl⟩
        · refine ⟨t⁻¹ • v₀, ϖ', ?_, hpK, Or.inr rfl, fun _ => rfl⟩
          rw [e', e]
          linear_combination (ϖ' : K) * ii
      · obtain ⟨v, hv⟩ := ex_one hG hm hL hτ hs hn (by omega)
        exact ⟨v, 1, hv, one_ne_zero, Or.inl rfl, fun h => absurd h.symm hne⟩
    obtain ⟨v, d, hv, hd0, hd, hdn⟩ := this
    have hv0 : H v v ≠ 0 := hv ▸ hd0
    have hf := fr_ker hv0
    obtain ⟨e, D, h1, h2, h3⟩ := ih _ (HermitianRestriction H (LinearMap.ker (H v))) (by omega) (star_Hr hs _) (Hr_ker_nondegenerate hs hn hv0)
    exact step hne hs hv hd0 hd hdn e D h1 h2 h3

end BinaryHermitianForms
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices UnitaryTraceFormula.IntegralClosureIndex DotProductLattice
namespace BinaryHermitianForms
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
  {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂] {l₁ : A₁ →ₗ[F] F} {l₂ : A₂ →ₗ[F] F} {N d : ℕ}

section herm
variable {V : Type} [AddCommGroup V] [Module K V] {H : V → V →ₗ[K] K}

theorem H_zero (hs : ∀ x y, star (H x y) = H y x) (z : V) : H 0 z = 0 := by
  have := H_smul hs 0 0 z
  simpa using this

theorem H_sum (hs : ∀ x y, star (H x y) = H y x) {ι : Type} (t : Finset ι) (f : ι → V) (z : V) :
    H (∑ i ∈ t, f i) z = ∑ i ∈ t, H (f i) z := by
  induction t using Finset.induction_on with
  | empty => simp [H_zero hs]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, H_add hs, ih]

theorem H_expand (hs : ∀ x y, star (H x y) = H y x) (e : Basis (Fin d) K V) (D : Fin d → K)
    (ho : ∀ i j, H (e i) (e j) = if i = j then D i else 0) (x y : V) :
    H x y = ∑ i, star (e.repr x i) * D i * e.repr y i := by
  have hy : ∀ i, H (e i) y = D i * e.repr y i := fun i => by
    conv_lhs => rw [← e.sum_repr y]
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, ho, if_pos rfl, smul_eq_mul, mul_comm]
    · intro j _ hj
      rw [map_smul, ho, if_neg hj.symm, smul_zero]
    · simp
  conv_lhs => rw [← e.sum_repr x]
  rw [H_sum hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H_smul hs, hy, mul_assoc]

theorem exists_basis_of_orthonormal [FiniteDimensional K V] (hs : ∀ x y, star (H x y) = H y x) (hr : finrank K V = d) (w : Fin d → V)
    (ho : ∀ i j, H (w i) (w j) = if i = j then 1 else 0) : ∃ e : Basis (Fin d) K V, ⇑e = w := by
  have hli : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (H (w i)) hg
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h1
    · simpa [ho] using h1
    · intro j _ hj
      rw [map_smul, ho, if_neg hj.symm, smul_zero]
    · simp
  haveI : Nonempty (Fin d) ∨ True := Or.inr trivial
  by_cases hd : d = 0
  · subst hd
    exact ⟨Module.finBasisOfFinrankEq K V hr, funext fun i => i.elim0⟩
  · haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hr]), coe_basisOfLinearIndependentOfCardEqFinrank hli _⟩
end herm

def HermitianFormOfMatrix (C : Matrix (Fin N) (Fin d) K) (x : Fin d → K) : (Fin d → K) →ₗ[K] K where
  toFun y := star (C *ᵥ x) ⬝ᵥ (C *ᵥ y)
  map_add' y z := by simp [mulVec_add, dotProduct_add]
  map_smul' c y := by simp [mulVec_smul, dotProduct_smul]

theorem HH_eq_star_mulVec_dotProduct (C : Matrix (Fin N) (Fin d) K) (x y : Fin d → K) : HermitianFormOfMatrix C x y = star (C *ᵥ x) ⬝ᵥ (C *ᵥ y) := rfl

theorem star_dot (u v : Fin N → K) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp [dotProduct, star_sum, mul_comm]

theorem star_HH (C : Matrix (Fin N) (Fin d) K) (x y : Fin d → K) : star (HermitianFormOfMatrix C x y) = HermitianFormOfMatrix C y x := star_dot _ _

section coord
variable (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω)
include hU hL hF hG

theorem coord_zero {u v : F} (h : (u : K) + (v : K) * ω = 0) : u = 0 ∧ v = 0 := by
  have hgt : 1 < ‖ϖ'⁻¹‖ := by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hL.ne)).2 hL.lt
  have hp := hL.ne
  have key : ∀ c : F, ‖c * u‖ ≤ 1 ∧ ‖c * v‖ ≤ 1 := fun c => by
    refine nk hU hL hF hG _ _ ?_
    have : (((c * u : F)) : K) + ((c * v : F) : K) * ω = (c : K) * ((u : K) + (v : K) * ω) := by push_cast; ring
    rw [this, h]; simp
  constructor
  · by_contra hu
    have := (key (ϖ'⁻¹ * u⁻¹)).1
    rw [mul_assoc, inv_mul_cancel₀ hu, mul_one] at this
    exact absurd this (not_le.2 hgt)
  · by_contra hv
    have := (key (ϖ'⁻¹ * v⁻¹)).2
    rw [mul_assoc, inv_mul_cancel₀ hv, mul_one] at this
    exact absurd this (not_le.2 hgt)

end coord

def kk (ω : K) (bas : Basis (Fin d) F A₁) : QuadraticBaseChange₂ a b A₁ →ₗ[F] (Fin d → K) where
  toFun u i := ((bas.equivFun u.re i : F) : K) + ((bas.equivFun u.im i : F) : K) * ω
  map_add' x y := by
    ext i
    simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    ring
  map_smul' c x := by
    ext i
    simp [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, Subfield.smul_def]
    ring

theorem kk_apply_eq_re_add_im_mul (bas : Basis (Fin d) F A₁) (u : QuadraticBaseChange₂ a b A₁) (i : Fin d) :
    kk ω bas u i = ((bas.equivFun u.re i : F) : K) + ((bas.equivFun u.im i : F) : K) * ω := rfl

theorem kk_omega_mul (hG : Gen K F a b ω) (bas : Basis (Fin d) F A₁) (u : QuadraticBaseChange₂ a b A₁) :
    kk ω bas ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A₁) * u) = ω • kk ω bas u := by
  ext i
  rw [omF, Pi.smul_apply, kk_apply_eq_re_add_im_mul, kk_apply_eq_re_add_im_mul, smul_eq_mul]
  simp only [← Algebra.smul_def, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-((bas.equivFun u.im i : F) : K)) * hG.2.2.1

theorem kk_bijective (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω) (bas : Basis (Fin d) F A₁) :
    Function.Bijective (kk ω bas : QuadraticBaseChange₂ a b A₁ → Fin d → K) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 := fun i => coord_zero hU hL hF hG (congrFun hu i)
    have e1 : bas.equivFun u.re = 0 := funext fun i => (h1 i).1
    have e2 : bas.equivFun u.im = 0 := funext fun i => (h1 i).2
    refine QuadraticAlgebra.ext ?_ ?_
    · simpa using e1
    · simpa using e2
  · intro x
    choose s t e using fun i => hG.2.2.2.2 (x i)
    refine ⟨⟨bas.equivFun.symm s, bas.equivFun.symm t⟩, ?_⟩
    ext i
    rw [kk_apply_eq_re_add_im_mul, e i]
    show ((bas.equivFun (bas.equivFun.symm s) i : F) : K) + ((bas.equivFun (bas.equivFun.symm t) i : F) : K) * ω = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def kE (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω) (bas : Basis (Fin d) F A₁) :
    QuadraticBaseChange₂ a b A₁ ≃ₗ[F] (Fin d → K) := LinearEquiv.ofBijective (kk ω bas) (kk_bijective hU hL hF hG bas)

section ps
variable {Ps : QuadraticBaseChange₂ a b A₁ →ₗ[F] (Fin N → K)}

def ι₁ (a b : F) (A₁ : Type) [CommRing A₁] [Algebra F A₁] : A₁ →ₗ[F] QuadraticBaseChange₂ a b A₁ where
  toFun x := ⟨x, 0⟩
  map_add' x y := by ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  map_smul' c x := by ext <;> simp [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul]

def FirstFactorCoordinateMatrix (Ps : QuadraticBaseChange₂ a b A₁ →ₗ[F] (Fin N → K)) (bas : Basis (Fin d) F A₁) : Matrix (Fin N) (Fin d) K :=
  Matrix.of fun k i => Ps ⟨bas i, 0⟩ k

theorem Ps_re (bas : Basis (Fin d) F A₁) (x : A₁) : Ps ⟨x, 0⟩ = ∑ i, ((bas.equivFun x i : F) : K) • fun k => FirstFactorCoordinateMatrix Ps bas k i := by
  have h1 : (Ps ∘ₗ ι₁ a b A₁) x = ∑ i, (bas.equivFun x i) • (Ps ∘ₗ ι₁ a b A₁) (bas i) := by
    conv_lhs => rw [← bas.sum_equivFun x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  exact h1

theorem Ps_C (hW : ∀ u, Ps ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A₁) * u) = ω • Ps u) (bas : Basis (Fin d) F A₁) (u : QuadraticBaseChange₂ a b A₁) :
    Ps u = FirstFactorCoordinateMatrix Ps bas *ᵥ kk ω bas u := by
  have e : u = ⟨u.re, 0⟩ + (⟨0, 1⟩ : QuadraticBaseChange₂ a b A₁) * ⟨u.im, 0⟩ := by
    rw [omF]; ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  conv_lhs => rw [e]
  rw [map_add, hW, Ps_re bas, Ps_re bas]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct, kk_apply_eq_re_add_im_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end ps

end BinaryHermitianForms
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices UnitaryTraceFormula.IntegralClosureIndex DotProductLattice
namespace BinaryHermitianForms
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
  {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂] {l₁ : A₁ →ₗ[F] F} {l₂ : A₂ →ₗ[F] F} {N : ℕ}
  {X₁ : A₁} {X₂ : A₂} {X' : Matrix (Fin N) (Fin N) K} {h : A₁ × A₂} {φ : QuadraticBaseChange₂ a b (A₁ × A₂) ≃ₗ[F] (Fin N → K)}

theorem mk_zero_im_mul {A : Type} [CommRing A] [Algebra F A] (x : A) (w : QuadraticBaseChange₂ a b A) : (⟨x, 0⟩ : QuadraticBaseChange₂ a b A) * w = ⟨x * w.re, x * w.im⟩ := by
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

def FirstFactorCoordinates (φ : QuadraticBaseChange₂ a b (A₁ × A₂) ≃ₗ[F] (Fin N → K)) : QuadraticBaseChange₂ a b A₁ →ₗ[F] (Fin N → K) := φ.toLinearMap ∘ₗ jj a b A₁ A₂

theorem Ps_apply (u : QuadraticBaseChange₂ a b A₁) : FirstFactorCoordinates φ u = φ (jj a b A₁ A₂ u) := rfl

theorem firstFactorCoordinates_omega_mul (hf : Frm ω ((X₁, X₂) : A₁ × A₂) (l₁.coprod l₂) X' h φ) (u : QuadraticBaseChange₂ a b A₁) :
    FirstFactorCoordinates φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A₁) * u) = ω • FirstFactorCoordinates φ u := by
  rw [Ps_apply, ← omega_mul_jj, hf.mulW]; rfl

theorem Ps_form (hf : Frm ω ((X₁, X₂) : A₁ × A₂) (l₁.coprod l₂) X' h φ) (u v : QuadraticBaseChange₂ a b A₁) :
    star (FirstFactorCoordinates φ u) ⬝ᵥ FirstFactorCoordinates φ v = lamK ω l₁ ((⟨h.1, 0⟩ : QuadraticBaseChange₂ a b A₁) * star u * v) := by
  rw [Ps_apply, Ps_apply, hf.form, mk_mul_star_jj_mul_jj, functional_firstFactorInclusion]

theorem Ps_ker (hf : Frm ω ((X₁, X₂) : A₁ × A₂) (l₁.coprod l₂) X' h φ) {Q : F[X]} (hQ : aeval X₁ Q = 0) (u : QuadraticBaseChange₂ a b A₁) :
    aeval X' (Q.map F.subtype) *ᵥ FirstFactorCoordinates φ u = 0 := by
  rw [Ps_apply, ← frm_poly hf.mulX, aeval_pair, hQ, mk_zero_im_mul]
  have : (⟨(0, aeval X₂ Q) * (jj a b A₁ A₂ u).re, (0, aeval X₂ Q) * (jj a b A₁ A₂ u).im⟩ : QuadraticBaseChange₂ a b (A₁ × A₂)) = 0 := by
    refine QuadraticAlgebra.ext ?_ ?_
    · exact Prod.ext (by simp [re_jj]) (by simp [re_jj])
    · exact Prod.ext (by simp [im_jj]) (by simp [im_jj])
  rw [this, map_zero]

theorem Ps_range (hf : Frm ω ((X₁, X₂) : A₁ × A₂) (l₁.coprod l₂) X' h φ) {Q : F[X]} (hQ : aeval X₁ Q = 0)
    (ht : IsUnit (aeval X₂ Q)) {w : Fin N → K} (hw : aeval X' (Q.map F.subtype) *ᵥ w = 0) : ∃ u, FirstFactorCoordinates φ u = w := by
  have h1 := frm_poly hf.mulX Q (φ.symm w)
  rw [LinearEquiv.apply_symm_apply, hw, aeval_pair, hQ, mk_zero_im_mul] at h1
  have h2 := φ.injective (h1.trans (map_zero φ).symm)
  have h3 := congrArg (fun z => z.re.2) h2
  have h4 := congrArg (fun z => z.im.2) h2
  have h5 : (φ.symm w).re.2 = 0 := (ht.mul_right_eq_zero).1 h3
  have h6 : (φ.symm w).im.2 = 0 := (ht.mul_right_eq_zero).1 h4
  refine ⟨⟨(φ.symm w).re.1, (φ.symm w).im.1⟩, ?_⟩
  have : jj a b A₁ A₂ ⟨(φ.symm w).re.1, (φ.symm w).im.1⟩ = φ.symm w := by
    refine QuadraticAlgebra.ext ?_ ?_
    · exact Prod.ext rfl h5.symm
    · exact Prod.ext rfl h6.symm
  rw [Ps_apply, this, LinearEquiv.apply_symm_apply]

theorem eq_zero_of_forall_functional_mul_eq_zero (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω)
    (hnd : ∀ y : A₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0) {w : QuadraticBaseChange₂ a b A₁} (hw : ∀ z, lamK ω l₁ (w * z) = 0) : w = 0 := by
  have key : ∀ x, l₁ (w.re * x) = 0 ∧ l₁ (w.im * x) = 0 := fun x => by
    have h1 := hw ⟨x, 0⟩
    have e : w * (⟨x, 0⟩ : QuadraticBaseChange₂ a b A₁) = ⟨w.re * x, w.im * x⟩ := by
      rw [mul_comm, mk_zero_im_mul, mul_comm x, mul_comm x]
    rw [e] at h1
    exact coord_zero hU hL hF hG h1
  refine QuadraticAlgebra.ext ?_ ?_
  · by_contra hc
    obtain ⟨x, hx⟩ := hnd _ hc
    exact hx (by rw [mul_comm]; exact (key x).1)
  · by_contra hc
    obtain ⟨x, hx⟩ := hnd _ hc
    exact hx (by rw [mul_comm]; exact (key x).2)

theorem core (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hϖ : (ϖ' : K) = ϖ) (hL : LF F q ϖ') (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω)
    (hnd : ∀ y : A₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0) [FiniteDimensional F A₁] [IsReduced A₁] {Q : F[X]}
    (bas : Basis (Fin (Q.map F.subtype).natDegree) F A₁) (hQ : aeval X₁ Q = 0) (ht : IsUnit (aeval X₂ Q)) (hh : (A₁ × A₂)ˣ)
    (hf : Frm ω ((X₁, X₂) : A₁ × A₂) (l₁.coprod l₂) X' (hh : A₁ × A₂) φ) :
    hermitianKappaSign (Q.map F.subtype) X' = eps (a := a) (b := b) q l₁ (hh : A₁ × A₂).1 := by
  have := hU.ultra
  set d := (Q.map F.subtype).natDegree with hd
  let c : A₁ˣ := Units.map (RingHom.fst A₁ A₂).toMonoidHom hh
  have hc : (c : A₁) = (hh : A₁ × A₂).1 := rfl
  rw [← hc]
  have hW := firstFactorCoordinates_omega_mul hf
  let C := FirstFactorCoordinateMatrix (FirstFactorCoordinates φ) bas
  let κ := kE (a := a) (b := b) hU hL hF hG bas
  have hκ : ∀ u, κ u = kk ω bas u := fun u => rfl
  have hPC : ∀ u, FirstFactorCoordinates φ u = C *ᵥ κ u := fun u => Ps_C hW bas u
  have hs := star_HH C
  have hH : ∀ u v, HermitianFormOfMatrix C (κ u) (κ v) = lamK ω l₁ ((⟨(c : A₁), 0⟩ : QuadraticBaseChange₂ a b A₁) * star u * v) := fun u v => by
    rw [HH_eq_star_mulVec_dotProduct, ← hPC, ← hPC]; exact Ps_form hf u v
  have hn : ∀ x, (∀ y, HermitianFormOfMatrix C x y = 0) → x = 0 := by
    intro x hx
    obtain ⟨u, rfl⟩ := κ.surjective x
    have h1 : (⟨(c : A₁), 0⟩ : QuadraticBaseChange₂ a b A₁) * star u = 0 :=
      eq_zero_of_forall_functional_mul_eq_zero hU hL hF hG hnd fun z => by rw [← hH, hx]
    have h2 : star u = 0 := by
      have e1 : (⟨((c⁻¹ : A₁ˣ) : A₁), 0⟩ : QuadraticBaseChange₂ a b A₁) * (⟨(c : A₁), 0⟩ : QuadraticBaseChange₂ a b A₁) = 1 := by
        rw [mk_zero_im_mul]
        refine QuadraticAlgebra.ext ?_ ?_
        · simp [QuadraticAlgebra.re_one]
        · simp [QuadraticAlgebra.im_one]
      calc star u = (⟨((c⁻¹ : A₁ˣ) : A₁), 0⟩ : QuadraticBaseChange₂ a b A₁) * (⟨(c : A₁), 0⟩ : QuadraticBaseChange₂ a b A₁) * star u := by rw [e1, one_mul]
        _ = 0 := by rw [mul_assoc, h1, mul_zero]
    rw [star_eq_zero.1 h2, map_zero]
  have mk : ∀ (e : Basis (Fin d) K (Fin d → K)) (D : Fin d → K), (∀ i j, HermitianFormOfMatrix C (e i) (e j) = if i = j then D i else 0) →
      DD ω l₁ (c : A₁) D (κ.trans (e.equivFun.restrictScalars F)) := by
    intro e D ho
    refine ⟨fun u => ?_, fun u v => ?_⟩
    · show e.equivFun (κ _) = ω • e.equivFun (κ u)
      rw [hκ, kk_omega_mul hG, map_smul, hκ]
    · rw [← hH, H_expand hs e D ho]
      rfl
  have onb₁ : ∀ (e : Basis (Fin d) K (Fin d → K)), (∀ i j, HermitianFormOfMatrix C (e i) (e j) = if i = j then (1 : K) else 0) →
      ∃ B : Matrix (Fin N) (Fin d) K, Bᴴ * B = 1 ∧ aeval X' (Q.map F.subtype) * B = 0 := by
    intro e ho
    refine ⟨Matrix.of fun k j => (C *ᵥ e j) k, ?_, ?_⟩
    · ext i j
      have := ho i j
      rw [HH_eq_star_mulVec_dotProduct] at this
      rw [Matrix.one_apply, ← this]
      rfl
    · ext k j
      obtain ⟨u, hu⟩ := κ.surjective (e j)
      have h1 := congrFun (Ps_ker hf hQ u) k
      rw [hPC, hu] at h1
      exact h1
  have onb₂ : (∃ B : Matrix (Fin N) (Fin d) K, Bᴴ * B = 1 ∧ aeval X' (Q.map F.subtype) * B = 0) →
      eps (a := a) (b := b) q l₁ (c : A₁) = 1 := by
    rintro ⟨B, h1, h2⟩
    have hcol : ∀ j, ∃ u, FirstFactorCoordinates φ u = fun k => B k j := fun j => Ps_range hf hQ ht (by
      ext k
      exact congrFun (congrFun h2 k) j)
    choose u hu using hcol
    have ho : ∀ i j, HermitianFormOfMatrix C (κ (u i)) (κ (u j)) = if i = j then (1 : K) else 0 := fun i j => by
      rw [HH_eq_star_mulVec_dotProduct, ← hPC, ← hPC, hu, hu, ← Matrix.one_apply, ← h1]
      rfl
    obtain ⟨e, he⟩ := exists_basis_of_orthonormal (d := d) hs (by simp) (fun j => κ (u j)) ho
    have ho' : ∀ i j, HermitianFormOfMatrix C (e i) (e j) = if i = j then (fun _ => (1 : K)) i else 0 := fun i j => by
      rw [he]; exact ho i j
    exact eps_of_one hU hϖ hL hF hG hnd (mk e _ ho') fun _ => rfl
  have hfix : (ϖ' : K) ≠ 1 := fun e => by
    have := hL.lt
    have h2 : ‖(ϖ' : K)‖ < 1 := this
    rw [e] at h2
    simp at h2
  obtain ⟨τ, -, hτ⟩ := UnitaryTraceFormula.CayleyTransform.exists_tau hU
  obtain ⟨e, D, ho, h2, h3⟩ := cl hG hF.1 hL hτ hfix d (Fin d → K) (HermitianFormOfMatrix C) (by simp) hs hn
  by_cases hall : ∀ i, D i = 1
  · have ho' : ∀ i j, HermitianFormOfMatrix C (e i) (e j) = if i = j then (1 : K) else 0 := fun i j => by
      rw [ho]; split_ifs with hij
      · exact hall i
      · rfl
    rw [eps_of_one hU hϖ hL hF hG hnd (mk e D ho) hall]
    unfold hermitianKappaSign
    exact if_pos (onb₁ e ho')
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have h0 : D i₀ = ϖ' := (h2 i₀).resolve_left hi₀
    have h1 : ∀ i, i ≠ i₀ → D i = 1 := fun i hi => (h2 i).resolve_right fun e' => hi (h3 i i₀ e' h0)
    have he := eps_of_pi hU hϖ hL hF hG hnd (mk e D ho) h0 h1
    rw [he]
    unfold hermitianKappaSign
    refine if_neg fun hB => ?_
    have := onb₂ hB
    rw [he] at this
    norm_num at this

end BinaryHermitianForms
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices BinaryHermitianForms

theorem cKap : OrthonormalBasisSignCriterion := by
  intro K _ _ q ϖ F a b ω Q₁ Q₂ l₁ l₂ N hc X' hX h φ hf hLat
  obtain ⟨hϖ, hL, -⟩ := hc.fix.2
  have hU := hc.uq
  have hQ0 : Q₁ ≠ 0 := fun e => hc.mon.ne_zero (by rw [e, zero_mul])
  let pb := AdjoinRoot.powerBasis hQ0
  haveI : FiniteDimensional F (AdjoinRoot Q₁) := pb.finite
  haveI : IsReduced (AdjoinRoot Q₁) := reduced_of_sep (Polynomial.Separable.of_mul_left hc.sep)
  have hr : finrank F (AdjoinRoot Q₁) = (Q₁.map F.subtype).natDegree := by
    rw [pb.finrank, Polynomial.natDegree_map]; rfl
  have hnd : ∀ y : AdjoinRoot Q₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0 := fun y hy => by
    obtain ⟨x, hx⟩ := hc.nd (y, 0) (fun e => hy (congrArg Prod.fst e))
    exact ⟨x.1, by simpa using hx⟩
  have hQ : aeval (AdjoinRoot.root Q₁) Q₁ = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have ht : IsUnit (aeval (AdjoinRoot.root Q₂) Q₁) := by
    obtain ⟨p, r, e⟩ := hc.sep.isCoprime
    have h1 := congrArg (aeval (AdjoinRoot.root Q₂)) e
    have h2 : aeval (AdjoinRoot.root Q₂) Q₂ = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [map_add, map_mul, map_mul, h2, mul_zero, add_zero, map_one] at h1
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h1)
  exact core hU rfl hL hc.fix hc.gen hnd (Module.finBasisOfFinrankEq F _ hr) hQ ht h hf

theorem cKap_of (onb : OrthonormalBasisTheorem) : OrthonormalBasisSignCriterion := cKap

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

variable {F : Type} [NormedField F]

section crt
variable {P Q₁ Q₂ : F[X]}

def chineseRemainderHom (hP : P = Q₁ * Q₂) : AdjoinRoot P →ₐ[F] AdjoinRoot Q₁ × AdjoinRoot Q₂ :=
  (AdjoinRoot.liftAlgHom P (Algebra.ofId F _) (AdjoinRoot.root Q₁) (by
    change aeval (AdjoinRoot.root Q₁) P = 0
    rw [hP, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul])).prod
  (AdjoinRoot.liftAlgHom P (Algebra.ofId F _) (AdjoinRoot.root Q₂) (by
    change aeval (AdjoinRoot.root Q₂) P = 0
    rw [hP, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, mul_zero]))

theorem chineseRemainderHom_mk (hP : P = Q₁ * Q₂) (f : F[X]) :
    chineseRemainderHom hP (AdjoinRoot.mk P f) = (AdjoinRoot.mk Q₁ f, AdjoinRoot.mk Q₂ f) := by
  simp only [chineseRemainderHom, AlgHom.prod_apply, AdjoinRoot.liftAlgHom_mk]
  exact Prod.ext (AdjoinRoot.aeval_eq f) (AdjoinRoot.aeval_eq f)

theorem chineseRemainderHom_root (hP : P = Q₁ * Q₂) : chineseRemainderHom hP (AdjoinRoot.root P) = (AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) := by
  simp only [chineseRemainderHom, AlgHom.prod_apply, AdjoinRoot.liftAlgHom_root]

theorem chineseRemainderHom_bijective (hP : P = Q₁ * Q₂) (hco : IsCoprime Q₁ Q₂) : Function.Bijective (chineseRemainderHom hP) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [chineseRemainderHom_mk, Prod.mk_eq_zero, AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_eq_zero] at hy
    rw [AdjoinRoot.mk_eq_zero, hP]; exact hco.mul_dvd hy.1 hy.2
  · rintro ⟨y₁, y₂⟩
    obtain ⟨f₁, rfl⟩ := AdjoinRoot.mk_surjective y₁
    obtain ⟨f₂, rfl⟩ := AdjoinRoot.mk_surjective y₂
    obtain ⟨u, v, huv⟩ := hco
    refine ⟨AdjoinRoot.mk P (f₁ * (v * Q₂) + f₂ * (u * Q₁)), ?_⟩
    rw [chineseRemainderHom_mk, Prod.mk.injEq, AdjoinRoot.mk_eq_mk, AdjoinRoot.mk_eq_mk]
    exact ⟨⟨u * (f₂ - f₁), by linear_combination f₁ * huv⟩, ⟨v * (f₁ - f₂), by linear_combination f₂ * huv⟩⟩

def chineseRemainderEquiv (hP : P = Q₁ * Q₂) (hco : IsCoprime Q₁ Q₂) : AdjoinRoot P ≃ₐ[F] AdjoinRoot Q₁ × AdjoinRoot Q₂ :=
  AlgEquiv.ofBijective (chineseRemainderHom hP) (chineseRemainderHom_bijective hP hco)

theorem chineseRemainderEquiv_root (hP : P = Q₁ * Q₂) (hco : IsCoprime Q₁ Q₂) :
    chineseRemainderEquiv hP hco (AdjoinRoot.root P) = (AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) := chineseRemainderHom_root hP
end crt

theorem RX_map_algEquiv {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B] (e : A ≃ₐ[F] B) (X : A) :
    ∀ y ∈ MonogenicOrder (F := F) X, e y ∈ MonogenicOrder (F := F) (e X) := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact Submodule.subset_span ⟨k, by simp [map_pow]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    change e ((c : F) • x) ∈ _
    rw [map_smul]; exact Submodule.smul_mem _ c hx

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

theorem tLam (hC : UnitaryTraceFormula.SelfDualFunctionalCount.LastCoeffSelfDual) : DirectSumFunctionalLemma := by
  intro F _ q ϖ Q₁ Q₂ hF m₁ m₂ i₁ i₂ hs
  have := hF.ultra
  obtain ⟨f0, e0, hm0⟩ := lift_monic (m₁.mul m₂) (hasIntegralCoefficients_mul₂ i₁ i₂)
  have hP : f0.map (algebraMap (oF F) F) = Q₁ * Q₂ := e0
  have hPm : (f0.map (algebraMap (oF F) F)).Monic := hP ▸ m₁.mul m₂
  have hPI : HasIntegralCoefficients₂ (f0.map (algebraMap (oF F) F)) := hP ▸ hasIntegralCoefficients_mul₂ i₁ i₂
  have hco : IsCoprime Q₁ Q₂ := hs.isCoprime
  set e := chineseRemainderEquiv hP hco with he
  set lam := UnitaryTraceFormula.SelfDualFunctionalCount.topCoefficientFunctional f0 hm0 with hlam
  have hsd : IsSelfDualOrder lam (AdjoinRoot.root (f0.map (algebraMap (oF F) F))) := hC F q ϖ hF f0 hm0
  have hX : e (AdjoinRoot.root _) = (AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) := chineseRemainderEquiv_root hP hco
  set X' : AdjoinRoot Q₁ × AdjoinRoot Q₂ := (AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) with hX'
  let l₁ : AdjoinRoot Q₁ →ₗ[F] F := lam.comp (e.symm.toLinearMap.comp (LinearMap.inl F _ _))
  let l₂ : AdjoinRoot Q₂ →ₗ[F] F := lam.comp (e.symm.toLinearMap.comp (LinearMap.inr F _ _))
  have hcop : ∀ y, l₁.coprod l₂ y = lam (e.symm y) := fun y => by
    simp only [LinearMap.coprod_apply, l₁, l₂, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      AlgEquiv.toLinearMap_apply]
    rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have toR : ∀ y, y ∈ MonogenicOrder (F := F) X' → e.symm y ∈ MonogenicOrder (F := F) (AdjoinRoot.root (f0.map (algebraMap (oF F) F))) :=
    fun y hy => by
      have := RX_map_algEquiv e.symm X' y hy
      rwa [← hX, AlgEquiv.symm_apply_apply] at this
  have ofR : ∀ y, y ∈ MonogenicOrder (F := F) (AdjoinRoot.root (f0.map (algebraMap (oF F) F))) → e y ∈ MonogenicOrder (F := F) X' :=
    fun y hy => by
      have := RX_map_algEquiv e _ y hy
      rwa [hX] at this
  have hm₁ := m₁.finite_adjoinRoot
  have hm₂ := m₂.finite_adjoinRoot
  refine ⟨l₁, l₂, inferInstance, ?_, ?_, ?_, reduced_of_sep hs.of_mul_left, reduced_of_sep hs.of_mul_right, ?_, ?_⟩
  · refine eq_top_iff.2 fun y _ => ?_
    have h1 : e.symm y ∈ Algebra.adjoin F {AdjoinRoot.root (f0.map (algebraMap (oF F) F))} := by
      rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
    have h2 : e (e.symm y) ∈ (Algebra.adjoin F {AdjoinRoot.root (f0.map (algebraMap (oF F) F))}).map
        e.toAlgHom := Subalgebra.mem_map.2 ⟨_, h1, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_singleton, AlgEquiv.apply_symm_apply] at h2
    simpa [hX] using h2
  · refine int_root hPm hPI X' ?_
    have : aeval (e (AdjoinRoot.root (f0.map (algebraMap (oF F) F)))) (f0.map (algebraMap (oF F) F)) =
        e (aeval (AdjoinRoot.root (f0.map (algebraMap (oF F) F))) (f0.map (algebraMap (oF F) F))) :=
      by
        change aeval (e.toAlgHom (AdjoinRoot.root _)) _ = e.toAlgHom _
        exact aeval_algHom_apply _ _ _
    rw [hX] at this
    rw [this, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  · intro y
    constructor
    · intro h
      have : e.symm y ∈ MonogenicOrder (F := F) (AdjoinRoot.root (f0.map (algebraMap (oF F) F))) := (hsd _).1 fun x₀ hx₀ => by
        have := h _ (ofR x₀ hx₀)
        rwa [hcop, map_mul, AlgEquiv.symm_apply_apply] at this
      have := ofR _ this
      rwa [AlgEquiv.apply_symm_apply] at this
    · intro hy x hx
      rw [hcop, map_mul]
      exact (hsd _).2 (toR y hy) _ (toR x hx)
  · intro y hy
    by_contra hall
    push Not at hall
    have h0 := nondegenerate_of_isSelfDualOrder hF hPm hPI lam hsd (e.symm (y, 0)) fun y₀ => by
      have : y₀ * e.symm (y, 0) = e.symm (((e y₀).1 * y, 0)) := by
        rw [← AlgEquiv.symm_apply_apply e y₀, ← map_mul, AlgEquiv.apply_symm_apply]
        congr 1; ext <;> simp
      rw [this]; exact hall (e y₀).1
    have : ((y, 0) : AdjoinRoot Q₁ × AdjoinRoot Q₂) = 0 := by
      rw [← AlgEquiv.apply_symm_apply e (y, 0), h0, map_zero]
    exact hy (congrArg Prod.fst this)
  · intro y hy
    by_contra hall
    push Not at hall
    have h0 := nondegenerate_of_isSelfDualOrder hF hPm hPI lam hsd (e.symm (0, y)) fun y₀ => by
      have : y₀ * e.symm (0, y) = e.symm ((0, (e y₀).2 * y)) := by
        rw [← AlgEquiv.symm_apply_apply e y₀, ← map_mul, AlgEquiv.apply_symm_apply]
        congr 1; ext <;> simp
      rw [this]; exact hall (e y₀).2
    have : ((0, y) : AdjoinRoot Q₁ × AdjoinRoot Q₂) = 0 := by
      rw [← AlgEquiv.apply_symm_apply e (0, y), h0, map_zero]
    exact hy (congrArg Prod.snd this)

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices ClassLatticeCorrespondence
namespace AdjoinRootSetting
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}

theorem setting_adjoinRoot (hK : IsUnramifiedQuadratic₂ K q ϖ) (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω) {Q : F[X]} {l : AdjoinRoot Q →ₗ[F] F}
    (hm : Q.Monic) (hi : HasIntegralCoefficients₂ Q) (hs : Q.Separable) (hl : ∀ y : AdjoinRoot Q, y ≠ 0 → ∃ x, l (x * y) ≠ 0) :
    Ctx q ϖ F a b ω (AdjoinRoot.root Q) l Q.natDegree Q where
  uq := hK
  fix := hF
  gen := hG
  mon := hm
  int := hi
  sep := hs
  deg := rfl
  root := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  fin := (AdjoinRoot.powerBasis' hm).finite
  rank := by rw [(AdjoinRoot.powerBasis' hm).finrank]; rfl
  adj := AdjoinRoot.adjoinRoot_eq_top
  nd := hl

theorem setting_adjoinRoot_prod (hK : IsUnramifiedQuadratic₂ K q ϖ) (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω) {Q₁ Q₂ : F[X]} {l₁ : AdjoinRoot Q₁ →ₗ[F] F}
    {l₂ : AdjoinRoot Q₂ →ₗ[F] F} (hm₁ : Q₁.Monic) (hm₂ : Q₂.Monic) (hi₁ : HasIntegralCoefficients₂ Q₁) (hi₂ : HasIntegralCoefficients₂ Q₂) (hs : (Q₁ * Q₂).Separable)
    (hl₁ : ∀ y : AdjoinRoot Q₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0) (hl₂ : ∀ y : AdjoinRoot Q₂, y ≠ 0 → ∃ x, l₂ (x * y) ≠ 0) :
    Ctx q ϖ F a b ω ((AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) : AdjoinRoot Q₁ × AdjoinRoot Q₂) (l₁.coprod l₂)
      (Q₁.natDegree + Q₂.natDegree) (Q₁ * Q₂) := by
  obtain ⟨hϖ, hL, -⟩ := hF.2
  have := hL.ultra
  obtain ⟨-, -, hfin, hadj, -⟩ := tLam UnitaryTraceFormula.SelfDualFunctionalCount.lastCoeffSelfDual_holds F q ⟨ϖ, hϖ⟩ Q₁ Q₂ hL hm₁ hm₂ hi₁ hi₂ hs
  have := (AdjoinRoot.powerBasis' hm₁).finite
  have := (AdjoinRoot.powerBasis' hm₂).finite
  refine ⟨hK, hF, hG, hm₁.mul hm₂, ?_, hs, hm₁.natDegree_mul hm₂, ?_, hfin, ?_, hadj, ?_⟩
  · exact UnitaryTraceFormula.CayleyTransform.IsIntegralPolynomial.mul hi₁ hi₂
  · ext
    · have := Polynomial.aeval_algHom_apply (AlgHom.fst F (AdjoinRoot Q₁) (AdjoinRoot Q₂))
        ((AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) : AdjoinRoot Q₁ × AdjoinRoot Q₂) (Q₁ * Q₂)
      exact this.symm.trans (by simp [AdjoinRoot.aeval_eq])
    · have := Polynomial.aeval_algHom_apply (AlgHom.snd F (AdjoinRoot Q₁) (AdjoinRoot Q₂))
        ((AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) : AdjoinRoot Q₁ × AdjoinRoot Q₂) (Q₁ * Q₂)
      exact this.symm.trans (by simp [AdjoinRoot.aeval_eq])
  · rw [Module.finrank_prod, (AdjoinRoot.powerBasis' hm₁).finrank, (AdjoinRoot.powerBasis' hm₂).finrank]; rfl
  · rintro ⟨y₁, y₂⟩ hy
    by_cases h1 : y₁ = 0
    · have h2 : y₂ ≠ 0 := fun h => hy (by simp [h1, h])
      obtain ⟨x, hx⟩ := hl₂ y₂ h2
      exact ⟨(0, x), by simpa using hx⟩
    · obtain ⟨x, hx⟩ := hl₁ y₁ h1
      exact ⟨(x, 0), by simpa using hx⟩

end AdjoinRootSetting
open AdjoinRootSetting

theorem cS_of (hEx : CEx) (hD : FrameLatticeSelfDual) (hB : SelfDualLatticeHasFrame) (hW : CWt) (hFin : FiniteFrameClasses) : AdjoinRootCorrespondence := by
  intro K _ _ q ϖ hK F hF a' b' ω hG Q l hm hi hs hl
  have hc := setting_adjoinRoot (a := a') (b := b') (ω := ω) (l := l) hK hF hG hm hi hs hl
  refine ⟨hFin K q ϖ F a' b' ω _ _ l _ Q hc, ?_⟩
  obtain ⟨e, he⟩ := corr hEx hD hB hc
  refine ⟨e, fun c => ?_⟩
  obtain ⟨φ, hφ, hL⟩ := he c
  exact hW K q ϖ F a' b' ω _ _ l _ Q hc _ (Quotient.out c.1).2 _ φ _ hφ hL

theorem kappaIdentity_of (hEx : CEx) (hD : FrameLatticeSelfDual) (hB : SelfDualLatticeHasFrame) (hW : CWt) (hFin : FiniteFrameClasses) (hKap : OrthonormalBasisSignCriterion) : KappaSignCorrespondence := by
  intro K _ _ q ϖ hK F hF a' b' ω hG Q₁ Q₂ l₁ l₂ hm₁ hm₂ hi₁ hi₂ hs hl₁ hl₂
  have hc := setting_adjoinRoot_prod (a := a') (b := b') (ω := ω) hK hF hG hm₁ hm₂ hi₁ hi₂ hs hl₁ hl₂
  have hmap : (Q₁ * Q₂).map F.subtype = Q₁.map F.subtype * Q₂.map F.subtype := Polynomial.map_mul _
  have h1 := hFin K q ϖ F a' b' ω _ _ _ _ _ hc
  have h2 := corr hEx hD hB hc
  have h3 : ∀ X' ∈ IntegralHermitianMatrices K (Q₁.natDegree + Q₂.natDegree), ∀ (h : (AdjoinRoot Q₁ × AdjoinRoot Q₂)ˣ)
      (φ : QuadraticBaseChange₂ a' b' (AdjoinRoot Q₁ × AdjoinRoot Q₂) ≃ₗ[F] (Fin (Q₁.natDegree + Q₂.natDegree) → K)) L, _ → _ → _ :=
    hW K q ϖ F a' b' ω _ _ _ _ _ hc
  rw [hmap] at h1 h2
  refine ⟨h1, ?_⟩
  obtain ⟨e, he⟩ := h2
  refine ⟨e, fun c => ?_⟩
  obtain ⟨φ, hφ, hL⟩ := he c
  exact ⟨h3 _ (Quotient.out c.1).2 _ φ _ hφ hL, hKap K q ϖ F a' b' ω Q₁ Q₂ l₁ l₂ _ hc _ (Quotient.out c.1).2 _ φ hφ ⟨_, hL⟩⟩

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
set_option linter.unusedVariables false
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.HermitianClassLattices

theorem stableClassCount_reduction (hEx : CEx) (hB : SelfDualLatticeHasFrame) (hFin : FiniteFrameClasses) : StableClassCount :=
  stableClassCount_of_adjoinRootCorrespondence (cS_of hEx cDual hB cWt hFin)

theorem tOK_red (hEx : CEx) (hB : SelfDualLatticeHasFrame) (hFin : FiniteFrameClasses) (hKap : OrthonormalBasisSignCriterion) : KappaCountCorrespondence :=
  tOK_of (kappaIdentity_of hEx cDual hB cWt hFin hKap)

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
section
set_option linter.unusedVariables false
namespace UnitaryTraceFormula.HermitianClassLattices

theorem tSO : StableClassCount := HermitianWeightedCorrespondence.stableClassCount_reduction HermitianWeightedCorrespondence.cEx HermitianWeightedCorrespondence.cBack (HermitianWeightedCorrespondence.cFin_of HermitianWeightedCorrespondence.cEx HermitianWeightedCorrespondence.cDual HermitianWeightedCorrespondence.cBack)

theorem tOK : KappaCountCorrespondence :=
  HermitianWeightedCorrespondence.tOK_red HermitianWeightedCorrespondence.cEx HermitianWeightedCorrespondence.cBack (HermitianWeightedCorrespondence.cFin_of HermitianWeightedCorrespondence.cEx HermitianWeightedCorrespondence.cDual HermitianWeightedCorrespondence.cBack) HermitianWeightedCorrespondence.cKap

end UnitaryTraceFormula.HermitianClassLattices
end
section
open Polynomial UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices.ResultantIndex
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}

theorem chi_det {V : Type} [AddCommGroup V] [Module F V] (h : LF F q ϖ) {n : ℕ} (e : Module.Basis (Fin n) F V)
    (g : V ≃ₗ[F] V) (N : Submodule (oF F) V) (hN : Lat (F := F) N) (hg : ∀ y, g y ∈ N ↔ y ∈ box h e 0) :
    ‖LinearMap.det (g : V →ₗ[F] V)‖ = ‖ϖ‖ ^ chi q (box h e 0) N := by
  obtain ⟨n', e', k, h1, h2⟩ := nf h (lat_box h e 0) hN
  have h3 := det_box h e' k g (by intro y; rw [← h2, ← h1]; exact hg y)
  rw [h1, h2, chi_box]
  simp only [Pi.zero_apply, sub_zero]
  exact h3

variable (F) in
def b1 (d e : ℕ) : Module.Basis (Fin (d + e)) F (F[X]_d × F[X]_e) :=
  ((degreeLT.basis F d).prod (degreeLT.basis F e)).reindex finSumFinEquiv

def sy (P Q : F[X]) {d e : ℕ} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ e) : F[X]_(d + e) →ₗ[F] F[X]_(d + e) :=
  sylvesterMap P Q hP hQ ∘ₗ ((degreeLT.basis F (d + e)).equiv (b1 F d e) (Equiv.refl _)).toLinearMap

theorem toMatrix_basis_equiv_refl {ι M N : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (b : Module.Basis ι F M) (c : Module.Basis ι F N) :
    LinearMap.toMatrix b c (b.equiv c (Equiv.refl _)).toLinearMap = 1 := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp [Module.Basis.equiv_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]

theorem repr_eqv {ι M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (b : Module.Basis ι F M) (c : Module.Basis ι F N) (y : M) (i : ι) :
    c.repr (b.equiv c (Equiv.refl _) y) i = b.repr y i := by
  simp [Module.Basis.equiv]

theorem det_sylvester_eq_resultant (P Q : F[X]) {d e : ℕ} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ e) :
    LinearMap.det (sy P Q hP hQ) = P.resultant Q d e := by
  rw [← LinearMap.det_toMatrix (degreeLT.basis F (d + e)), sy,
    LinearMap.toMatrix_comp (degreeLT.basis F (d + e)) (b1 F d e) (degreeLT.basis F (d + e)), toMatrix_basis_equiv_refl, mul_one, b1,
    toMatrix_sylvesterMap', resultant]

def SylvesterImageLattice (h : LF F q ϖ) (P Q : F[X]) {d e : ℕ} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ e) : Submodule (oF F) (F[X]_(d + e)) :=
  (box h (b1 F d e) 0).map ((sylvesterMap P Q hP hQ).restrictScalars (oF F))

theorem mem_b1 (h : LF F q ϖ) {d e : ℕ} (y : F[X]_d × F[X]_e) :
    y ∈ box h (b1 F d e) 0 ↔ y.1 ∈ box h (degreeLT.basis F d) 0 ∧ y.2 ∈ box h (degreeLT.basis F e) 0 := by
  simp only [mem_box, b1, Module.Basis.repr_reindex_apply, Pi.zero_apply]
  constructor
  · intro H
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simpa using H (finSumFinEquiv (Sum.inl i))
    · simpa using H (finSumFinEquiv (Sum.inr i))
  · rintro ⟨H1, H2⟩ i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rcases j with j | j
    · simpa using H1 j
    · simpa using H2 j

theorem chi_sylvesterImageLattice (h : LF F q ϖ) (P Q : F[X]) {d e : ℕ} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ e) {m : ℤ}
    (hm : ‖P.resultant Q d e‖ = ‖ϖ‖ ^ m) :
    chi q (box h (degreeLT.basis F (d + e)) 0) (SylvesterImageLattice h P Q hP hQ) = m := by
  haveI := h.ultra
  have hr : LinearMap.det (sy P Q hP hQ) ≠ 0 := by
    rw [det_sylvester_eq_resultant]
    intro h0
    rw [h0, norm_zero] at hm
    exact (zpow_ne_zero m (npos h).ne') hm.symm
  let g := (sy P Q hP hQ).equivOfDetNeZero hr
  have hgc : ∀ y, g y = sy P Q hP hQ y := fun y => rfl
  let E := (degreeLT.basis F (d + e)).equiv (b1 F d e) (Equiv.refl _)
  have hE : ∀ y, E y ∈ box h (b1 F d e) 0 ↔ y ∈ box h (degreeLT.basis F (d + e)) 0 := by
    intro y
    simp only [mem_box, E, Pi.zero_apply]
    simp only [repr_eqv]
  have hg : ∀ y, g y ∈ SylvesterImageLattice h P Q hP hQ ↔ y ∈ box h (degreeLT.basis F (d + e)) 0 := by
    intro y
    rw [← hE y]
    constructor
    · rintro ⟨z, hz, e1⟩
      have : z = E y := by
        have e2 : g (E.symm z) = g y := by
          rw [← e1]
          show sylvesterMap P Q hP hQ (E (E.symm z)) = sylvesterMap P Q hP hQ z
          rw [LinearEquiv.apply_symm_apply]
        have := g.injective e2
        rw [← this]; simp
      rw [← this]; exact hz
    · intro hy
      exact ⟨E y, hy, rfl⟩
  have hL : Lat (F := F) (SylvesterImageLattice h P Q hP hQ) := by
    have e1 : SylvesterImageLattice h P Q hP hQ = FourierQuadraticAlgebra.cm2 g.symm (box h (degreeLT.basis F (d + e)) 0) := by
      ext z
      rw [FourierQuadraticAlgebra.mem_cm2, ← hg]; simp
    rw [e1]
    exact FourierQuadraticAlgebra.lat_cm2 h g.symm (lat_box h _ 0)
  have h1 := chi_det h (degreeLT.basis F (d + e)) g _ hL hg
  have h2 : LinearMap.det (g : (F[X]_(d + e)) →ₗ[F] (F[X]_(d + e))) = P.resultant Q d e := by
    rw [← det_sylvester_eq_resultant P Q hP hQ]; rfl
  rw [h2, hm] at h1
  exact (norm_uniformizer_zpow_injective h h1).symm

end UnitaryTraceFormula.HermitianClassLattices.ResultantIndex
end
end
section
open Polynomial UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices.ResultantIndex
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}

theorem ix_eq_of_surjective_mod_of_mem_iff {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    (W₀ N : Submodule (oF F) V) (M R : Submodule (oF F) U) (t : W₀ →ₗ[oF F] M)
    (h1 : ∀ m : M, ∃ w : W₀, (m : U) - (t w : U) ∈ R) (h2 : ∀ w : W₀, (t w : U) ∈ R ↔ (w : V) ∈ N) :
    ix W₀ N = ix M R := by
  let u := (R.comap M.subtype).mkQ ∘ₗ t
  have hs : Function.Surjective u := by
    intro x
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨w, hw⟩ := h1 m
    refine ⟨w, ?_⟩
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    have : (t w - m : M) ∈ R.comap M.subtype := by
      rw [Submodule.mem_comap]
      have := R.neg_mem hw
      simpa using this
    exact this
  have hk : LinearMap.ker u = N.comap W₀.subtype := by
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, ← h2]
    show Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  unfold ix
  rw [← hk]
  exact Nat.card_congr (u.quotKerEquivOfSurjective hs).toEquiv

abbrev mp (s : StableLatticeUnit.PS F) : F[X] := s.map (algebraMap (oF F) F)

theorem mem_W (h : LF F q ϖ) {n : ℕ} (w : F[X]_n) :
    w ∈ box h (degreeLT.basis F n) 0 ↔ ∃ s : StableLatticeUnit.PS F, mp s = (w : F[X]) := by
  haveI := h.ultra
  rw [mem_box]
  simp only [degreeLT.basis_repr, Pi.zero_apply, zpow_zero]
  constructor
  · intro H
    have hl : (w : F[X]) ∈ Polynomial.lifts (algebraMap (oF F) F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      by_cases hi : i < n
      · exact ⟨⟨_, (mem_integers_iff_norm_le_one₁₈ h).2 (H ⟨i, hi⟩)⟩, rfl⟩
      · have : (w : F[X]).coeff i = 0 := by
          have := Polynomial.mem_degreeLT.1 w.2
          exact coeff_eq_zero_of_degree_lt (this.trans_le (by exact_mod_cast not_lt.1 hi))
        rw [this]; exact ⟨0, by simp⟩
    obtain ⟨s, hs⟩ := hl
    exact ⟨s, by simpa using hs⟩
  · rintro ⟨s, hs⟩ i
    rw [← hs, coeff_map]
    exact (mem_integers_iff_norm_le_one₁₈ h).1 (Subtype.prop _)

theorem deg_map_lt {s : StableLatticeUnit.PS F} {n : ℕ} (hs : s.degree < n) : mp s ∈ F[X]_n := by
  rw [Polynomial.mem_degreeLT]
  exact (degree_map_le).trans_lt hs

theorem deg_of_map {s : StableLatticeUnit.PS F} {n : ℕ} (hs : mp s ∈ F[X]_n) : s.degree < n := by
  rw [Polynomial.mem_degreeLT, degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _)] at hs
  exact hs

theorem deg_lt_of_mul {Q b : StableLatticeUnit.PS F} (hQ : Q.Monic) {d e : ℕ} (he : Q.natDegree = e) (h : (Q * b).degree < (d + e : ℕ)) :
    b.degree < d := by
  by_cases hb : b = 0
  · simp [hb]
  rw [mul_comm, hQ.degree_mul, degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree hb, he] at h
  rw [degree_eq_natDegree hb]
  norm_cast at h ⊢
  omega

theorem deg_mul_lt {P a : StableLatticeUnit.PS F} (hP : P.Monic) {d e : ℕ} (hd : P.natDegree = d) (h : a.degree < e) :
    (P * a).degree < (d + e : ℕ) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [mul_comm, hP.degree_mul, degree_eq_natDegree hP.ne_zero, degree_eq_natDegree ha, hd]
  rw [degree_eq_natDegree ha] at h
  norm_cast at h ⊢
  omega

theorem chi_of_le {V : Type} [AddCommGroup V] [Module F V] (h : LF F q ϖ) {M N : Submodule (oF F) V} (hle : N ≤ M) :
    chi q M N = Nat.log q (ix M N) := by
  have : ix N M = 1 := by
    rw [latticeIndex_eq_relIndex₃]
    exact AddSubgroup.relIndex_eq_one.2 hle
  simp [chi, this]

theorem lift_mon (h : LF F q ϖ) {P : F[X]} (hm : P.Monic) (hi : HasIntegralCoefficients₂ P) : ∃ s : StableLatticeUnit.PS F, mp s = P ∧ s.Monic := by
  have := h.ultra
  have hl : P ∈ Polynomial.lifts (algebraMap (oF F) F) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (mem_integers_iff_norm_le_one₁₈ h).2 (hi i)⟩, rfl⟩
  obtain ⟨s, hs, -, hsm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨s, hs, hsm⟩

section
variable [IsUltrametricDist F] {P Q : StableLatticeUnit.PS F}

theorem fst_R (s : StableLatticeUnit.PS F) (x₁ : AdjoinRoot (mp P)) (x₂ : AdjoinRoot (mp Q)) :
    StableLatticeUnit.φX F ((x₁, x₂) : AdjoinRoot (mp P) × AdjoinRoot (mp Q)) s = (StableLatticeUnit.φX F x₁ s, StableLatticeUnit.φX F x₂ s) := by
  rw [StableLatticeUnit.φX_map, StableLatticeUnit.φX_map, StableLatticeUnit.φX_map]
  ext
  · exact (aeval_algHom_apply (AlgHom.fst F (AdjoinRoot (mp P)) (AdjoinRoot (mp Q))) (x₁, x₂) (mp s)).symm
  · exact (aeval_algHom_apply (AlgHom.snd F (AdjoinRoot (mp P)) (AdjoinRoot (mp Q))) (x₁, x₂) (mp s)).symm

def e1 (P : StableLatticeUnit.PS F) (n : ℕ) : (F[X]_n) →ₗ[F] AdjoinRoot (mp P) :=
  (AdjoinRoot.mkₐ (mp P)).toLinearMap ∘ₗ (F[X]_n).subtype

theorem phi_mod (hP : P.Monic) (s : StableLatticeUnit.PS F) :
    StableLatticeUnit.φX F (AdjoinRoot.root (mp P)) (s %ₘ P) = StableLatticeUnit.φX F (AdjoinRoot.root (mp P)) s := by
  have h1 : StableLatticeUnit.φX F (AdjoinRoot.root (mp P)) (s - s %ₘ P) = 0 := by
    refine (StableLatticeUnit.eval_root_eq_zero_iff_dvd hP _).2 ⟨s /ₘ P, ?_⟩
    have := modByMonic_add_div s P
    rw [sub_eq_iff_eq_add]
    linear_combination -this
  rw [map_sub, sub_eq_zero] at h1
  exact h1.symm

theorem phi_P (hP : P.Monic) : StableLatticeUnit.φX F (AdjoinRoot.root (mp P)) P = 0 := (StableLatticeUnit.eval_root_eq_zero_iff_dvd hP _).2 dvd_rfl

theorem e1_W (h : LF F q ϖ) {n : ℕ} (w : F[X]_n) {s : StableLatticeUnit.PS F} (hs : mp s = (w : F[X])) :
    e1 P n w = StableLatticeUnit.φX F (AdjoinRoot.root (mp P)) s := by
  have e : s.map (algebraMap (oF F) F) = (w : F[X]) := hs
  rw [StableLatticeUnit.φM, e]; rfl

def tt (h : LF F q ϖ) (P Q : StableLatticeUnit.PS F) (n : ℕ) :
    box h (degreeLT.basis F n) 0 →ₗ[oF F]
      ((MonogenicOrder (F := F) (AdjoinRoot.root (mp P))).prod (MonogenicOrder (F := F) (AdjoinRoot.root (mp Q))) : Submodule (oF F) (AdjoinRoot (mp P) × AdjoinRoot (mp Q))) :=
  LinearMap.codRestrict _ ((LinearMap.inl (oF F) _ _) ∘ₗ ((e1 P n).restrictScalars (oF F)) ∘ₗ (box h (degreeLT.basis F n) 0).subtype)
    (fun w => by
      obtain ⟨s, hs⟩ := (mem_W h w.1).1 w.2
      refine Submodule.mem_prod.2 ⟨?_, Submodule.zero_mem _⟩
      show e1 P n w.1 ∈ _
      rw [e1_W h w.1 hs]
      exact (StableLatticeUnit.mem_monogenicOrder_iff _ _).2 ⟨s, rfl⟩)

theorem tt_val (h : LF F q ϖ) {n : ℕ} (w : box h (degreeLT.basis F n) 0) {s : StableLatticeUnit.PS F} (hs : mp s = ((w : F[X]_n) : F[X])) :
    (tt h P Q n w : AdjoinRoot (mp P) × AdjoinRoot (mp Q)) = (StableLatticeUnit.φX F (AdjoinRoot.root (mp P)) s, 0) := by
  rw [← e1_W h w.1 hs]; rfl

theorem tt_surj (h : LF F q ϖ) (hP : P.Monic) {d e : ℕ} (hd : P.natDegree = d)
    (m : ((MonogenicOrder (F := F) (AdjoinRoot.root (mp P))).prod (MonogenicOrder (F := F) (AdjoinRoot.root (mp Q))) : Submodule (oF F) (AdjoinRoot (mp P) × AdjoinRoot (mp Q)))) :
    ∃ w : box h (degreeLT.basis F (d + e)) 0, (m : AdjoinRoot (mp P) × AdjoinRoot (mp Q)) - (tt h P Q (d + e) w : AdjoinRoot (mp P) × AdjoinRoot (mp Q)) ∈
      MonogenicOrder (F := F) ((AdjoinRoot.root (mp P), AdjoinRoot.root (mp Q)) : AdjoinRoot (mp P) × AdjoinRoot (mp Q)) := by
  obtain ⟨⟨x, y⟩, hm⟩ := m
  obtain ⟨hx, hy⟩ := Submodule.mem_prod.1 hm
  obtain ⟨s, rfl⟩ := (StableLatticeUnit.mem_monogenicOrder_iff _ _).1 hx
  obtain ⟨s', rfl⟩ := (StableLatticeUnit.mem_monogenicOrder_iff _ _).1 hy
  have hdeg : ((s - s') %ₘ P).degree < (d + e : ℕ) := by
    refine (degree_modByMonic_lt _ hP).trans_le ?_
    rw [degree_eq_natDegree hP.ne_zero, hd]
    exact_mod_cast Nat.le_add_right d e
  let w : F[X]_(d + e) := ⟨mp ((s - s') %ₘ P), deg_map_lt hdeg⟩
  have hw : w ∈ box h (degreeLT.basis F (d + e)) 0 := (mem_W h w).2 ⟨_, rfl⟩
  refine ⟨⟨w, hw⟩, ?_⟩
  rw [tt_val h ⟨w, hw⟩ (s := (s - s') %ₘ P) rfl, phi_mod hP]
  refine (StableLatticeUnit.mem_monogenicOrder_iff _ _).2 ⟨s', ?_⟩
  rw [fst_R]
  simp

theorem tt_ker (h : LF F q ϖ) (hP : P.Monic) (hQ : Q.Monic) {d e : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e)
    (hd' : (mp P).natDegree ≤ d) (he' : (mp Q).natDegree ≤ e) (w : box h (degreeLT.basis F (d + e)) 0) :
    (tt h P Q (d + e) w : AdjoinRoot (mp P) × AdjoinRoot (mp Q)) ∈
      MonogenicOrder (F := F) ((AdjoinRoot.root (mp P), AdjoinRoot.root (mp Q)) : AdjoinRoot (mp P) × AdjoinRoot (mp Q)) ↔
    (w : F[X]_(d + e)) ∈ SylvesterImageLattice h (mp P) (mp Q) hd' he' := by
  obtain ⟨s, hs⟩ := (mem_W h w.1).1 w.2
  rw [tt_val h w hs]
  constructor
  · intro hR
    obtain ⟨t, ht⟩ := (StableLatticeUnit.mem_monogenicOrder_iff _ _).1 hR
    rw [fst_R, Prod.mk.injEq] at ht
    obtain ⟨ht1, ht2⟩ := ht
    obtain ⟨b, rfl⟩ := (StableLatticeUnit.eval_root_eq_zero_iff_dvd hQ t).1 ht2
    have h3 : StableLatticeUnit.φX F (AdjoinRoot.root (mp P)) (Q * b - s) = 0 := by rw [map_sub, ht1, sub_self]
    obtain ⟨a, ha⟩ := (StableLatticeUnit.eval_root_eq_zero_iff_dvd hP _).1 h3
    have hsd : s.degree < (d + e : ℕ) := deg_of_map (hs ▸ w.1.2)
    have hdiv := modByMonic_add_div (-a) Q
    set a1 := (-a) %ₘ Q with ha1
    set c := (-a) /ₘ Q with hc
    set b1 := b + P * c with hb1
    have hs2 : s = P * a1 + Q * b1 := by
      rw [hb1]
      linear_combination (-1 : StableLatticeUnit.PS F) * ha - P * hdiv
    have hda : a1.degree < e := by
      refine (degree_modByMonic_lt _ hQ).trans_le ?_
      rw [degree_eq_natDegree hQ.ne_zero, he]
    have hdb : b1.degree < d := by
      refine deg_lt_of_mul hQ he ?_
      have : Q * b1 = s - P * a1 := by rw [hs2]; ring
      rw [this]
      exact (degree_sub_le _ _).trans_lt (max_lt hsd (deg_mul_lt hP hd hda))
    let y : F[X]_d × F[X]_e := (⟨mp b1, deg_map_lt hdb⟩, ⟨mp a1, deg_map_lt hda⟩)
    refine ⟨y, (mem_b1 h y).2 ⟨(mem_W h _).2 ⟨b1, rfl⟩, (mem_W h _).2 ⟨a1, rfl⟩⟩, Subtype.ext ?_⟩
    show mp P * mp a1 + mp Q * mp b1 = ((w : F[X]_(d + e)) : F[X])
    rw [← hs, hs2]
    simp [mp, Polynomial.map_add, Polynomial.map_mul]
  · rintro ⟨y, hy, hyw⟩
    obtain ⟨h1, h2⟩ := (mem_b1 h y).1 hy
    obtain ⟨p, hp⟩ := (mem_W h _).1 h1
    obtain ⟨r, hr⟩ := (mem_W h _).1 h2
    have e2 : mp P * (y.2 : F[X]) + mp Q * (y.1 : F[X]) = ((w : F[X]_(d + e)) : F[X]) := congrArg Subtype.val hyw
    have e3 : s = P * r + Q * p := by
      apply Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective (oF F) F)
      show mp s = mp (P * r + Q * p)
      rw [hs, ← e2, ← hp, ← hr]
      simp [mp, Polynomial.map_add, Polynomial.map_mul]
    refine (StableLatticeUnit.mem_monogenicOrder_iff _ _).2 ⟨Q * p, ?_⟩
    have k1 : StableLatticeUnit.φX F (AdjoinRoot.root (mp P)) (P * r + Q * p) = StableLatticeUnit.φX F (AdjoinRoot.root (mp P)) (Q * p) := by
      rw [map_add, map_mul _ P r, phi_P hP, zero_mul, zero_add]
    have k2 : StableLatticeUnit.φX F (AdjoinRoot.root (mp Q)) (Q * p) = 0 := by rw [map_mul, phi_P hQ, zero_mul]
    rw [fst_R, e3, k1, k2]

theorem sylvesterImageLattice_le_box (h : LF F q ϖ) {d e : ℕ} (hd' : (mp P).natDegree ≤ d) (he' : (mp Q).natDegree ≤ e) :
    SylvesterImageLattice h (mp P) (mp Q) hd' he' ≤ box h (degreeLT.basis F (d + e)) 0 := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨h1, h2⟩ := (mem_b1 h y).1 hy
  obtain ⟨p, hp⟩ := (mem_W h _).1 h1
  obtain ⟨r, hr⟩ := (mem_W h _).1 h2
  refine (mem_W h _).2 ⟨P * r + Q * p, ?_⟩
  show _ = mp P * (y.2 : F[X]) + mp Q * (y.1 : F[X])
  rw [← hp, ← hr]
  simp [mp, Polynomial.map_add, Polynomial.map_mul]

theorem ix_box_NS_eq_ix_RX (h : LF F q ϖ) (hP : P.Monic) (hQ : Q.Monic) {d e : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e)
    (hd' : (mp P).natDegree ≤ d) (he' : (mp Q).natDegree ≤ e) :
    ix (box h (degreeLT.basis F (d + e)) 0) (SylvesterImageLattice h (mp P) (mp Q) hd' he') =
      ix ((MonogenicOrder (F := F) (AdjoinRoot.root (mp P))).prod (MonogenicOrder (F := F) (AdjoinRoot.root (mp Q))))
        (MonogenicOrder (F := F) ((AdjoinRoot.root (mp P), AdjoinRoot.root (mp Q)) : AdjoinRoot (mp P) × AdjoinRoot (mp Q))) :=
  ix_eq_of_surjective_mod_of_mem_iff _ _ _ _ (tt h P Q (d + e)) (tt_surj h hP hd) (tt_ker h hP hQ hd he hd' he')

theorem R_le (x₁ : AdjoinRoot (mp P)) (x₂ : AdjoinRoot (mp Q)) :
    MonogenicOrder (F := F) ((x₁, x₂) : AdjoinRoot (mp P) × AdjoinRoot (mp Q)) ≤ (MonogenicOrder (F := F) x₁).prod (MonogenicOrder (F := F) x₂) := by
  intro z hz
  obtain ⟨s, rfl⟩ := (StableLatticeUnit.mem_monogenicOrder_iff _ _).1 hz
  rw [fst_R]
  exact Submodule.mem_prod.2 ⟨(StableLatticeUnit.mem_monogenicOrder_iff _ _).2 ⟨s, rfl⟩, (StableLatticeUnit.mem_monogenicOrder_iff _ _).2 ⟨s, rfl⟩⟩

end
end UnitaryTraceFormula.HermitianClassLattices.ResultantIndex
end
end
section
open Polynomial UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open ResultantIndex

theorem tRes : OrderIndexEqResultantPower := by
  intro F _ q ϖ Q₁ Q₂ m h hm₁ hm₂ hi₁ hi₂ hsep hm
  have := h.ultra
  obtain ⟨P, rfl, hP⟩ := lift_mon h hm₁ hi₁
  obtain ⟨Q, rfl, hQ⟩ := lift_mon h hm₂ hi₂
  have h0 := chi_sylvesterImageLattice h (mp P) (mp Q) le_rfl le_rfl hm
  have hd : P.natDegree = (mp P).natDegree := (hP.natDegree_map _).symm
  have he : Q.natDegree = (mp Q).natDegree := (hQ.natDegree_map _).symm
  rw [chi_of_le h (sylvesterImageLattice_le_box (P := P) (Q := Q) h le_rfl le_rfl), ix_box_NS_eq_ix_RX h hP hQ hd he le_rfl le_rfl] at h0
  rw [chi_of_le h (R_le _ _)]
  exact h0

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula

theorem hermitianOfLatticeLemma_reduction (hL : HermitianClassLattices.DirectSumFunctionalLemma) (hS : HermitianClassLattices.StableClassCount) (hO : HermitianClassLattices.KappaCountCorrespondence) (hR : HermitianClassLattices.OrderIndexEqResultantPower) : HermitianOfLatticeLemma :=
  HermitianClassLattices.hermitianOfLatticeLemma_of_steps HermitianClassLattices.tFix (HermitianClassLattices.tCor_of hL hS hO) hR HermitianClassLattices.tVan

theorem hermitianOfLatticeLemma_of_stableClassCount (hS : HermitianClassLattices.StableClassCount) (hO : HermitianClassLattices.KappaCountCorrespondence) : HermitianOfLatticeLemma :=
  hermitianOfLatticeLemma_reduction (HermitianClassLattices.tLam SelfDualFunctionalCount.lastCoeffSelfDual_holds) hS hO HermitianClassLattices.tRes

end UnitaryTraceFormula
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.LatticeSignParity
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem lat_fst (h : LF F q ϖ) {L : Submodule (oF F) (V × W)} (hL : Lat (F := F) L) :
    Lat (F := F) (L.map (LinearMap.fst (oF F) V W)) := by
  haveI := h.ultra
  refine LatticeVolumeRatio.lat_of_pow h (hL.1.map _) fun x => ?_
  obtain ⟨c, hc⟩ := bdd_pt h hL (x, (0 : W))
  exact ⟨c, Submodule.mem_map.2 ⟨_, hc, by simp⟩⟩

theorem lat_snd (h : LF F q ϖ) {L : Submodule (oF F) (V × W)} (hL : Lat (F := F) L) :
    Lat (F := F) (L.map (LinearMap.snd (oF F) V W)) := by
  haveI := h.ultra
  refine LatticeVolumeRatio.lat_of_pow h (hL.1.map _) fun x => ?_
  obtain ⟨c, hc⟩ := bdd_pt h hL ((0 : V), x)
  exact ⟨c, Submodule.mem_map.2 ⟨_, hc, by simp⟩⟩

theorem lat_inr (h : LF F q ϖ) {L : Submodule (oF F) (V × W)} (hL : Lat (F := F) L) :
    Lat (F := F) (L.comap (LinearMap.inr (oF F) V W)) := by
  haveI := h.ultra
  refine LatticeVolumeRatio.lat_of_pow h ?_ fun x => ?_
  · refine Submodule.fg_of_fg_map_injective (LinearMap.inr (oF F) V W) LinearMap.inr_injective ?_
    exact LatticeVolumeRatio.fg_of_le h hL.1 (Submodule.map_comap_le _ _)
  · obtain ⟨c, hc⟩ := bdd_pt h hL ((0 : V), x)
    refine ⟨c, ?_⟩
    rw [Submodule.mem_comap]
    simpa using hc

theorem lat_prod {M : Submodule (oF F) V} {N : Submodule (oF F) W} (h : LF F q ϖ) (hM : Lat (F := F) M) (hN : Lat (F := F) N) :
    Lat (F := F) (M.prod N) := by
  haveI := h.ultra
  refine LatticeVolumeRatio.lat_of_pow h (hM.1.prod hN.1) fun x => ?_
  obtain ⟨c, hc⟩ := bdd_pt h hM x.1
  obtain ⟨d, hd⟩ := bdd_pt h hN x.2
  refine ⟨c + d, ?_⟩
  have e1 : ϖ ^ (c + d) • x.1 = ϖ ^ d • ϖ ^ c • x.1 := by rw [smul_smul, pow_add, mul_comm]
  have e2 : ϖ ^ (c + d) • x.2 = ϖ ^ c • ϖ ^ d • x.2 := by rw [smul_smul, pow_add]
  exact ⟨by show ϖ ^ (c + d) • x.1 ∈ M; rw [e1]; exact smul_mem_lattice_of_norm_le_one h hc (norm_uniformizer_pow_le_one h d),
    by show ϖ ^ (c + d) • x.2 ∈ N; rw [e2]; exact smul_mem_lattice_of_norm_le_one h hd (norm_uniformizer_pow_le_one h c)⟩

theorem chi_swap (M N : Submodule (oF F) V) : chi q M N = - chi q N M := by
  unfold chi; ring

theorem chi_prod (h : LF F q ϖ) {M₁ N₁ : Submodule (oF F) V} {M₂ N₂ : Submodule (oF F) W} (a₁ : Lat (F := F) M₁)
    (b₁ : Lat (F := F) N₁) (a₂ : Lat (F := F) M₂) (b₂ : Lat (F := F) N₂) :
    chi q (M₁.prod M₂) (N₁.prod N₂) = chi q M₁ N₁ + chi q M₂ N₂ := by
  have key : ∀ {P P' : Submodule (oF F) V} {Q Q' : Submodule (oF F) W}, Lat (F := F) P → Lat (F := F) P' → Lat (F := F) Q →
      Lat (F := F) Q' → Nat.log q (ix (P.prod Q) (P'.prod Q')) = Nat.log q (ix P P') + Nat.log q (ix Q Q') := by
    intro P P' Q Q' hP hP' hQ hQ'
    rw [FourierQuadraticAlgebra.FourierIndexRatio.latticeIndex_prod, latticeIndex_pow h hP hP', latticeIndex_pow h hQ hQ', ← pow_add, Nat.log_pow (one_lt_q h),
      Nat.log_pow (one_lt_q h), Nat.log_pow (one_lt_q h)]
  unfold chi
  rw [key a₁ b₁ a₂ b₂, key b₁ a₁ b₂ a₂]
  push_cast
  ring

theorem chi_graph (h : LF F q ϖ) {L : Submodule (oF F) (V × W)} (hL : Lat (F := F) L) :
    chi q L ((L.map (LinearMap.fst (oF F) V W)).prod (L.comap (LinearMap.inr (oF F) V W))) = 0 := by
  obtain ⟨P, hP⟩ : ∃ P, P = L.map (LinearMap.fst (oF F) V W) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = L.comap (LinearMap.inr (oF F) V W) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = L.map (LinearMap.snd (oF F) V W) := ⟨_, rfl⟩
  rw [← hP, ← hQ]
  have lP : Lat (F := F) P := hP ▸ lat_fst h hL
  have lQ : Lat (F := F) Q := hQ ▸ lat_inr h hL
  have lS : Lat (F := F) S := hS ▸ lat_snd h hL
  have lT := lat_prod h lP lS
  have lPQ := lat_prod h lP lQ
  have mP : ∀ {x y}, (x, y) ∈ L → x ∈ P := fun {x y} hxy => hP ▸ Submodule.mem_map.2 ⟨_, hxy, rfl⟩
  have mS : ∀ {x y}, (x, y) ∈ L → y ∈ S := fun {x y} hxy => hS ▸ Submodule.mem_map.2 ⟨_, hxy, rfl⟩
  have mQ : ∀ {y}, y ∈ Q ↔ ((0 : V), y) ∈ L := fun {y} => by rw [hQ, Submodule.mem_comap]; rfl
  have hQS : Q ≤ S := fun y hy => mS (mQ.1 hy)
  have hLT : L ≤ P.prod S := fun z hz => ⟨mP (x := z.1) (y := z.2) hz, mS (x := z.1) (y := z.2) hz⟩
  have hPQT : P.prod Q ≤ P.prod S := Submodule.prod_mono le_rfl hQS
  let t : S →ₗ[oF F] (P.prod S : Submodule (oF F) (V × W)) :=
    LinearMap.codRestrict (P.prod S) (LinearMap.inr (oF F) V W ∘ₗ S.subtype) fun y => Submodule.mem_prod.2 ⟨P.zero_mem, y.2⟩
  have e1 : ix S Q = ix (P.prod S) L := by
    refine HermitianClassLattices.ResultantIndex.ix_eq_of_surjective_mod_of_mem_iff S Q (P.prod S) L t ?_ ?_
    · rintro ⟨⟨x, y⟩, hx, hy⟩
      obtain ⟨⟨x', y'⟩, hz, hzx⟩ := Submodule.mem_map.1 (hP ▸ hx)
      obtain rfl : x' = x := hzx
      refine ⟨⟨y - y', S.sub_mem hy (mS hz)⟩, ?_⟩
      show (x', y) - ((0 : V), y - y') ∈ L
      simpa using hz
    · intro w
      exact mQ.symm
  have e2 : ix S Q = ix (P.prod S) (P.prod Q) := by
    refine HermitianClassLattices.ResultantIndex.ix_eq_of_surjective_mod_of_mem_iff S Q (P.prod S) (P.prod Q) t ?_ ?_
    · rintro ⟨⟨x, y⟩, hx, hy⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      show (x, y) - ((0 : V), y) ∈ P.prod Q
      have e : ((x, y) - ((0 : V), y) : V × W) = (x, 0) := by simp
      rw [e]
      exact Submodule.mem_prod.2 ⟨hx, Q.zero_mem⟩
    · intro w
      show ((0 : V), (w : W)) ∈ P.prod Q ↔ _
      simp
  have c1 := chi_le (q := q) h lT hL hLT
  have c2 := chi_le (q := q) h lT lPQ hPQT
  have c3 := chi_add (q := q) h hL lT lPQ
  rw [chi_swap L, c1, c2, ← e1, ← e2] at c3
  rw [← c3]
  ring

lemma neg_one_pow_natAbs_of_even {z : ℤ} (h : Even z) : (-1 : ℤ) ^ z.natAbs = 1 := (Int.natAbs_even.2 h).neg_one_pow
lemma neg_one_pow_natAbs_of_odd {z : ℤ} (h : Odd z) : (-1 : ℤ) ^ z.natAbs = -1 := (Int.natAbs_odd.2 h).neg_one_pow

theorem neg_one_pow_natAbs_add (x y : ℤ) : (-1 : ℤ) ^ (x + y).natAbs = (-1) ^ x.natAbs * (-1) ^ y.natAbs := by
  rcases Int.even_or_odd x with hx | hx <;> rcases Int.even_or_odd y with hy | hy
  · rw [neg_one_pow_natAbs_of_even (hx.add hy), neg_one_pow_natAbs_of_even hx, neg_one_pow_natAbs_of_even hy]; rfl
  · rw [neg_one_pow_natAbs_of_odd (hx.add_odd hy), neg_one_pow_natAbs_of_even hx, neg_one_pow_natAbs_of_odd hy]; rfl
  · rw [neg_one_pow_natAbs_of_odd (hx.add_even hy), neg_one_pow_natAbs_of_odd hx, neg_one_pow_natAbs_of_even hy]; rfl
  · rw [neg_one_pow_natAbs_of_even (hx.add_odd hy), neg_one_pow_natAbs_of_odd hx, neg_one_pow_natAbs_of_odd hy]; rfl

section alg
variable {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]

theorem RX_prod_fst (X₁ : A₁) (X₂ : A₂) :
    (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)).map (LinearMap.fst (oF F) A₁ A₂) = MonogenicOrder (F := F) X₁ := by
  unfold MonogenicOrder
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2

theorem RX_prod_snd (X₁ : A₁) (X₂ : A₂) :
    (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)).map (LinearMap.snd (oF F) A₁ A₂) = MonogenicOrder (F := F) X₂ := by
  unfold MonogenicOrder
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2

theorem monogenicOrder_prod_le (X₁ : A₁) (X₂ : A₂) :
    MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂) ≤ (MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂) := fun z hz =>
  ⟨RX_prod_fst (F := F) X₁ X₂ ▸ Submodule.mem_map.2 ⟨z, hz, rfl⟩, RX_prod_snd (F := F) X₁ X₂ ▸ Submodule.mem_map.2 ⟨z, hz, rfl⟩⟩

theorem prj_core (h : LF F q ϖ) {X₁ : A₁} {X₂ : A₂} {L : Submodule (oF F) (A₁ × A₂)}
    (hL : L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂)) : prL L ∈ StableLatticesUnder F X₁ ∧ scL L ∈ StableLatticesUnder F X₂ := by
  refine ⟨⟨lat_fst h hL.1, ?_⟩, ⟨lat_inr h hL.1, ?_⟩⟩
  · rintro _ hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    exact Submodule.mem_map.2 ⟨_, hL.2 z hz, rfl⟩
  · intro y hy
    have h1 : ((0 : A₁), y) ∈ L := hy
    have h2 := hL.2 _ h1
    show ((0 : A₁), X₂ * y) ∈ L
    simpa using h2

theorem chi_L (h : LF F q ϖ) {X₁ : A₁} {X₂ : A₂} (lR : Lat (F := F) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)))
    {L : Submodule (oF F) (A₁ × A₂)} (hL : Lat (F := F) L) :
    chi q L (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)) = chi q (prL L) (MonogenicOrder (F := F) X₁) + chi q (scL L) (MonogenicOrder (F := F) X₂) +
      chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)) := by
  have l1 : Lat (F := F) (MonogenicOrder (F := F) X₁) := RX_prod_fst (F := F) X₁ X₂ ▸ lat_fst h lR
  have l2 : Lat (F := F) (MonogenicOrder (F := F) X₂) := RX_prod_snd (F := F) X₁ X₂ ▸ lat_snd h lR
  have lP : Lat (F := F) (prL L) := lat_fst h hL
  have lQ : Lat (F := F) (scL L) := lat_inr h hL
  have lPQ := lat_prod h lP lQ
  have lRR := lat_prod h l1 l2
  have c0 : chi q L ((prL L).prod (scL L)) = 0 := chi_graph h hL
  rw [← chi_add (q := q) h hL lPQ lR, c0, ← chi_add (q := q) h lPQ lRR lR, chi_prod h lP l1 lQ l2]
  ring
end alg
end UnitaryTraceFormula.LatticeSignParity

namespace UnitaryTraceFormula.LatticeSignParity
open UnitaryTraceFormula.Fl
theorem prj0 : ProjectionStableLattices := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hD h₁ h₂ L hL
  exact prj_core hD.1 hL

theorem latticeSignProduct_holds : LatticeSignProduct := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hD h₁ h₂
  obtain ⟨hF, hQ, hfd, hadj, hint, hsd⟩ := hD
  have lR := IntegralClosureIndex.isLattice_monogenicOrder hF hadj hint
  have l1 : Lat (F := F) (MonogenicOrder (F := F) X₁) := RX_prod_fst (F := F) X₁ X₂ ▸ lat_fst hF lR
  have l2 : Lat (F := F) (MonogenicOrder (F := F) X₂) := RX_prod_snd (F := F) X₁ X₂ ▸ lat_snd hF lR
  refine ⟨?_, fun L hL => ?_⟩
  · rw [IntegralClosureIndex.chi_le hF (lat_prod hF l1 l2) lR (monogenicOrder_prod_le X₁ X₂)]
    exact Int.natCast_nonneg _
  · unfold sg
    rw [chi_L hF lR hL.1, neg_one_pow_natAbs_add, neg_one_pow_natAbs_add]
    ring
end UnitaryTraceFormula.LatticeSignParity
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.LatticeSignParity
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.NormClassesAtFactor UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}

theorem norm_quot {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A] {e x : A} (hx : x * (1 - e) = 1 - e) :
    Algebra.norm F x = Algebra.norm F (Ideal.Quotient.mk (Ideal.span {1 - e}) x) := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, I = Ideal.span {1 - e} := ⟨_, rfl⟩
  rw [← hI]
  let W : Submodule F A := I.restrictScalars F
  let T : A →ₗ[F] A := Algebra.lmul F A x
  have he' : W ≤ W.comap T := fun y hy => I.mul_mem_left x hy
  have hd := LinearMap.det_eq_det_mul_det W T he'
  have h1 : T.restrict he' = LinearMap.id := by
    ext ⟨y, hy⟩
    have hy' : y ∈ Ideal.span {1 - e} := hI ▸ hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy'
    show x * (c * (1 - e)) = c * (1 - e)
    linear_combination c * hx
  have h2 : (W.mapQ W T he').det = Algebra.norm F (Ideal.Quotient.mk I x) := by
    rw [Algebra.norm_apply]
    let g : (A ⧸ W) ≃ₗ[F] (A ⧸ I) := Submodule.Quotient.restrictScalarsEquiv F I
    rw [← LinearMap.det_conj _ g]
    congr 1
    ext z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  rw [Algebra.norm_apply, ← h2]
  rw [h1, LinearMap.det_id, one_mul] at hd
  exact hd

section field
variable {K : Type} [CommRing K] [Algebra F K] [FiniteDimensional F K]

theorem vN_one_of_LF (hF : LF F q ϖ) : algebraNormValuation ϖ (1 : Kˣ) = 0 := LatticeQuotientRepresentatives.normValuation_OAu hF (Subgroup.one_mem _)

theorem vN_pow_of_LF (hF : LF F q ϖ) (t : Kˣ) (n : ℕ) : algebraNormValuation ϖ (t ^ n) = n * algebraNormValuation ϖ t := by
  induction n with
  | zero => simpa using vN_one_of_LF hF
  | succ n ih => rw [pow_succ, LatticeQuotientRepresentatives.normValuation_mul_units hF, ih]; push_cast; ring

theorem par_even (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) (hK : IsField K) (hr : HasQuadraticRoot a b K) (t : Kˣ) : Even (algebraNormValuation ϖ t) := by
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field K := hK.toField
  obtain ⟨r, hr⟩ := hr
  exact UnitaryTraceFormula.Fl.QuadraticNormArithmetic.even_val_norm_of_root hF hQ hr t

theorem par_ex (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) (hK : IsField K) (hr : ¬ HasQuadraticRoot a b K) : ∃ t : Kˣ, Odd (algebraNormValuation ϖ t) := by
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field K := hK.toField
  exact UnitaryTraceFormula.QuadraticRootFiniteField.main hF hQ hr

theorem par_odd (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) (hK : IsField K) (hr : ¬ HasQuadraticRoot a b K) (t : Kˣ) (hU : IsAlgebraUniformizer F (t : K)) :
    Odd (algebraNormValuation ϖ t) := by
  haveI : Nontrivial K := ⟨hK.exists_pair_ne⟩
  obtain ⟨t', ht'⟩ := par_ex hF hQ hK hr
  obtain ⟨n, u, v, hu, hv, huv, h⟩ := hU t' t'.ne_zero
  let w : Kˣ := ⟨u, v, huv, by rw [mul_comm]; exact huv⟩
  have hw : algebraNormValuation ϖ w = 0 := LatticeQuotientRepresentatives.normValuation_OAu hF (Subgroup.subset_closure ⟨hu, hv⟩)
  rw [← Int.not_even_iff_odd] at ht' ⊢
  intro he
  apply ht'
  rcases h with h | h
  · have e1 : t' = t ^ n * w := Units.ext (by simpa [w] using h)
    rw [e1, LatticeQuotientRepresentatives.normValuation_mul_units hF, hw, add_zero, vN_pow_of_LF hF]
    exact he.mul_left _
  · have e1 : t' * t ^ n = w := Units.ext (by simpa [w] using h)
    have e2 := congrArg (algebraNormValuation ϖ) e1
    rw [LatticeQuotientRepresentatives.normValuation_mul_units hF, hw, vN_pow_of_LF hF] at e2
    have e3 : algebraNormValuation ϖ t' = -(n * algebraNormValuation ϖ t) := by linarith
    rw [e3]
    exact (he.mul_left _).neg
end field

section alg
variable {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A] {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}

theorem ex_unit (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) (i : Fin k) : ∃ t : Aˣ, (t : A) = π i + (1 - e i) := by
  obtain ⟨y, hy⟩ := U.pinv i
  have hp := U.pe i
  have he := D.idem i
  have h1 : (π i + (1 - e i)) * (y * e i + (1 - e i)) = 1 := by
    linear_combination e i * hy - hp + (2 - y) * he
  exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

theorem fac_par (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) (i : Fin k)
    (t : Aˣ) (ht : (t : A) = π i + (1 - e i)) : (i ∈ s → Even (algebraNormValuation ϖ t)) ∧ (i ∉ s → Odd (algebraNormValuation ϖ t)) := by
  have he := D.idem i
  have hp := U.pe i
  haveI := fdq (F := F) D U i
  have hK := kf (F := F) D U i
  let t' : (A ⧸ Ideal.span {1 - e i})ˣ := Units.map (Ideal.Quotient.mk (Ideal.span {1 - e i})).toMonoidHom t
  have h0 : Ideal.Quotient.mk (Ideal.span {1 - e i}) (1 - e i) = 0 := (mk_zero he).2 (by linear_combination -he)
  have ht' : (t' : A ⧸ Ideal.span {1 - e i}) = Ideal.Quotient.mk (Ideal.span {1 - e i}) (π i) := by
    show Ideal.Quotient.mk (Ideal.span {1 - e i}) (t : A) = _
    rw [ht, map_add, h0, add_zero]
  have hU : IsAlgebraUniformizer F (t' : A ⧸ Ideal.span {1 - e i}) := ht' ▸ isAlgebraUniformizer_factorQuotient D U i
  have hv : algebraNormValuation ϖ t = algebraNormValuation ϖ t' := by
    refine LatticeQuotientRepresentatives.zpow_inj hF ((LatticeQuotientRepresentatives.normValuation_spec hF t).symm.trans ?_)
    rw [← LatticeQuotientRepresentatives.normValuation_spec hF t']
    congr 1
    refine norm_quot ?_
    rw [ht]
    linear_combination -hp + he
  rw [hv]
  refine ⟨fun hi => par_even hF hQ hK ?_ t', fun hi => par_odd hF hQ hK ?_ t' hU⟩
  · obtain ⟨z, hz, hq⟩ := (D.spl i).1 hi
    refine ⟨Ideal.Quotient.mk _ z, ?_⟩
    have h1 := congrArg (Ideal.Quotient.mk (Ideal.span {1 - e i})) hq
    rw [map_zero, map_sub, map_sub, map_mul, map_mul, map_mul, mk_e he, mul_one] at h1
    have e1 : ∀ c : F, Ideal.Quotient.mk (Ideal.span {1 - e i}) (algebraMap F A c) =
      algebraMap F (A ⧸ Ideal.span {1 - e i}) c := fun c => rfl
    rw [e1, e1] at h1
    linear_combination h1
  · rintro ⟨r, hr⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h1 : Ideal.Quotient.mk (Ideal.span {1 - e i}) (r ^ 2 - (algebraMap F A a + algebraMap F A b * r)) = 0 := by
      rw [map_sub, map_pow, map_add, map_mul, hr]
      exact sub_eq_zero.2 rfl
    have h2 := (mk_zero he).1 h1
    refine hi ((D.spl i).2 ⟨r * e i, by rw [mul_assoc, he], ?_⟩)
    linear_combination h2 + r ^ 2 * he
end alg
end UnitaryTraceFormula.LatticeSignParity

namespace UnitaryTraceFormula.LatticeSignParity
open UnitaryTraceFormula.Fl
theorem etaUniformiserProduct_holds : EtaUniformiserProduct := by
  intro F _ q ϖ a b A _ _ hF hQ hfd hred k e π s D U S
  choose t ht using ex_unit D U
  have hs : sh e π S 1 = ((∏ i ∈ S, t i : Aˣ) : A) := by
    simp [sh, ht, Units.coe_prod]
  rw [hs]
  clear hs
  show (-1 : ℤ) ^ (algebraNormValuation ϖ (∏ i ∈ S, t i)).natAbs = _
  induction S using Finset.induction_on with
  | empty => simp [vN_one_of_LF hF]
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, LatticeQuotientRepresentatives.normValuation_mul_units hF, neg_one_pow_natAbs_add]
    obtain ⟨h1, h2⟩ := fac_par hF hQ D U j (t j) (ht j)
    by_cases hjs : j ∈ s
    · rw [neg_one_pow_natAbs_of_even (h1 hjs), one_mul, Finset.insert_sdiff_of_mem _ hjs, ih]
    · rw [neg_one_pow_natAbs_of_odd (h2 hjs), Finset.insert_sdiff_of_notMem _ hjs,
        Finset.card_insert_of_notMem (fun h => hj (Finset.mem_sdiff.1 h).1), pow_succ, ih]
      ring
end UnitaryTraceFormula.LatticeSignParity
end
end
section
namespace UnitaryTraceFormula
theorem latticeSignProduct_holds₂ : Fl.LatticeSignProduct := LatticeSignParity.latticeSignProduct_holds
theorem prj : Fl.ProjectionStableLattices := LatticeSignParity.prj0
theorem etaUniformiserProduct_holds₂ : Fl.EtaUniformiserProduct := LatticeSignParity.etaUniformiserProduct_holds
end UnitaryTraceFormula
end
section
namespace UnitaryTraceFormula
open Fl
theorem jacquetRallis_reduction (w2f : W2f) : JacquetRallisIdentity :=
  have h12 := fieldsToReducedAlgebras_holds w0 w1f w2f
  jacquetRallisAssembly_holds₂ jr1 jr2 (w6 wPsi w0 h12.1 h12.2 w4 w5)
theorem unitaryFundamentalLemma_reduction (w2f : W2f) : UnitaryFundamentalLemma :=
  cay (hermitianOfLatticeLemma_of_stableClassCount HermitianClassLattices.tSO HermitianClassLattices.tOK (of_sub3 (jacquetRallis_reduction w2f) cw ws etaUniformiserProduct_holds₂ fs0 prj fib latticeSignProduct_holds₂ pw pw1 pw2))
end UnitaryTraceFormula
end
section
namespace UnitaryTraceFormula
theorem fl : UnitaryFundamentalLemma := unitaryFundamentalLemma_reduction Fl.w2f
theorem unitOrbitalIntegralBasics_holds : UnitOrbitalIntegralBasics := fl0
end UnitaryTraceFormula
end
