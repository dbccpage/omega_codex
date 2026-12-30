import Gln.Functoriality.Statements.LocalFields.ArtinConductor.Defs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh induceCharacter chQ nrm deligneEpsilon psi sd nPsi cond ptV subgroupExtendByZero₃ chP IsUnramifiedIrreducible GoodPsi Mat ch restrictConjCharacter BoundedIrreducibleWeilCharacter dec)
open WeilDeligneTheory (isWeilCharacter_iff)
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.IntegralConductorCharacters
variable {x y : Pt} {N : Fld} {n k : ℕ} {θ θ' : G → ℂ}
theorem finiteInQ (h : Lev x N) : Finite (InertiaQuotient x N) := by
  have := h.1
  have := WeilDeligneTheory.gal_fi h.1
  exact Subgroup.finite_quotient_of_finiteIndex
def artinLin (x : Pt) (N : Fld) (h : Lev x N) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun := artin x N
  map_add' a b := by
    have := finiteInQ h
    have : Fintype (InertiaQuotient x N) := Fintype.ofFinite _
    simp only [artin, finsum_eq_sum_of_fintype, ← add_div, ← Finset.sum_add_distrib, Pi.add_apply]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c a := by
    have := finiteInQ h
    have : Fintype (InertiaQuotient x N) := Fintype.ofFinite _
    simp only [artin, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem artin_add (h : Lev x N) : artin x N (θ + θ') = artin x N θ + artin x N θ' := (artinLin x N h).map_add θ θ'
theorem artin_zero (h : Lev x N) : artin x N 0 = 0 := (artinLin x N h).map_zero
theorem artin_congr (h : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = θ' g) : artin x N θ = artin x N θ' := by
  simp only [artin, h 1 (one_mem _)]
  congr 1
  exact finsum_congr fun g => by rw [h _ g.out.2]
def HasStableArtinConductor (x : Pt) (θ : G → ℂ) (a : ℤ) : Prop :=
  ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧ ∀ N, Lev x N → N₀ ≤ N → artin x N θ = a
def HasIntegralConductorExponent (x : Pt) (θ : G → ℂ) (n : ℕ) : Prop :=
  IsCh x.k x.P n θ ∧ ∃ a : ℤ, HasStableArtinConductor x θ a ∧ HasEpsilonExponent₅ x θ ((a : ℝ) + n * (nPsi x (psi x) : ℝ))
theorem dim_eq (h : IsCh x.k x.P n θ) (h' : IsCh x.k x.P k θ) : n = k := by
  have := (isWeilCharacter_iff.1 h).one
  have := (isWeilCharacter_iff.1 h').one
  exact_mod_cast (‹θ 1 = n›).symm.trans ‹θ 1 = k›
theorem isCharacter_add₂ (h : IsCh x.k x.P n θ) (h' : IsCh x.k x.P k θ') : IsCh x.k x.P (n + k) (θ + θ') :=
  isWeilCharacter_iff.2 ((isWeilCharacter_iff.1 h).add (isWeilCharacter_iff.1 h'))
theorem HasStableArtinConductor.add {a b : ℤ} : HasStableArtinConductor x θ a → HasStableArtinConductor x θ' b → HasStableArtinConductor x (θ + θ') (a + b) :=
  fun ⟨A, fa, ha⟩ ⟨B, fb, hb⟩ => ⟨A ⊔ B, inferInstance, fun N l e => by
    rw [artin_add l, ha N l (le_sup_left.trans e), hb N l (le_sup_right.trans e)]; push_cast; rfl⟩
theorem HasIntegralConductorExponent.add (hE : EpsilonExponentProperties₂) : HasIntegralConductorExponent x θ n → HasIntegralConductorExponent x θ' k → HasIntegralConductorExponent x (θ + θ') (n + k) :=
  fun ⟨h, a, ha, ea⟩ ⟨h', b, hb, eb⟩ => ⟨isCharacter_add₂ h h', a + b, ha.add hb, by
    have := hE.add x n k θ θ' _ _ h h' ea eb
    convert this using 1
    push_cast; ring⟩
theorem HasIntegralConductorExponent.nsmul (hE : EpsilonExponentProperties₂) (z : HasIntegralConductorExponent x 0 0) (h : HasIntegralConductorExponent x θ n) (c : ℕ) : HasIntegralConductorExponent x (c • θ) (c * n) := by
  induction c with
  | zero => simpa using z
  | succ c ih =>
    rw [succ_nsmul, add_mul, one_mul]
    exact ih.add hE h
theorem nrm_one_on (z : ℂ) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) : nrm x.k x.P z g = 1 := WeilDeligneTheory.nrm_I LocalCoefficients.Loc.WeilGroupRankOne.weil x z hg
theorem HasIntegralConductorExponent.tw (hE : EpsilonExponentProperties₂) (z : ℂ) : HasIntegralConductorExponent x θ n → HasIntegralConductorExponent x (θ * nrm x.k x.P z) n :=
  fun ⟨h, a, ⟨N₀, f0, ha⟩, ea⟩ => ⟨(isWeilCharacter_iff.1 h).tw LocalCoefficients.Loc.WeilGroupRankOne.weil False.elim |>.isWeilCharacter₂, a, ⟨N₀, f0, fun N l e => by
    rw [← ha N l e]
    exact artin_congr fun g hg => by simp [nrm_one_on z hg]⟩, hE.twist x θ _ z ea⟩
theorem hasIntegralConductorExponent_zero (hE : EpsilonExponentProperties₂) : HasIntegralConductorExponent x 0 0 := by
  have h0 : IsCh x.k x.P 0 (0 : G → ℂ) := isWeilCharacter_iff.2 WeilDeligneTheory.IsSmoothCharacterBounded.zero
  obtain ⟨m, hm⟩ := hE.exi x 0 0 h0
  have h1 := hE.add x 0 0 0 0 m m h0 h0 hm hm
  rw [add_zero] at h1
  have h2 : m = 0 := by linarith [hE.uniq x 0 m (m + m) hm h1]
  refine ⟨h0, 0, ⟨⊥, inferInstance, fun N l _ => by simpa using artin_zero l⟩, by simpa [h2] using hm⟩
theorem HasIntegralConductorExponent.cancel (hE : EpsilonExponentProperties₂) (h : IsCh x.k x.P n θ) {θ' : G → ℂ} :
    HasIntegralConductorExponent x θ' k → HasIntegralConductorExponent x (θ + θ') (n + k) → HasIntegralConductorExponent x θ n := by
  rintro ⟨h', a, ⟨A, fa, ha⟩, ea⟩ ⟨-, b, ⟨B, fb, hb⟩, eb⟩
  obtain ⟨m, hm⟩ := hE.exi x n θ h
  have e1 := hE.uniq x _ _ _ (hE.add x n k θ θ' _ _ h h' hm ea) eb
  refine ⟨h, b - a, ⟨A ⊔ B, inferInstance, fun N l e => ?_⟩, ?_⟩
  · have := hb N l (le_sup_right.trans e)
    rw [artin_add l, ha N l (le_sup_left.trans e)] at this
    push_cast
    linear_combination this
  · convert hm using 1
    push_cast at e1 ⊢
    linarith
end WeilDeligneDictionary.EpsilonArtinConductor.IntegralConductorCharacters
