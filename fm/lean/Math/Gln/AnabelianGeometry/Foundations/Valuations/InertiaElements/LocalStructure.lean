import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.NormaliserHypothesis
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.CentraliserStatements
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.LocalStructureLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.SylowRestrictScalars
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.ComparisonOfDefinitions
import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.FromRankOne
import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.RootsOfUnityFixed
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.InertiaSubgroup

noncomputable section

namespace PadicSections
namespace G

def ExistsFrobeniusAtPlace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K']
    [Algebra F K'], B.IsFunField F K' → ∀ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ →
    ∃ (ph : HE.GK K') (n : ℕ), HE.Fr p ph s n

theorem cyclotomic_exponent_mod_eq_prime_pow_mod {K : Type} [Field K] {p r : ℕ} (s : ValuationSubring (HE.Cl K))
    (h : HE.GK K) (n N a : ℕ) (hFr : HE.Fr p h s n)
    (hsM : ∃ t : ℕ, ((r ^ N : ℕ) : HE.Cl K) * t = 1) (hM : 0 < r ^ N)
    (hcyc : ∀ ζ : HE.Cl K, ζ ^ (r ^ N) = 1 → h ζ = ζ ^ a) :
    a % (r ^ N) = (p ^ n) % (r ^ N) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_natCast_mul_eq_one (A := HE.Cl K) (r ^ N) hsM
  have hζM : ζ ^ (r ^ N) = 1 := hζ.pow_eq_one
  have h1 : h ζ = ζ ^ a := hcyc ζ hζM
  have h2 : h ζ = ζ ^ (p ^ n) := rootsOfUnity_eq_of_valuation_sub_lt_one₂ s hM hsM
    (by rw [← map_pow, hζM, map_one])
    (by rw [← pow_mul, mul_comm, pow_mul, hζM, one_pow])
    (hFr.2.2 ζ (valuation_eq_one_and_mem_of_pow_eq_one s hM.ne' hζM).2)
  have hmod : ∀ x : ℕ, ζ ^ x = ζ ^ (x % r ^ N) := by
    intro x
    conv_lhs => rw [← Nat.mod_add_div x (r ^ N)]
    rw [pow_add, pow_mul, hζM, one_pow, mul_one]
  have e : ζ ^ (a % r ^ N) = ζ ^ ((p ^ n) % r ^ N) := by rw [← hmod, ← hmod, ← h1, h2]
  exact hζ.pow_inj (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) e


theorem conj_eq_pow_prime_pow_of_cyclotomic {K : Type} [Field K] {p r : ℕ} [Fact r.Prime]
    (s : ValuationSubring (HE.Cl K)) (τ h : HE.GK K) (n : ℕ) (c : ℤ_[r])
    (hτr : IsProPrimeElement r (τ : GaloisClosureAutGroup K (HE.Cl K))) (hFr : HE.Fr p h s n)
    (hsR : ∃ t : ℕ, (r : HE.Cl K) * t = 1)
    (hrel : IsConjugateAdicPower r (τ : GaloisClosureAutGroup K (HE.Cl K)) h c)
    (hcyc : ∀ (N : ℕ) (ζ : HE.Cl K), ζ ^ (r ^ N) = 1 → h ζ = ζ ^ (PadicInt.appr c N)) :
    h * τ * h⁻¹ = τ ^ (p ^ n) := by
  ext bb
  obtain ⟨k1, hk1⟩ := hτr bb
  obtain ⟨k2, hk2⟩ := hτr (h.symm bb)
  have hb1 := isProPrimeElement_up hk1 (max k1 k2) (le_max_left _ _)
  have hb2 := isProPrimeElement_up hk2 (max k1 k2) (le_max_right _ _)
  have e := hrel (max k1 k2) bb hb1 hb2
  rw [e]
  set N := max k1 k2
  have hsM : ∃ t : ℕ, ((r ^ N : ℕ) : HE.Cl K) * t = 1 := by
    obtain ⟨t, ht⟩ := hsR
    exact ⟨t ^ N, by push_cast; rw [← mul_pow, ht, one_pow]⟩
  have hM : 0 < r ^ N := pow_pos (Fact.out : r.Prime).pos N
  have hmod := cyclotomic_exponent_mod_eq_prime_pow_mod s h n N _ hFr hsM hM (hcyc N)
  rw [algEquiv_pow_apply_eq_pow_mod₂ τ (r ^ N) _ bb hb1, hmod, ← algEquiv_pow_apply_eq_pow_mod₂ τ (r ^ N) (p ^ n) bb hb1]

theorem inertia_local_structure_of_frobenius (hN : FunctionFieldGaloisInertia) (hF : ExistsFrobeniusAtPlace) : InertiaLocalStructure := by
  intro p _ F K' _ _ _ _ _ hK r s ta hr hrp hs hpro hta
  have : Fact r.Prime := ⟨hr⟩
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p :=
    charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  have hS := isFiniteFunctionFieldSetting_closure (E := K') p F Fact.out inferInstance inferInstance hK
  have L := hN p F K'
  obtain ⟨τ, -, hτi, hτr, hconj, hfratt⟩ := L.n4 r inferInstance hS hrp s hs
  obtain ⟨w, hwi, -, b, hb⟩ := hconj ta ((isInertiaElement_iff_inertAt ta s).mpr hta) ((proL_iff_isProPrimeElement r ta).mp hpro)
  have hwc : w * ta * w⁻¹ ∈ closure (Subgroup.zpowers τ : Set (HE.GK K')) :=
    mem_closure_zpowers_of_isPadicPow r τ _ hτr b hb
  let φ : HE.GK K' →* HE.GK K' := (MulAut.conj w⁻¹).toMonoidHom
  have hφ : ∀ g, φ g = w⁻¹ * g * w := by intro g; simp [φ, MulAut.conj_apply]
  have hφc : Continuous φ := by
    have : (φ : HE.GK K' → HE.GK K') = fun g => w⁻¹ * g * w := funext hφ
    rw [this]; exact (continuous_const.mul continuous_id).mul continuous_const
  have hφcl : ∀ x ∈ closure (Subgroup.zpowers τ : Set (HE.GK K')),
      w⁻¹ * x * w ∈ closure (Subgroup.zpowers (w⁻¹ * τ * w) : Set (HE.GK K')) := by
    intro x hx
    have h1 := image_closure_subset_closure_image hφc ⟨x, hx, rfl⟩
    rwa [← Subgroup.coe_map, MonoidHom.map_zpowers, hφ, hφ] at h1
  have hIG : ∀ g : HE.GK K', g ∈ ClosureInertiaSubgroup (E := K') (A := HE.Cl K') s ↔ HE.InertAt g s :=
    fun g => (isInertiaElement_iff_inertAt g s)
  have hta'I : HE.InertAt (w⁻¹ * τ * w) s := (hIG _).mp
    (mul_mem (mul_mem (inv_mem hwi) hτi) hwi)
  have hta'P : HE.IsProLElement r (w⁻¹ * τ * w) := by
    have := isProPrimeElement_conj hτr w⁻¹
    rw [inv_inv] at this
    exact (proL_iff_isProPrimeElement r _).mpr this
  obtain ⟨ph0, n, hFr0⟩ := hF p F K' hK s hs
  obtain ⟨w0, h, hw0i, -, hph0, c, -, hrel, hcyc⟩ :=
    hfratt ph0 ((fixesValuationSubring_closure_iff ph0 s).mpr hFr0.2.1)
  have hFrh : HE.Fr p h s n := by
    have e : h = w0⁻¹ * ph0 := by rw [hph0]; group
    rw [e]
    exact frobenius_inertia_mul₂ _ _ s n ((hIG _).mp (inv_mem hw0i)) hFr0
  have hhτ := conj_eq_pow_prime_pow_of_cyclotomic s τ h n c hτr hFrh (exists_natCast_mul_natCast_eq_one hS r hr hrp) hrel hcyc
  refine ⟨w⁻¹ * τ * w, w⁻¹ * h * w, n, hta'P, hta'I, ?_, ?_, inertAt_fixes_kSet _ s hta'I, ?_, ?_⟩
  · intro x hxI hxP
    obtain ⟨wx, hwxi, -, bx, hbx⟩ := hconj x ((isInertiaElement_iff_inertAt x s).mpr hxI) ((proL_iff_isProPrimeElement r x).mp hxP)
    refine ⟨w⁻¹ * wx, (hIG _).mp (mul_mem (inv_mem hwi) hwxi), ?_⟩
    have := hφcl _ (mem_closure_zpowers_of_isPadicPow r τ _ hτr bx hbx)
    convert this using 1
    group
  · have := hφcl _ hwc
    convert this using 1
    group
  · have e : w⁻¹ * h * w = w⁻¹ * (h * w) := by rw [mul_assoc]
    rw [e]
    exact frobenius_inertia_mul₂ _ _ s n ((hIG _).mp (inv_mem hwi))
      (frobenius_mul_inertia h w s n ((hIG _).mp hwi) hFrh)
  · calc w⁻¹ * h * w * (w⁻¹ * τ * w) * (w⁻¹ * h * w)⁻¹ = w⁻¹ * (h * τ * h⁻¹) * w := by group
      _ = w⁻¹ * τ ^ (p ^ n) * w := by rw [hhτ]
      _ = (w⁻¹ * τ * w) ^ (p ^ n) := by
        have := conj_pow (a := w⁻¹) (b := τ) (i := p ^ n)
        rw [inv_inv] at this
        exact this.symm

theorem inertialPair_of_existsFrobeniusAtPlace (hN : FunctionFieldGaloisInertia) (hR : RatFuncZModIsFunctionField) (hF : ExistsFrobeniusAtPlace) :
    InertialPairOfNontrivialImage :=
  inertialPairOfNontrivialImage_of_galoisInertia hN hR (inertia_local_structure_of_frobenius hN hF)

end G
end PadicSections
