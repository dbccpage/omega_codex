import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology ComplexConjugate
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

section ConjugateForm₂
variable {F : Type} [Field F] [NumberField F]

theorem cusp_conj {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.IsCuspForm (fun x => conj (φ x)) where
  cont := (Complex.continuous_conj).comp h.cont
  inv γ g := by simp only [h.inv γ g]
  cen z := by
    obtain ⟨c, hc⟩ := h.cen z
    exact ⟨conj c, fun g => by simp only [hc g, map_mul]⟩
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => by rw [Complex.norm_conj]; exact hC g⟩
  cusp i hi hi' μ _ D hD g := by
    have := h.cusp i hi hi' μ D hD g
    rw [integral_conj, this, map_zero]
  ne := by
    intro h0
    apply h.ne
    funext x
    have := congrFun h0 x
    simpa using this

def conjForm (f : RamanujanSelberg.Form F) : RamanujanSelberg.Form F := ⟨f.n, f.pos, fun x => conj (f.φ x), cusp_conj f.cusp⟩

end ConjugateForm₂
section satc
variable {F : Type} [Field F] [NumberField F]

theorem esymm_conj (s : Multiset ℂ) (k : ℕ) : (s.map conj).esymm k = conj (s.esymm k) := by
  simp [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum, map_multiset_prod,
    Function.comp_def]

theorem finsum_conj {α : Sort*} (f : α → ℂ) : ∑ᶠ i, conj (f i) = conj (∑ᶠ i, f i) :=
  ((starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective (RingHom.injective _) f).symm

theorem hecke_conj {n : ℕ} (v : RamanujanSelberg.Pl F) (t : GL (Fin n) (v.adicCompletion F)) (φ : RamanujanSelberg.G F n → ℂ) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.hecke v t (fun x => conj (φ x)) g = conj (RamanujanSelberg.hecke v t φ g) := by
  unfold RamanujanSelberg.hecke
  rw [← finsum_conj]
  congr 1; funext h
  exact finsum_conj (fun _ => φ (g * RamanujanSelberg.finitePlaceEmbedding v (Quotient.out h)))

theorem sat_conj {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a) :
    RamanujanSelberg.Sat v (fun x => conj (φ x)) (a.map conj) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [Multiset.card_map]; exact h1, fun k hk g => by simp only [h2 k hk g], fun ϖ hϖ i hi g => ?_⟩
  rw [hecke_conj, h3 ϖ hϖ i hi g, esymm_conj]
  simp only [map_mul, map_pow, Complex.conj_ofReal]
end satc

section satu
variable {F : Type} [Field F] [NumberField F]

theorem unif_ex (v : RamanujanSelberg.Pl F) : ∃ ϖ : (v.adicCompletion F)ˣ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h0 : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    have : v.valuation F π = 0 := by
      rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation', h, map_zero]
    rw [this] at hπ; exact WithZero.zero_ne_coe hπ
  refine ⟨Units.mk0 _ h0, ?_⟩
  show Valued.v (π : v.adicCompletion F) = _
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]

theorem multiset_eq_of_esymm {n : ℕ} {a b : Multiset ℂ} (ha : a.card = n) (hb : b.card = n)
    (h : ∀ i ≤ n, a.esymm i = b.esymm i) : a = b := by
  have hP : (a.map fun x => Polynomial.X - Polynomial.C x).prod = (b.map fun x => Polynomial.X - Polynomial.C x).prod := by
    ext k
    by_cases hk : k ≤ n
    · have e1 := Multiset.prod_X_sub_C_coeff a (k := k) (by omega)
      have e2 := Multiset.prod_X_sub_C_coeff b (k := k) (by omega)
      rw [ha] at e1
      rw [hb] at e2
      rw [e1, e2, h (n - k) (by omega)]
    · push Not at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hb]; exact hk
      · rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, ha]; exact hk
  have := congrArg Polynomial.roots hP
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

theorem sat_unique {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0) {v : RamanujanSelberg.Pl F} {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra hz; push Not at hz; exact h0 (funext hz)
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  refine multiset_eq_of_esymm ha.1 hb.1 fun i hi => ?_
  have e := (ha.2.2 ϖ hϖ i hi g).symm.trans (hb.2.2 ϖ hϖ i hi g)
  have hq : ((Real.sqrt (RamanujanSelberg.q v) : ℂ)) ^ (i * (n - i)) ≠ 0 := by
    apply pow_ne_zero
    have : (0 : ℝ) < Real.sqrt (RamanujanSelberg.q v) := Real.sqrt_pos.2 (by
      unfold RamanujanSelberg.q
      have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
      exact_mod_cast Nat.pos_of_ne_zero this)
    exact_mod_cast this.ne'
  have := mul_right_cancel₀ hg e
  exact mul_left_cancel₀ hq this
end satu

section ConjugateFormData
variable {F : Type} [Field F] [NumberField F]

theorem sph_conj (f : RamanujanSelberg.Form F) (h : ArtinGalois.Aut.Sph f.φ) : ArtinGalois.Aut.Sph (conjForm f).φ :=
  h.mono fun v ⟨a, ha⟩ => ⟨a.map conj, sat_conj ha⟩

theorem sat_eq {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a) :
    ArtinGalois.Pair.sat φ v = a := by
  unfold ArtinGalois.Pair.sat
  have hex : ∃ a, RamanujanSelberg.Sat v φ a := ⟨a, ha⟩
  rw [dif_pos hex]
  exact sat_unique h0 hex.choose_spec ha

theorem satakeData_conjForm_ae_eq_star (f : RamanujanSelberg.Form F) (h : ArtinGalois.Aut.Sph f.φ) :
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum (conjForm f)) (star (ArtinGalois.Pair.cuspFormDatum f)) := by
  filter_upwards [h] with v ⟨a, ha⟩ m _
  have h0 : (conjForm f).φ ≠ 0 := (conjForm f).cusp.ne
  have e1 : ArtinGalois.Pair.sat f.φ v = a := sat_eq f.cusp.ne ha
  have e2 : ArtinGalois.Pair.sat (conjForm f).φ v = a.map conj := sat_eq h0 (sat_conj ha)
  simp only [ArtinGalois.Pair.cuspFormDatum, Pi.star_apply, e1, e2, ArtinGalois.Pair.ps, Multiset.map_map, Function.comp_def]
  rw [show star (Multiset.map (fun x => x ^ m) a).sum = conj (Multiset.map (fun x => x ^ m) a).sum from rfl,
    map_multiset_sum, Multiset.map_map]
  simp [Function.comp_def]
end ConjugateFormData

end ArtinGaloisProofs.TensorFunctionalEquation
