import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.OrdinaryFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
open TotallyRealModularity.OrdinaryLocalFamily
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.FlatLocalFamily
def FlatLocalFamilyAtL : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (i : ZMod l →+* kl l)
  (r : Rep 2 (ZMod l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R), C < l → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P →
  Dec P ≤ Gal F → FiniteDimensional ℚ_[l] E → LocalLiftingRing.Large E F P → IsOpenKernelHom (loc F P) r → (∀ g ∈ loc F P, (r g).val.det = eb l g) →
  IsFlatOnInertia P r → LocalLiftingRing.IsUniv E (loc F P) (KhareWintenbergerLifts.dl i r) R ρ → ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (5 : ℕ) ≤ quotientKrullDim R (van R Z) ∧
    KhareWintenbergerLifts.dI (loc F P) R ρ ≤ van R Z ∧ ∀ y ∈ V R (van R Z), ∀ σ, IsPt (loc F P) ρ (y : R.R →+* Ql l) σ → TameTaylorWilesSystems.Box 2 1 F P σ
def FlatLocalFamilyImplication : Prop := TameTaylorWilesSystems.T.FontaineLaffailleIrreducible → PerfectRingCohomology.T.BoxCrystallineQuotientExists → PerfectRingCohomology.T.BoxEta → PerfectRingCohomology.T.DimEq → KhareWintenbergerLifts.T.Retr → LocalCrystallineLiftSplit → FlatLocalFamilyAtL

theorem flatLocalFamilyImplication_holds : FlatLocalFamilyImplication := by
  intro hFL hBR hBE hDE hRe hCr
  obtain ⟨C₁, hC₁⟩ := hFL 2 1
  obtain ⟨C₂, hC₂⟩ := hCr
  refine ⟨max (max C₁ C₂) 2, fun l _ E F P i r R ρ hC fdF hP hl hdec fd lar hr hdet hord hU => ?_⟩
  have h1 : C₁ < l := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have h2 : C₂ < l := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have hl2 : l ≠ 2 := (lt_of_le_of_lt (le_max_right _ _) hC).ne'
  have t : At l F P := ⟨fdF, hP, hl⟩
  obtain ⟨⟨σ₀, hσ₀, cσ₀, dσ₀⟩, hdet1⟩ := hC₂ l F P i r h2 fdF hP hl hdec hr hdet hord
  have sit : PerfectRingCohomology.UniversalLiftingRingData F P E _ R ρ := ⟨t, fd, lar, hU⟩
  obtain ⟨J, qJ, -⟩ := hBR 2 l F P E _ R ρ 1 sit
  have hpt : ∀ (x : Pt R) σ, IsPt (loc F P) ρ (x : R.R →+* Ql l) σ → (x ∈ V R J ↔ TameTaylorWilesSystems.Box 2 1 F P σ) :=
    fun x σ hx => qJ.pts x σ hx
  have hex : ∀ x : Pt R, ∃ σ, IsPt (loc F P) ρ (x : R.R →+* Ql l) σ := fun x =>
    ((ptInt l E R x fd).2.2 2 _ _ ρ hU.1).1
  have hlift : ∀ (x : Pt R) σ, IsPt (loc F P) ρ (x : R.R →+* Ql l) σ → σ ∈ Lifts (loc F P) (KhareWintenbergerLifts.dl i r) :=
    fun x σ hx => ((ptInt l E R x fd).2.2 2 _ _ ρ hU.1).2 σ hx
  have hbox0 : TameTaylorWilesSystems.Box 2 1 F P σ₀ := ⟨cσ₀, _, dσ₀, fun j _ a ha => by
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
    have := b.2
    exact ⟨by positivity, by norm_cast; omega⟩⟩
  obtain ⟨y₀, py₀, -⟩ := (LocalLiftingRing.regIff alg l 2 E (loc F P) _ R ρ fd (LocalLiftingRing.goodLoc l F P Fact.out fdF hP) hU).1 σ₀ hσ₀
  have hZne : (V R J).Nonempty := ⟨y₀, (hpt y₀ σ₀ py₀).2 hbox0⟩
  have hZe : V R J = {y : Pt R | ∃ σ, IsPt (loc F P) ρ (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box 2 1 F P σ} := by
    ext x; obtain ⟨σ, hσ⟩ := hex x
    exact ⟨fun h => ⟨σ, hσ, (hpt x σ hσ).1 h⟩, fun ⟨σ', a, b⟩ => (hpt x σ' a).2 b⟩
  obtain ⟨hG, μ, hμ, hdR⟩ := hC₁ l E F P _ R ρ _ h1 t hdec fd hU hZe hZne
  have L := BreuilKisin.deformationRing_hypotheses_holds.L
  have hη : ∀ σ ∈ Lifts (loc F P) (KhareWintenbergerLifts.dl i r), TameTaylorWilesSystems.Box 2 1 F P σ → PadicHodge.D.dR 2 l F P σ (PerfectRingCohomology.eta l 2) := fun σ hσ hb => by
    have e1 := (L.uniq 2 l F P σ₀ _ _ t hσ₀.1 dσ₀).1 (hdR σ₀ hσ₀ hbox0)
    exact (L.uniq 2 l F P σ _ _ t hσ.1 (hdR σ hσ hb)).2 fun j hj => (e1 j hj).symm
  have hV : V R (van R (V R J)) = V R J := PolarisedDeformation.th3.V_van J
  have qD : IsQuot (loc F P) R ρ (PadicHodge.D.S F F P (PerfectRingCohomology.eta l 2)) (van R (V R J)) := by
    refine ⟨(Ideal.isRadical_iff_quotient_reduced _).1 fun r ⟨n, hn⟩ => PolarisedDeformation.ca1.mem_van.2 fun y hy =>
      eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact PolarisedDeformation.ca1.mem_van.1 hn y hy), PolarisedDeformation.th3.quotientEllTorsionFree_van _, fun x σ hx => ?_⟩
    change x ∈ V R (van R (V R J)) ↔ _
    rw [hV, hpt x σ hx]
    refine ⟨fun hb => ⟨hη σ (hlift x σ hx) hb, hb.1⟩, fun hs => ⟨hs.2, _, hs.1, fun j _ z hz => ?_⟩⟩
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hz
    have := b.2
    exact ⟨by positivity, by norm_cast; omega⟩
  have hPr : (van R (V R J)).IsPrime := PolarisedDeformation.ca1.van_prime hG
  have hB := hBE 2 l F P E _ R ρ J _ sit qJ qD
  have hk := hDE 2 l F P E _ R ρ _ _ sit qD _ ⟨⟨hPr, le_rfl⟩, fun _ h _ => h.2⟩
  have hdeg := deg_pos (l := l) fdF hP hl
  have hk6 : ((4 + 2 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R (V R J)) := by
    rw [hk, hB.1]
    have : 4 + 2 ≤ 2 ^ 2 + PerfectRingCohomology.deg l F P * (2 * (2 - 1) / 2) + 1 := by
      norm_num; omega
    exact_mod_cast this
  have hres := residue_cyclotomic_mul_det_dual R i hdet
  have hIH : ∀ σ ∈ Ine P ⊓ Gal F, σ ∈ loc F P := fun σ hσ => ⟨Ideal.inertia_le_stabilizer P hσ.1, hσ.2⟩
  have hI : KhareWintenbergerLifts.dI (Ine P ⊓ Gal F) R ρ ≤ van R (V R J) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine mem_van.2 fun y hy => ?_
    obtain ⟨σ, hσ⟩ := hex y
    have e1 := hdet1 σ (hlift y σ hσ) ((hpt y σ hσ).1 hy) g hg.1
    have e2 : y (ρ g).val.det = (gen σ g).val.det := by
      have := (y : R.R →+* Ql l).map_det (ρ g).val
      rw [← hσ g (hIH g hg)]
      exact this
    have e3 : y (algebraMap _ R.R (integralCyclotomicChar E g)) = eps l g := y.commutes _
    rw [map_sub, map_mul, map_one, e2, e3, e1, sub_self]
  obtain ⟨Z₀, g0, k0, d0, c0⟩ := hRe l E F P _ R ρ _ 4 hl2 fdF hP fd hU hres hG hk6 hI
  refine ⟨Z₀, g0, by simpa using k0, d0, ?_⟩
  have hJZ : J ≤ van R Z₀ := fun r hr => mem_van.2 fun y hy => by
    obtain ⟨y₁, hy₁, ψ, hψ, hu, he⟩ := c0 y hy
    obtain ⟨σ₁, p₁⟩ := hex y₁
    obtain ⟨σ₂, p₂⟩ := hex y
    have hb : TameTaylorWilesSystems.Box 2 1 F P σ₂ := box_twist t (hlift _ _ p₂).1 (hlift _ _ p₁).1 hψ hu (fun g hg => by
      rw [← p₂ g hg, ← p₁ g hg]; exact he g hg) ((hpt y₁ σ₁ p₁).1 hy₁)
    exact (hpt y σ₂ p₂).2 hb hr
  intro y hy σ hσ
  exact (hpt y σ hσ).1 fun r hr => hy (hJZ hr)

end TotallyRealModularity.FlatLocalFamily
