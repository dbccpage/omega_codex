import Gln.ArtinConjecture.AllFields.EveryField.Operators.Local
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaProduct.DistributionProduct

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
open Set Function Topology IsLocalRing
open ArtinAllFields.EF.Op
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinAllFields.Kron (IsDist)
open ArtinAllFields.Cx (integ)

namespace ArtinAllFieldsProofs.KappaDistributionProduct

instance totallyDisconnectedSpace_units {p : ℕ} [Fact p.Prime] : TotallyDisconnectedSpace (Z2 p)ˣ :=
  ⟨fun _ _ ht _ hx _ hy => Units.ext
    ((ht.image _ Units.continuous_val.continuousOn).subsingleton (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))⟩

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k]
  {P : Type} [Fintype P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] (F : ∀ v, Model 𝔈 (𝒦 v)) (a b : ℕ)
  [NeZero a] [NeZero b] [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A] (𝔟 : ∀ v, Bd Λ A (𝒦 v)) (s : Bool) (Q : Quad p k 𝔈) (root : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p)

def fac (v : P) (U : Set ((Z2 p)ˣ × (Z2 p)ˣ)) : A := (𝔟 v).φ (kappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀ U)

include Q root

omit [Fintype P] in
theorem isUnitDist_fac (v : P) : IsUnitDist (fac F a b 𝔟 s v) := by
  obtain ⟨⟨hd, n, hn, h⟩, -, -⟩ := isKappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀ Q (root v)
  refine ⟨fun U U' hU hU' d => by simp only [fac, hd U U' hU hU' d, map_add], (𝔟 v).φ ∘ n,
    fun U U' hU hU' d => by simp only [comp_apply, hn U U' hU hU' d, map_add], fun U hU => ?_⟩
  refine (integ_map (𝔟 v).φ hd (f := fun z => n ((z * ·) ⁻¹' U)) ((isLocallyConstant_translate hU).comp _)).trans ?_
  rw [h U hU]
  by_cases e : 1 ∈ U <;> simp [e]

theorem kappaAll_spec : IsDist .univ (kappaAll F a b 𝔟 s) ∧
    ∀ U : P → Set _, (∀ v, IsClopen (U v)) → kappaAll F a b 𝔟 s (univ.pi U) = ∏ v, fac F a b 𝔟 s v (U v) := by
  have hm (v : P) : IsDist .univ (fac F a b 𝔟 s v) := (isUnitDist_fac F a b 𝔟 s Q root v).dist
  unfold kappaAll
  exact Classical.epsilon_spec (p := fun κ : Set (P → (Z2 p)ˣ × (Z2 p)ˣ) → A => IsDist .univ κ ∧
    ∀ U : P → Set _, (∀ v, IsClopen (U v)) → κ (univ.pi U) = ∏ v, fac F a b 𝔟 s v (U v))
    ⟨_, isDist_prodDist hm, fun _ hU => prodDist_pi hm hU⟩

theorem isUnitDist_all : IsUnitDist (kappaAll F a b 𝔟 s) := by
  obtain ⟨hd, box⟩ := kappaAll_spec F a b 𝔟 s Q root
  exact ⟨hd, exists_inv hd (fun v => (isUnitDist_fac F a b 𝔟 s Q root v).dist) box
    fun v => (isUnitDist_fac F a b 𝔟 s Q root v).inv⟩

theorem swap_all : ∃ u : ℤˣ, ∀ U, IsClopen U →
    kappaAll F b a 𝔟 s ((Prod.swap ∘ ·) ⁻¹' U) = u • kappaAll F a b 𝔟 s U := by
  choose u hu using fun v : P => kappa_swap (F v) s a b (𝔟 v).S (𝔟 v).Λ₀ Q (root v)
  obtain ⟨hd, box⟩ := kappaAll_spec F a b 𝔟 s Q root
  obtain ⟨hd', box'⟩ := kappaAll_spec F b a 𝔟 s Q root
  have hc : Continuous fun x : P → (Z2 p)ˣ × (Z2 p)ˣ => Prod.swap ∘ x :=
    continuous_pi fun v => continuous_swap.comp (continuous_apply v)
  refine ⟨∏ v, u v, fun U hU => ext_pi (m := fun U => kappaAll F b a 𝔟 s ((Prod.swap ∘ ·) ⁻¹' U))
    (m' := fun U => (∏ v, u v) • kappaAll F a b 𝔟 s U) ?_ ?_ ?_ hU⟩
  · intro U U' hU hU' d
    exact (congr_arg _ preimage_union).trans (add_of_isClopen hd' ((isTest_iff.1 hU).preimage hc)
      ((isTest_iff.1 hU').preimage hc) (d.preimage _))
  · intro U U' hU hU' d
    simp only [hd U U' hU hU' d, smul_add]
  · intro B hB
    rw [show (fun x : P → (Z2 p)ˣ × (Z2 p)ˣ => Prod.swap ∘ x) ⁻¹' univ.pi B = univ.pi fun v => Prod.swap ⁻¹' B v by ext x; simp,
      box' _ fun v => (hB v).preimage continuous_swap, box _ hB]
    simp only [fac, hu, Units.smul_def, map_zsmul]
    simp only [zsmul_eq_mul, Finset.prod_mul_distrib, Units.coe_prod, Int.cast_prod]

end ArtinAllFieldsProofs.KappaDistributionProduct
