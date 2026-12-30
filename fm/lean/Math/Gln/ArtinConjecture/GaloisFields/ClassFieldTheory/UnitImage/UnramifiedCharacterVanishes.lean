import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.ClassNumberPower
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedZpCharacter
open CharactersWithLocalConditions WeilDeligneTheory
set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A]
  [IsTopologicalGroup A]

lemma nu_loc_pow [IsTotallyComplex k] (F : Ab (Gal k) →* A) (hFc : Continuous F)
    (hF : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1)
    (w : HeightOneSpectrum (𝓞 k)) (c : (w.adicCompletion k)ˣ) :
    nu F (WeilDeligneTheory.F.atI w c) ^ classNumber k = 1 := by
  obtain ⟨ϖ, hϖ, hν⟩ := nu_pi F hFc hF w
  have he : WeilDeligneTheory.F.od (c ^ (classNumber k : ℤ) * (ϖ ^ WeilDeligneTheory.F.od c)⁻¹) = 0 := by
    rw [WeilDeligneTheory.F.completion_ord_mul, ← zpow_neg, WeilDeligneTheory.F.completion_ord_zpow, WeilDeligneTheory.F.completion_ord_zpow, hϖ]; ring
  have hu : Valued.v ((c ^ (classNumber k : ℤ) * (ϖ ^ WeilDeligneTheory.F.od c)⁻¹ : (w.adicCompletion k)ˣ) :
      w.adicCompletion k) = 1 := by
    rw [WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂, he, neg_zero, WithZero.exp_zero]
  have := nu_unit F hF w _ hu
  simp only [map_mul, map_inv, map_zpow, hν, one_zpow, inv_one, mul_one] at this
  rwa [zpow_natCast] at this

lemma nu_pow [IsTotallyComplex k] (F : Ab (Gal k) →* A) (hFc : Continuous F)
    (hF : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1)
    (a : IdeleGroup₄ k) : nu F a ^ classNumber k = 1 := by
  have : IsEmpty {w : InfinitePlace k // w.IsReal} :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
  rw [WeilDeligneTheory.F.idele_eq_real_mul_complex_mul_finite₂ a]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rw [map_mul, mul_pow]
  have h1 : nu F ((1, a.1.2), 1) = 1 := by show F (globalArtinMap₂ k _) = 1; rw [phi_inf, map_one]
  rw [h1, one_pow, one_mul]
  have hZ : IsClosed {x : IdeleGroup₄ k | nu F x ^ classNumber k = 1} :=
    isClosed_eq ((nu_cont hFc).pow _) continuous_const
  exact hZ.mem_of_tendsto (WeilDeligneTheory.F.tends_prod a) (Eventually.of_forall fun S => by
    show nu F _ ^ _ = 1
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun w _ => nu_loc_pow F hFc hF w _)

theorem unr (p : ℕ) [Fact p.Prime] (k : Fld) [NumberField k] [IsTotallyComplex k] (lam : G → ℤ_[p])
    (hadd : ∀ x ∈ Gal k, ∀ y ∈ Gal k, lam (x * y) = lam x + lam y) (hc : ContinuousOn lam (Gal k))
    (hi : ∀ P : Ideal Zb, P.IsMaximal → ∀ h ∈ Ine P ⊓ Gal k, lam h = 0) : ∀ h ∈ Gal k, lam h = 0 := by
  have l1 : lam 1 = 0 := by
    have := hadd 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact left_eq_add.1 this
  let χ : Gal k →* Multiplicative ℤ_[p] :=
    { toFun := fun g => Multiplicative.ofAdd (lam g)
      map_one' := by show Multiplicative.ofAdd (lam 1) = 1; rw [l1]; rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (lam (x * y : G)) = _
        rw [hadd _ x.2 _ y.2, ofAdd_add] }
  have hχ : Continuous χ := continuous_ofAdd.comp hc.domRestrict
  obtain ⟨F, hFc, hFχ⟩ := WeilDeligneTheory.F.ab_lift χ hχ
  have hF : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1 := by
    intro P hP g hg
    rw [hFχ]
    show Multiplicative.ofAdd (lam g) = 1
    rw [hi P hP g ⟨hg, g.2⟩]; rfl
  intro g hg
  have hZ : IsClosed {z : Ab (Gal k) | F z ^ classNumber k = 1} :=
    isClosed_eq (hFc.pow _) continuous_const
  have key := WeilDeligneTheory.A.dense_phi ClassFieldsTheory.classFieldTheory_of_reciprocity hZ (fun a => nu_pow F hFc hF a) ⟨g, hg⟩
  have key' : Multiplicative.ofAdd (classNumber k • lam g) = 1 := by
    rw [ofAdd_nsmul]
    change F (toAb ⟨g, hg⟩) ^ classNumber k = 1 at key
    rw [hFχ] at key
    exact key
  have h0 : classNumber k • lam g = 0 := by simpa using key'
  rw [nsmul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast classNumber_ne_zero k)

end ArtinGaloisProofs.UnramifiedZpCharacter
