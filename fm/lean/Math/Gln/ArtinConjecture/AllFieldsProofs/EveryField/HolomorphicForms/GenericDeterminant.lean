import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.GeneratorsLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

omit [NeZero N] in
theorem exists_fixingSubgroup_padicLog_ne_zero (γ : Path 𝒯 t C m) : ∃ g : K.fixingSubgroup, P.padicLogarithm ((γ.κ (𝒯.π g) : ℂ_[p])) ≠ 0 := by
  by_contra h
  push Not at h
  apply γ.inf
  apply ArtinSoluble.L.Chars.isOfFinOrder_of_eventually
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hc : ∀ᶠ g in 𝓝 (1 : 𝒯.G), ‖((γ.κ g : ℂ_[p])) - 1‖ < (p : ℝ)⁻¹ := by
    have := (ArtinSoluble.L.Chars.continuous_val γ.κ).tendsto' 1 1 (by simp)
    exact this.eventually (eventually_norm_sub_lt (1 : ℂ_[p]) hp0)
  refine hc.mono fun g hg => ?_
  obtain ⟨g', rfl⟩ := 𝒯.onto g
  refine Units.ext ?_
  have h1 : ‖(1 : ℂ_[p]) - 1‖ < (p : ℝ)⁻¹ := by simpa using hp0
  refine ArtinSoluble.L.HasLog.eq_of_algebraLog_eq (p := p) hg h1 ?_
  rw [ArtinSoluble.L.algebraLog_eq_padicLog, h g']
  simp

omit [NeZero N] in
theorem tay_univChar (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) (g : 𝒯.G) :
    γ.tay pt ((Iwasawa.univChar Λ 𝒯.G g : (Iwasawa Λ 𝒯.G)ˣ) : Iwasawa Λ 𝒯.G) = γ.jet fun χ => ((χ g : C.C)) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  show γ.jet (fun χ => pt.evHom χ (Iwasawa.of Λ g)) = _
  simp only [IsPoint.evHom_apply]
  congr 1
  funext χ
  rw [ev_of]
  rfl

omit [NeZero N] in
theorem taylor_det_localTwist_sub_cyclotomic_ne_zero (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) {r : MatRep K.fixingSubgroup (Fin N) Λ} {w : Fin N → ℤ}
    (one : ∀ g i k, (r g - 1) i k ∈ maximalIdeal Λ) (o : IsOrd (r.map ι) w) (anti : StrictAnti w) (φ0 : ℤ_[p] →+* Λ)
    (g : K.fixingSubgroup) (hg : P.padicLogarithm ((γ.κ (𝒯.π g) : ℂ_[p])) ≠ 0) :
    γ.tay pt ((locTw 𝒯.π r g - ((algebraMap Λ (Iwasawa Λ 𝒯.G)).comp φ0) (fixingCyclotomicCharacter g : ℤ_[p]) • (1 : Matrix (Fin N) (Fin N) _)).det) ≠ 0 := by
  rw [RingHom.map_det, Matrix.det_of_isUpperTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro l _
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, map_sub]
    rw [locTw_apply, map_mul, tay_algebraMap, RingHom.comp_apply, tay_algebraMap, tay_univChar]
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    rw [map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_C, Path.jet_char, map_zero] at h1
    simp only [one_ne_zero, if_false, sub_zero, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    have u : IsUnit (r g l l) := by
      by_contra hu
      have hm : r g l l ∈ maximalIdeal Λ := hu
      have := (maximalIdeal Λ).sub_mem hm (by simpa [Matrix.sub_apply] using one g l l)
      simp at this
    have a1 : ι (r g l l) ≠ 0 := (u.map ι).ne_zero
    have a2 : ((γ.χ (𝒯.π g) : C.C)) ≠ 0 := Units.ne_zero _
    have a3 : algebraMap ℂ_[p] C.C (P.padicLogarithm ((γ.κ (𝒯.π g) : ℂ_[p]))) ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap ℂ_[p] C.C).injective]
    exact mul_ne_zero (mul_ne_zero a2 a3) a1 h1
  · intro i j hij
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    have hij' : j < i := hij
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_gt hij'), smul_zero, sub_zero]
    exact tay_locTw_tri γ pt o anti g hij'

end ArtinAllFieldsProofs.CochainLinearForms
