import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Generators
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Characters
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

section Gens
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] {r : MatRep K.fixingSubgroup ι Λ}

theorem gens_at (hp : (p : Λ) ∈ maximalIdeal Λ) (c : r.Cont Λ) (φ : ℤ_[p] →+* Λ) (g : K.fixingSubgroup) :
    ∃ (n : ℕ) (y : Fin n → contCocycles Λ r.lin ∅) (L : Fin n → Form K.fixingSubgroup ι Λ),
      ∀ (R : Type) [NormedCommRing R] [IsUltrametricDist R] (e : Λ →+* R), IsPoint e →
        ∀ z ∈ Blk.cocycles (fun g => (r g).map e), ∀ g' i,
          e (r g - φ (fixingCyclotomicCharacter g) • 1).det * z g' i = ∑ l, ((L l).map e).val z * e ((y l).1 g' i) := by
  obtain ⟨m, n, D, u, P, -, k⟩ := CohomologyPosition.CocycleGenerators.exists_presents hp c φ
  obtain ⟨X, k⟩ := k g
  obtain ⟨y, L, H⟩ := CohomologyPosition.CocycleGenerators.exists_gens P k
  refine ⟨n, y, L, fun R _ _ e pt z hz g i => ?_⟩
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra Λ R, algebraMap Λ R = e := ⟨e.toAlgebra, rfl⟩
  refine CohomologyPosition.CocycleGenerators.eq_of_quot pt hz fun N c => ?_
  rw [← Algebra.smul_def, map_smul, H _ _ c, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Form.val, Form.map, Finsupp.sum_mapRange_index (by simp)]
  simp only [← Algebra.smul_def, map_smul, map_finsuppSum]
end Gens

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

omit [Fact (7 ≤ p)] [HasQuad K] in
theorem exists_padicLog_direction_ne_zero (γ : Path 𝒯 t C m) : ∃ g : 𝒯.G, P.padicLogarithm (γ.κ g : ℂ_[p]) ≠ 0 := by
  by_contra h
  push Not at h
  apply γ.inf
  have tor : ∀ g, IsOfFinOrder (γ.κ g : ℂ_[p]) := fun g => (HasLog.padicLog_eq_zero_iff (HasLog.of_compact p γ.κ g)).1 (h g)
  have cpt : IsCompact (Set.range fun g => (γ.κ g : ℂ_[p])) := isCompact_range (Units.continuous_val.comp γ.κ.continuous)
  have fin := ArtinSoluble.L.Fam.LimitFieldTwists.finite_torsion cpt
  have eq : {z ∈ Set.range (fun g => (γ.κ g : ℂ_[p])) | IsOfFinOrder z} = Set.range (fun g => (γ.κ g : ℂ_[p])) := by
    ext z; constructor
    · exact fun hz => hz.1
    · rintro ⟨g, rfl⟩; exact ⟨⟨g, rfl⟩, tor g⟩
  rw [eq] at fin
  have npos : 0 < ∏ z ∈ fin.toFinset, orderOf z := Finset.prod_pos fun z hz => by
    obtain ⟨g, rfl⟩ := fin.mem_toFinset.1 hz; exact (tor g).orderOf_pos
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨_, npos, ?_⟩
  ext g
  have d : orderOf (γ.κ g : ℂ_[p]) ∣ ∏ z ∈ fin.toFinset, orderOf z := Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 ⟨g, rfl⟩)
  have := orderOf_dvd_iff_pow_eq_one.1 d
  simpa using this

theorem tay_of (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) (h : 𝒯.G) :
    γ.tay pt (Iwasawa.of Λ h) = γ.jet fun χ => (χ h : C) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  show γ.jet (fun χ => pt.evHom χ (Iwasawa.of Λ h)) = _
  have e : ∀ χ : Chars 𝒯.G C, ev ι (Iwasawa.of Λ h) χ = (χ h : C) := fun χ => (ev_of (p := p) ι h χ).trans (by simp)
  simp only [IsPoint.evHom_apply, e]

omit [NeZero N] in
theorem tay_det_ne (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) {r : MatRep K.fixingSubgroup (Fin N) Λ} {w : Fin N → ℤ}
    (o : IsOrd (r.map ι) w) (anti : StrictAnti w) (one : ∀ g i k, (r g - 1) i k ∈ maximalIdeal Λ) (φ : ℤ_[p] →+* Λ)
    {g : K.fixingSubgroup} (hg : P.padicLogarithm (γ.κ (𝒯.π g) : ℂ_[p]) ≠ 0) :
    γ.tay pt ((locTw 𝒯.π r g - ((algebraMap Λ (Iwasawa Λ 𝒯.G)).comp φ) (fixingCyclotomicCharacter g) • 1).det) ≠ 0 := by
  rw [RingHom.map_det, Matrix.det_of_isUpperTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, map_sub, RingHom.comp_apply] at h1
    rw [locTw_apply, map_mul, tay_algebraMap, tay_algebraMap, Iwasawa.coe_univChar, tay_of, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_C, Path.jet_char] at h1
    simp only [one_ne_zero, if_false, sub_zero, pow_one, Nat.factorial_one, Nat.cast_one, div_one, map_zero] at h1
    have u : IsUnit (r g i i) := by
      have h := one g i i
      rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
      by_contra nu
      have hm : r g i i ∈ maximalIdeal Λ := (IsLocalRing.mem_maximalIdeal _).2 nu
      exact (IsLocalRing.maximalIdeal.isMaximal Λ).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using (maximalIdeal Λ).sub_mem hm h))
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact (γ.χ (𝒯.π g)).ne_zero h3
      · exact hg ((map_eq_zero_iff _ (algebraMap ℂ_[p] C).injective).1 h3)
    · exact (u.map ι).ne_zero h2
  · intro i j hij
    have hij' : j < i := hij
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij'.ne', smul_zero, sub_zero]
    exact tay_locTw_tri γ pt o anti g hij'

omit [Fact (7 ≤ p)] [NeZero N] [FiniteDimensional ℚ_[p] K] [HasQuad K] in
theorem locTw_cont {r : MatRep K.fixingSubgroup (Fin N) Λ} (cont : r.Cont Λ) : (locTw 𝒯.π r).Cont (Iwasawa Λ 𝒯.G) := by
  have c : IsCont (Iwasawa Λ 𝒯.G) fun g => Iwasawa.of Λ (𝒯.π g) := by
    refine ((isCont_char_iff (χ := Iwasawa.univChar Λ 𝒯.G)).2 fun j => ?_).comp 𝒯.π.continuous
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar 𝒯.G _ (PComplete.mem_maximalIdeal p Λ) j
    rw [Iwasawa.maximalIdeal_eq]; exact eventually_of_mem U.mem_nhds_one hU
  intro i k
  simp only [locTw_apply, Iwasawa.coe_univChar]
  exact c.mul (cont.localHom (algebraMap Λ (Iwasawa Λ 𝒯.G)) i k)

theorem tay_eq (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) (x : Iwasawa Λ 𝒯.G) : γ.tay pt x = γ.jet (ev ι x) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  show γ.jet (fun χ => pt.evHom χ x) = _
  simp only [IsPoint.evHom_apply]

end ArtinAllFieldsProofs.CochainLinearForms
