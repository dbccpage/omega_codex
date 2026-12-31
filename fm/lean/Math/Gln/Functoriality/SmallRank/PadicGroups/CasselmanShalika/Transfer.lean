import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.InertStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.SplitCase
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.T
open SymplecticTransfer
variable {G G' : Type} [Group G] [Group G'] (Φ : G ≃* G')
def tf : (G → ℂ) →ₗ[ℂ] (G' → ℂ) := LinearMap.funLeft ℂ ℂ Φ.symm
theorem transportFunction_apply (W : G → ℂ) (x) : tf Φ W x = W (Φ.symm x) := rfl
@[simp] theorem transportFunction_symm_transportFunction (W : G → ℂ) : tf Φ.symm (tf Φ W) = W := funext fun x => by simp [transportFunction_apply]
@[simp] theorem transfer_transfer_symm (W : G' → ℂ) : tf Φ (tf Φ.symm W) = W := funext fun x => by simp [transportFunction_apply]
theorem rightTranslate_transfer (g : G') (W : G → ℂ) : rt g (tf Φ W) = tf Φ (rt (Φ.symm g) W) := funext fun x => by simp [rt, transportFunction_apply]
theorem eq_of_transportFunction_eq {W W' : G → ℂ} (h : tf Φ W = tf Φ W') : W = W' := by rw [← transportFunction_symm_transportFunction Φ W, h, transportFunction_symm_transportFunction]
def tS (𝒲 : Submodule ℂ (G → ℂ)) : Submodule ℂ (G' → ℂ) := 𝒲.map (tf Φ)
variable {Φ} {𝒲 : Submodule ℂ (G → ℂ)}
theorem mem_transportSpace_iff {f : G' → ℂ} : f ∈ tS Φ 𝒲 ↔ tf Φ.symm f ∈ 𝒲 :=
  ⟨by rintro ⟨a, ha, rfl⟩; rwa [transportFunction_symm_transportFunction], fun h => ⟨_, h, transfer_transfer_symm Φ f⟩⟩
theorem transportFunction_mem_transportSpace {f : G → ℂ} (h : f ∈ 𝒲) : tf Φ f ∈ tS Φ 𝒲 := ⟨f, h, rfl⟩
theorem transportSpace_transportSpace_symm (P : Submodule ℂ (G' → ℂ)) : tS Φ (tS Φ.symm P) = P := by
  ext f; rw [mem_transportSpace_iff, mem_transportSpace_iff]; simp
theorem transportSpace_symm_transportSpace : tS Φ.symm (tS Φ 𝒲) = 𝒲 := by
  ext f; rw [mem_transportSpace_iff, mem_transportSpace_iff]; simp
theorem rInv_transfer_space (h : IsRightInvariantSpace 𝒲) : IsRightInvariantSpace (tS Φ 𝒲) := by
  rintro g _ ⟨f, hf, rfl⟩
  exact (rightTranslate_transfer Φ g f).symm ▸ transportFunction_mem_transportSpace (h _ _ hf)
theorem smooth_transportFunction [TopologicalSpace G] [TopologicalSpace G'] (hc : Continuous Φ.symm) {f : G → ℂ} (h : FSmooth f) :
    FSmooth (tf Φ f) := by
  have e : {g : G' | rt g (tf Φ f) = tf Φ f} = Φ.symm ⁻¹' {g | rt g f = f} := by
    ext g
    show rt g (tf Φ f) = tf Φ f ↔ rt (Φ.symm g) f = f
    rw [rightTranslate_transfer]
    exact ⟨eq_of_transportFunction_eq Φ, congrArg _⟩
  show IsOpen _
  rw [e]; exact IsOpen.preimage hc h
theorem irreducibleAdmissible_transportSpace [TopologicalSpace G] [TopologicalSpace G'] (hc : Continuous Φ) (hc' : Continuous Φ.symm)
    (h : IrrAdmFn 𝒲) : IrrAdmFn (tS Φ 𝒲) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨rInv_transfer_space h1, fun e => h2 ?_, ?_, fun P hP hR => ?_, fun J hJ => ?_⟩
  · rw [← transportSpace_symm_transportSpace (Φ := Φ) (𝒲 := 𝒲), e]; exact Submodule.map_bot _
  · rintro _ ⟨f, hf, rfl⟩
    exact smooth_transportFunction hc' (h3 f hf)
  · have l : tS Φ.symm P ≤ 𝒲 := transportSpace_symm_transportSpace (Φ := Φ) (𝒲 := 𝒲) ▸ Submodule.map_mono hP
    rcases h4 _ l (rInv_transfer_space hR) with e | e
    · left; rw [← transportSpace_transportSpace_symm (Φ := Φ) P, e]; exact Submodule.map_bot _
    · right; rw [← e, transportSpace_transportSpace_symm]
  · obtain ⟨X, fd, hX⟩ := h5 (J.comap Φ.toMonoidHom) (hJ.preimage hc)
    refine ⟨tS Φ X, Module.Finite.map X (tf Φ), ?_⟩
    rintro _ ⟨f, hf, rfl⟩ hj
    refine transportFunction_mem_transportSpace (hX f hf fun j hjJ => eq_of_transportFunction_eq Φ ?_)
    have := hj (Φ j) hjJ
    rwa [rightTranslate_transfer, MulEquiv.symm_apply_apply] at this
theorem subquotient_of_transportSpace {P : Set (G' → ℂ)} {P' : Set (G → ℂ)} (hP : ∀ f ∈ P, tf Φ.symm f ∈ P')
    (h : AutomorphicRepresentationsGL.Sp.SubFn P (tS Φ 𝒲)) : AutomorphicRepresentationsGL.Sp.SubFn P' 𝒲 := by
  obtain ⟨A, T, hA, hR, hm, hT⟩ := h
  refine ⟨tS Φ.symm A, tf Φ.symm ∘ₗ T ∘ₗ tf Φ, ?_, rInv_transfer_space hR, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact hP f (hA hf)
  · ext f; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have : T a ∈ tS Φ 𝒲 := hm ▸ Submodule.mem_map_of_mem ha
      simpa using mem_transportSpace_iff.1 this
    · intro hf
      have : tf Φ f ∈ A.map T := hm ▸ transportFunction_mem_transportSpace hf
      obtain ⟨a, ha, e⟩ := this
      exact ⟨_, transportFunction_mem_transportSpace ha, by simp [e]⟩
  · rintro g _ ⟨a, ha, rfl⟩
    simp only [LinearMap.comp_apply, transfer_transfer_symm]
    rw [rightTranslate_transfer Φ.symm, rightTranslate_transfer Φ.symm, MulEquiv.symm_symm, transfer_transfer_symm, hT _ _ ha]
end UnitaryLift.UnitaryCasselmanShalika₂.T
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.T
open SymplecticTransfer AdelicSymplecticBasics
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def eE (hs : ¬ Split v) : SemilocalCompletion v ≃+* Fv E (chosenPlaceAbove₂ v).1 := RingEquiv.ofBijective (evO (chosenPlaceAbove₂ v)) ⟨semilocalEval_injective_of_not_split hs _, semilocalEval_surjective _⟩
theorem eE_apply_eq_evO (hs : ¬ Split v) (x : SemilocalCompletion v) : eE hs x = evO (chosenPlaceAbove₂ v) x := rfl
theorem continuous_eE_symm (hs : ¬ Split v) : Continuous (eE hs).symm := continuous_semilocalCompletion_of_eval fun w => by
  obtain rfl := placeOver_eq_of_not_split hs (chosenPlaceAbove₂ v) w
  have : ∀ x, evO (chosenPlaceAbove₂ v) ((eE hs).symm x) = x := fun x => (eE hs).apply_symm_apply x
  simp only [this]; exact continuous_id
theorem semilocalAddChar_of_not_split (hs : ¬ Split v) (ψ : Psi v) (x : SemilocalCompletion v) : semilocalAddChar₂ ψ x = ψ (chosenPlaceAbove₂ v) (evO (chosenPlaceAbove₂ v) x) := prod_placesOver_of_not_split hs (chosenPlaceAbove₂ v) _
theorem modulus_of_not_split (hs : ¬ Split v) (μ : LocalCocharacter n v) : δG μ = δU (chosenPlaceAbove₂ v).1 (μ (chosenPlaceAbove₂ v)) := prod_placesOver_of_not_split hs (chosenPlaceAbove₂ v) _
theorem isDominantCocharacter_iff_of_not_split (hs : ¬ Split v) (μ : LocalCocharacter n v) : IsDominantCocharacter μ ↔ Antitone (μ (chosenPlaceAbove₂ v)) ∧ 0 ≤ lastZ (μ (chosenPlaceAbove₂ v)) :=
  ⟨fun h => h _, fun h w => by obtain rfl := placeOver_eq_of_not_split hs (chosenPlaceAbove₂ v) w; exact h⟩
section st
variable (hs : ¬ Split v) [StarRing (Fv E (chosenPlaceAbove₂ v).1)] [NormedStarGroup (Fv E (chosenPlaceAbove₂ v).1)]
  (hc : ∀ x, star x = cL ((not_split_iff (chosenPlaceAbove₂ v)).1 hs) x)
include hc
theorem ev_star (x : SemilocalCompletion v) : evO (chosenPlaceAbove₂ v) (star x) = star (evO (chosenPlaceAbove₂ v) x) := by
  rw [hc]; exact semilocalEval_star_of_conjPlace_eq _ x
theorem nonsplitEquiv_symm_star (x : Fv E (chosenPlaceAbove₂ v).1) : (eE hs).symm (star x) = star ((eE hs).symm x) := by
  apply (eE hs).injective
  rw [RingEquiv.apply_symm_apply, eE_apply_eq_evO, ev_star hs hc, ← eE_apply_eq_evO hs, RingEquiv.apply_symm_apply]
def LocalOddUnitaryEquivAtPlace : LocalOddUnitary n v ≃* OddUnitaryAtPlace n (chosenPlaceAbove₂ v).1 where
  toFun := oddUnitaryMap (evO (chosenPlaceAbove₂ v)) (ev_star hs hc)
  invFun := oddUnitaryMap ((eE hs).symm : _ →+* _) (nonsplitEquiv_symm_star hs hc)
  left_inv g := unitaryGroup_ext_mat (Matrix.ext fun i j => (eE hs).symm_apply_apply _)
  right_inv g := unitaryGroup_ext_mat (Matrix.ext fun i j => (eE hs).apply_symm_apply _)
  map_mul' := map_mul _
theorem nonsplitUnitaryEquiv_apply (g : LocalOddUnitary n v) : LocalOddUnitaryEquivAtPlace hs hc g = oddUnitaryMap (evO (chosenPlaceAbove₂ v)) (ev_star hs hc) g := rfl
theorem matrix_nonsplitUnitaryEquiv (g : LocalOddUnitary n v) : mat (LocalOddUnitaryEquivAtPlace hs hc g) = (mat g).map (evO (chosenPlaceAbove₂ v)) := rfl
theorem continuous_nonsplitUnitaryEquiv : Continuous (LocalOddUnitaryEquivAtPlace (n := n) hs hc) := continuous_unitaryGroupMap (ev_star hs hc) (oddFormMatrix_map _) (continuous_semilocalEval _)
theorem continuous_Ph_symm : Continuous (LocalOddUnitaryEquivAtPlace (n := n) hs hc).symm :=
  continuous_unitaryGroupMap (nonsplitEquiv_symm_star hs hc) (oddFormMatrix_map _) (continuous_eE_symm hs)
theorem Ph_oddLevi (a : LocalSiegelLevi n v) : LocalOddUnitaryEquivAtPlace hs hc (mG a) = mG (gw (chosenPlaceAbove₂ v) a) := mapOddUnitary_oddLevi _ (ev_star hs hc) a
theorem whittakerArgument_nonsplitUnitaryEquiv (g : LocalOddUnitary n v) : whittakerArgument (LocalOddUnitaryEquivAtPlace hs hc g) = evO (chosenPlaceAbove₂ v) (whittakerArgument g) := whittakerArg_mapOddUnitary _ (ev_star hs hc) g
theorem Ph_mem_NG {g : LocalOddUnitary n v} (h : g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) : LocalOddUnitaryEquivAtPlace hs hc g ∈ OddUnitaryBorelRadical n (Fv E (chosenPlaceAbove₂ v).1) :=
  mapUnitary_mem_unitaryRadical _ (ev_star hs hc) (oddFormMatrix_map _) h
theorem Ph_symm_mem_NG {g : OddUnitaryAtPlace n (chosenPlaceAbove₂ v).1} (h : g ∈ OddUnitaryBorelRadical n (Fv E (chosenPlaceAbove₂ v).1)) : (LocalOddUnitaryEquivAtPlace hs hc).symm g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) :=
  mapUnitary_mem_unitaryRadical _ (nonsplitEquiv_symm_star hs hc) (oddFormMatrix_map _) h
theorem Ph_mem_KU_iff {g : LocalOddUnitary n v} : LocalOddUnitaryEquivAtPlace hs hc g ∈ OddUnitaryIntegralSubgroup n (chosenPlaceAbove₂ v).1 ↔ g ∈ OddUnitaryIntegralPoints n v := by
  rw [UnitaryCasselmanShalika₂.mem_oddUnitaryIntegralSubgroup_iff, UnitaryLift.mem_oddUnitaryIntegralPoints_iff]
  refine forall₂_congr fun i j => ?_
  rw [semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)]; rfl
theorem Ph_symm_mem_oddIntegralSubgroup {g : OddUnitaryAtPlace n (chosenPlaceAbove₂ v).1} (h : g ∈ OddUnitaryIntegralSubgroup n (chosenPlaceAbove₂ v).1) : (LocalOddUnitaryEquivAtPlace hs hc).symm g ∈ OddUnitaryIntegralPoints n v :=
  (Ph_mem_KU_iff hs hc).1 (by simpa using h)
theorem Ph_oddLevi_tA (μ : LocalCocharacter n v) : LocalOddUnitaryEquivAtPlace hs hc (mG (tA μ)) = tU (μ (chosenPlaceAbove₂ v)) := by
  rw [Ph_oddLevi, placeComponent_tA]; rfl
theorem transport_unramifiedPrincipalSeries (z : Fin n → ℂˣ) (f) (hf : f ∈ unramifiedPrincipalSeriesUnitary (v := (chosenPlaceAbove₂ v).1) z) :
    tf (LocalOddUnitaryEquivAtPlace hs hc).symm f ∈ unramifiedPrincipalSeriesInert v z := by
  refine ⟨smooth_transportFunction (by simpa using continuous_nonsplitUnitaryEquiv hs hc) hf.1, fun u hu μ k hk hd g => ?_⟩
  have := hf.2 (LocalOddUnitaryEquivAtPlace hs hc u) (Ph_mem_NG hs hc hu) (μ (chosenPlaceAbove₂ v)) (LocalOddUnitaryEquivAtPlace hs hc k) ((Ph_mem_KU_iff hs hc).2 hk)
    (by rw [matrix_nonsplitUnitaryEquiv]; exact hd.map (map_zero _)) (LocalOddUnitaryEquivAtPlace hs hc g)
  simp only [transportFunction_apply, MulEquiv.symm_symm, map_mul, Ph_oddLevi_tA, modulus_of_not_split hs]
  exact this
theorem step (core : StCore (chosenPlaceAbove₂ v).1 n) (ψ : Psi v) (hok : IsUnramifiedAdditiveDatum ψ) (ho : Odd ψ) (sph : StSphOne n ψ)
    (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (hW : IsUnitaryWhittakerModel ψ 𝒲) (W) (hm : W ∈ 𝒲) (hS : IsNormalizedSphericalOddUnitary W) :
    ∃ z, AutomorphicRepresentationsGL.Sp.SubFn (unramifiedPrincipalSeriesInert v z) 𝒲 ∧ UnitaryCasselmanShalikaFormula (fun _ => uEig z) W := by
  have h := (not_split_iff (chosenPlaceAbove₂ v)).1 hs
  have chi : ∀ g : OddUnitaryAtPlace n (chosenPlaceAbove₂ v).1, (semilocalAddChar₂ ψ (whittakerArgument ((LocalOddUnitaryEquivAtPlace hs hc).symm g)))⁻¹ = chU (ψ (chosenPlaceAbove₂ v)) g := fun g => by
    rw [semilocalAddChar_of_not_split hs, chU, ← whittakerArgument_nonsplitUnitaryEquiv hs hc, MulEquiv.apply_symm_apply]
  have un : IsOddUnramifiedInvolution (chosenPlaceAbove₂ v).1 := by
    obtain ⟨x, -, hx⟩ := hok.unr
    refine ⟨(ho _).1, evO (chosenPlaceAbove₂ v) (star x - x), hx _ h, ?_⟩
    rw [← ev_star hs hc, star_sub, star_star, ← neg_sub (star x) x, map_neg]
  have cj : ∀ x, ψ (chosenPlaceAbove₂ v) (star x) = ψ (chosenPlaceAbove₂ v) x := fun x => by
    have key : ∀ (u : Ov v) (e : cO (chosenPlaceAbove₂ v) = u) (h' : cP (chosenPlaceAbove₂ v).1 = u.1),
        ψ u (cL h' x) = ψ (chosenPlaceAbove₂ v) x := by
      rintro _ rfl h'; exact hok.cj _ x
    rw [hc]; exact key _ (conjPlaceOver_of_not_split hs _) h
  have H := core un (ψ (chosenPlaceAbove₂ v)) (hok.cont _) (ho _).2 cj (tS (LocalOddUnitaryEquivAtPlace hs hc) 𝒲)
    (irreducibleAdmissible_transportSpace (continuous_nonsplitUnitaryEquiv hs hc) (continuous_Ph_symm hs hc) hW.1) ?_ ?_ ?_ (tf (LocalOddUnitaryEquivAtPlace hs hc) W) (transportFunction_mem_transportSpace hm)
    (by simpa [transportFunction_apply] using hS.1) ?_
  · obtain ⟨z, h1, h2⟩ := H
    refine ⟨z, subquotient_of_transportSpace (transport_unramifiedPrincipalSeries hs hc z) h1, ?_⟩
    rw [UnitaryCasselmanShalikaFormula, if_neg hs]
    refine ⟨z, fun _ => rfl, fun μ => ?_⟩
    have := h2 (μ (chosenPlaceAbove₂ v))
    rw [← Ph_oddLevi_tA hs hc, transportFunction_apply, MulEquiv.symm_apply_apply] at this
    rw [this, modulus_of_not_split hs]
    simp only [isDominantCocharacter_iff_of_not_split hs]
  · rintro _ ⟨f, hf, rfl⟩ x hx g
    simp only [transportFunction_apply, map_mul]
    rw [hW.2.1 f hf _ (Ph_symm_mem_NG hs hc hx), chi]
  · intro lam hl
    obtain ⟨c, hc'⟩ := hW.2.2 (lam ∘ₗ tf (LocalOddUnitaryEquivAtPlace hs hc)) fun x hx f hf => by
      have := hl (LocalOddUnitaryEquivAtPlace hs hc x) (Ph_mem_NG hs hc hx) _ (transportFunction_mem_transportSpace hf)
      rw [rightTranslate_transfer, MulEquiv.symm_apply_apply, ← chi, MulEquiv.symm_apply_apply] at this
      exact this
    refine ⟨c, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    simpa [transportFunction_apply] using hc' f hf
  · rintro _ ⟨f, hf, rfl⟩ hk h0
    by_contra hne
    refine (sph ho).1 𝒲 ⟨hW.1, hW.2.1⟩ f hf (fun e => hne (by rw [e, map_zero])) (fun k hk' => eq_of_transportFunction_eq (LocalOddUnitaryEquivAtPlace hs hc) ?_)
      (by simpa [transportFunction_apply] using h0)
    have := hk (LocalOddUnitaryEquivAtPlace hs hc k) ((Ph_mem_KU_iff hs hc).2 hk')
    rwa [rightTranslate_transfer, MulEquiv.symm_apply_apply] at this
  · intro k hk
    rw [rightTranslate_transfer, hS.2 _ (Ph_symm_mem_oddIntegralSubgroup hs hc hk)]
end st
end UnitaryLift.UnitaryCasselmanShalika₂.T
namespace UnitaryLift
@[reducible] def UnitaryCasselmanShalika₂.T.starOf {E : Type} [Field E] [NumberField E] [IsCMField E] {w : AdelicSymplecticBasics.Pl E} (h : cP w = w) :
    StarRing (AdelicSymplecticBasics.Fv E w) where
  star := cL h
  star_involutive := cL_cL' h h
  star_mul x y := (map_mul _ x y).trans (mul_comm _ _)
  star_add := map_add _
theorem UnitaryCasselmanShalika₂.tr : UnitaryCasselmanShalika₂.StTr := by
  intro core sph E _ _ _ n v ψ hn hok ho 𝒲 hW W hm hS hs
  have h := (not_split_iff (chosenPlaceAbove₂ v)).1 hs
  let := UnitaryCasselmanShalika₂.T.starOf h
  let : NormedStarGroup (AdelicSymplecticBasics.Fv E (chosenPlaceAbove₂ v).1) := ⟨fun x => (norm_cL h x).le⟩
  exact UnitaryCasselmanShalika₂.T.step hs (fun _ => rfl) (core E (chosenPlaceAbove₂ v).1 n hn) ψ hok ho (sph E n v ψ hn hok) 𝒲 hW W hm hS
theorem unitaryCasselmanShalikaAll_of_inert (core : ∀ (F : Type) [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) [StarRing (AdelicSymplecticBasics.Fv F v)]
    [NormedStarGroup (AdelicSymplecticBasics.Fv F v)] (n : ℕ), 1 ≤ n → UnitaryCasselmanShalika₂.StCore v n) : TSphOne → UnitaryCasselmanShalikaAll := fun sph E _ _ _ n v ψ hn hok ho 𝒲 hW W hm hS =>
  ⟨UnitaryCasselmanShalika₂.tr core sph E n v ψ hn hok ho 𝒲 hW W hm hS, csSplit E n v ψ hn hok ho 𝒲 hW W hm hS⟩
end UnitaryLift
end
end
