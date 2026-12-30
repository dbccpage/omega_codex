import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ExplicitComparisonMap
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightPart
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.TwistedAction
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GlobalRepresentatives
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusLocalLevels
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem ker_open (χ : Arith D) (hfin : IsOfFinOrder χ.μ) :
    ∃ U : OpenSubgroup (WeightGroup D), ∀ x ∈ U, χ.μ x = 1 := by
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hroot : ∀ x, (χ.μ x : Ql B.p) ^ m = 1 := fun x => by
    have := congrArg (fun g : WeightGroup D →* (Ql B.p)ˣ => ((g x : (Ql B.p)ˣ) : Ql B.p)) hpow
    simpa using this
  have hSfin : ({z : Ql B.p | z ^ m = 1} \ {1}).Finite := by
    refine Set.Finite.subset ((Polynomial.X ^ m - Polynomial.C (1 : Ql B.p)).roots.toFinset.finite_toSet) ?_
    intro z hz
    have h1 : z ^ m = 1 := hz.1
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hm (1 : Ql B.p))]
    simp [h1]
  have e : (χ.μ.ker : Set (WeightGroup D)) = ((fun x => (χ.μ x : Ql B.p)) ⁻¹' ({z : Ql B.p | z ^ m = 1} \ {1}))ᶜ := by
    ext x
    simp [hroot x]
  have ho : IsOpen (χ.μ.ker : Set (WeightGroup D)) := by
    rw [e]
    exact (hSfin.isClosed.preimage χ.cμ).isOpen_compl
  exact ⟨⟨χ.μ.ker, ho⟩, fun x hx => MonoidHom.mem_ker.1 hx⟩

variable {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

theorem pointCharacter_weightGroup (hE : EvF n χ φ f) (g : WeightGroup D) :
    chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) g)) = (χ.μ g : Ql B.p) :=
  hE.1.1.2.1 g

def auxiliaryNebentypusAtPoint (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) : DiamondGroupModPow D n →* (Ql B.p)ˣ :=
  (Units.map (chS f).toMonoidHom).comp (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)))

theorem invNebentypusAtPoint_eq (hE : EvF n χ φ f) (u : FiniteAdelicGL₁₁ D) :
    invNebentypusAtPoint f u = χ.μ (normDetCharacter D u)⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n u)⁻¹ := by
  unfold invNebentypusAtPoint
  rw [map_mul]
  congr 1
  exact Units.ext (pointCharacter_weightGroup hE _)

set_option maxHeartbeats 800000 in
theorem mu_hom (hfin : IsOfFinOrder χ.μ) :
    ∃ c0, ∀ cc ≥ c0, ∀ u ∈ LevelSubgroup D n cc, ∀ u' ∈ LevelSubgroup D n cc,
      χ.μ (normDetCharacter D (u * u')) = χ.μ (normDetCharacter D u) * χ.μ (normDetCharacter D u') := by
  obtain ⟨U, hU⟩ := ker_open χ hfin
  have hLN := ArtinGalois.Fam.locNorm_holds
  have hm : ∀ w : RamanujanSelberg.Pl D.K, ∃ m : ℕ, ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1) (x : (w.adicCompletionIntegers D.K)ˣ)
      (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ U := by
    intro w
    by_cases h : ∃ v : D.P, PlaceLiesAbove w v.1
    · obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.weightGroup_mem_nhds_of_congr_one U h.choose
      obtain ⟨_, _, hc3⟩ := hLN B D h.choose.1 w h.choose.2 h.choose_spec
      obtain ⟨m, hm⟩ := hc3 k
      exact ⟨m, fun _ x y h1 h2 => hk y (hm x y h1 h2)⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mf hmf using hm
  obtain ⟨M, hM⟩ := ((ArtinGaloisProofs.NebentypusWeightPart.finite_In (D := D)).image mf).bddAbove
  refine ⟨M + 1, fun cc hcc u hu u' hu' => ?_⟩
  have hcc1 : 1 ≤ cc := by omega
  have hset := (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).1
  have hJ : ∀ x ∈ LevelSubgroup D n cc, ∀ w, D.LiesAbovePlaceSet₂ D.P w → atW D w x ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
    intro x hx w hw
    have hx' : x ∈ LevelSubgroupConditions D n cc := by rw [← hset]; exact hx
    exact (hx' w).2.1 hw
  have hJi : ∀ x ∈ LevelSubgroup D n cc, ∀ w, D.LiesAbovePlaceSet₂ D.P w → (atW D w x)⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
    intro x hx w hw
    rw [← map_inv]; exact hJ _ (inv_mem hx) w hw
  have hq : normDetCharacter D (u * u') * (normDetCharacter D u * normDetCharacter D u')⁻¹ ∈ U := by
    rw [ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq, ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq, ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq, ArtinGaloisProofs.NebentypusWeightPart.fp_ratio _ ArtinGaloisProofs.NebentypusWeightPart.finite_In]
    apply ArtinGaloisProofs.NebentypusWeightPart.fp_mem U.toSubgroup
    intro w hw
    have h : ∃ v : D.P, PlaceLiesAbove w v.1 := by
      obtain ⟨v, hv, hov⟩ := hw
      exact ⟨⟨v, hv⟩, hov⟩
    rw [dif_pos h, dif_pos h, dif_pos h, map_mul]
    have hle : mf w ≤ cc := by
      have := hM ⟨w, hw, rfl⟩
      omega
    refine ArtinGaloisProofs.NebentypusWeightPart.local_ratio hLN h hcc1 (hJ u hu w hw) (hJi u hu w hw) (hJ u' hu' w hw) (hJi u' hu' w hw) ?_ ?_
      U.toSubgroup (mf w) hle (hmf w h)
    · rw [← map_mul]; exact hJ _ (mul_mem hu hu') w hw
    · rw [← map_mul]; exact hJi _ (mul_mem hu hu') w hw
  have h1 := hU _ hq
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul] at h1
  exact h1

set_option maxHeartbeats 800000 in
theorem invNebentypusAtPoint_hom (hfin : IsOfFinOrder χ.μ) (hE : EvF n χ φ f) :
    ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v := by
  obtain ⟨c0, hc⟩ := mu_hom (n := n) hfin
  refine ⟨max c0 1, fun cc hcc => ?_⟩
  have hcc1 : 1 ≤ cc := le_of_max_le_right hcc
  refine ⟨hcc1, fun u hu v hv => ?_⟩
  have e1 := hc cc (le_of_max_le_left hcc) u hu v hv
  have e2 := (ArtinGalois.Fam.logDetIsHomomorphism_holds B D n cc hcc1).2 u hu v hv
  calc invNebentypusAtPoint f (u * v) = χ.μ (normDetCharacter D (u * v))⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n (u * v))⁻¹ := invNebentypusAtPoint_eq hE _
    _ = (χ.μ (normDetCharacter D u) * χ.μ (normDetCharacter D v))⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n u * logLowerBlockDet D n v)⁻¹ := by rw [map_inv, e1, e2]
    _ = (χ.μ (normDetCharacter D u)⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n u)⁻¹) * (χ.μ (normDetCharacter D v)⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n v)⁻¹) := by
        rw [mul_inv, mul_inv, map_mul, map_inv χ.μ (normDetCharacter D u), map_inv χ.μ (normDetCharacter D v)]
        exact mul_mul_mul_comm _ _ _ _
    _ = invNebentypusAtPoint f u * invNebentypusAtPoint f v := by rw [← invNebentypusAtPoint_eq hE, ← invNebentypusAtPoint_eq hE]

theorem invNebentypusAtPoint_one₂ {cc : ℕ} (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v) :
    invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) = 1 := by
  have := hm 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.1 this

def nebentypusKernelLevel (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v) : Subgroup (FiniteAdelicGL₁₁ D) where
  carrier := {x | x ∈ LevelSubgroup D n cc ∧ invNebentypusAtPoint f x = 1}
  one_mem' := ⟨one_mem _, invNebentypusAtPoint_one₂ hm⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [hm a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    have := hm a ha.1 a⁻¹ (inv_mem ha.1)
    rw [mul_inv_cancel, invNebentypusAtPoint_one₂ hm, ha.2, one_mul] at this
    exact this.symm⟩

def NebentypusLocalLevel (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v) (w : RamanujanSelberg.Pl D.K) :
    Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) :=
  (nebentypusKernelLevel f cc hm).comap (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N)

theorem loc_mem_iff {cc : ℕ} (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ LevelSubgroup D n cc ↔ InLocalLevelSubgroup D n cc w g := by
  have hset := (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D n cc hcc).1
  rw [← SetLike.mem_coe, hset]
  constructor
  · intro h
    have h' := h w
    rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at h'
    exact h'
  · intro hg u
    by_cases hu : u = w
    · subst hu
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
      exact hg
    · have h1 := (ArtinGaloisProofs.LevelSubgroupCompactOpen.Mon D n cc).one_mem u
      rw [map_one] at h1
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu]
      exact h1

theorem isLocAt_iff (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) (x : FiniteAdelicGL₁₁ D) :
    IsLocAt D w g.val x ↔ x = ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun u => ?_
    by_cases hu : u = w
    · subst hu
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
      exact Units.ext h1
    · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu, h2 u hu]
  · rintro rfl
    exact ⟨by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self], fun u hu => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g⟩

theorem coe_Uloc_eq_UpLoc {cc : ℕ} (hcc : 1 ≤ cc)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v) (w : RamanujanSelberg.Pl D.K) :
    (NebentypusLocalLevel f cc hm w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w := by
  ext g
  show ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ LevelSubgroup D n cc ∧ _ ↔ _
  rw [loc_mem_iff hcc]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h => h _ ((isLocAt_iff w g _).2 rfl)⟩
  rw [(isLocAt_iff w g x).1 hx]
  exact h

theorem mem_maximalCompact_iff_mem_integralGL₂ (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) : g ∈ RamanujanSelberg.KO w D.N ↔ g ∈ IntegralGeneralLinear₃ D w := by
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (P.val i j).2
    · rw [← map_inv]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((P⁻¹).val i j).2
  · rintro ⟨h1, h2⟩
    let A : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) := Matrix.of fun i j =>
      ⟨g.val i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h1 i j)⟩
    let A' : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) := Matrix.of fun i j =>
      ⟨g⁻¹.val i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h2 i j)⟩
    have hinj : Function.Injective fun M : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) =>
        M.map (w.adicCompletionIntegers D.K).subtype := Matrix.map_injective Subtype.coe_injective
    have eA : A.map (w.adicCompletionIntegers D.K).subtype = g.val := rfl
    have eA' : A'.map (w.adicCompletionIntegers D.K).subtype = g⁻¹.val := rfl
    refine ⟨⟨A, A', hinj ?_, hinj ?_⟩, Units.ext rfl⟩
    · simp only [Matrix.map_mul, eA, eA', Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · simp only [Matrix.map_mul, eA, eA', Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

theorem nebentypusLocalLevel_eq_maximalCompact {cc : ℕ} (hcc : 1 ≤ cc)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v) (w : RamanujanSelberg.Pl D.K)
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) : NebentypusLocalLevel f cc hm w = RamanujanSelberg.KO w D.N := by
  ext g
  rw [mem_maximalCompact_iff_mem_integralGL₂]
  constructor
  · intro hg
    have h := ((loc_mem_iff hcc w g).1 hg.1).2.2.2
    refine h fun ⟨v, hv, hov⟩ => ?_
    rcases hv with (hv | hv) | hv
    · exact hw ⟨v, Or.inl hv, hov⟩
    · exact ArtinGaloisProofs.DoubleCosetSumOperator.notP hw ⟨v, hv, hov⟩
    · exact hw ⟨v, Or.inr hv, hov⟩
  · intro hg
    have hN : ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w :=
      ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 fun u hu => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g
    refine ⟨ArtinGaloisProofs.DoubleCosetSumOperator.mem_LevelSubgroup_of_loc hw cc (fun u hu => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g)
      (by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact hg), ?_⟩
    have e : invNebentypusAtPoint f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = invNebentypusAtPoint f 1 := by
      simp only [invNebentypusAtPoint, ArtinGaloisProofs.DoubleCosetSumOperator.normDetCharacter_eq hw hN, ArtinGaloisProofs.DoubleCosetSumOperator.logD_eq_logD_one_of_supportedAtPlace hw hN]
    rw [e]
    exact invNebentypusAtPoint_one₂ hm

end ArtinGaloisProofs.NebentypusLocalLevels
