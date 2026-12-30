import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.AbstractTwoReadings
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.SecondReading
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.OpenNormalSubgroup
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.PrimitiveRootOfUnity
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.KummerTheory
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.RootsFieldImage
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.RationalFunctionRepresentation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Kummer
import Gln.AnabelianGeometry.Foundations.FieldTheory.CyclotomicPrimeDivisors.Main
import Gln.AnabelianGeometry.Foundations.GroupTheory.MultisetsOfHomomorphisms.Uniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.LimitsOfConjugates
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.Characteristic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteExponent.Main

open scoped Topology

noncomputable section

set_option linter.style.haveILetI false

namespace PadicSections
namespace G

open HE

theorem degree_comp_congr_at_modulus (h3 : ProRWitnessOverFields) (p l : ℕ) [hp : Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l)
    (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) (io : D.Om → Cl K)
    (ch : ℕ → ℕ → D.Om → GK K → Cl K) (hKo : HE.EmbeddingWithCharacters p l D io ch) (m : ℕ) (t : D.Om)
    (htm : t ∈ D.Omm m) (htk : t ∉ HE.algebraicConstants p D) (e1 : D.Om → RatFuncZModClosure p)
    (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) (hCo : HE.IsCorrespondenceDatum p l D io ch t m e1 MD)
    (hHo : HE.InertiaSylowAlternative p l D ch t m e1) (hDeg : ¬ HE.PlacesMeetInOnePlace p l D e1 t m)
    (hM : InfinitelyManyDecompositionGroupsLe (ValuationSubring (RatFunc (ZMod p))) (HE.ActivePlaces p l D e1 t m) (HE.DecompositionGroupsClosure p)
      (HE.psiOf p l D e1 t m))
    (th : (D.Km m).fixingSubgroup →* HE.GK (RatFunc (ZMod p))) (hth : Continuous th)
    (h7 : HasProfinitePowInCorrespondence MD th) (b : ℕ) (g : (D.Km m).fixingSubgroup) :
    (MD.deg (th g)).1 (abOf p l D b) = (MD.deg' g).1 (abOf p l D b) := by
  classical
  have hIn3 : HasProRCharWitness MD := h3 p l hl hpl ka K hK D hR io ch hKo m t htm htk e1 MD hCo hHo hDeg hM
  have _ : CharP D.Om p := ClosureCharP.charP (ka := ka) D hR hKo
  obtain ⟨hE, ⟨hCC, h01, hdeg', hdeg, -⟩, hBasic, hThetaPointConjugateUpToTwist, -, -, -, hStar⟩ := hCo
  have hO : OmAx l D := hR.2.1
  haveI : IsTopologicalGroup (D.Km m).fixingSubgroup := h01.prof'.1
  haveI : CompactSpace (D.Km m).fixingSubgroup := h01.prof'.2.1
  haveI : IsTopologicalGroup (RatFuncZModGaloisGroup p) := h01.isProfinite₂.1
  haveI : CompactSpace (RatFuncZModGaloisGroup p) := h01.isProfinite₂.2.1
  set n : ℕ+ := abOf p l D b with hn
  let degH := degreeResidueHom MD.deg h01.deg_deg n
  let N : Subgroup (RatFuncZModGaloisGroup p) := degH.ker
  have hNo : IsOpen (N : Set (RatFuncZModGaloisGroup p)) := degreeResidueHom_open _ _ _
  haveI : Finite (RatFuncZModGaloisGroup p ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have hcomm : ∀ a c : RatFuncZModGaloisGroup p ⧸ N, a * c = c * a := by
    intro a c
    apply QuotientGroup.kerLift_injective degH
    rw [map_mul, map_mul, mul_comm]
  have hcardle : Nat.card (RatFuncZModGaloisGroup p ⧸ N) ≤ n := by
    have := Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective degH)
    rw [show Nat.card (Multiplicative (ZMod n)) = n from Nat.card_zmod n] at this
    exact this
  have hPR := infinitelyManyPrimesDvdCardSubOne_holds p l hl hpl ka K hK D hR
  obtain ⟨r₀, hr₀⟩ := hIn3 N hNo
  obtain ⟨r, ⟨hr, hrl, b'', hb'', hrQ''⟩, hrgt⟩ := hPR.exists_gt (r₀ + n + l + p)
  have hr₀r : r₀ < r := by omega
  have hnr : (n : ℕ) < r := by omega
  have hlr : l < r := by omega
  have hpr : p < r := by omega
  obtain ⟨y₀, x₀, be, hy₀, hyx₀, hbe, hbx₀, hoff⟩ := hr₀ r hr hr₀r
  set b' := max b b'' with hb'def
  have hb' : 1 ≤ b' := le_trans hb'' (le_max_right _ _)
  have hrQ : r ∣ Qb l D b' - 1 :=
    hrQ''.trans (Qb_sub_one_dvd_of_le p l D hp.out hl hpl b'' b' hb'' (le_max_right _ _))
  have hQPositive := (prime_pow_dvd_Qb_sub_one p l D hp.out hl hpl hO b' hb').1
  set k := (Qb l D b' - 1) / r with hkdef
  have hkr : k * r = Qb l D b' - 1 := Nat.div_mul_cancel hrQ
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hQPositive hrQ) hr.pos
  have hUN : LevelConstantsFixingSubgroup p l D e1 m b' ≤ N := fun x hx => by
    show degH x = 1
    apply Multiplicative.toAdd.injective
    rw [degreeResidueHom_apply, toAdd_one]
    exact degree_residue_eq_zero_of_mem_level p l D hl hpl e1 hE m (le_max_left _ _) x hx _ (hdeg x)
  obtain ⟨ζ, hζL, hζ⟩ := exists_primitiveRoot_mem_constantsRatFuncField p l D hl hpl e1 hE m b' r hr hrQ
  have hbe1 : be 1 = 0 := by
    have := hbe.1 1 N.one_mem 1 N.one_mem; simpa using this
  have hrK : ((r : ℕ) : RatFunc (ZMod p)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (RatFunc (ZMod p)) p]
    intro hdv
    have := (Nat.prime_dvd_prime_iff_eq hp.out hr).1 hdv
    omega
  obtain ⟨w, hw0, hwr, apply_eq_root_pow_mul⟩ := exists_kummer_generator_of_character kummerTheoryOrderDividing_holds (constantsRatFuncField p l D e1 m b') r hr hrK ζ hζL hζ
    be (fun x hx y hy => hbe.1 x (hUN hx) y (hUN hy)) {x | x ∈ N ∧ be x = 0}
    (hbe.2.mem_nhds ⟨N.one_mem, hbe1⟩) (fun x hx _ => hx.2)
  obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq w hk
  have S : KummerCharSetting p l D io ch t m e1 MD b' r k ζ be w w' :=
    { hI := hKo.1, hE := hE, hStar := hStar, hb' := hb', hk := hk, hkr := hkr, hr := hr,
      hζ := hζ, hw0 := hw0, hw' := hw', apply_eq_root_pow_mul := apply_eq_root_pow_mul,
      hconj := fun g x hx => conj_mem_levelSubgroup p l D e1 hE m b' MD.deg hdeg g x hx }
  have rep : ∀ g : RatFuncZModGaloisGroup p, ∃ P Q : Polynomial D.Om,
      (∀ n, P.coeff n ∈ LevelConstants p l D m b' ∧ Q.coeff n ∈ LevelConstants p l D m b') ∧ P.eval t ≠ 0 ∧
      Q.eval t ≠ 0 ∧ (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) = g⁻¹ (w ^ r) := by
    intro g
    apply exists_eval_div_eval_eq_of_levelConstants p l D e1 hE m b' t htk
    · exact galois_mem_constantsRatFuncField p l D e1 hE m b' MD.deg hdeg g⁻¹ _ hwr
    · rw [Ne, map_eq_zero_iff _ (g⁻¹).injective]; exact pow_ne_zero _ hw0
  choose cj hcj using fun s : (D.Km m).fixingSubgroup => h01.deg_onto (MD.deg' s)
  obtain ⟨ka₂, hk2q, hk2m, hk2c, U₂, hU₂, hk2U⟩ :=
    exists_second_kummer_cocycle S hKo htm hO hBasic hdeg' hdeg N hUN hbe.1 rep cj hcj
  obtain ⟨a, hF1, -, -⟩ := degreeScaledSectionOfHom_holds _ _ MD h01 th hth h7
  obtain ⟨M, hMo, hMN, hMq, hrM⟩ := exists_open_normal_conjChar_eq_zero_dvd_index MD.deg h01.deg_deg h01.deg_onto N r hr be hbe
  let ar : ZMod r := a.1 ⟨r, hr.pos⟩
  let ka₁ : (D.Km m).fixingSubgroup → ZModValuedFunctions (RatFuncZModGaloisGroup p ⧸ N) r := fun y => ar • conjCharFunction N r be (th y)
  let f₁ := degH.comp th
  let f₂ := degreeResidueHom MD.deg' h01.deg'_deg n
  let Hg : Subgroup (D.Km m).fixingSubgroup :=
    (GLa l D m b').comap (D.Km m).fixingSubgroup.subtype
  let V : Subgroup (D.Km m).fixingSubgroup := Hg ⊓ N.comap th ⊓ (f₁ / f₂).ker
  have hHn : Hg.Normal := ⟨fun y hy s => by
    show ((s * y * s⁻¹ : (D.Km m).fixingSubgroup) : GK K) ∈ GLa l D m b'
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact conj_mem_levelGroup hO _ hy⟩
  haveI : (N.comap th).Normal := Subgroup.Normal.comap inferInstance th
  haveI : V.Normal := inferInstance
  have hk1o : IsOpen ((f₁.ker : Subgroup _) : Set (D.Km m).fixingSubgroup) := hNo.preimage hth
  have hk2o : IsOpen ((f₂.ker : Subgroup _) : Set (D.Km m).fixingSubgroup) := degreeResidueHom_open _ _ _
  have hVo : IsOpen (V : Set (D.Km m).fixingSubgroup) := by
    have o1 : IsOpen (Hg : Set (D.Km m).fixingSubgroup) :=
      (LevelConjugateLimits.isOpen_levelGroup₂ l D hl.pos hO m b').preimage continuous_subtype_val
    have o2 : IsOpen ((N.comap th : Subgroup _) : Set (D.Km m).fixingSubgroup) := hNo.preimage hth
    have o3 : IsOpen (((f₁ / f₂).ker : Subgroup _) : Set (D.Km m).fixingSubgroup) := by
      apply Subgroup.isOpen_mono (H₁ := f₁.ker ⊓ f₂.ker)
      · intro y hy
        rw [MonoidHom.mem_ker, MonoidHom.div_apply, (MonoidHom.mem_ker).1 hy.1,
          (MonoidHom.mem_ker).1 hy.2, div_one]
      · rw [Subgroup.coe_inf]; exact hk1o.inter hk2o
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (o1.inter o2).inter o3
  have hVeq : ∀ v ∈ V, f₁ v = f₂ v := fun v hv => by
    have := (MonoidHom.mem_ker).1 hv.2
    rwa [MonoidHom.div_apply, div_eq_one] at this
  have h1m : ∀ y ∈ V, ∀ z ∈ V, ka₁ (y * z) = ka₁ y + ka₁ z := by
    intro y hy z hz
    simp only [ka₁, map_mul]
    rw [conjCharFunction_mul N r be hbe.1 _ _ hy.1.2 hz.1.2, smul_add]
  have h2m : ∀ y ∈ V, ∀ z ∈ V, ka₂ (y * z) = ka₂ y + ka₂ z :=
    fun y hy z hz => hk2m y z hy.1.1 hz.1.1
  have h1c : ∀ s, ∀ y ∈ V, ka₁ (s * y * s⁻¹) = (th s : RatFuncZModGaloisGroup p ⧸ N) • ka₁ y := by
    intro s y hy
    simp only [ka₁, map_mul, map_inv]
    rw [conjCharFunction_conj N r be hbe.1 _ hy.1.2 (th s)]
    rfl
  have h2c : ∀ s, ∀ y ∈ V, ka₂ (s * y * s⁻¹) = (cj s : RatFuncZModGaloisGroup p ⧸ N) • ka₂ y :=
    fun s y hy => hk2c s y hy.1.1
  have hU₁ : th ⁻¹' (M : Set (RatFuncZModGaloisGroup p)) ∈ 𝓝 (1 : (D.Km m).fixingSubgroup) :=
    hth.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hMo.1.mem_nhds M.one_mem)
  have h1U : ∀ y ∈ th ⁻¹' (M : Set (RatFuncZModGaloisGroup p)), y ∈ V → ka₁ y = 0 := by
    intro y hy _
    simp only [ka₁]
    rw [hMq _ hy, smul_zero]
  have hO' : ∀ y ∈ V, ∃ c : RatFuncZModGaloisGroup p ⧸ N, ka₁ y = c • ka₂ y := by
    intro y hy
    obtain ⟨x₁, hpow, hcc⟩ := hF1 y
    haveI : Finite (RatFuncZModGaloisGroup p ⧸ M) := Subgroup.quotient_finite_of_isOpen M hMo.1
    have hidx : 0 < M.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    obtain ⟨kk, hkk, hmem⟩ := hpow M hMo hidx
    have har : ar = (kk : ZMod r) := by
      have := a.2 ⟨r, hr.pos⟩ ⟨M.index, hidx⟩ hrM
      rw [← hkk] at this
      have h2 : (ZMod.castHom hrM (ZMod r)) (kk : ZMod M.index) = (kk : ZMod r) := map_natCast _ kk
      exact this.symm.trans h2
    have hthN : th y ∈ N := hy.1.2
    have hm : x₁⁻¹ * (th y) ^ kk ∈ N := hMN hmem
    have hx1N : x₁ ∈ N := by
      have e : (th y) ^ kk * (x₁⁻¹ * (th y) ^ kk)⁻¹ = x₁ := by group
      rw [← e]; exact N.mul_mem (N.pow_mem hthN kk) (N.inv_mem hm)
    have hq1 : conjCharFunction N r be x₁ = ka₁ y := by
      have e : (th y) ^ kk = x₁ * (x₁⁻¹ * (th y) ^ kk) := by group
      have := conjCharFunction_mul N r be hbe.1 _ _ hx1N hm
      rw [← e, hMq _ hmem, add_zero, conjCharFunction_pow N r be hbe.1 _ hthN] at this
      show _ = ar • _
      rw [har]; exact this.symm
    have hyG : ((y : GK K), x₁) ∈ PartnerPairLimitSetLevelZero p D e1 t m := by rw [hCC] at hcc; exact hcc
    obtain ⟨c, x₂, hx₂, hx₁⟩ := (hThetaPointConjugateUpToTwist m b' le_rfl y hy.1.1 x₁).1 hyG
    refine ⟨(c : RatFuncZModGaloisGroup p ⧸ N), ?_⟩
    rw [← hq1, hx₁, conjCharFunction_conj N r be hbe.1 _
      (hUN (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m b' _ _ hx₂).2) c, hk2q y x₂ hx₂]
  have hcopn : Nat.Coprime r n :=
    (Nat.Prime.coprime_iff_not_dvd hr).2 (fun h => by have := Nat.le_of_dvd n.pos h; omega)
  have hf2 : f₂ y₀ = 1 := map_eq_one_of_isProRElement_coprime r f₂ hk2o y₀ hy₀ hcopn
  have hf1 : f₁ y₀ = 1 := map_eq_one_of_isProRElement_coprime r f₁ hk1o y₀ hy₀ hcopn
  have hgla : (y₀ : GK K) ∈ GLa l D m b' := by
    refine mem_galoisSubgroup_of_degree_totient_eq_zero hl hpl m b' hb' (y₀ : GK K) y₀.2 (MD.deg' y₀) (hdeg' y₀) ?_
    have := map_eq_one_of_isProRElement_coprime r (degreeResidueHom MD.deg' h01.deg'_deg
      ⟨Nat.totient (l ^ b'), Nat.totient_pos.2 (pow_pos hl.pos b')⟩) (degreeResidueHom_open _ _ _) y₀ hy₀
      (coprime_totient_prime_pow l r b' hl hr hlr hb')
    exact congrArg Multiplicative.toAdd this
  have hy0V : y₀ ∈ V := ⟨⟨hgla, hf1⟩, by
    show (f₁ / f₂) y₀ = 1
    rw [MonoidHom.div_apply, hf1, hf2, div_one]⟩
  have hx0N : x₀ ∈ N := by
    show degH x₀ = 1
    apply Multiplicative.toAdd.injective
    rw [degreeResidueHom_apply, h01.deg_eq _ _ hyx₀]
    exact congrArg Multiplicative.toAdd hf2
  have hfr := conjCharFunction_free N r be hbe.1 x₀ hx0N hbx₀ hoff
  have hyG0 : ((y₀ : GK K), x₀) ∈ PartnerPairLimitSetLevelZero p D e1 t m := by rw [hCC] at hyx₀; exact hyx₀
  obtain ⟨c₀, x₂, hx₂, hx₀⟩ := (hThetaPointConjugateUpToTwist m b' le_rfl y₀ hgla x₀).1 hyG0
  have he0 : (c₀ : RatFuncZModGaloisGroup p ⧸ N)⁻¹ • conjCharFunction N r be x₀ = ka₂ y₀ := by
    rw [hx₀, conjCharFunction_conj N r be hbe.1 _ (hUN (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m b' _ _ hx₂).2) c₀,
      ← mul_smul, inv_mul_cancel, one_smul, hk2q y₀ x₂ hx₂]
  have hfree : ∀ c : RatFuncZModGaloisGroup p ⧸ N, c • ka₂ y₀ = ka₂ y₀ → c = 1 := by
    rw [← he0]; exact conjCharFunction_free_smul _ hfr _
  have hfin : ∀ s, (th s : RatFuncZModGaloisGroup p ⧸ N) = (cj s : RatFuncZModGaloisGroup p ⧸ N) → f₁ s = f₂ s := by
    intro s hs
    rw [QuotientGroup.eq] at hs
    have h2 : degH (th s) = degH (cj s) := by
      have := (MonoidHom.mem_ker).1 hs
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    show degH (th s) = f₂ s
    rw [h2]
    apply Multiplicative.toAdd.injective
    rw [degreeResidueHom_apply, degreeResidueHom_apply, hcj]
  have hfeq := two_additive_maps_conj_movers_agree homEqOfValuesAmongHoms_holds N hcomm r hr (lt_of_le_of_lt hcardle hnr) f₁ f₂ th
    (fun s => (cj s : RatFuncZModGaloisGroup p ⧸ N)) hfin V hVo hVeq ka₁ ka₂ h1m h2m h1c h2c _ U₂ hU₁ hU₂ h1U
    (fun y hyU hyV => hk2U y hyU hyV.1.1) hO' y₀ hy0V (fun M' hM'o hM'n => hy₀ M' ⟨hM'o, hM'n⟩)
    hfree
  have := congrArg (fun f => Multiplicative.toAdd (f g)) hfeq
  exact this

theorem degreeCompCongrOverFields_of (h3 : ProRWitnessOverFields) : DegreeCompCongrOverFields := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo hHo hDeg hM th hth h7 b g
  exact degree_comp_congr_at_modulus h3 p l hl hpl ka K hK D hR io ch hKo m t htm htk e1 MD hCo hHo hDeg hM th hth h7 b g

end G
end PadicSections
