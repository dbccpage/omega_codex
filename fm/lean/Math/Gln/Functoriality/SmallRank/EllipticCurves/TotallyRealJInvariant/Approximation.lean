import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealJInvariant.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke incl)
open PolarisedDeformation (pt)
open AutomorphicTensorProduct (Isob cf satI WBC twI SphI)
open TotallyRealModularity (sI sE pl Good)
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.J
def SolubleTotallyRealApproximation : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (P : Ideal Zb) (δ : Qb), F ≤ K → P.IsMaximal →
  Ine P ⊓ Gal F ≤ Gal K → δ ∈ K → δ ≠ 0 → ∃ (E : Fld) (_ : NumberField E) (δ₀ y : Qb), IsTotallyReal E ∧ SolStep F E ∧
    loc E P = loc K P ∧ δ₀ ∈ E ∧ δ₀ ≠ 0 ∧ δ₀ = y ^ 2 * δ ∧ ∀ g ∈ loc K P, g y = y
def IsQuadraticHeckeCharacter {K : Fld} [NumberField K] (χ : Hecke K) (y : Qb) : Prop := ∀ A : Isob K, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit (twI χ A) ∧
  AutomorphicTensorProduct.rank (twI χ A) = AutomorphicTensorProduct.rank A ∧ (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter (twI χ A) φ = BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ) ∧
    ∀ P hP, (∀ g ∈ Ine P ⊓ Gal K, g y = y) → SphI A (pt K P hP).v → SphI (twI χ A) (pt K P hP).v ∧
      ∀ φ, IsFrob K P φ → sI (twI χ A) P hP = (sI A P hP).map fun α => if φ y = y then α else -α
def QuadraticHeckeCharacterExists : Prop := ∀ (K : Fld) [NumberField K] (y : Qb), y ^ 2 ∈ K → y ≠ 0 → ∃ χ : Hecke K, IsQuadraticHeckeCharacter χ y
def ExT : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K') (A : Isob K) (A' : Isob K'), SolStep K K' →
  AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → (∀ (X : Fld) [NumberField X] (hX : K ≤ X), ∃ B, AutomorphicTensorProduct.Unit B ∧ WBC hX A B) →
  ∀ P hP, loc K P ≤ Gal K' → SphI A' (pt K' P hP).v → SphI A (pt K P hP).v ∧ sI A P hP = sI A' P hP
def BcA : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (h : F ≤ K) (π : Cusp F (Fin 2)), QuaternionJacquetLanglands.IsWeightTwo π →
  ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ CMBaseChange.IsTemperedAlmostEverywhere₃ A ∧ WBC h {cf π two_pos} A ∧ (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧
    ∀ P hP, PolarisedDeformation.Sph π P → loc F P ≤ Gal K → SphI A (pt K P hP).v ∧ sI A P hP = AutomorphicTensorProduct.sat (π.loc (pt F P hP).v)
def TotallyRealJInvariantStatement : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (h : F ≤ K) (W : WeierstrassCurve K) [W.IsElliptic],
  (W.j : Qb) ∈ F → W.j ≠ 0 → W.j ≠ 1728 → ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧
    ∀ P hP, Good W (pl K P hP) → Ine P ⊓ Gal F ≤ Gal K → SphI A (pt K P hP).v ∧ sI A P hP = sE W (pl K P hP)
def TotallyRealJInvariantOfInputs : Prop := TotallyRealModularity.GoodModelsExist → TotallyRealModularity.ModularityTotallyRealSubfields → TotallyRealModularity.TrEq → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealModularity.QuadraticTwistDescent → TotallyRealModularity.GoodModelsStableSplitExtension → TotallyRealModularity.QuadraticTwistAlmostAllPlaces → SolubleTotallyRealApproximation → QuadraticHeckeCharacterExists → ExT → BcA → TotallyRealJInvariantStatement
end CyclicBaseChange.J
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace CyclicBaseChange.J
namespace SolubleFieldApproximation

lemma res_pow {P : Ideal Zb} [hP : P.IsMaximal] {g : G} (hg : g ∈ Dec P) (x : Zb) :
    ∃ m : ℕ, g • x - x ^ m ∈ P := by
  have := nf (⊥ : Fld)
  obtain ⟨φ, hφ⟩ := exists_frob (⊥ : Fld) P
  let N : Fld := IntermediateField.adjoin ℚ {(x : Qb)}
  have fN : FiniteDimensional ℚ N :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨j, i, hi, n, hn, rfl⟩ := cyc N bot_le hφ (Gal_bot g) hg
  refine ⟨Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) ^ j, ?_⟩
  have e1 : n • x = x := NumberField.RingOfIntegers.ext (by
    rw [CharactersWithLocalConditions.coe_smul]
    exact mem_Gal.1 hn _ (IntermediateField.mem_adjoin_simple_self ℚ (x : Qb)))
  have e2 : Ideal.Quotient.mk P (i • x) = Ideal.Quotient.mk P x :=
    Ideal.Quotient.eq.2 (mem_Ine.1 hi.1 x)
  rw [mul_smul, mul_smul, e1, ← Ideal.Quotient.eq, frob_pow hφ, e2, map_pow]

lemma comm_res {P : Ideal Zb} [hP : P.IsMaximal] {g h : G} (hg : g ∈ Dec P) (hh : h ∈ Dec P) (x : Zb) :
    (g * h) • x - (h * g) • x ∈ P := by
  obtain ⟨a, ea⟩ := res_pow hg x
  obtain ⟨b, eb⟩ := res_pow hh x
  have aux : ∀ {s t : G} {u v : ℕ}, s ∈ Dec P → s • x - x ^ u ∈ P → t • x - x ^ v ∈ P →
      (s * t) • x - x ^ (u * v) ∈ P := by
    intro s t u v hs es et
    have h1 : s • (t • x - x ^ v) ∈ P := (smul_mem_iff_of_Dec hs _).2 et
    rw [smul_sub, smul_pow', ← mul_smul] at h1
    have h2 : Ideal.Quotient.mk P (s • x) = Ideal.Quotient.mk P (x ^ u) := Ideal.Quotient.eq.2 es
    rw [← Ideal.Quotient.eq] at h1 ⊢
    rw [h1, map_pow, h2, map_pow, map_pow, pow_mul]
  have e1 := aux hg ea eb
  have e2 := aux hh eb ea
  rw [mul_comm b a] at e2
  simpa using P.sub_mem e1 e2

lemma nrm {P : Ideal Zb} [hP : P.IsMaximal] {F K : Fld} (hFK : F ≤ K) (hI : Ine P ⊓ Gal F ≤ Gal K) {g h : G}
    (hg : g ∈ AutomorphyLiftingStatement.loc F P) (hh : h ∈ AutomorphyLiftingStatement.loc K P) : g * h * g⁻¹ ∈ AutomorphyLiftingStatement.loc K P := by
  have hc : g * h * g⁻¹ * h⁻¹ ∈ Ine P := mem_Ine.2 fun y => by
    have := comm_res hg.1 hh.1 ((h * g)⁻¹ • y)
    rw [smul_inv_smul] at this
    rwa [show g * h * g⁻¹ * h⁻¹ = (g * h) * (h * g)⁻¹ by group, mul_smul]
  have hhF : h ∈ Gal F := Gal_anti hFK hh.2
  have hF : g * h * g⁻¹ * h⁻¹ ∈ Gal F := mul_mem (mul_mem (mul_mem hg.2 hhF) (inv_mem hg.2)) (inv_mem hhF)
  have hK : g * h * g⁻¹ * h⁻¹ ∈ Gal K := hI ⟨hc, hF⟩
  refine ⟨(Dec P).mul_mem ((Dec P).mul_mem hg.1 hh.1) ((Dec P).inv_mem hg.1), ?_⟩
  rw [show g * h * g⁻¹ = (g * h * g⁻¹ * h⁻¹) * h by group]
  exact mul_mem hK hh.2

lemma conj_sum (E K' : Fld) [NumberField K'] (hEK : E ≤ K') : ∃ (ι : Type) (T : Finset ι) (r : ι → G),
    (∀ i ∈ T, r i ∈ Gal E ∧ r i ∉ Gal K') ∧ ∀ x ∈ K', x + ∑ i ∈ T, r i x ∈ E := by
  have fi : (Gal K').FiniteIndex := WeilDeligneTheory.gal_fi inferInstance
  let H' : Subgroup (Gal E) := (Gal K').subgroupOf (Gal E)
  have : Finite (Gal E ⧸ H') := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (Gal E ⧸ H')
  let r : (Gal E ⧸ H') → Gal E := Quotient.out
  have hr : ∀ c : Gal E ⧸ H', ((r c : Gal E) : Gal E ⧸ H') = c := fun c => QuotientGroup.out_eq' c
  let o : Gal E ⧸ H' := ((1 : Gal E) : Gal E ⧸ H')
  refine ⟨Gal E ⧸ H', Finset.univ.erase o, fun c => (r c : G), fun c hc => ⟨(r c).2, fun m => ?_⟩, fun x hx => ?_⟩
  · refine (Finset.mem_erase.1 hc).1 ?_
    rw [← hr c]
    exact (QuotientGroup.eq.2 (by simpa [H'] using Subgroup.mem_subgroupOf.2 m : (r c)⁻¹ * 1 ∈ H')).symm ▸ rfl
  have hf : ∀ h : Gal E, (r (h : Gal E ⧸ H') : G) x = (h : G) x := fun h => by
    have m : (r (h : Gal E ⧸ H'))⁻¹ * h ∈ H' := QuotientGroup.eq.1 (hr _)
    have m' := mem_Gal.1 (Subgroup.mem_subgroupOf.1 m) x hx
    have : (r (h : Gal E ⧸ H') : G) (((r (h : Gal E ⧸ H') : G)⁻¹ * (h : G)) x) = (h : G) x := by
      change ((r (h : Gal E ⧸ H') : G) * ((r (h : Gal E ⧸ H') : G)⁻¹ * (h : G))) x = _
      rw [mul_inv_cancel_left]
    rw [← this]
    exact congrArg _ (by simpa using m'.symm)
  have e1 : (r o : G) x = x := by
    have := hf 1
    simpa using this
  have e2 := Finset.add_sum_erase Finset.univ (fun c => (r c : G) x) (Finset.mem_univ o)
  simp only [e1] at e2
  change x + ∑ i ∈ Finset.univ.erase o, (r i : G) x ∈ E
  rw [e2]
  refine mem_of_fixed fun h hh => ?_
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨h, hh⟩ : Gal E)) _ _ fun c => ?_
  have := hf (⟨h, hh⟩ * r c)
  rw [show (((⟨h, hh⟩ * r c : Gal E)) : Gal E ⧸ H') = MulAction.toPerm (⟨h, hh⟩ : Gal E) c by
    conv_rhs => rw [← hr c]
    rfl] at this
  rw [this]
  rfl

end SolubleFieldApproximation
end CyclicBaseChange.J
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace CyclicBaseChange.J
namespace SolubleFieldApproximation

def IsFourMulMaximalIdealMultiple (P : Ideal Zb) (δ x : Qb) : Prop := ∃ a ∈ P, ∃ b : Zb, b ∉ P ∧ (b : Qb) * x = 4 * a * δ

lemma cm (x y : Zb) : ((x * y : Zb) : Qb) = x * y := rfl
lemma ca (x y : Zb) : ((x + y : Zb) : Qb) = x + y := rfl

lemma IsFourMulMaximalIdealMultiple.add {P : Ideal Zb} [hP : P.IsPrime] {δ x y : Qb} (h1 : IsFourMulMaximalIdealMultiple P δ x) (h2 : IsFourMulMaximalIdealMultiple P δ y) : IsFourMulMaximalIdealMultiple P δ (x + y) := by
  obtain ⟨a, ha, b, hb, e⟩ := h1
  obtain ⟨a', ha', b', hb', e'⟩ := h2
  refine ⟨a * b' + a' * b, P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ ha'), b * b',
    fun m => (hP.mem_or_mem m).elim hb hb', ?_⟩
  rw [ca, cm, cm, cm]
  linear_combination (b' : Qb) * e + (b : Qb) * e'

lemma IsFourMulMaximalIdealMultiple.zero {P : Ideal Zb} [hP : P.IsPrime] {δ : Qb} : IsFourMulMaximalIdealMultiple P δ 0 :=
  ⟨0, P.zero_mem, 1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp⟩

lemma IsFourMulMaximalIdealMultiple.sum {ι : Type} {P : Ideal Zb} [hP : P.IsPrime] {δ : Qb} (T : Finset ι) (f : ι → Qb)
    (h : ∀ i ∈ T, IsFourMulMaximalIdealMultiple P δ (f i)) : IsFourMulMaximalIdealMultiple P δ (∑ i ∈ T, f i) :=
  Finset.sum_induction f (IsFourMulMaximalIdealMultiple P δ) (fun _ _ => IsFourMulMaximalIdealMultiple.add) IsFourMulMaximalIdealMultiple.zero h

lemma exists_near_one_near_zero_crt {ι : Type} (K' : Fld) [NumberField K'] (P : Ideal Zb) [hP : P.IsMaximal] (T : Finset ι) (Q : ι → Ideal Zb)
    (hQ : ∀ i ∈ T, (Q i).IsMaximal) (hne : ∀ i ∈ T, P.under (𝓞 K') ≠ (Q i).under (𝓞 K')) {N : 𝓞 K'} (hN : N ≠ 0) :
    ∃ t : 𝓞 K', (∃ a ∈ P, ∃ b, b ∉ P ∧ b * (algebraMap (𝓞 K') Zb t - 1) = 4 * a) ∧
      ∀ i ∈ T, ∃ a ∈ Q i, ∃ b, b ∉ Q i ∧ b * algebraMap (𝓞 K') Zb t = algebraMap (𝓞 K') Zb N * a := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, ⟨0, P.zero_mem, 1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp⟩, by simp⟩
  | insert i T hi ih =>
    obtain ⟨t, ⟨a, ha, b, hb, e⟩, h⟩ := ih (fun j hj => hQ j (Finset.mem_insert_of_mem hj))
      (fun j hj => hne j (Finset.mem_insert_of_mem hj))
    have := hQ i (Finset.mem_insert_self _ _)
    obtain ⟨s, ⟨a', ha', b', hb', e'⟩, a2, ha2, b2, hb2, e2⟩ :=
      TotallyRealModularity.WeakApproximationLemmas.dens K' P (Q i) (hne i (Finset.mem_insert_self _ _)) (by norm_num : (4 : 𝓞 K') ≠ 0) hN
    rw [map_ofNat] at e'
    refine ⟨t * s, ⟨b' * algebraMap (𝓞 K') Zb s * a + b * a', P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ ha'),
      b * b', fun m => (hP.isPrime.mem_or_mem m).elim hb hb', ?_⟩, fun j hj => ?_⟩
    · rw [map_mul]
      linear_combination (b' * algebraMap (𝓞 K') Zb s) * e + b * e'
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · refine ⟨a2 * algebraMap (𝓞 K') Zb t, Ideal.mul_mem_right _ _ ha2, b2, hb2, ?_⟩
        rw [map_mul]
        linear_combination algebraMap (𝓞 K') Zb t * e2
      · obtain ⟨a3, ha3, b3, hb3, e3⟩ := h j hj
        refine ⟨a3 * algebraMap (𝓞 K') Zb s, Ideal.mul_mem_right _ _ ha3, b3, hb3, ?_⟩
        rw [map_mul]
        linear_combination algebraMap (𝓞 K') Zb s * e3

lemma near_term {P : Ideal Zb} {δ : Qb} (hδ : δ ≠ 0) (g : G) {d d' : ℤ} {α β t a b : Zb} (hα : (α : Qb) = d * δ)
    (hβ : (β : Qb) = d' * δ⁻¹) (ha : a ∈ g⁻¹ • P) (hb : b ∉ g⁻¹ • P) (e : b * t = ((4 * d * d' : ℤ) : Zb) * a) :
    IsFourMulMaximalIdealMultiple P δ (g ((t : Qb) * δ)) := by
  have ha' : g • a ∈ P := by
    have := Ideal.smul_mem_pointwise_smul g a (g⁻¹ • P) ha
    rwa [smul_inv_smul] at this
  have hb' : g • b ∉ P := fun m => hb (by
    have := Ideal.smul_mem_pointwise_smul g⁻¹ (g • b) P m
    rwa [inv_smul_smul] at this)
  have e' : (b : Qb) * t = 4 * d * d' * a := by
    have := congrArg (algebraMap Zb Qb) e
    simp only [map_mul, map_intCast, Int.cast_mul, Int.cast_ofNat, map_ofNat] at this
    exact this
  have eg := congrArg g e'
  simp only [map_mul, map_ofNat, map_intCast] at eg
  have hβδ : (β : Qb) * δ = d' := by rw [hβ]; field_simp
  refine ⟨(g • a) * (g • α) * β, P.mul_mem_right _ (P.mul_mem_right _ ha'), g • b, hb', ?_⟩
  rw [cm, cm, CharactersWithLocalConditions.coe_smul, CharactersWithLocalConditions.coe_smul, CharactersWithLocalConditions.coe_smul, hα]
  simp only [map_mul, map_intCast]
  linear_combination g δ * eg - (4 * g a * d * g δ) * hβδ

end SolubleFieldApproximation

open SolubleFieldApproximation in
theorem solubleTotallyRealApproximation_holds : SolubleTotallyRealApproximation := by
  intro F K _ _ _ P δ hFK hP hI hδK hδ
  obtain ⟨E, sE, -, lE, rE⟩ := WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂ F F inferInstance
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ {placeUnderMaximalIdeal₃ F P} Finset.univ
    (fun _ => P) (fun _ => K) (fun _ => True) (fun v hv => by
      rw [Finset.mem_singleton.1 hv]
      exact ⟨hP, rfl, hFK, inferInstance, fun g hg h hh => nrm hFK hI hg hh⟩)
  have lEK : AutomorphyLiftingStatement.loc E P = AutomorphyLiftingStatement.loc K P := lE _ (Finset.mem_singleton_self _)
  have fE : FiniteDimensional ℚ E := sE.2.1
  have : NumberField E := { to_finiteDimensional := inferInstance }
  have conjE : ∀ (j : Qb →+* ℂ) (c : G), (∀ x, j (c x) = starRingEnd ℂ (j x)) → c ∈ Gal E := fun j c hc =>
    (rE (InfinitePlace.mk (j.comp (algebraMap F Qb))) (Finset.mem_univ _)
      (IsTotallyReal.isReal _) c ⟨j, rfl, hc⟩).2 trivial
  have trE : IsTotallyReal E := by
    refine ⟨fun w => InfinitePlace.isReal_iff.2 ?_⟩
    obtain ⟨j, hj⟩ := WeilDeligneTheory.R.ext_emb E.val.toRingHom w.embedding
    obtain ⟨c, hc⟩ := exists_conj j
    ext x
    change (starRingEnd ℂ) (w.embedding x) = w.embedding x
    rw [← hj x]
    change (starRingEnd ℂ) (j x) = j x
    rw [← hc, mem_Gal.1 (conjE j c hc) _ x.2]
  let K' : Fld := K ⊔ E
  have : FiniteDimensional ℚ K' := IntermediateField.finiteDimensional_sup K E
  have : NumberField K' := { to_finiteDimensional := inferInstance }
  obtain ⟨ι, T, r, hr, hs⟩ := conj_sum E K' (le_sup_right (a := K) (b := E))
  obtain ⟨d, hd0, hdi⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic δ))
  obtain ⟨d', hd0', hdi'⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic δ⁻¹))
  let α : Zb := ⟨(d : Qb) * δ, by rw [← zsmul_eq_mul]; exact hdi⟩
  let β : Zb := ⟨(d' : Qb) * δ⁻¹, by rw [← zsmul_eq_mul]; exact hdi'⟩
  have hN : ((4 * d * d' : ℤ) : 𝓞 K') ≠ 0 := by
    rw [Ne, Int.cast_eq_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hd0) hd0'
  have hne : ∀ i ∈ T, P.under (𝓞 K') ≠ ((r i)⁻¹ • P).under (𝓞 K') := fun i hi e => by
    have := WeilDeligneTheory.max_smul (r i)⁻¹ hP
    obtain ⟨g, hg, eg⟩ := trans_primes K' P ((r i)⁻¹ • P) e
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
    have m : r i * g ∈ AutomorphyLiftingStatement.loc K P := lEK ▸ Subgroup.mem_inf.2
      ⟨mem_Dec.2 (by rw [mul_smul, ← eg, smul_inv_smul]), mul_mem (hr i hi).1 g2⟩
    have m' : r i * g ∈ Gal K' := mem_Gal_sup.2 ⟨(Subgroup.mem_inf.1 m).2, mul_mem (hr i hi).1 g2⟩
    exact (hr i hi).2 (by simpa using mul_mem m' (inv_mem hg))
  obtain ⟨t, ⟨a1, ha1, b1, hb1, e1⟩, h0⟩ := exists_near_one_near_zero_crt K' P T (fun i => (r i)⁻¹ • P)
    (fun i _ => WeilDeligneTheory.max_smul (r i)⁻¹ hP) hne hN
  let tZ : Zb := algebraMap (𝓞 K') Zb t
  have hxK : (tZ : Qb) * δ ∈ K' := K'.mul_mem (t : K').2 (le_sup_left (a := K) (b := E) hδK)
  have hE := hs _ hxK
  have nr : IsFourMulMaximalIdealMultiple P δ ((tZ : Qb) * δ + ∑ i ∈ T, r i ((tZ : Qb) * δ) - δ) := by
    rw [show (tZ : Qb) * δ + ∑ i ∈ T, r i ((tZ : Qb) * δ) - δ =
      ((tZ : Qb) - 1) * δ + ∑ i ∈ T, r i ((tZ : Qb) * δ) by ring]
    refine IsFourMulMaximalIdealMultiple.add ⟨a1, ha1, b1, hb1, ?_⟩ (IsFourMulMaximalIdealMultiple.sum T _ fun i hi => ?_)
    · have := congrArg (algebraMap Zb Qb) e1
      simp only [map_mul, map_sub, map_one, map_ofNat] at this
      change (b1 : Qb) * ((tZ : Qb) - 1) = 4 * a1 at this
      rw [← mul_assoc, this]
    · obtain ⟨a, ha, b, hb, e⟩ := h0 i hi
      rw [map_intCast] at e
      exact near_term hδ (r i) (α := α) (β := β) rfl rfl ha hb e
  obtain ⟨a, ha, b, hb, h⟩ := nr
  obtain ⟨y, hy0, hy, hfix⟩ := TotallyRealModularity.WeakApproximationLemmas.root P ha hb hδ h
  refine ⟨E, inferInstance, _, y, trE, sE, lEK, hE, hy ▸ mul_ne_zero (pow_ne_zero 2 hy0) hδ, hy,
    fun g hg => hfix g (Subgroup.mem_inf.1 hg).1 (mem_Gal.1 (Subgroup.mem_inf.1 hg).2 δ hδK)
      (mem_Gal.1 (Subgroup.mem_inf.1 (lEK ▸ hg : g ∈ AutomorphyLiftingStatement.loc E P)).2 _ hE)⟩

end CyclicBaseChange.J

end
end
