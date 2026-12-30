import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.GlobalStatements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G

def PolynomialNeZeroAtNonconstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K) [CharP D.Om p] (t : D.Om),
    t ∉ HE.algebraicConstants p D → ∀ Q : Polynomial D.Om, Q ≠ 0 → (∀ n, Q.coeff n ∈ HE.algebraicConstants p D) → Q.eval t ≠ 0

def PolyOverConstantsNeZeroAtNonconstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP (HE.Cl F) p] (y : HE.Cl F),
    y ∉ HE.kSet (K := F) p → ∀ (R : Type) [CommRing R] (ψ : R → HE.Cl F) (P : Polynomial R),
    P ≠ 0 → (∀ n, P.coeff n ≠ 0 → ψ (P.coeff n) ≠ 0 ∧ ψ (P.coeff n) ∈ HE.kSet (K := F) p) →
    (∑ n ∈ P.support, Polynomial.monomial n (ψ (P.coeff n))).eval y ≠ 0

def VariableNotConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], HE.cX p ∉ HE.kSet (K := RatFunc (ZMod p)) p

def FieldSizePredCoprime : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ (K : Type) [Field K] (D : HE.Datum K)
    [CharP D.Om p], HE.OmAx l D → ∀ b, 1 ≤ b → 0 < HE.Qb l D b - 1 ∧ ¬ p ∣ HE.Qb l D b - 1

def ConstantEmbeddingsConjugate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP (HE.Cl K) p] (D : HE.Datum K)
    [CharP D.Om p] (io ps : D.Om → HE.Cl K),
    (Set.InjOn io (HE.algebraicConstants p D) ∧ Set.MapsTo io (HE.algebraicConstants p D) (HE.kSet (K := K) p) ∧ io 1 = 1 ∧
      ∀ x ∈ HE.algebraicConstants p D, ∀ y ∈ HE.algebraicConstants p D, io (x + y) = io x + io y ∧ io (x * y) = io x * io y) →
    (Set.InjOn ps (HE.algebraicConstants p D) ∧ Set.MapsTo ps (HE.algebraicConstants p D) (HE.kSet (K := K) p) ∧ ps 1 = 1 ∧
      ∀ x ∈ HE.algebraicConstants p D, ∀ y ∈ HE.algebraicConstants p D, ps (x + y) = ps x + ps y ∧ ps (x * y) = ps x * ps y) →
    ∃ si si', HE.IsInverseConstantAutPair (K := K) p si si' ∧ ∀ x ∈ HE.algebraicConstants p D, si' (io x) = ps x

def UniformConjugatorCompactness : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ (K : Type) [Field K] (D : HE.Datum K),
    HE.DensityEvaluationRootConditions p l D → ∀ io ch t m e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    ∀ m', m ≤ m' → ∀ g : HE.GK K, (∀ b, 1 ≤ b → g ∈ HE.GLa l D m' b) →
    ∀ x : HE.RatFuncZModGaloisGroup p, (g, x) ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m →
      ∃ c : HE.RatFuncZModGaloisGroup p, ∀ b, 1 ≤ b → (g, c⁻¹ * x * c) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b

def SameDegreeTrivialOnConstants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E E' : Type) [Field E] [Field E'] [CharP (HE.Cl E) p]
    [CharP (HE.Cl E') p] (g : HE.GK E) (x : HE.GK E') (a : ProfiniteInteger),
    HE.CDegIs p g a → HE.CDegIs p x a → (∀ c ∈ HE.kSet (K := E) p, g c = c) →
    ∀ c ∈ HE.kSet (K := E') p, x c = c

def KummerClassesOfLinearFactors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP (HE.Cl K) p]
    (j : HE.RatFuncZModClosure p → HE.Cl K) (y : HE.Cl K) (x : HE.RatFuncZModGaloisGroup p) (g : HE.GK K),
    Set.BijOn j (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K) p) →
    (∀ a ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ a' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j (a + a') = j a + j a' ∧ j (a * a') = j a * j a') →
    y ∉ HE.kSet (K := K) p → g y = y → (∀ c ∈ HE.kSet (K := K) p, g c = c) →
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, x c = c) →
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ n : ℕ, 0 < n → ¬ p ∣ n →
      ∀ (w : HE.Cl (RatFunc (ZMod p))) (w' : HE.Cl K),
        w ^ n = HE.ratFuncVariableInClosure (F := ZMod p) - c → w' ^ n = y - j c → j (x w / w) = g w' / w') →
    ∀ (R : Type) [CommRing R] (ψ : R → HE.RatFuncZModClosure p) (P Q : Polynomial R), P ≠ 0 → Q ≠ 0 →
    (∀ n, P.coeff n ≠ 0 → ψ (P.coeff n) ≠ 0 ∧ ψ (P.coeff n) ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    (∀ n, Q.coeff n ≠ 0 → ψ (Q.coeff n) ≠ 0 ∧ ψ (Q.coeff n) ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∀ N : ℕ, 0 < N → ¬ p ∣ N → ∀ (v : HE.RatFuncZModClosure p) (v' : HE.Cl K),
      v ^ N = (∑ n ∈ P.support, Polynomial.monomial n (ψ (P.coeff n))).eval (HE.cX p) /
        (∑ n ∈ Q.support, Polynomial.monomial n (ψ (Q.coeff n))).eval (HE.cX p) →
      v' ^ N = (∑ n ∈ P.support, Polynomial.monomial n (j (ψ (P.coeff n)))).eval y /
        (∑ n ∈ Q.support, Polynomial.monomial n (j (ψ (Q.coeff n)))).eval y →
      j (x v / v) = g v' / v'

namespace PointwiseConstantAutomorphism

open HE

theorem mem_fixingSubgroup_of_level_le {K : Type} [Field K] (l : ℕ) (D : HE.Datum K) (hmono : Monotone D.Km) {m m' b : ℕ}
    (hm : m ≤ m') {g : HE.GK K} (hg : g ∈ HE.GLa l D m' b) : g ∈ (D.Km m).fixingSubgroup := by
  unfold HE.GLa at hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  exact hg x ((le_sup_left : D.Km m' ≤ D.Km m' ⊔ HE.adjRoots (K := K) l b) (hmono hm hx))

theorem evalMap {F : Type} [Field F] (c : HE.GK F) (a : ℕ → HE.Cl F)
    (s : Finset ℕ) (z : HE.Cl F) :
    c ((∑ n ∈ s, Polynomial.monomial n (a n)).eval z) =
      (∑ n ∈ s, Polynomial.monomial n (c (a n))).eval (c z) := by
  simp [Polynomial.eval_finsetSum, map_sum, map_mul, map_pow]

theorem kSet_map {F : Type} [Field F] (p : ℕ) (c : HE.GK F) {x : HE.Cl F}
    (hx : x ∈ HE.kSet (K := F) p) : c x ∈ HE.kSet (K := F) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem zero_of_add {A B : Type} [AddGroup A] [AddGroup B] (f : A → B) (h : f (0 + 0) = f 0 + f 0) :
    f 0 = 0 := by
  rw [add_zero] at h
  have := congrArg (fun z => z - f 0) h
  simpa using this.symm

end PointwiseConstantAutomorphism

open HE in
theorem pointwiseAutomorphismExists_of_compactness (hTr : PolynomialNeZeroAtNonconstant) (hNz : PolyOverConstantsNeZeroAtNonconstant) (hXnc : VariableNotConstant)
    (hQb : FieldSizePredCoprime) (hExt : ConstantEmbeddingsConjugate) (hCpt : UniformConjugatorCompactness) (hDeg : SameDegreeTrivialOnConstants)
    (apply_eq_root_pow_mul : KummerClassesOfLinearFactors) : PointwiseAutomorphismExists := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo th hc hL
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective p
  have hp : p.Prime := Fact.out
  have : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have hmono : Monotone D.Km := hR.2.1.2.2.2.2.2.2.1
  obtain ⟨j, y, hjB, hjR, hy, hgy⟩ := hL.2.2
  refine ⟨y, hy, ?_, ?_⟩
  · intro m' hm' g hg
    obtain ⟨hgbar, b, hb, hgL⟩ := hg
    exact (hgy ⟨g, PointwiseConstantAutomorphism.mem_fixingSubgroup_of_level_le l D hmono hm' hgL⟩ hgbar).1
  intro m' hm' g hg
  obtain ⟨hgbar, b0, hb0, hgL0⟩ := hg
  have hgK : g ∈ (D.Km m).fixingSubgroup := PointwiseConstantAutomorphism.mem_fixingSubgroup_of_level_le l D hmono hm' hgL0
  have hgK' : g ∈ (D.Km m').fixingSubgroup := PointwiseConstantAutomorphism.mem_fixingSubgroup_of_level_le l D hmono le_rfl hgL0
  set g' : (D.Km m).fixingSubgroup := ⟨g, hgK⟩ with hg'
  have hgall : ∀ b, 1 ≤ b → g ∈ HE.GLa l D m' b := fun b hb =>
    mem_levelGroup_of_mem_barPart p l D hp hl hpl m' b hb g ⟨hgK', hgbar.2⟩
  have hθCC : (g, th g') ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m := by
    have h1 := hL.1 g'
    rw [hCo.2.1.1] at h1
    exact h1
  obtain ⟨c, hcx⟩ := hCpt p l hl hpl K D hR io ch t m e1 MD hCo m' hm' g hgall (th g') hθCC
  have hθ0 : ∀ a ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g' a = a := by
    have h2 := hCo.2.1.2.2.2.1 (th g')
    rw [hL.2.1 g'] at h2
    exact hDeg p K (RatFunc (ZMod p)) g (th g') (MD.deg' g') (hCo.2.1.2.2.1 g') h2 hgbar.2
  have he1 := hCo.1
  have he10 : e1 0 = 0 := PointwiseConstantAutomorphism.zero_of_add e1 (he1.2.2.2 0 ⟨1, le_rfl, by simp [hp.ne_zero]⟩ 0
    ⟨1, le_rfl, by simp [hp.ne_zero]⟩).1
  have hk0 : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have hj0 : j 0 = 0 := PointwiseConstantAutomorphism.zero_of_add j (hjR 0 ⟨1, le_rfl, by simp [hp.ne_zero]⟩ 0
    ⟨1, le_rfl, by simp [hp.ne_zero]⟩).1
  have hjk1 : (1 : HE.RatFuncZModClosure p) ∈ HE.kSet (K := RatFunc (ZMod p)) p := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have hjk0 : (0 : HE.RatFuncZModClosure p) ∈ HE.kSet (K := RatFunc (ZMod p)) p := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have hj1 : j 1 = 1 := by
    have h := (hjR 1 hjk1 1 hjk1).2
    rw [mul_one] at h
    have hne : j 1 ≠ 0 := by
      intro h0
      have := hjB.injOn hjk1 hjk0 (h0.trans hj0.symm)
      exact one_ne_zero this
    have h' : j 1 * (j 1 - 1) = 0 := by rw [mul_sub, ← h, mul_one, sub_self]
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' hne
    · exact sub_eq_zero.1 h''
  have hce : ∀ a ∈ HE.algebraicConstants p D, c (e1 a) ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun a ha =>
    PointwiseConstantAutomorphism.kSet_map p c (he1.2.1 ha)
  have hcoef : ∀ a ∈ HE.algebraicConstants p D, a ≠ 0 → c (e1 a) ≠ 0 ∧ c (e1 a) ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    intro a ha ha0
    refine ⟨?_, hce a ha⟩
    intro h0
    have : e1 a = 0 := by simpa using h0
    exact ha0 (he1.1 ha hk0 (this.trans he10.symm))
  obtain ⟨si, si', hA, hsi'⟩ := hExt p K D io (fun a => j (c (e1 a)))
    ⟨hKo.1.1, hKo.1.2.1, hKo.1.2.2.1, fun x hx y hy => hKo.1.2.2.2.1 x hx y hy⟩
    ⟨fun a ha a' ha' h => he1.1 ha ha' (c.injective (hjB.injOn (hce a ha) (hce a' ha') h)),
      fun a ha => hjB.mapsTo (hce a ha),
      by show j (c (e1 1)) = 1; rw [he1.2.2.1, map_one, hj1],
      fun x hx y hy => by
        show j (c (e1 (x + y))) = j (c (e1 x)) + j (c (e1 y)) ∧ j (c (e1 (x * y))) = j (c (e1 x)) * j (c (e1 y))
        rw [(he1.2.2.2 x hx y hy).1, (he1.2.2.2 x hx y hy).2, map_add, map_mul]
        exact hjR _ (hce x hx) _ (hce y hy)⟩
  refine ⟨si, si', hA, ?_⟩
  intro P Q hcf hcm hP0 hQ0 hmem b hb hgb w hw
  have hPk : ∀ n, P.coeff n ∈ HE.algebraicConstants p D := fun n => (hcf n).1
  have hQk : ∀ n, Q.coeff n ∈ HE.algebraicConstants p D := fun n => (hcf n).2
  have hPt : P.eval t ≠ 0 := hTr p K D t htk P hP0 hPk
  have hQt : Q.eval t ≠ 0 := hTr p K D t htk Q hQ0 hQk
  obtain ⟨hN0, hNp⟩ := hQb p l hl hpl K D hR.2.1 b hb
  have he1c : ∀ a ∈ HE.algebraicConstants p D, a ≠ 0 → e1 a ≠ 0 ∧ e1 a ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    fun a ha ha0 => ⟨fun h0 => ha0 (he1.1 ha hk0 (h0.trans he10.symm)), he1.2.1 ha⟩
  have hr1 : (HE.cMapE1 p D e1 P).eval (HE.cX p) / (HE.cMapE1 p D e1 Q).eval (HE.cX p) ≠ 0 :=
    div_ne_zero (hNz p (RatFunc (ZMod p)) (HE.cX p) (hXnc p) D.Om e1 P hP0
        (fun n hn => he1c _ (hPk n) hn))
      (hNz p (RatFunc (ZMod p)) (HE.cX p) (hXnc p) D.Om e1 Q hQ0 (fun n hn => he1c _ (hQk n) hn))
  obtain ⟨w1, hw1⟩ := IsAlgClosed.exists_pow_nat_eq
    ((HE.cMapE1 p D e1 P).eval (HE.cX p) / (HE.cMapE1 p D e1 Q).eval (HE.cX p)) hN0
  have hw10 : w1 ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0.ne'] at hw1
    exact hr1 hw1.symm
  have hLf : ∀ a, a ∈ D.Omm m' → a ∈ HE.LevelCompositumField l D m' b := fun a ha =>
    (le_sup_left : D.Omm m' ≤ D.Omm m' ⊔ HE.rootsField D.Om l b) ha
  obtain ⟨z, hz, he1z, hch⟩ := hCo.2.2.2.2.2.2.2 m' b hm' hb g (c⁻¹ * th g' * c) (hcx b hb) P Q
    (fun n => ⟨⟨hLf _ (hcm n).1, hPk n⟩, ⟨hLf _ (hcm n).2, hQk n⟩⟩) hPt hQt w1 hw10 hw1
  rw [hch]
  have hcX : c (HE.cX p) = HE.cX p := c.commutes _
  have hv : (c w1) ^ (HE.Qb l D b - 1) =
      (∑ n ∈ P.support, Polynomial.monomial n ((fun a => c (e1 a)) (P.coeff n))).eval (HE.cX p) /
        (∑ n ∈ Q.support, Polynomial.monomial n ((fun a => c (e1 a)) (Q.coeff n))).eval (HE.cX p) := by
    rw [← map_pow, hw1, map_div₀]
    unfold HE.cMapE1
    rw [PointwiseConstantAutomorphism.evalMap, PointwiseConstantAutomorphism.evalMap, hcX]
  have hPJ : HE.mapCoefficients₂ D (si' ∘ io) P =
      ∑ n ∈ P.support, Polynomial.monomial n (j ((fun a => c (e1 a)) (P.coeff n))) :=
    Finset.sum_congr rfl (fun n _ => by rw [Function.comp_apply, hsi' _ (hPk n)])
  have hQJ : HE.mapCoefficients₂ D (si' ∘ io) Q =
      ∑ n ∈ Q.support, Polynomial.monomial n (j ((fun a => c (e1 a)) (Q.coeff n))) :=
    Finset.sum_congr rfl (fun n _ => by rw [Function.comp_apply, hsi' _ (hQk n)])
  have hw' := hw
  rw [hPJ, hQJ] at hw'
  have hKu := apply_eq_root_pow_mul p K j y (th g') g hjB hjR hy (hgy g' hgbar).1 hgbar.2 hθ0 (hgy g' hgbar).2
    D.Om (fun a => c (e1 a)) P Q hP0 hQ0 (fun n hn => hcoef _ (hPk n) hn)
    (fun n hn => hcoef _ (hQk n) hn) (HE.Qb l D b - 1) hN0 hNp (c w1) w hv hw'
  have hez : c (e1 z) = (th g') (c w1) / c w1 := by
    rw [he1z, map_div₀]
    congr 1
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    exact c.apply_symm_apply _
  have hgw : g w / w = si' (io z) := by
    rw [hsi' z hz]
    show g w / w = j (c (e1 z))
    rw [hez, hKu]
  rw [hgw, (hA.2.2.1 _ (hKo.1.2.1 hz)).1]

end G
end PadicSections
