import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.CharacterMap

noncomputable section

namespace PadicSections
namespace G
namespace KummerTwistRatio

variable {K : Type} [Field K]

theorem mapJ_map_subtype (D : HE.Datum K) (k0 : Subfield D.Om) (j : D.Om → HE.Cl K)
    (φ : k0 →+* HE.Cl K) (hj : ∀ c : k0, j c = φ c) (R : Polynomial k0) :
    HE.mapCoefficients₂ D j (R.map k0.subtype) = R.map φ := by
  rw [HE.mapCoefficients₂, Polynomial.support_map_of_injective _ k0.subtype_injective]
  conv_rhs => rw [Polynomial.as_sum_support (R.map φ),
    Polynomial.support_map_of_injective _ φ.injective]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  exact congrArg _ (hj _)

theorem eval_split {F L : Type} [Field F] [Field L] (f : F →+* L) (a : L) (h : RatFunc F) :
    RatFunc.eval f a h = (h.num.map f).eval a / (h.denom.map f).eval a := by
  rw [RatFunc.eval, Polynomial.eval_map, Polynomial.eval_map]

open KummerCharacterFamilies in
theorem link (p l : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (hl : l.Prime) (hpl : p ≠ l)
    (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → HE.Cl K}
    {ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K} (hKo : HE.EmbeddingWithCharacters p l D io ch) (hQ : HasCoprimeFieldSizes p l D)
    (k0 : Subfield D.Om) (hk0 : ∀ x : D.Om, x ∈ k0 ↔ x ∈ HE.algebraicConstants p D) (k : Subfield (HE.Cl K))
    (io' : k0 →+* k) (hio' : ∀ c : k0, ((io' c : k) : HE.Cl K) = io c) (t : D.Om)
    {y : HE.Cl K} {si si' : HE.Cl K → HE.Cl K} (hau : HE.IsInverseConstantAutPair p si si')
    (hw : IsTwistedKummerValue p l D io ch t y si si') (σ : k ≃+* k)
    (hσ : ∀ c : k, ((σ c : k) : HE.Cl K) = si' c) (h : RatFunc k0) (x : D.Omˣ) (y' : (HE.Cl K)ˣ)
    (hx : (x : D.Om) = RatFunc.eval k0.subtype t h)
    (hy' : (y' : HE.Cl K) = RatFunc.eval (k.subtype.comp ((σ : k →+* k).comp io')) y h) :
    tw p l hp hl hpl si (primaryPartCharacterHom p l hp hl hpl D hR hKo hQ x) = brH p l hp hl D hQ y' := by
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [RatFunc.eval_zero] at hx; exact x.ne_zero hx
  set P := h.num.map k0.subtype with hP
  set Q := h.denom.map k0.subtype with hQd
  have hcoef : ∀ n, P.coeff n ∈ HE.algebraicConstants p D ∧ Q.coeff n ∈ HE.algebraicConstants p D := fun n => by
    rw [hP, hQd, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ⟨(hk0 _).1 (h.num.coeff n).2, (hk0 _).1 (h.denom.coeff n).2⟩
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff k0.subtype_injective).2 (RatFunc.num_ne_zero hh0)
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff k0.subtype_injective).2 (RatFunc.denom_ne_zero h)
  obtain ⟨m', C, U, hmem, hC, -, hU, h1U, hW⟩ := hw P Q hcoef hP0 hQ0
  have hxPQ : (x : D.Om) = P.eval t / Q.eval t := by rw [hx, eval_split]
  have hj : ∀ c : k0, (si' ∘ io) c = (k.subtype.comp ((σ : k →+* k).comp io')) c := fun c => by
    simp [hσ, hio']
  have hyPQ : (y' : HE.Cl K) =
      (HE.mapCoefficients₂ D (si' ∘ io) P).eval y / (HE.mapCoefficients₂ D (si' ∘ io) Q).eval y := by
    rw [hy', eval_split, hP, hQd, mapJ_map_subtype D k0 _ _ hj, mapJ_map_subtype D k0 _ _ hj]
  rw [← hxPQ] at hmem
  rw [primaryPartCharacterHom_eq_mk p l hp hl hpl D hR hKo hQ x hmem]
  have hex : ∃ f', HE.IsInverseConstantAutPair p si f' := ⟨si', hau⟩
  unfold tw
  rw [dif_pos hex]
  have hA := Classical.choose_spec hex
  obtain ⟨hUf, h1f, hnear⟩ := near p l hp hl hpl D hR m'
  show (QuotientGroup.mk (famMap l (tHom p l hp hl hpl _ (mk_of_aut p hA)) (primaryPartCharacterFamily l D ch m' (x : D.Om))) :
    FamiliesModLocallyTorsion K p l) = QuotientGroup.mk (brF l D (y' : HE.Cl K))
  refine mk_eq_of p l C hC (U ∩ ((D.Km m').fixingSubgroup : Set (HE.GK K)) ∩
      (MulAction.stabilizer (HE.GK K) (y' : HE.Cl K) : Set (HE.GK K)))
    ((hU.inter hUf).inter (stabilizer_isOpen_of_isIntegral _)) ⟨⟨h1U, h1f⟩, one_mem _⟩
    fun b hb g hg hgb => ?_
  have hgla := hnear g hg.1.2 hgb b
  have hgy : g (y' : HE.Cl K) = y' := hg.2
  obtain ⟨a0, al, av⟩ := primaryPartCharacterFamily_val p l hl D hKo hQ hb (mem_Lf_of_mem_Omm l D hmem) x.ne_zero hgla
  obtain ⟨c0, cl, cv⟩ := brF_val p l hl D b (hQ b).1 y'.ne_zero hgy
  have hr := chosenRoot_pow l D b (hQ b).1 (y' : HE.Cl K)
  have hWg := hW b hb g hg.1.1 hgb hgla (rt l D b (y' : HE.Cl K)) (by rw [hr, hyPQ])
  rw [← hxPQ] at hWg
  set A := ch m' b (x : D.Om) g ^ lpE l D b with hAdef
  set z := g (rt l D b (y' : HE.Cl K)) / rt l D b (y' : HE.Cl K) with hz
  set B := z ^ lpE l D b with hB
  have hzQ : z ^ (HE.Qb l D b - 1) = 1 := by
    have hr0 : rt l D b (y' : HE.Cl K) ≠ 0 := by
      rintro h0; rw [h0, zero_pow (hQ b).1.ne'] at hr; exact y'.ne_zero hr.symm
    rw [hz, div_pow, ← map_pow, hr, hgy, div_self y'.ne_zero]
  have hzk : z ∈ HE.kSet (K := K) p := exists_pow_pow_eq_self_of_pow_eq_one p _ (hQ b).1 (hQ b).2 z hzQ
  have hBk : B ∈ HE.kSet (K := K) p := constants_pow_mem₂ p hp hzk _
  have hAk : A ∈ HE.kSet (K := K) p := mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl _ al
  have hmk := mk_of_aut' p hau
  have hmk' := mk_of_aut p hA
  have hAC : A ^ C = si B ^ C := by
    rw [hAdef, ← pow_mul, mul_comm, pow_mul, hWg, hB, mk_pow p hp hmk hzk, ← pow_mul, ← pow_mul,
      mul_comm]
  have key : (Classical.choose hex) A ^ C = B ^ C := by
    rw [← mk_pow p hp hmk' hAk, hAC, ← mk_pow p hp hmk hBk, (hA.2.2.1 _ (constants_pow_mem₂ p hp hBk C)).2]
  apply Subtype.ext; apply Units.ext
  show (((famMap l (tHom p l hp hl hpl _ hmk') (primaryPartCharacterFamily l D ch m' (x : D.Om)) b g : LR K l) :
      (HE.Cl K)ˣ) : HE.Cl K) ^ C = (((brF l D (y' : HE.Cl K) b g : LR K l) : (HE.Cl K)ˣ) : HE.Cl K) ^ C
  rw [cv]
  show ((Classical.choose hex) (((primaryPartCharacterFamily l D ch m' (x : D.Om) b g : LR K l) : (HE.Cl K)ˣ) : HE.Cl K)) ^ C = _
  rw [av]
  exact key

end KummerTwistRatio
end G
end PadicSections
