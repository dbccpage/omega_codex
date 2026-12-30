import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.FromFactorization
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.MapsOnConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.BivariateLift
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.PolynomialValues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.CorrespondenceStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.EmbeddingNonzero

noncomputable section

namespace PadicSections
namespace G

theorem two_le_Qb₂ {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l) {K : Type} [Field K]
    (D : HE.Datum K) [CharP D.Om p] (b : ℕ) : 2 ≤ HE.Qb l D b := by
  obtain ⟨N0, hN0, hfix⟩ := HE.exists_pow_eq_self_on_rootsField p l (Fact.out) hl hpl b (F := D.Om)
  have hT := HE.finite_eqLocusField_iterateFrobenius (F := D.Om) p hN0
  have hfin : ((HE.rootsField D.Om l b : Subfield D.Om) : Set D.Om).Finite := by
    refine hT.subset fun z hz => ?_
    show iterateFrobenius D.Om p N0 z = z
    rw [iterateFrobenius_def]; exact hfix z hz
  have : Finite (HE.rootsField D.Om l b) := hfin.to_subtype
  have := Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (HE.rootsField D.Om l b))
  exact this

theorem rc2Red_fin (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l) (K : Type) [Field K]
    [CharP (HE.Cl K) p] (D : HE.Datum K) [CharP D.Om p] (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1)
    (he0 : e1 0 = 0) (m' b : ℕ) (P₀ Bp : Polynomial (Polynomial D.Om))
    (om : (HE.rootsField D.Om l b)ˣ →* ℂˣ) (i i0 : ℕ) (u : ValuationSubring (HE.Cl K)) (n e : ℕ)
    (x : HE.RatFuncZModGaloisGroup p) (W : ValuationSubring (HE.RatFuncZModClosure p)) (t : D.Om) (he : 1 ≤ e) (jj : HE.RatFuncZModClosure p → HE.Cl K)
    (hj : IsConstantsIsomorphism (RatFunc (ZMod p)) K p jj) (res : HE.RatFuncZModClosure p → HE.RatFuncZModClosure p)
    (A Bb : Polynomial (Polynomial (HE.RatFuncZModClosure p))) (c : HE.RatFuncZModClosure p)
    (hbij : Set.BijOn res {α | (A.map (Polynomial.evalRingHom (HE.cX p))).eval α = 0 ∧ (x ^ e) α = α}
        {r | r ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ r ^ (p ^ (n * e)) = r ∧
          (A.map (Polynomial.evalRingHom c)).eval r = 0})
    (hkum : ∀ α, (A.map (Polynomial.evalRingHom (HE.cX p))).eval α = 0 → (x ^ e) α = α →
      ∀ q, 1 ≤ q → q ∣ p ^ (n * e) - 1 → ∀ w : HE.RatFuncZModClosure p,
        w ^ q = (Bb.map (Polynomial.evalRingHom (HE.cX p))).eval α → ((x ^ e) w / w) ^ q = 1 →
        (x ^ e) w / w = ((Bb.map (Polynomial.evalRingHom c)).eval (res α)) ^ ((p ^ (n * e) - 1) / q))
    (hGP : ∀ k, (HE.evPoly D i u (specializeCoeffsAt t P₀)).coeff k = jj ((A.map (Polynomial.evalRingHom c)).coeff k))
    (hGB : ∀ k, (HE.evPoly D i u (specializeCoeffsAt t Bp)).coeff k = jj ((Bb.map (Polynomial.evalRingHom c)).coeff k))
    (hF0k : ∀ k, (A.map (Polynomial.evalRingHom c)).coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (hB0k : ∀ k, (Bb.map (Polynomial.evalRingHom c)).coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (hA : A = rc2Lift e1 P₀) (hB : Bb = rc2Lift e1 Bp)
    (hBne : ∀ α, (bivariateTransport e1 P₀).eval α = 0 → (bivariateTransport e1 Bp).eval α ≠ 0)
    (hfixB : ∀ k, (x ^ e) ((Bb.map (Polynomial.evalRingHom (HE.cX p))).coeff k) =
      (Bb.map (Polynomial.evalRingHom (HE.cX p))).coeff k)
    (hx : x ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b)) (hFrx : HE.Fr p x W n)
    (hA1 : RootsFieldMapsOntoRootsOfUnity) (hC1a : RootsFieldUnitsOrderDvdAtFrobenius)
    (hk0i0 : ∀ z ∈ HE.LevelConstants p l D m' b, z ∈ D.R i0) (hevi : ∀ z ∈ D.R i0, D.ev i u z = D.ev i0 u z)
    (hje : ∀ z ∈ HE.LevelConstants p l D m' b, jj (e1 z) = D.ev i0 u z) :
    ∃ z : HE.Cl K → (HE.rootsField D.Om l b)ˣ,
      (∀ y ∈ HE.EvaluatedRootsInFiniteField p D i u (specializeCoeffsAt t P₀) (n * e),
        D.ev i u ((z y : HE.rootsField D.Om l b) : D.Om) =
          ((HE.evPoly D i u (specializeCoeffsAt t Bp)).eval y) ^ ((p ^ (n * e) - 1) / (HE.Qb l D b - 1))) ∧
      rootCharacterSum l D b e1 P₀ Bp om e x =
        ∑ᶠ y ∈ HE.EvaluatedRootsInFiniteField p D i u (specializeCoeffsAt t P₀) (n * e), ((om (z y) : ℂˣ) : ℂ) := by
  classical
  have hQ2 : 2 ≤ HE.Qb l D b := two_le_Qb₂ hl hpl D b
  have hAX : A.map (Polynomial.evalRingHom (HE.cX p)) = bivariateTransport e1 P₀ := by rw [hA, bivariateLift_map_eval_eq_bivariateTransport]
  have hBX : Bb.map (Polynomial.evalRingHom (HE.cX p)) = bivariateTransport e1 Bp := by rw [hB, bivariateLift_map_eval_eq_bivariateTransport]
  rw [hAX] at hbij hkum
  rw [hBX] at hkum hfixB
  have hN : 1 ≤ n * e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hFrx.1; omega)
    (by omega))
  have hbijj : Set.BijOn jj {r | r ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ r ^ (p ^ (n * e)) = r ∧
      (A.map (Polynomial.evalRingHom c)).eval r = 0} (HE.EvaluatedRootsInFiniteField p D i u (specializeCoeffsAt t P₀) (n * e)) := by
    refine ⟨fun r hr => ?_, hj.1.injOn.mono fun r hr => hr.1, fun y hy => ?_⟩
    · obtain ⟨hrk, hrp, hr0⟩ := hr
      refine ⟨?_, ?_⟩
      · rw [← constantsIsomorphism_map_pow hj hrk, hrp]
      · rw [(isConstantsIsomorphism_map_eval hj _ _ hF0k hGP hrk).2, hr0, isConstantsIsomorphism_map_zero hj]
    · obtain ⟨hyp, hy0⟩ := hy
      have hyk : y ∈ HE.kSet (K := K) p := ⟨n * e, hN, hyp⟩
      obtain ⟨r, hrk, rfl⟩ := hj.1.surjOn hyk
      refine ⟨r, ⟨hrk, ?_, ?_⟩, rfl⟩
      · apply hj.1.injOn (pow_mem_kSet₃ hrk _) hrk
        rw [constantsIsomorphism_map_pow hj hrk, hyp]
      · have h1 := isConstantsIsomorphism_map_eval hj _ _ hF0k hGP hrk
        apply hj.1.injOn h1.1 zero_mem_kSet₄
        rw [← h1.2, hy0, isConstantsIsomorphism_map_zero hj]
  have hcomp := hbijj.comp hbij
  have hkey : ∀ α ∈ {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (x ^ e) α = α},
      D.ev i u ((rc2Inv l b e1 ((x ^ e) (chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval α)) /
        chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval α)) : HE.rootsField D.Om l b) : D.Om) =
      ((HE.evPoly D i u (specializeCoeffsAt t Bp)).eval (jj (res α))) ^ ((p ^ (n * e) - 1) / (HE.Qb l D b - 1)) := by
    intro α hα
    obtain ⟨hα0, hαf⟩ := hα
    set Bα := (bivariateTransport e1 Bp).eval α with hBα
    have hBα0 : Bα ≠ 0 := hBne α hα0
    have hex : ∃ w : HE.RatFuncZModClosure p, w ^ (HE.Qb l D b - 1) = Bα :=
      IsAlgClosed.exists_pow_nat_eq Bα (by omega)
    set w0 := chosenRootOfOrderPred (HE.Qb l D b) Bα with hw0def
    have hw0 : w0 ^ (HE.Qb l D b - 1) = Bα := by
      rw [hw0def, chosenRootOfOrderPred, dif_pos hex]; exact hex.choose_spec
    have hw00 : w0 ≠ 0 := by
      intro h; rw [h, zero_pow (by omega)] at hw0; exact hBα0 hw0.symm
    have hfixBα : (x ^ e) Bα = Bα := by
      rw [hBα, map_eval_of_fix_coeff (x ^ e) _ hfixB α, hαf]
    set ζ := (x ^ e) w0 / w0 with hζdef
    have hζpow : ζ ^ (HE.Qb l D b - 1) = 1 := by
      rw [hζdef, div_pow, ← map_pow, hw0, hfixBα, div_self hBα0]
    have hζ0 : ζ ≠ 0 := by
      intro h; rw [h, zero_pow (by omega)] at hζpow; exact zero_ne_one hζpow
    obtain ⟨z', hz'mem, hz'⟩ := hA1 p l hl hpl K D e1 he1 b ζ hζpow
    have hz'0 : z' ≠ 0 := by intro h; rw [h, he0] at hz'; exact hζ0 hz'.symm
    have hexr : ∃ r : (HE.rootsField D.Om l b)ˣ, e1 ((r : HE.rootsField D.Om l b) : D.Om) = ζ :=
      ⟨Units.mk0 ⟨z', hz'mem⟩ (fun h => hz'0 (congrArg Subtype.val h)), hz'⟩
    have hinv : e1 ((rc2Inv l b e1 ζ : HE.rootsField D.Om l b) : D.Om) = ζ := by
      rw [rc2Inv, dif_pos hexr]; exact hexr.choose_spec
    have hrrk : ((rc2Inv l b e1 ζ : HE.rootsField D.Om l b) : D.Om) ∈ HE.LevelConstants p l D m' b := by
      obtain ⟨N0, hN0, hfix⟩ := HE.exists_pow_eq_self_on_rootsField p l (Fact.out) hl hpl b (F := D.Om)
      exact ⟨(le_sup_right : HE.rootsField D.Om l b ≤ HE.LevelCompositumField l D m' b)
        (rc2Inv l b e1 ζ : HE.rootsField D.Om l b).2, N0, hN0, hfix _ (rc2Inv l b e1 ζ : HE.rootsField D.Om l b).2⟩
    have hdiv : HE.Qb l D b - 1 ∣ p ^ (n * e) - 1 := by
      have h1 := hC1a p l hl hpl K D e1 he1 m' b n x W hx hFrx
      have h2 := Nat.sub_dvd_pow_sub_pow (p ^ n) 1 e
      rw [one_pow, ← pow_mul] at h2
      exact h1.trans h2
    have hK := hkum α hα0 hαf (HE.Qb l D b - 1) (by omega) hdiv w0 hw0 hζpow
    have hres : res α ∈ HE.kSet (K := RatFunc (ZMod p)) p := (hbij.mapsTo ⟨hα0, hαf⟩).1
    have hBv := isConstantsIsomorphism_map_eval hj _ _ hB0k hGB hres
    rw [hevi _ (hk0i0 _ hrrk), ← hje _ hrrk, hinv, hBv.2, ← constantsIsomorphism_map_pow hj hBv.1]
    exact congrArg jj hK
  let zmap : HE.Cl K → (HE.rootsField D.Om l b)ˣ := fun y =>
    if h : ∃ α, α ∈ {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (x ^ e) α = α} ∧ jj (res α) = y then
      rc2Inv l b e1 ((x ^ e) (chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval h.choose)) /
        chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval h.choose))
    else 1
  have hzat : ∀ α ∈ {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (x ^ e) α = α}, zmap (jj (res α)) =
      rc2Inv l b e1 ((x ^ e) (chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval α)) /
        chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval α)) := by
    intro α hα
    have h : ∃ α', α' ∈ {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (x ^ e) α = α} ∧ jj (res α') = jj (res α) :=
      ⟨α, hα, rfl⟩
    have hch : h.choose = α := hcomp.injOn h.choose_spec.1 hα h.choose_spec.2
    simp only [zmap, dif_pos h, hch]
  refine ⟨zmap, fun y hy => ?_, ?_⟩
  · obtain ⟨α, hα, rfl⟩ := hcomp.surjOn hy
    simp only [Function.comp_apply]
    rw [hzat α hα]
    exact hkey α hα
  · unfold rootCharacterSum
    exact finsum_mem_eq_of_bijOn (jj ∘ res) hcomp (fun α hα => by
      simp only [Function.comp_apply]; rw [hzat α hα])

end G
end PadicSections

end
