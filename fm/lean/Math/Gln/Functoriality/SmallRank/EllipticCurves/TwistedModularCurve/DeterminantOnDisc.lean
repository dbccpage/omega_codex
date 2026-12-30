import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GenericCurve
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalConditions
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.TorsionMatrices
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFactorisation
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NondeformingTorsionPoint
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.KrasnerValuations
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.MonodromyDeterminant
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnramifiedApproximation
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.ConditionAtResidualPrime
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GoodReductionTorsion
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Main02
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.OrdinaryShape
section
open scoped Matrix Classical
open CharactersWithLocalConditions Polynomial WeierstrassCurve
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant)
open MoretBaillyTheory (yc IsTorsionBasis₂ gen spc Geo AlgClosureRatFunc PlaceOverPoint₂)
open MoretBaillyTheory.TwistedCurvePlaneModel
noncomputable section
namespace TotallyRealModularity.P
namespace S
variable {l : ℕ} [Fact l.Prime]
def MatricesWithDetClass (ε : (ZMod l)ˣ) : Finset (Matrix (Fin 2) (Fin 2) (ZMod l)) :=
  Finset.univ.filter fun g => g.det ≠ 0 ∧ IsSquare (g.det * ε)
def BasisTestFunction {K : Type} [Field K] {V : WeierstrassCurve K} (π μ x₀ y₀ u : K) (β : (Fin 2 → ZMod l) →+ Pt V)
    (g : Matrix (Fin 2) (Fin 2) (ZMod l)) : K :=
  fw π μ x₀ y₀ u (xc (β (g *ᵥ ![1, 0]))) (yc (β (g *ᵥ ![1, 0]))) (xc (β (g *ᵥ ![0, 1]))) (yc (β (g *ᵥ ![0, 1])))

lemma prod_matricesWithDetClass_mul_left {K : Type} [CommMonoid K] (ε : (ZMod l)ˣ) (M : GL (Fin 2) (ZMod l)) (hM : IsSquare M.val.det)
    (f : Matrix (Fin 2) (Fin 2) (ZMod l) → K) : ∏ g ∈ MatricesWithDetClass ε, f (M.val * g) = ∏ g ∈ MatricesWithDetClass ε, f g := by
  have h0 : M.val.det ≠ 0 := M.det_ne_zero
  have hi : Function.Injective fun g : Matrix (Fin 2) (Fin 2) (ZMod l) => M.val * g :=
    fun _ _ e => M.mul_right_inj.1 e
  have hm : ∀ g ∈ MatricesWithDetClass ε, M.val * g ∈ MatricesWithDetClass ε := fun g hg => by
    simp only [MatricesWithDetClass, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.det_mul, mul_assoc] at hg ⊢
    exact ⟨mul_ne_zero h0 hg.1, hM.mul hg.2⟩
  exact Finset.prod_nbij _ hm hi.injOn
    (Finset.surjOn_of_injOn_of_card_le _ hm hi.injOn le_rfl) fun _ _ => rfl

lemma glob (d : MonodromySquareDet) (W : WeierstrassCurve Qb[X]) (hW : W.Δ ≠ 0) (hΔ : (gen Qb W).Δ ≠ 0)
    (α : (Fin 2 → ZMod l) →+ Pt (gen Qb W)) (hα : IsTorsionBasis₂ _ l α) (ε : (ZMod l)ˣ) (π μ x₀ y₀ u : Qb) :
    ∃ N : Qb[X], ∀ (a : Qb) (p : PlaceOverPoint₂ a) (r : Pt (gen Qb W) →+ Pt (spc Qb W a)),
      (∀ P, l • P = 0 → xc (r P) = p.π (xc P) ∧ yc (r P) = p.π (yc P)) →
      N.eval a = ∏ g ∈ MatricesWithDetClass ε, BasisTestFunction π μ x₀ y₀ u (r.comp α) g := by
  have hl : l.Prime := Fact.out
  obtain ⟨-, hint, hinv, -⟩ := MoretBaillyTheory.placeExtension_holds Qb
  let j : Qb → AlgClosureRatFunc Qb := fun c => algebraMap Qb[X] (AlgClosureRatFunc Qb) (C c)
  have hm : ∀ (a : Qb) (p : PlaceOverPoint₂ a) m, xc (α m) ∈ p.O ∧ yc (α m) ∈ p.O := fun a p m => by
    have := MoretBaillyTheory.ti (AlgClosureRatFunc Qb) _ p.O.valuation (gen Qb W) (α m) l hΔ
      ⟨vle p (p.pol _).1, vle p (p.pol _).1, vle p (p.pol _).1, vle p (p.pol _).1, vle p (p.pol _).1⟩
      (MoretBaillyTheory.TwistedCurvePlaneModel.valuation_natCast_eq_one₄ p hl.ne_zero) (tors _ _)
    simpa only [p.O.valuation_le_one_iff] using this
  have key : ∀ (a : Qb) (p : PlaceOverPoint₂ a), ∃ z : p.O, (z : AlgClosureRatFunc Qb) = ∏ g ∈ MatricesWithDetClass ε, BasisTestFunction (j π) (j μ) (j x₀) (j y₀) (j u) α g ∧
      ph p z = ∏ g ∈ MatricesWithDetClass ε, fw π μ x₀ y₀ u (p.π (xc (α (g *ᵥ ![1, 0])))) (p.π (yc (α (g *ᵥ ![1, 0]))))
        (p.π (xc (α (g *ᵥ ![0, 1])))) (p.π (yc (α (g *ᵥ ![0, 1])))) := fun a p => by
    have hc : ∀ c, ph p (pin p (C c)) = c := fun c => by rw [← RingHom.comp_apply, ph_comp_pin_eq_evalRingHom]; simp
    refine ⟨∏ g ∈ MatricesWithDetClass ε, fw (pin p (C π)) (pin p (C μ)) (pin p (C x₀)) (pin p (C y₀)) (pin p (C u))
      ⟨_, (hm a p (g *ᵥ ![1, 0])).1⟩ ⟨_, (hm a p (g *ᵥ ![1, 0])).2⟩ ⟨_, (hm a p (g *ᵥ ![0, 1])).1⟩
      ⟨_, (hm a p (g *ᵥ ![0, 1])).2⟩, ?_, ?_⟩
    · rw [← p.O.subtype_apply, map_prod]
      exact Finset.prod_congr rfl fun g _ => map_fw ..
    · rw [map_prod]
      refine Finset.prod_congr rfl fun g _ => ?_
      rw [map_fw, hc, hc, hc, hc, hc]
      rfl
  obtain ⟨N, hN⟩ := hinv (∏ g ∈ MatricesWithDetClass ε, BasisTestFunction (j π) (j μ) (j x₀) (j y₀) (j u) α g)
    (hint _ fun a p => by
      obtain ⟨z, hz, -⟩ := key a p
      exact hz ▸ z.2) (by
    intro h hh
    obtain ⟨φ, hi, hφ⟩ := exists_injective_addMonoidHom_of_ok EllipticTateModule.pointMap_additivity_holds (ok_gen_of_geo (W := W) hh)
    obtain ⟨M, hM, -⟩ := ((MoretBaillyTheory.torsionBasisReduction_holds.1 _ _ l hl hΔ).2.2 α hα).2.2 φ hi
    have hs : IsSquare M.val.det := d l W α h M.val hl hW hα hh fun m => by
      rw [Matrix.one_mulVec, Matrix.one_mulVec, ← hM, (hφ _).1]
    rw [map_prod, ← prod_matricesWithDetClass_mul_left ε M hs (BasisTestFunction (j π) (j μ) (j x₀) (j y₀) (j u) α)]
    refine Finset.prod_congr rfl fun g _ => ?_
    have hj : ∀ c, h (j c) = j c := fun c => hh _
    have := map_fw (h : AlgClosureRatFunc Qb →+* AlgClosureRatFunc Qb) (j π) (j μ) (j x₀) (j y₀) (j u)
    simp only [RingHom.coe_coe, hj] at this
    simp only [BasisTestFunction, this, ← Matrix.mulVec_mulVec, ← hM, (hφ _).2])
  refine ⟨N, fun a p r hr => ?_⟩
  obtain ⟨z, hz, hz'⟩ := key a p
  rw [← (p.pol N).2, hN, ← hz]
  refine hz'.trans (Finset.prod_congr rfl fun g _ => ?_)
  simp only [BasisTestFunction, AddMonoidHom.comp_apply, hr _ (tors _ _)]

lemma one (n : Nrm) {O : ValuationSubring Qb} {ζ μ x₀ y₀ : Qb} (E : Qb → WeierstrassCurve Qb)
    (h : ∀ s ∈ O, OrdinaryReductionData l O ζ μ x₀ y₀ (E s)) (β : ∀ s, (Fin 2 → ZMod l) →+ Pt (E s)) (hβ : ∀ s ∈ O, IsTorsionBasis₂ _ l (β s))
    (hN : ∀ ε u, ∃ N : Qb[X], ∀ s ∈ O, N.eval s = ∏ g ∈ MatricesWithDetClass ε, BasisTestFunction (ζ - 1) μ x₀ y₀ u (β s) g) :
    ∃ ε : (ZMod l)ˣ, ∀ s ∈ O, ∀ T Q, IsNormalizedCanonicalGenerator l O ζ μ T → IsTorsionPointLifting l O x₀ y₀ Q → ∃ g : Matrix (Fin 2) (Fin 2) (ZMod l),
      β s (g *ᵥ ![1, 0]) = T ∧ β s (g *ᵥ ![0, 1]) = Q ∧ IsSquare (g.det * ε) := by
  choose N hN using hN
  obtain ⟨ε, hε⟩ := pigeon O (fun (ε : (ZMod l)ˣ) s => ∀ u ∈ O, O.valuation ((N ε u).eval s) < 1) fun s hs => by
    obtain ⟨⟨g, hg, hT, hQ⟩, h2, -⟩ := loc n (h s hs) (β s) (hβ s hs)
    refine ⟨Units.mk0 _ hg, fun u hu => ?_⟩
    have hm : g ∈ MatricesWithDetClass (Units.mk0 _ hg) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, IsSquare.mul_self _⟩
    rw [hN _ _ s hs, ← Finset.mul_prod_erase _ _ hm, map_mul, map_prod]
    refine mul_lt_one_of_nonneg_of_lt_one_left zero_le (valuation_fw_lt_one (h s hs) hT hQ hu)
      (Finset.prod_le_one' fun g' hg' => valuation_torsionFunction_le_one n (h s hs) (tors _ _) (tors _ _) (h2 g' ?_) hu)
    exact (Finset.mem_filter.1 (Finset.mem_of_mem_erase hg')).2.1
  refine ⟨ε, fun s hs T Q hT hQ => ?_⟩
  obtain ⟨⟨g, hg⟩, H⟩ := pigeon O (fun (g : MatricesWithDetClass ε) u => O.valuation (BasisTestFunction (ζ - 1) μ x₀ y₀ u (β s) g) < 1) fun u hu => by
    have := small_eval O _ (hε (N ε u) fun s _ hs => hs u hu) s hs
    rw [hN _ _ s hs, map_prod] at this
    by_contra hc
    exact absurd this (not_lt.2 (Finset.one_le_prod' fun g hg => not_lt.1 fun e => hc ⟨⟨g, hg⟩, e⟩))
  obtain ⟨h1, h2⟩ := of_fp (h s hs) (tors (β s) (g *ᵥ ![1, 0])) (tors (β s) (g *ᵥ ![0, 1]))
    (H _ fun u _ hu => by rw [fp_eval]; exact hu)
  obtain ⟨g', e1, e2, e3⟩ := (loc n (h s hs) (β s) (hβ s hs)).2.2 g h1 h2 T Q hT hQ
  exact ⟨g', e1, e2, e3 ▸ (Finset.mem_filter.1 hg).2.2⟩
end S

theorem sgn (n : Nrm) (d : MonodromySquareDet) : Sgn := by
  intro l ζ a₂ a₄ I _ O μ x₀ y₀ h
  by_cases hl : l.Prime
  swap
  · exact ⟨1, fun _ h => absurd h hl⟩
  have : Fact l.Prime := ⟨hl⟩
  by_cases h0 : ∃ s, (cv a₂ (a₄ + l * s)).Δ ≠ 0
  swap
  · exact ⟨1, fun s _ _ h => absurd ⟨s, h⟩ h0⟩
  obtain ⟨s₀, h0⟩ := h0
  let W : WeierstrassCurve Qb[X] := cv (C a₂) (C a₄ + C (l : Qb) * X)
  have e : ∀ s, cv a₂ (a₄ + l * s) = spc Qb W s := fun s => by
    rw [spc, S.map_twoTorsionCurve]
    simp
  have p := fun s => ((MoretBaillyTheory.placeExtension_holds Qb).1 s).some
  have hW : W.Δ ≠ 0 := fun hz => h0 (by rw [e, spc, map_Δ, hz, map_zero])
  have hΔ := (MoretBaillyTheory.torsionBasisReduction_holds.2 Qb Qb W s₀ (p s₀) (e s₀ ▸ h0)).1
  obtain ⟨α, hα⟩ := (MoretBaillyTheory.torsionBasisReduction_holds.1 _ _ l hl hΔ).1
  have : ∀ s, ∃ r : Pt (gen Qb W) →+ Pt (spc Qb W s), (spc Qb W s).Δ ≠ 0 → IsTorsionBasis₂ _ l (r.comp α) ∧
      ∀ P, l • P = 0 → xc (r P) = (p s).π (xc P) ∧ yc (r P) = (p s).π (yc P) := fun s => by
    by_cases hs : (spc Qb W s).Δ ≠ 0
    · obtain ⟨-, r, h1, h2⟩ := MoretBaillyTheory.torsionBasisReduction_holds.2 Qb Qb W s (p s) hs
      exact ⟨r, fun _ => ⟨(h2 l hl).1 α hα, fun P hP =>
        ⟨(h1 l P hl.ne_zero hP).2.2.1, (h1 l P hl.ne_zero hP).2.2.2.1⟩⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose r hr using this
  have hO : ∀ i, ∀ s ∈ O i, OrdinaryReductionData l (O i) ζ (μ i) (x₀ i) (y₀ i) (spc Qb W s) := fun i s hs => by
    rw [← e]
    refine S.Od_congr_of_coeff_valuation_lt_one (h i) (by simp) ?_
    rw [add_sub_cancel_left, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (h i).vl (((O i).valuation_le_one_iff s).2 hs)
  have hD : ∀ i, ∀ s ∈ O i, (spc Qb W s).Δ ≠ 0 := fun i s hs hz => by
    have := (hO i s hs).int.Δ
    simp [hz] at this
  choose ε hε using fun i => S.one n (spc Qb W) (hO i) (fun s => (r s).comp α) (fun s hs => (hr s (hD i s hs)).1)
    fun ε u => (S.glob d W hW hΔ α hα ε (ζ - 1) (μ i) (x₀ i) (y₀ i) u).imp fun N hN s hs =>
      hN s (p s) (r s) (hr s (hD i s hs)).2
  refine ⟨ε, fun s _ hs hΔs => ?_⟩
  rw [e] at hΔs ⊢
  exact ⟨(r s).comp α, (hr s hΔs).1, fun i => hε i s (hs i)⟩
end TotallyRealModularity.P
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve MoretBaillyTheory.WeierstrassNormalFormTorsion MoretBaillyTheory.TorsionBasisGaloisMatrices
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory

theorem curveAOf : TotallyRealModularity.P.CurveAOf := by
  intro glob yq
  refine ⟨4, fun l _ hl4 => ?_⟩
  have hlp : l.Prime := Fact.out
  have hl5 : 5 ≤ l := hl4
  have hl2 : l ≠ 2 := by omega
  have hl3 : l ≠ 3 := by omega
  obtain ⟨N, hN, hNu, hG⟩ := glob l hl5
  refine ⟨N, hN, hNu, fun F r S hTR hUn hrz hdet hAt hS => ?_⟩
  have hdet' : ∀ g ∈ Gal F, (r g).val.det = um l (ez l g) := hdet
  obtain ⟨S', s1, s2, s3, s4, s5⟩ := exists_prime_orbit_representatives hTR.1 S hlp
  obtain ⟨E, β, hE, ha₁, ha₃, hβ, hEl⟩ := hG F r S' hTR hUn s2 s5 (fun P hP => by
    rcases s1 P hP with h | ⟨hm, hlP⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hS P h
      exact ⟨h1, .inr ⟨h2, h3, h4, h5⟩⟩
    · obtain ⟨h1, h2⟩ := hAt P hm hlP
      exact ⟨hm, .inl ⟨hlP, h1, h2⟩⟩)
  obtain ⟨hadd, -, -, htf, htl⟩ := EllipticTateModule.L.existenceProperty F E hE
  obtain ⟨⟨e, ρ, hT⟩, hT2⟩ := htl l
  obtain ⟨hρhom, -, -, -⟩ := hT2 e ρ hT
  obtain ⟨R, hRh, hRd, hRE⟩ := basis_rep MoretBaillyTheory.torsionBasisReduction_holds hE hadd hT hρhom hβ
  have hRd' : ∀ g ∈ Gal F, (R g).val.det = um l (ez l g) := fun g hg => by
    rw [hRd, det_reduction_eq_toZMod_det, EllipticTateModule.L.tateDeterminantCyclotomic_holds l F E e ρ hE hT g hg]; rfl
  obtain ⟨⟨e', ρ', hT'⟩, hT'2⟩ := htl 3
  obtain ⟨hρ'hom, -, hρ'tf, -⟩ := hT'2 e' ρ' hT'
  obtain ⟨β', hβ', hβ'E⟩ := tate_basis hT' hadd
  have hmdz : IsOpenKernelHom (Gal F) (md ρ') := ⟨fun a ha b hb => by simp [md, hρ'hom a ha b hb], tf F E 3,
    (htf 3 (by norm_num)).1, fun g hg => md_eq_one_of_dvd_sub_one₂ ρ' g ((hρ'tf 1 g hg.1).1 (by rw [pow_one]; exact hg.2))⟩
  obtain ⟨F', A', hGal, hTR', hOv, hloc', hα, -⟩ := yq l 3 F E r (md ρ') β β' S' (fun _ => E)
    hlp Nat.prime_three hl2 (by norm_num) hl3 hTR hE ha₁ ha₃ hrz hmdz hβ hβ'
    (fun g hg M hM => by rw [eqv_unique hβ.1 hM (hRE g hg), hRd' g hg, hdet' g hg])
    (fun g hg M hM => by rw [eqv_unique hβ'.1 hM (hβ'E g hg)])
    (fun c hc hcc => ⟨conj_equiv_at_complexConjugation hl2 hRh hrz.1 hRd' hdet' hc hcc (hRE c hc),
      ⟨1, Matrix.det_one, fun σ hσ => by
        rw [Set.mem_singleton_iff] at hσ; subst hσ; exact hβ'E _ hc⟩⟩)
    s2
    (fun P hP => by
      obtain ⟨hgood, hseq⟩ := hEl P hP
      have hm : P.IsMaximal := by
        rcases s1 P hP with h | h
        · exact (hS P h).1
        · exact h.1
      have hH : AutomorphyLiftingStatement.loc F P ≤ Gal F := inf_le_right
      exact ⟨hm, hE, ha₁, ha₃, hgood, .inl ⟨rfl, hseq, 1, Matrix.det_one, fun σ hσ => hβ'E σ (hH hσ)⟩⟩)
  refine ⟨F', A', hGal, hTR', hOv, torIso_of MoretBaillyTheory.torsionBasisReduction_holds hOv (EllipticTateModule.L.existenceProperty F' A' hOv).1 hα, fun P hP g hg => ?_,
    fun P hP hlP => ?_⟩
  · obtain ⟨g₀, hg₀, P', hP', rfl⟩ := s3 P hP
    rw [smul_smul]
    exact hloc' P' hP' (g * g₀) ((Gal F).mul_mem hg hg₀)
  · obtain ⟨g₀, hg₀, P', hP', rfl⟩ := s4 P hP hlP
    exact hloc' P' hP' g₀ hg₀

end MoretBaillyTheory

end
end
section
namespace TotallyRealModularity
theorem P.glob : P.Glob :=
  have f := P.fac P.divisionPolynomialRootTorsion_proof
  have e := P.exp' f
  have n := P.nrm P.divisionPolynomialRootTorsion_proof
  P.globOf n (P.dat (P.der f e P.two) P.unr) P.unr (P.krasner_step P.divisionPolynomialRootTorsion_proof e n) (P.sgn n (P.monodromySquareDet_of_square P.sq)) (MoretBaillyTheory.redI P.unr)
theorem curveA : CurveA := MoretBaillyTheory.curveAOf P.glob MoretBaillyTheory.yq
end TotallyRealModularity
end
section
namespace TotallyRealModularity
theorem shapeO : ShapeO := P.shapeO P.unr
end TotallyRealModularity
end
