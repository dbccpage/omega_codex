import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.ReadingConjugation
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.Equivariance

open scoped Topology

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] {p l : ℕ} [hp : Fact p.Prime] {D : Datum K}
variable {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K} {t : D.Om} {m : ℕ}
  {e1 : D.Om → RatFuncZModClosure p} {MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)} {b' r k : ℕ} {ζ : RatFuncZModClosure p}
  {be : RatFuncZModGaloisGroup p → ZMod r} {w w' : RatFuncZModClosure p}

theorem exists_second_kummer_cocycle [CharP D.Om p] (S : KummerCharSetting p l D io ch t m e1 MD b' r k ζ be w w')
    (hKo : EmbeddingWithCharacters p l D io ch) (htm : t ∈ D.Omm m) (hO : OmAx l D)
    (hBasic : CoBasic p l D io ch t m e1 MD)
    (hdeg' : ∀ g : (D.Km m).fixingSubgroup, CDegIs p (g : GK K) (MD.deg' g))
    (hdeg : ∀ x, CDegIs p x (MD.deg x)) (N : Subgroup (RatFuncZModGaloisGroup p)) [N.Normal] [Finite (RatFuncZModGaloisGroup p ⧸ N)]
    (hUN : LevelConstantsFixingSubgroup p l D e1 m b' ≤ N) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (rep : ∀ g : RatFuncZModGaloisGroup p, ∃ P Q : Polynomial D.Om,
      (∀ n, P.coeff n ∈ LevelConstants p l D m b' ∧ Q.coeff n ∈ LevelConstants p l D m b') ∧ P.eval t ≠ 0 ∧
      Q.eval t ≠ 0 ∧ (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) = g⁻¹ (w ^ r))
    (cj : (D.Km m).fixingSubgroup → RatFuncZModGaloisGroup p) (hcj : ∀ s, MD.deg (cj s) = MD.deg' s) :
    ∃ ka₂ : (D.Km m).fixingSubgroup → ZModValuedFunctions (RatFuncZModGaloisGroup p ⧸ N) r,
      (∀ (y : (D.Km m).fixingSubgroup) x, ((y : GK K), x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b' →
        ka₂ y = conjCharFunction N r be x) ∧
      (∀ y z : (D.Km m).fixingSubgroup, (y : GK K) ∈ GLa l D m b' → (z : GK K) ∈ GLa l D m b' →
        ka₂ (y * z) = ka₂ y + ka₂ z) ∧
      (∀ s y : (D.Km m).fixingSubgroup, (y : GK K) ∈ GLa l D m b' →
        ka₂ (s * y * s⁻¹) = (cj s : RatFuncZModGaloisGroup p ⧸ N) • ka₂ y) ∧
      (∃ U ∈ 𝓝 (1 : (D.Km m).fixingSubgroup), ∀ y ∈ U, (y : GK K) ∈ GLa l D m b' → ka₂ y = 0) := by
  classical
  choose RP RQ hRPQ hRPt hRQt hRrat using rep
  have onto := (hBasic m b' le_rfl).2.1
  let ka₂ : (D.Km m).fixingSubgroup → ZModValuedFunctions (RatFuncZModGaloisGroup p ⧸ N) r := fun y =>
    if h : (y : GK K) ∈ GLa l D m b' then conjCharFunction N r be (Classical.choose (onto _ h)) else 0
  have hxN : ∀ (y : GK K) x, (y, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b' → x ∈ N := fun y x h =>
    hUN (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m b' y x h).2
  have h1 : ∀ (y : (D.Km m).fixingSubgroup) x, ((y : GK K), x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b' →
      ka₂ y = conjCharFunction N r be x := by
    intro y x hyx
    have hy := (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m b' _ x hyx).1
    simp only [ka₂, dif_pos hy]
    apply ZModValuedFunctions.ext'
    intro ga
    rw [conjCharFunction_ev, conjCharFunction_ev]
    exact character_conj_eq_of_partners S ga.out (RP _) (RQ _) (hRPQ _) (hRPt _) (hRQt _) (hRrat _) _ _ _
      (Classical.choose_spec (onto _ hy)) hyx
  refine ⟨ka₂, h1, ?_, ?_, ?_⟩
  · intro y z hy hz
    have hyz : ((y * z : (D.Km m).fixingSubgroup) : GK K) ∈ GLa l D m b' := by
      rw [Subgroup.coe_mul]; exact (GLa l D m b').mul_mem hy hz
    obtain ⟨x₁, sy⟩ := onto _ hy
    obtain ⟨x₂, sz⟩ := onto _ hz
    obtain ⟨x₃, syz⟩ := onto _ hyz
    rw [h1 _ _ sy, h1 _ _ sz, h1 _ _ syz]
    apply ZModValuedFunctions.ext'
    intro ga
    rw [ZModValuedFunctions.add_ev, conjCharFunction_ev, conjCharFunction_ev, conjCharFunction_ev]
    rw [Subgroup.coe_mul] at syz
    exact character_conj_add_of_partners_mul S hKo htm ga.out (RP _) (RQ _) (hRPQ _) (hRPt _) (hRQt _) (hRrat _) _ _ _ _ _
      sy sz syz
  · intro s y hy
    have hsy : ((s * y * s⁻¹ : (D.Km m).fixingSubgroup) : GK K) ∈ GLa l D m b' := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact conj_mem_levelGroup hO _ hy
    obtain ⟨x₁, sy⟩ := onto _ hy
    obtain ⟨x₂, ssy⟩ := onto _ hsy
    rw [h1 _ _ sy, h1 _ _ ssy]
    apply ZModValuedFunctions.ext'
    intro ga
    rw [ZModValuedFunctions.smul_ev, conjCharFunction_ev]
    have hgm : ga * (cj s : RatFuncZModGaloisGroup p ⧸ N) = ((ga.out * cj s : RatFuncZModGaloisGroup p) : RatFuncZModGaloisGroup p ⧸ N) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rw [hgm, conjCharFunction_ev_rep N r be hbe _ (hxN _ _ sy)]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at ssy
    have := character_conj_partner_conj S hKo htm hO s s.2 (MD.deg' s) (hdeg' s) (cj s)
      (by rw [← hcj]; exact hdeg _) (ga.out * cj s) (RP _) (RQ _) (hRPQ _) (hRPt _) (hRQt _)
      (hRrat _) _ _ _ sy ssy
    rw [mul_inv_cancel_right] at this
    exact this
  · have hch : ∀ ga : RatFuncZModGaloisGroup p ⧸ N, ∃ M, OpenNormalIn (GLa l D m b') M ∧ ∀ g ∈ M,
        ch m b' ((RP ga.out).eval t / (RQ ga.out).eval t) g = 1 := by
      intro ga
      have hLf : (RP ga.out).eval t / (RQ ga.out).eval t ∈ LevelCompositumField l D m b' :=
        (LevelCompositumField l D m b').div_mem
          (eval_mem_subfield_of_coeff_mem₃ D (LevelCompositumField l D m b') _ (fun n => (hRPQ _ n).1.1) t (le_sup_left (a := D.Omm m) htm))
          (eval_mem_subfield_of_coeff_mem₃ D (LevelCompositumField l D m b') _ (fun n => (hRPQ _ n).2.1) t (le_sup_left (a := D.Omm m) htm))
      exact (hKo.2.1 m b' S.hb' _ hLf (div_ne_zero (hRPt _) (hRQt _))).2.1
    choose M hM hM1 using hch
    refine ⟨⋂ ga, (Subtype.val ⁻¹' (M ga : Set (GK K))), ?_, ?_⟩
    · rw [Filter.iInter_mem]
      intro ga
      exact continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((hM ga).2.1.mem_nhds (M ga).one_mem)
    · intro y hyU hy
      obtain ⟨x₁, sy⟩ := onto _ hy
      rw [h1 _ _ sy]
      apply ZModValuedFunctions.ext'
      intro ga
      rw [conjCharFunction_ev, ZModValuedFunctions.zero_ev]
      exact character_conj_eq_zero_of_eq_one S ga.out (RP _) (RQ _) (hRPQ _) (hRPt _) (hRQt _) (hRrat _) _ _ sy
        (hM1 ga _ (Set.mem_iInter.1 hyU ga))

end G
end PadicSections
