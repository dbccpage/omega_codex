import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open AutomorphicRepComparison (Fin' InIndI)
namespace WInd
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
def wtL (m : Fin r → ℕ) (y : ∀ i, G K (m i)) : ℝ := ∏ i, abI (adelicDet (y i)) ^ rho m i
theorem leviWeight_mulSingle_mul (i : Fin r) (h : G K (m i)) (y : ∀ i, G K (m i)) :
    wtL m (Pi.mulSingle i h * y) = abI (adelicDet h) ^ rho m i * wtL m y := by
  have key : ∀ j, abI (adelicDet ((Pi.mulSingle i h * y : ∀ i, G K (m i)) j)) ^ rho m j =
      (if j = i then abI (adelicDet h) ^ rho m i else 1) * abI (adelicDet (y j)) ^ rho m j := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, Pi.mul_apply, Pi.mulSingle_eq_same, adelicDet_mul, ideleNorm_mul₃,
        Real.mul_rpow (ideleNorm_pos₂ _).le (ideleNorm_pos₂ _).le]
    · rw [if_neg hj, Pi.mul_apply, Pi.mulSingle_eq_of_ne hj, one_mul, one_mul]
  unfold wtL
  rw [Finset.prod_congr rfl fun j _ => key j, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
theorem exp_cancel (i : Fin r) (h : G K (m i)) (w : ℝ) :
    exp (-((1 + (0 : ℂ)) * rho m i * LogAbsDet h)) * ((abI (adelicDet h) ^ rho m i * w : ℝ) : ℂ) = w := by
  have hp := ideleNorm_pos₂ (adelicDet h)
  have e : abI (adelicDet h) ^ rho m i = Real.exp (LogAbsDet h * rho m i) := by
    rw [Real.rpow_def_of_pos hp]; rfl
  rw [e, Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  have z : -((1 + (0 : ℂ)) * rho m i * LogAbsDet h) + ((LogAbsDet h * rho m i : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [z, Complex.exp_zero, one_mul]
theorem slice_prods (V : ∀ i, Submodule ℂ (G K (m i) → ℂ)) (S : ∀ i, Set (G K (m i) → ℂ))
    (hS : ∀ i, ∀ φ ∈ S i, ∀ g, rt g φ ∈ V i) (i : Fin r) (y : ∀ i, G K (m i))
    (Φ : (∀ i, G K (m i)) → ℂ) (hΦ : Φ ∈ prods S) :
    (fun h : G K (m i) => Φ (Pi.mulSingle i h * y)) ∈ V i := by
  unfold prods at hΦ
  induction hΦ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    have e : (fun h : G K (m i) => ∏ j, φ j ((Pi.mulSingle i h * y : ∀ i, G K (m i)) j)) =
        (∏ j ∈ Finset.univ.erase i, φ j (y j)) • rt (y i) (φ i) := by
      funext h
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have a : ∏ j ∈ Finset.univ.erase i, φ j ((Pi.mulSingle i h * y : ∀ i, G K (m i)) j) =
          ∏ j ∈ Finset.univ.erase i, φ j (y j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), one_mul]
      rw [a, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [e]
    exact (V i).smul_mem _ (hS i _ (hφ i) _)
  | zero => exact (V i).zero_mem
  | add a b _ _ ha hb => exact (V i).add_mem ha hb
  | smul c a _ ha => exact (V i).smul_mem c ha
end WInd
open WInd in
theorem induced_module_continuous_sections : InducedSectionsContinuousOfInputs := by
  intro hB hL hBig hS K _ _ r m π hm f hf
  obtain ⟨hlev, -, -, -, hmul, -, -, -, hiw, -⟩ := hL hB K r m hm
  have hrt : ∀ i, ∀ φ ∈ (π i).fin, ∀ g, rt g φ ∈ (π i).1 := fun i φ hφ g =>
    (((hBig hB K (m i) (hm i) (π i)).2.1 φ hφ.1).2.2 g)
  refine ⟨((hS K _).2.1 f hf.1.sm hf.1.lev).1, ?_, ?_⟩
  · intro u hu g
    obtain ⟨p, y, k, hk, hp, rfl⟩ := hiw g
    obtain ⟨Φ, -, hΦ⟩ := hf.2 k hk
    have h1 := hmul u p 1 y hu hp
    rw [one_mul] at h1
    rw [← mul_assoc, hΦ _ _ h1, hΦ _ _ hp]
  · intro i g
    obtain ⟨p, y, k, hk, hp, rfl⟩ := hiw g
    obtain ⟨Φ, hΦm, hΦ⟩ := hf.2 k hk
    have e : (fun h : G K (m i) => exp (-((1 + (0 : ℂ)) * rho m i * LogAbsDet h)) *
          f (adelicBlockDiagonal (Pi.mulSingle i h) * (p * k))) =
        ((wtL m y : ℝ) : ℂ) • fun h : G K (m i) => Φ (Pi.mulSingle i h * y) := by
      funext h
      have h1 := hmul _ p _ y (hlev (Pi.mulSingle i h)) hp
      have h2 : f (adelicBlockDiagonal (Pi.mulSingle i h) * (p * k)) =
          ((abI (adelicDet h) ^ rho m i * wtL m y : ℝ) : ℂ) * Φ (Pi.mulSingle i h * y) := by
        rw [← mul_assoc, hΦ _ _ h1, ← leviWeight_mulSingle_mul]
        rfl
      rw [h2, ← mul_assoc, exp_cancel]
      rfl
    exact e ▸ (π i).1.smul_mem _ (slice_prods (fun i => (π i).1) (fun i => (π i).fin) hrt i y Φ hΦm)
end IsobaricSumTheory
end
