import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.UnipotentColumns
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.OneStep
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.AveragingLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingShear
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_uni uni_add uni_val)
open GeneralLinearForms.Proofs₂.FourierCoefficientOneStep (cont_col continuous_lastEntry)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of avg_smul)

variable {k : Type} [Field k] [NumberField k] {n l : ℕ}

theorem cont_uni : Continuous (uni : (Blk n l → Ad k) → G k n) := by
  rw [Units.continuous_iff]
  have : Continuous fun X : Blk n l → Ad k => (blk X : Matrix (Fin n) (Fin n) (Ad k)) := by
    refine continuous_matrix fun a b => ?_
    simp only [blk, of_apply]
    by_cases h : a.val < l ∧ l ≤ b.val
    · simp only [dif_pos h]; exact continuous_apply _
    · simp only [dif_neg h]; exact continuous_const
  exact ⟨continuous_const.add this, continuous_const.sub this⟩
def su (X : Blk n l → Ad k) : Ad k := sup 0 (uni X : G k n)
theorem continuous_superdiagonalEntry : Continuous (su : (Blk n l → Ad k) → Ad k) := by
  unfold su SymmetricFunctions.sup
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  by_cases h : 0 ≤ a.val ∧ a.val + 1 = b.val
  · simp only [if_pos h]; exact (Units.continuous_val.comp cont_uni).matrix_elem a b
  · simp only [if_neg h]; exact continuous_const
theorem superdiagonalEntry_add (hm : St_mat) (X Y : Blk n l → Ad k) : su (X + Y) = su X + su Y := by
  unfold su; rw [uni_add, (hm _ n).sup 0 _ _ (uni_uni _) (uni_uni _)]
theorem blockUnipotent_rational (η : Blk n l → k) : (uni (ra η) : G k n) = rat (uni η) := by
  apply Units.ext; ext a b
  simp only [rat, uni_val, GeneralLinearGroup.map_apply, Matrix.add_apply, Matrix.one_apply, blk, of_apply, ra]
  split_ifs <;> simp
theorem su_ra_eq_algebraMap_sup_uni (hm : St_mat) (η : Blk n l → k) : su (ra η) = algebraMap k (Ad k) (sup 0 (uni η : GL (Fin n) k)) := by
  unfold su; rw [blockUnipotent_rational]; exact ((((hm k n).map (Ad k) (algebraMap k (Ad k))).2.2.2 (uni η)).2.1 0)
theorem per_G (hψ : AdditiveCharacterProperties₂ k) (hm : St_mat) (c : k) {F : G k n → ℂ} (hF : IsInvariantRationalUnipotentFromRow 0 F) (g : G k n) :
    Per fun X : Blk n l → Ad k => F (uni X * g) * conj (psi (algebraMap k _ c * su X)) := by
  intro η X
  simp only
  rw [uni_add, blockUnipotent_rational, mul_assoc, hF _ _ (fun a b _ hab => uni_uni η a b hab), superdiagonalEntry_add hm, su_ra_eq_algebraMap_sup_uni hm, mul_add, hψ.add, hψ.psi_algebraMap_mul_algebraMap, one_mul]
theorem cont_G (hψ : AdditiveCharacterProperties₂ k) (c : k) {F : G k n → ℂ} (hF : Continuous F) (A g : G k n) :
    Continuous fun X : Blk n l → Ad k => F (A * (uni X * g)) * conj (psi (algebraMap k _ c * su X)) :=
  (hF.comp (continuous_const.mul (cont_uni.mul continuous_const))).mul (continuous_conj.comp (hψ.cont.comp (continuous_const.mul continuous_superdiagonalEntry)))

section
variable {J : Type} [Fintype J] (P : J → Prop)
def el (Y : {q : J // ¬ P q} → Ad k) (Z : {q : J // P q} → Ad k) : J → Ad k := fun q => if h : P q then Z ⟨q, h⟩ else Y ⟨q, h⟩
def eqv : J ≃ {q : J // ¬ P q} ⊕ {q : J // P q} := (Equiv.sumCompl P).symm.trans (Equiv.sumComm _ _)
theorem elim_eq (Y : {q : J // ¬ P q} → Ad k) (Z : {q : J // P q} → Ad k) : Sum.elim Y Z ∘ eqv P = el P Y Z := by
  funext q
  by_cases h : P q
  · simp [eqv, el, h, Equiv.sumCompl_symm_apply_of_pos]
  · simp [eqv, el, h, Equiv.sumCompl_symm_apply_of_neg]
theorem continuous_coordinate_extension (Y : {q : J // ¬ P q} → Ad k) : Continuous (el P Y) := by
  refine continuous_pi fun q => ?_
  unfold el
  by_cases h : P q
  · simp only [dif_pos h]; exact continuous_apply _
  · simp only [dif_neg h]; exact continuous_const
variable [AdeleTopologyProperties k]
theorem shear (ha : St_avg) (Gf Φ : (J → Ad k) → ℂ) (E : (J → Ad k) → J → Ad k) (cG : Continuous Gf) (pG : Per Gf) (cΦ : Continuous Φ) (hE : ∀ X, Gf X = Φ (X + E X))
    (h0 : ∀ X q, ¬ P q → E X q = 0) (h1 : ∀ X X', (∀ q, ¬ P q → X q = X' q) → E X = E X') : avg Gf = avg Φ := by
  rw [(ha k J).sum _ _ (eqv P) Gf cG, (ha k J).sum _ _ (eqv P) Φ cΦ]
  congr 1; funext Y
  simp only [elim_eq]
  set ε : {q : J // P q} → Ad k := fun q => E (el P Y 0) q.1 with hε
  have e : ∀ Z, Φ (el P Y Z) = Gf (el P Y (Z + -ε)) := by
    intro Z
    rw [hE]; congr 1; funext q
    have e2 : E (el P Y (Z + -ε)) = E (el P Y 0) := h1 _ _ fun q hq => by simp [el, hq]
    rw [Pi.add_apply, e2]
    by_cases h : P q
    · simp [el, h, hε]
    · simp [el, h, h0 _ q h]
  simp only [e]
  refine ((ha k _).shift (fun Z => Gf (el P Y Z)) (-ε) (cG.comp (continuous_coordinate_extension P Y)) ?_).symm
  intro ζ Z
  have : el P Y (ra ζ + Z) = ra (fun q => if h : P q then ζ ⟨q, h⟩ else 0) + el P Y Z := by
    funext q
    by_cases h : P q <;> simp [el, h, ra]
  simp only [this, pG _ _]
end

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → UnipotentColumnIdentities → RadicalCoefficientCommutesSteps := by
  intro _ _ hp ha hm hu k _ _ _ i l c F p cF iF hl hpn
  have hψ := ps_of hp k
  funext h
  have U := fun X x => hu (Ad k) i l p hpn.le X x hl
  have key : ∀ x : Fin p → Ad k, avg (fun X : Blk (i + l) l → Ad k => F (uni X * (RankinSelbergDefinitions.col p x * h)) * conj (psi (algebraMap k _ c * su X))) =
      avg fun X : Blk (i + l) l → Ad k => F (RankinSelbergDefinitions.col p x * (uni X * h)) * conj (psi (algebraMap k _ c * su X)) := by
    intro x
    refine shear (fun q : Blk (i + l) l => q.1.2.val = p) ha _ _ (fun X => eU p (sh hpn.le X x)) ?_ (per_G hψ hm c iF _) (cont_G hψ c cF _ _) ?_ ?_ ?_
    · simpa using cont_G hψ c cF 1 (RankinSelbergDefinitions.col p x * h)
    · intro X
      simp only [su]
      rw [(U X x).2.2.1, ← mul_assoc, (U X x).1, mul_assoc]
    · intro X q hq
      simp [eU, hq]
    · intro X X' hX
      funext q
      unfold eU
      split_ifs with hq
      · unfold sh
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        simp only [blk, of_apply]
        split_ifs with h2
        · exact hX _ (by have := s.2; simp; omega)
        · rfl
      · rfl
  show step c p (PiU c F) h = PiU c (step c p F) h
  unfold step PiU
  have e1 : (fun x : Fin p → Ad k => avg (fun X : Blk (i + l) l → Ad k => F (uni X * (RankinSelbergDefinitions.col p x * h)) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))) * conj (psi (algebraMap k _ c * lastEntry x))) =
      fun x => avg fun X : Blk (i + l) l → Ad k => conj (psi (algebraMap k _ c * lastEntry x)) * (F (RankinSelbergDefinitions.col p x * (uni X * h)) * conj (psi (algebraMap k _ c * su X))) := by
    funext x
    rw [avg_smul, mul_comm]; congr 1; exact key x
  have e2 : (fun X : Blk (i + l) l → Ad k => avg (fun x : Fin p → Ad k => F (RankinSelbergDefinitions.col p x * (uni X * h)) * conj (psi (algebraMap k _ c * lastEntry x))) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))) =
      fun X => avg fun x : Fin p → Ad k => conj (psi (algebraMap k _ c * lastEntry x)) * (F (RankinSelbergDefinitions.col p x * (uni X * h)) * conj (psi (algebraMap k _ c * su X))) := by
    funext X
    rw [mul_comm, ← avg_smul]; congr 1; funext x; simp only [su]; ring
  rw [e1, e2]
  refine (ha k (Fin p)).swap _ (fun x X => conj (psi (algebraMap k _ c * lastEntry x)) * (F (RankinSelbergDefinitions.col p x * (uni X * h)) * conj (psi (algebraMap k _ c * su X)))) ?_
  refine (continuous_conj.comp (hψ.cont.comp (continuous_const.mul ((continuous_lastEntry p).comp continuous_fst)))).mul (((cF.comp ?_)).mul
    (continuous_conj.comp (hψ.cont.comp (continuous_const.mul (continuous_superdiagonalEntry.comp continuous_snd)))))
  exact ((cont_col p).comp continuous_fst).mul ((cont_uni.comp continuous_snd).mul continuous_const)

end GeneralLinearForms.Proofs₂.UnfoldingShear
