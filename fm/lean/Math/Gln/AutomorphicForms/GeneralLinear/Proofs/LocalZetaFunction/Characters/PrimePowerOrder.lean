import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.NormCharacterAtPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.LocalIdentification
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.EulerProductConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.BasePointTorusElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerOrderCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.NormCharacterAtPlace GeneralLinearForms.Proofs₂.LocalGaussSumMatrix

variable {k : Type} [Field k] [NumberField k]

theorem localCharacter_character_pow (χ : (Ad k)ˣ →* ℂ) (a : ℕ) (l : Pl k) (x : (l.adicCompletion k)ˣ) : cu (χ ^ a) l x = cu χ l x ^ a := rfl

theorem isChar_pow₂ {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) (a : ℕ) : IsChar (χ ^ a) :=
  ⟨h.cont.pow a, fun z => by rw [MonoidHom.pow_apply, norm_pow, h.abs, one_pow], fun x => by rw [MonoidHom.pow_apply, h.triv, one_pow]⟩

theorem ChAt_pow₂ {χ : (Ad k)ˣ →* ℂ} {v : Pl k} {e : ℂ} (h : IsUnramifiedWithValueAt χ v e) (a : ℕ) : IsUnramifiedWithValueAt (χ ^ a) v (e ^ a) := fun t j ht => by
  rw [MonoidHom.pow_apply, h t j ht, ← zpow_natCast (e ^ j), ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast]

theorem cu_eq_one_of_ChAt_one {χ : (Ad k)ˣ →* ℂ} {v : Pl k} (h : IsUnramifiedWithValueAt χ v 1) (t : (v.adicCompletion k)ˣ) : cu χ v t = 1 := by
  have h0 : Valued.v t.val ≠ 0 := (Valuation.ne_zero_iff _).mpr t.ne_zero
  show χ (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)) = 1
  simpa using h t (-(WithZero.log (Valued.v t.val))) (by rw [neg_neg, WithZero.exp_log h0])

def cuH (χ : (Ad k)ˣ →* ℂ) (l : Pl k) : (l.adicCompletion k)ˣ →* ℂ where
  toFun := cu χ l
  map_one' := localCharacter_map_one χ l
  map_mul' := localCharacter_map_mul χ l

theorem exists_ChAt_of_unramified (Bs : AdeleComponentProperties k) (hq : ∀ v : Pl k, 2 ≤ q v) (χ : (Ad k)ˣ →* ℂ) (l : Pl k) (h : ∀ x : (l.adicCompletion k)ˣ, ‖x.val‖ = 1 → cu χ l x = 1) : ∃ e, IsUnramifiedWithValueAt χ l e := by
  obtain ⟨ϖ, hϖ⟩ := GodementJacquetConvergence.unif_ex l
  refine ⟨cu χ l ϖ, fun t j ht => ?_⟩
  have hq0 : q l ≠ 0 := by have := hq l; positivity
  have n1 : ‖t.val‖ = q l ^ (-j) := ((Bs.nrm l t.val).2.1 j).1 ht
  have n2 : ‖ϖ.val‖ = q l ^ (-(1 : ℤ)) := ((Bs.nrm l ϖ.val).2.1 1).1 hϖ
  have n3 : ‖(t * ϖ ^ (-j)).val‖ = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, n1, n2, ← _root_.zpow_mul, ← zpow_add₀ hq0]; simp
  have e1 : t = (t * ϖ ^ (-j)) * ϖ ^ j := by rw [mul_assoc, ← _root_.zpow_add]; simp
  show cu χ l t = _
  rw [e1, localCharacter_map_mul, h _ n3, one_mul]
  exact map_zpow (cuH χ l) ϖ j

theorem tr0 (C : AdelicGLComponentProperties k 1) (χ : (Ad k)ˣ →* ℂ) (hinf : ∀ z : (Ad k)ˣ, (∀ u, pv u z.val = 1) → χ z = 1) :
    ∀ S' : Finset (Pl k), (∀ u ∈ S', ∀ t, cu χ u t = 1) → IsTrivialAtInfinityAndOn₂ S' χ := by
  intro S'
  induction S' using Finset.induction_on with
  | empty => exact fun _ z hz => hinf z fun u => hz u (Finset.notMem_empty u)
  | @insert u S'' hu ih =>
    intro hS z hz
    obtain ⟨t, ht⟩ : ∃ t : (u.adicCompletion k)ˣ, t = Units.map (pv u).toMonoidHom z := ⟨_, rfl⟩
    have htv : t.val = pv u z.val := by rw [ht]; rfl
    have e1 : z = (z * (localIdele₂ u t)⁻¹) * localIdele₂ u t := by rw [inv_mul_cancel_right]
    have e2 : χ (localIdele₂ u t) = 1 := hS u (Finset.mem_insert_self _ _) t
    rw [e1, map_mul, e2, mul_one]
    refine ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) _ fun w hw => ?_
    rw [Units.val_mul, map_mul, WhittakerBasePoint.localComponent_unit_inv]
    by_cases h : w = u
    · subst h; rw [component_localIdele_self₂ C, htv, mul_inv_cancel₀ (WhittakerBasePoint.localComponent_unit_ne_zero w z)]
    · rw [pv_idl_eq_one_of_ne C u t w h, inv_one, mul_one]
      exact hz w (by simp [h, hw])

theorem ord_lem (N₀ r i : ℕ) (hp : N₀.Prime) (y : ℂ) (h1 : y ^ (N₀ ^ r) = 1) (hy : y ≠ 1) (hi : 0 < i) (hlt : i < N₀) : y ^ i ≠ 1 := by
  intro h2
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one h1)
  have h3 := orderOf_dvd_of_pow_eq_one h2
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [pow_zero] at hj; exact hy (orderOf_eq_one_iff.1 hj)
  · have : N₀ ∣ i := (dvd_pow_self N₀ hj0.ne').trans (hj ▸ h3)
    exact absurd (Nat.le_of_dvd hi this) (by omega)

end GeneralLinearForms.Proofs₂.PrimePowerOrderCharacters
