import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeRelation.CommutingOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralHeckeOperators

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CentralPolynomialRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k]

theorem fin_orb (hcos : St_cos) (v : Pl k) (n i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ n) :
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, -, hb⟩ := hcos k v n i ϖ hϖ hi
  have hf : {x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) | x.1.card = i ∧ x.2 ∈ U x.1}.Finite := by
    apply Set.Finite.subset ((Set.finite_univ (α := Finset (Fin n))).prod
      ((Finset.univ.biUnion U).finite_toSet))
    rintro ⟨I, u⟩ ⟨-, h⟩
    exact ⟨Set.mem_univ _, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, h⟩)⟩
  have := hf.image (fun x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) =>
      ((x.2 * dg fun j => if j ∈ x.1 then ϖ else 1 : GL (Fin n) _) : _ ⧸ KO v n))
  rwa [hb.image_eq] at this

variable (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (i l : ℕ)

def oS (n p : ℕ) : Finset (GL (Fin n) (u.adicCompletion k) ⧸ KO u n) :=
  if h : (MulAction.orbit (KO u n) ((blockScalarDiagonal p ϖ : GL (Fin n) _) : _ ⧸ KO u n)).Finite then h.toFinset else ∅

theorem sum_oS_eq_finsum_orbit (hcos : St_cos) (hϖ : Unif u ϖ) {n p : ℕ} (hp : p ≤ n) (f : GL (Fin n) (u.adicCompletion k) ⧸ KO u n → ℂ) :
    ∑ h ∈ oS u ϖ n p, f h = ∑ᶠ h ∈ MulAction.orbit (KO u n) ((blockScalarDiagonal p ϖ : GL (Fin n) _) : _ ⧸ KO u n), f h := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (fin_orb hcos u n p ϖ hϖ hp), oS, dif_pos (fin_orb hcos u n p ϖ hϖ hp)]

variable {i l}
def sh (x : G k i) (y : G k l) : Module.End ℂ (G k i × G k l → ℂ) := LinearMap.funLeft ℂ ℂ fun z => (z.1 * x, z.2 * y)
theorem sh_apply (x : G k i) (y : G k l) F z : sh x y F z = F (z.1 * x, z.2 * y) := rfl
variable (i l)
def TA (p : ℕ) : Module.End ℂ (G k i × G k l → ℂ) := ∑ h ∈ oS u ϖ i p, sh (finitePlaceEmbedding u h.out) 1
def RightHeckeOperator (p : ℕ) : Module.End ℂ (G k i × G k l → ℂ) := ∑ h ∈ oS u ϖ l p, sh 1 (finitePlaceEmbedding u h.out)
theorem TA_eq_sum_cosets (p : ℕ) F z : TA u ϖ i l p F z = ∑ h ∈ oS u ϖ i p, F (z.1 * finitePlaceEmbedding u h.out, z.2) := by
  simp [TA, LinearMap.sum_apply, Finset.sum_apply, sh_apply]
theorem TB_eq_sum_cosets (p : ℕ) F z : RightHeckeOperator u ϖ i l p F z = ∑ h ∈ oS u ϖ l p, F (z.1, z.2 * finitePlaceEmbedding u h.out) := by
  simp [RightHeckeOperator, LinearMap.sum_apply, Finset.sum_apply, sh_apply]
theorem TA_eq_hecke (hcos : St_cos) (hϖ : Unif u ϖ) {p : ℕ} (hp : p ≤ i) F z :
    TA u ϖ i l p F z = hecke u (blockScalarDiagonal p ϖ) (fun a => F (a, z.2)) z.1 := by
  rw [TA_eq_sum_cosets, sum_oS_eq_finsum_orbit u ϖ hcos hϖ hp]; rfl
theorem TB_eq_hecke (hcos : St_cos) (hϖ : Unif u ϖ) {p : ℕ} (hp : p ≤ l) F z :
    RightHeckeOperator u ϖ i l p F z = hecke u (blockScalarDiagonal p ϖ) (fun d => F (z.1, d)) z.2 := by
  rw [TB_eq_sum_cosets, sum_oS_eq_finsum_orbit u ϖ hcos hϖ hp]; rfl

def Inv : Submodule ℂ (G k i × G k l → ℂ) where
  carrier := {F | ∀ κ ∈ KO u i, ∀ κ' ∈ KO u l, ∀ a d, F (a * finitePlaceEmbedding u κ, d * finitePlaceEmbedding u κ') = F (a, d)}
  add_mem' := fun {F F'} h h' κ hκ κ' hκ' a d => by simp only [Pi.add_apply, h κ hκ κ' hκ', h' κ hκ κ' hκ']
  zero_mem' := fun _ _ _ _ _ _ => rfl
  smul_mem' := fun c F h κ hκ κ' hκ' a d => by simp only [Pi.smul_apply, h κ hκ κ' hκ']
variable {u i l}
theorem apply_mul_jFin_left_of_mem_Inv {F} (h : F ∈ Inv u i l) {κ} (hκ : κ ∈ KO u i) (a d) : F (a * finitePlaceEmbedding u κ, d) = F (a, d) := by
  simpa using h κ hκ 1 (one_mem _) a d
theorem invR {F} (h : F ∈ Inv u i l) {κ} (hκ : κ ∈ KO u l) (a d) : F (a, d * finitePlaceEmbedding u κ) = F (a, d) := by
  simpa using h 1 (one_mem _) κ hκ a d
variable {ϖ}
theorem TA_mem_Inv (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (hϖ : Unif u ϖ) {p : ℕ} (hp : p ≤ i) {F} (h : F ∈ Inv u i l) :
    TA u ϖ i l p F ∈ Inv u i l := fun κ hκ κ' hκ' a d => by
  rw [TA_eq_hecke u ϖ i l hcos hϖ hp, TA_eq_hecke u ϖ i l hcos hϖ hp]
  simp only [invR h hκ']
  exact (hcm k i u ϖ p _ hϖ hp fun x hx g => apply_mul_jFin_left_of_mem_Inv h hx g d).1 κ hκ a
theorem TB_mem_Inv (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (hϖ : Unif u ϖ) {p : ℕ} (hp : p ≤ l) {F} (h : F ∈ Inv u i l) :
    RightHeckeOperator u ϖ i l p F ∈ Inv u i l := fun κ hκ κ' hκ' a d => by
  rw [TB_eq_hecke u ϖ i l hcos hϖ hp, TB_eq_hecke u ϖ i l hcos hϖ hp]
  simp only [apply_mul_jFin_left_of_mem_Inv h hκ]
  exact (hcm k l u ϖ p _ hϖ hp fun x hx g => invR h hx a g).1 κ' hκ' d
theorem cAA (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (hϖ : Unif u ϖ) {p r : ℕ} (hp : p ≤ i) (hr : r ≤ i) {F} (h : F ∈ Inv u i l) :
    TA u ϖ i l p (TA u ϖ i l r F) = TA u ϖ i l r (TA u ϖ i l p F) := by
  funext z
  rw [TA_eq_hecke u ϖ i l hcos hϖ hp, TA_eq_hecke u ϖ i l hcos hϖ hr]
  simp only [TA_eq_hecke u ϖ i l hcos hϖ hp, TA_eq_hecke u ϖ i l hcos hϖ hr]
  exact congrFun ((hcm k i u ϖ p _ hϖ hp fun x hx g => apply_mul_jFin_left_of_mem_Inv h hx g z.2).2.2 r hr) z.1
theorem cBB (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (hϖ : Unif u ϖ) {p r : ℕ} (hp : p ≤ l) (hr : r ≤ l) {F} (h : F ∈ Inv u i l) :
    RightHeckeOperator u ϖ i l p (RightHeckeOperator u ϖ i l r F) = RightHeckeOperator u ϖ i l r (RightHeckeOperator u ϖ i l p F) := by
  funext z
  rw [TB_eq_hecke u ϖ i l hcos hϖ hp, TB_eq_hecke u ϖ i l hcos hϖ hr]
  simp only [TB_eq_hecke u ϖ i l hcos hϖ hp, TB_eq_hecke u ϖ i l hcos hϖ hr]
  exact congrFun ((hcm k l u ϖ p _ hϖ hp fun x hx g => invR h hx z.1 g).2.2 r hr) z.2
theorem cAB (p r : ℕ) (F) : TA u ϖ i l p (RightHeckeOperator u ϖ i l r F) = RightHeckeOperator u ϖ i l r (TA u ϖ i l p F) := by
  funext z
  rw [TA_eq_sum_cosets, TB_eq_sum_cosets]
  simp only [TA_eq_sum_cosets, TB_eq_sum_cosets]
  exact Finset.sum_comm
theorem TA_zero_eq_self (hcos : St_cos) (hϖ : Unif u ϖ) {F} (h : F ∈ Inv u i l) : TA u ϖ i l 0 F = F := by
  funext z
  rw [TA_eq_hecke u ϖ i l hcos hϖ (Nat.zero_le _), GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.dia_zero_eq_one₄,
    GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.hecke_central u 1 (fun x => by simp) _ (fun x hx g => apply_mul_jFin_left_of_mem_Inv h hx g z.2)]
  simp
theorem TB_zero_eq_self (hcos : St_cos) (hϖ : Unif u ϖ) {F} (h : F ∈ Inv u i l) : RightHeckeOperator u ϖ i l 0 F = F := by
  funext z
  rw [TB_eq_hecke u ϖ i l hcos hϖ (Nat.zero_le _), GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.dia_zero_eq_one₄,
    GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.hecke_central u 1 (fun x => by simp) _ (fun x hx g => invR h hx z.1 g)]
  simp
theorem TA_top_eq_sh (hcos : St_cos) (hϖ : Unif u ϖ) {F} (h : F ∈ Inv u i l) : TA u ϖ i l i F = sh (finitePlaceEmbedding u (blockScalarDiagonal i ϖ)) 1 F := by
  funext z
  rw [TA_eq_hecke u ϖ i l hcos hϖ le_rfl,
    GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.hecke_central u _ (GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃ ϖ) _ (fun x hx g => apply_mul_jFin_left_of_mem_Inv h hx g z.2), sh_apply, mul_one]

end GeneralLinearForms.GodementJacquet.CentralPolynomialRelation
