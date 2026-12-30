import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.RootElementMembership
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.ConeInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.IwahoriSet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedSphericalVector₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc (q_gt)
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_mul diagonalGL_map_mul)
open GeneralLinearForms.Proofs₂.BigCellVector (unipotent_conj_diagonal₂ mm torusCharacter_mul₃ torusCharacter_eq_one_of_units)
open GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue (norm_ex unramifiedCharacter_eq_getD_zpow)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (nrm_unif diagonal_mem_maximalCompact)
open GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector (mem_congruenceSubgroup_one_of_mem_integralGL)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem getD_ne {β : Fin n → ℂ} (hβ : β ∈ GammaMultiplicativity.Tor n) (i : ℕ) : (List.ofFn β).getD i 1 ≠ 0 := by
  by_cases h : i < (List.ofFn β).length
  · rw [List.getD_eq_getElem _ _ h, List.getElem_ofFn]; exact hβ _
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; exact one_ne_zero

theorem getD_fin (β : Fin n → ℂ) (i : Fin n) : (List.ofFn β).getD i.val 1 = β i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem chM (Bs : AdeleComponentProperties k) {β : Fin n → ℂ} (hβ : β ∈ GammaMultiplicativity.Tor n) : ChM v (IwahoriForms.chU v (List.ofFn β)) := by
  refine ⟨fun i t t' => ?_, fun i t => ?_⟩
  · obtain ⟨e, he⟩ := norm_ex Bs t.ne_zero
    obtain ⟨e', he'⟩ := norm_ex Bs t'.ne_zero
    have hq : (q v : ℝ) ≠ 0 := (zero_lt_one.trans (q_gt v)).ne'
    rw [unramifiedCharacter_eq_getD_zpow _ i t e he, unramifiedCharacter_eq_getD_zpow _ i t' e' he',
      unramifiedCharacter_eq_getD_zpow _ i (t * t') (e + e') (by rw [Units.val_mul, norm_mul, he, he', zpow_add₀ hq]), neg_add, zpow_add₀ (getD_ne hβ i)]
  · obtain ⟨e, he⟩ := norm_ex Bs t.ne_zero
    rw [unramifiedCharacter_eq_getD_zpow _ i t e he]; exact zpow_ne_zero _ (getD_ne hβ i)

theorem ch1 (L : List ℂ) (i : ℕ) (u : (v.adicCompletion k)ˣ) (hu : ‖u.val‖ = 1) : IwahoriForms.chU v L i u = 1 := by
  rw [unramifiedCharacter_eq_getD_zpow L i u 0 (by rw [hu, zpow_zero])]; simp

def pw (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) : Fin n → (v.adicCompletion k)ˣ := fun j => ϖ ^ l j

theorem uniformizerPow_add₆ (ϖ : (v.adicCompletion k)ˣ) (e l : Fin n → ℤ) : pw ϖ (e + l) = pw ϖ e * pw ϖ l :=
  funext fun _ => zpow_add _ _ _

theorem norm_uniformizerPow₄ (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (l : Fin n → ℤ) (j : Fin n) :
    ‖(pw ϖ l j).val‖ = (q v : ℝ) ^ (-(l j)) := by
  rw [pw, Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif hb v hϖ, _root_.inv_zpow']

def lw (ϖ : (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) : Fin n → ℤ :=
  Classical.epsilon fun l => ∃ y x, Uni y ∧ x ∈ KO v n ∧ g = y * dg (pw ϖ l) * x

def UniqueIwasawaDecomposition (n : ℕ) (ϖ : (v.adicCompletion k)ˣ) : Prop := ∀ g : GL (Fin n) (v.adicCompletion k),
  ∃! l : Fin n → ℤ, ∃ y x, Uni y ∧ x ∈ KO v n ∧ g = y * dg (pw ϖ l) * x

variable {ϖ : (v.adicCompletion k)ˣ}

theorem iwasawa_decomposition_spec (H : UniqueIwasawaDecomposition n ϖ) (g : GL (Fin n) (v.adicCompletion k)) :
    ∃ y x, Uni y ∧ x ∈ KO v n ∧ g = y * dg (pw ϖ (lw ϖ g)) * x := Classical.epsilon_spec (H g).exists

theorem iwasawaExponent_eq_of_decomposition (H : UniqueIwasawaDecomposition n ϖ) {g y x : GL (Fin n) (v.adicCompletion k)} {l : Fin n → ℤ} (hy : Uni y) (hx : x ∈ KO v n)
    (e : g = y * dg (pw ϖ l) * x) : lw ϖ g = l := (H g).unique (iwasawa_decomposition_spec H g) ⟨y, x, hy, hx, e⟩

theorem dec (hb : St_bas) (hϖ : Unif v ϖ) (t : Fin n → (v.adicCompletion k)ˣ) :
    ∃ (e : Fin n → ℤ) (u : Fin n → (v.adicCompletion k)ˣ), (∀ j, ‖(u j).val‖ = 1) ∧ t = pw ϖ e * u := by
  have h : ∀ j, ∃ e : ℤ, ‖((ϖ ^ e)⁻¹ * t j : (v.adicCompletion k)ˣ).val‖ = 1 := fun j => by
    obtain ⟨m, hm⟩ := norm_ex (hb k) (t j).ne_zero
    have hq : (q v : ℝ) ≠ 0 := (zero_lt_one.trans (q_gt v)).ne'
    refine ⟨-m, ?_⟩
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif hb v hϖ,
      _root_.inv_zpow', neg_neg, hm, inv_mul_cancel₀ (zpow_ne_zero _ hq)]
  choose e he using h
  exact ⟨e, fun j => (ϖ ^ e j)⁻¹ * t j, he, funext fun j => by simp [pw]⟩

theorem shift (hc : St_cmp) (H : UniqueIwasawaDecomposition n ϖ) {y : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) (e : Fin n → ℤ)
    (u : Fin n → (v.adicCompletion k)ˣ) (hu : ∀ j, ‖(u j).val‖ = 1) (g : GL (Fin n) (v.adicCompletion k)) :
    lw ϖ (y * dg (pw ϖ e * u) * g) = e + lw ϖ g := by
  obtain ⟨y', x, hy', hx, eg⟩ := iwasawa_decomposition_spec H g
  generalize lw ϖ g = l at eg ⊢
  subst eg
  refine iwasawaExponent_eq_of_decomposition H (y := y * (dg (pw ϖ e * u) * y' * (dg (pw ϖ e * u))⁻¹)) (x := dg u * x) (uni_mul hy (unipotent_conj_diagonal₂ _ hy'))
    ((KO v n).mul_mem (diagonal_mem_maximalCompact hc v u hu) hx) ?_
  have h1 : dg (pw ϖ e * u) * dg (pw ϖ l) = dg (pw ϖ (e + l)) * dg u := by
    rw [← diagonalGL_map_mul, ← diagonalGL_map_mul, uniformizerPow_add₆]; congr 1; exact mul_right_comm _ _ _
  calc _ = y * (dg (pw ϖ e * u) * y' * (dg (pw ϖ e * u))⁻¹) * (dg (pw ϖ e * u) * dg (pw ϖ l)) * x := by group
    _ = _ := by rw [h1]; simp only [mul_assoc]

def IwasawaTorusCharacter (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (ϖ : (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) : ℂ := mm χ (pw ϖ (lw ϖ g))

theorem iwasawaTorusCharacter_mem_induced (hb : St_bas) (hc : St_cmp) (hϖ : Unif v ϖ) (H : UniqueIwasawaDecomposition n ϖ) {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} (h : ChM v χ)
    (h1 : ∀ i (u : (v.adicCompletion k)ˣ), ‖u.val‖ = 1 → χ i u = 1) : Ind χ (IwasawaTorusCharacter (n := n) χ ϖ) := by
  intro y t g hy
  obtain ⟨e, u, hu, rfl⟩ := dec hb hϖ t
  show IwasawaTorusCharacter χ ϖ _ = mm χ (pw ϖ e * u) * IwasawaTorusCharacter χ ϖ g
  unfold IwasawaTorusCharacter
  rw [shift hc H hy e u hu, uniformizerPow_add₆, torusCharacter_mul₃ h, torusCharacter_mul₃ h, torusCharacter_eq_one_of_units (fun i => h1 _ _ (hu i)) hu, mul_one]

theorem Lj_one_Md_of_Iw (H : UniqueIwasawaDecomposition n ϖ) (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) : HasLevelAlong v (MonoidHom.id _) 1 (IwasawaTorusCharacter (n := n) χ ϖ) := by
  intro κ hκ g
  obtain ⟨y, x, hy, hx, eg⟩ := iwasawa_decomposition_spec H g
  unfold IwasawaTorusCharacter
  rw [iwasawaExponent_eq_of_decomposition H (g := g * MonoidHom.id _ κ) (l := lw ϖ g) hy ((KO v n).mul_mem hx hκ.1)
    (by rw [MonoidHom.id_apply, ← mul_assoc, ← eg])]

theorem iwasawaTorusCharacter_one (H : UniqueIwasawaDecomposition n ϖ) {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} (h1 : ∀ i (u : (v.adicCompletion k)ˣ), ‖u.val‖ = 1 → χ i u = 1) :
    IwasawaTorusCharacter (n := n) χ ϖ 1 = 1 := by
  have e : lw ϖ (1 : GL (Fin n) (v.adicCompletion k)) = 0 := by
    refine iwasawaExponent_eq_of_decomposition H (y := 1) (x := 1) GeneralLinearForms.Proofs₂.LongWeylElement.uni_one (KO v n).one_mem ?_
    have : pw ϖ (0 : Fin n → ℤ) = 1 := funext fun j => by simp [pw]
    rw [this, GeneralLinearForms.Proofs₂.BigCellVector.diagonal_one_eq_one₃]; simp
  unfold IwasawaTorusCharacter
  rw [e]
  exact torusCharacter_eq_one_of_units (fun i => h1 _ _ (by simp [pw])) (fun i => by simp [pw])

theorem uniq (hb : St_bas) (hc : St_cmp) (H : UniqueIwasawaDecomposition n ϖ) {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hI : Ind χ F) (hL : HasLevelAlong v (MonoidHom.id _) 1 F) (g : GL (Fin n) (v.adicCompletion k)) : F g = IwasawaTorusCharacter χ ϖ g * F 1 := by
  obtain ⟨y, x, hy, hx, eg⟩ := iwasawa_decomposition_spec H g
  have a := hI y (pw ϖ (lw ϖ g)) x hy
  have b := hL x (mem_congruenceSubgroup_one_of_mem_integralGL (hb k) (hc k n) hx) 1
  rw [MonoidHom.id_apply, one_mul] at b
  rw [← eg, b] at a
  exact a

end GeneralLinearForms.Proofs₂.UnramifiedSphericalVector₂
