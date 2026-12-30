import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.SymmetricShiftAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.SphericalWhittaker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalTranslates

open NumberField IsDedekindDomain RamanujanSelberg Matrix MvPolynomial
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.ShintaniRecursionProof HeckeEigenfunctionLastRow Loc
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
namespace HeckeLaurentPolynomials
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k} (ϖ : (v.adicCompletion k)ˣ)

def LocalFunctionCondition (W : AdicGeneralLinear v m → ℂ) : Prop := ∀ x ∈ KO v m, ∀ g, W (g * x) = W g
def Eig (W : AdicGeneralLinear v m → ℂ) (α : Fin m → ℂ) : Prop := (∀ i, α i ≠ 0) ∧ LocalFunctionCondition W ∧
  ∀ i ≤ m, ∀ g, hk v (.id _) (blockScalarDiagonal i ϖ) W g = √(q v) ^ (i * (m - i)) * (Finset.univ.val.map α).esymm i * W g
def Ext (W : AdicGeneralLinear v m → ℂ) (A : (Fin m → ℤ) → ℂ) : Prop := ∀ l, Antitone l → A (l + rho m) = (√(q v) : ℂ) ^ twoRhoPairing l * W (dg fun j => ϖ ^ l j)
def IsRealisedByHeckeOperator (c : ℝ) (e : (Fin m → ℂ) → ℂ) (T : ((Fin m → ℤ) → ℂ) → (Fin m → ℤ) → ℂ) : Prop := ∃ ν : AdicGeneralLinear v m →₀ ℂ, (∀ x ∈ ν.support, ‖x.val.det‖ = c) ∧
  (∀ W, LocalFunctionCondition W → LocalFunctionCondition (act ν W)) ∧ (∀ W α, Eig ϖ W α → ∀ g, act ν W g = e α * W g) ∧ (∀ A, Alt A → Alt (T A)) ∧
  ∀ W A, IsLocalWhittakerFunction v W → LocalFunctionCondition W → Alt A → Ext ϖ W A → Ext ϖ (act ν W) (T A)

variable {ϖ} {c c' : ℝ} {e e' : (Fin m → ℂ) → ℂ} {T T' : ((Fin m → ℤ) → ℂ) → (Fin m → ℤ) → ℂ}
lemma act_single (y : AdicGeneralLinear v m) (a : ℂ) (W : AdicGeneralLinear v m → ℂ) : act (Finsupp.single y a) W = fun g => a * W (g * y) :=
  funext fun _ => Finsupp.sum_single_index (zero_mul _)
lemma act_add (μ ν : AdicGeneralLinear v m →₀ ℂ) (W : AdicGeneralLinear v m → ℂ) : act (μ + ν) W = fun g => act μ W g + act ν W g :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])

lemma IsRealisedByHeckeOperator.zero : IsRealisedByHeckeOperator (m := m) ϖ c (fun _ => 0) (fun _ _ => 0) := ⟨0, by simp, by simp [LocalFunctionCondition, act], by simp [act], by simp [Alt], by simp [Ext, act]⟩
lemma IsRealisedByHeckeOperator.const (a : ℂ) : IsRealisedByHeckeOperator (m := m) ϖ 1 (fun _ => a) (fun A l => a * A l) :=
  ⟨.single 1 a, fun x h => by simp [Finset.mem_singleton.1 (Finsupp.support_single_subset h)], fun W h x hx g => by simp [act_single, h x hx],
    fun W α _ g => by simp [act_single], fun A h σ l => by simp only [h σ l, mul_left_comm], fun W A _ _ _ h l hl => by simp only [act_single, h l hl, mul_one, mul_left_comm]⟩
lemma IsRealisedByHeckeOperator.add : IsRealisedByHeckeOperator ϖ c e T → IsRealisedByHeckeOperator ϖ c e' T' → IsRealisedByHeckeOperator ϖ c (fun α => e α + e' α) (fun A l => T A l + T' A l) := fun ⟨μ, a1, a2, a3, a4, a5⟩ ⟨ν, b1, b2, b3, b4, b5⟩ =>
  ⟨μ + ν, fun x h => (Finset.mem_union.1 (Finsupp.support_add h)).elim (a1 x) (b1 x), fun W h x hx g => by simp only [act_add, a2 W h x hx, b2 W h x hx],
    fun W α h g => by simp only [act_add, a3 W α h, b3 W α h, add_mul], fun A h σ l => by simp only [a4 A h σ l, b4 A h σ l, mul_add],
    fun W A w f h x l hl => by simp only [act_add, a5 W A w f h x l hl, b5 W A w f h x l hl, mul_add]⟩
lemma IsRealisedByHeckeOperator.mul : IsRealisedByHeckeOperator ϖ c e T → IsRealisedByHeckeOperator ϖ c' e' T' → IsRealisedByHeckeOperator ϖ (c * c') (fun α => e α * e' α) (fun A => T (T' A)) := fun ⟨μ, a1, a2, a3, a4, a5⟩ ⟨ν, b1, b2, b3, b4, b5⟩ => by
  obtain ⟨ρ, h1, h2⟩ := ex_conv μ ν
  refine ⟨ρ, fun x h => ?_, fun W h => h2 W ▸ a2 _ (b2 W h), fun W α h g => ?_, fun A h => a4 _ (b4 A h),
    fun W A w f h x => h2 W ▸ a5 _ _ (isLocalWhittakerFunction_act w) (b2 W f) (b4 A h) (b5 W A w f h x)⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := h1 x h
    rw [Units.val_mul, det_mul, norm_mul, a1 y hy, b1 z hz]
  · rw [h2, act_eq fun y _ => b3 W α h (g * y), a3 W α h]
    ring

lemma rho2_add (a b : Fin m → ℤ) : twoRhoPairing (fun j => a j + b j) = twoRhoPairing a + twoRhoPairing b := by simp only [twoRhoPairing, mul_add, Finset.sum_add_distrib]
lemma rho2_const (a : ℤ) : twoRhoPairing (fun _ : Fin m => a) = 0 := by
  have : ∀ n : ℕ, ∑ i : Fin n, (2 * (i.val : ℤ)) = n * (n - 1) := fun n => by
    induction n with
    | zero => simp
    | succ n h => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, h, Fin.val_last]; push_cast; ring
  rw [twoRhoPairing, ← Finset.sum_mul, Finset.sum_sub_distrib, this]
  simp [mul_sub]

lemma IsRealisedByHeckeOperator.es (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) (hϖ : Unif v ϖ) {i : ℕ} (hi : i ≤ m) :
    IsRealisedByHeckeOperator ϖ (‖ϖ.val‖ ^ i) (fun α => eval α (esymm (Fin m) ℂ i)) (sh (esymm (Fin m) ℂ i)) := by
  obtain ⟨U, -, hb⟩ := symmetric_functions_aux_one k v m i ϖ hϖ hi
  have hf : (MulAction.orbit (KO v m) ((blockScalarDiagonal i ϖ : AdicGeneralLinear v m) : _ ⧸ KO v m)).Finite := hb.image_eq ▸ Set.Finite.image _
    ((Finset.univ ×ˢ Finset.univ.biUnion U).finite_toSet.subset fun x hx => by simpa using ⟨x.1, hx.2⟩)
  have hQ : ((√(q v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_pos.trans (one_lt_q v))).ne'
  have hQ' := pow_ne_zero (i * (m - i)) hQ
  have e : ∀ W, act (∑ x ∈ hf.toFinset, Finsupp.single x.out (((√(q v) : ℝ) : ℂ) ^ (i * (m - i)))⁻¹) W =
      fun g => (((√(q v) : ℝ) : ℂ) ^ (i * (m - i)))⁻¹ * hk v (.id _) (blockScalarDiagonal i ϖ) W g := fun W => funext fun g => by
    rw [act, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul]), hk, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (zero_mul _)
  refine ⟨∑ x ∈ hf.toFinset, Finsupp.single x.out (((√(q v) : ℝ) : ℂ) ^ (i * (m - i)))⁻¹, fun x h => ?_, fun W h x hx g => by simp only [e, hecke_mul_maximalCompact h _ x hx], fun W α h g => ?_, fun A => alternating_shift_esymm i, fun W A w f h x l hl => ?_⟩
  · obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
    obtain ⟨κ, rfl⟩ := hf.mem_toFinset.1 hy
    obtain ⟨κ', e⟩ := QuotientGroup.mk_out_eq_mul (KO v m) (κ.val * blockScalarDiagonal i ϖ)
    rw [(Finset.mem_singleton.1 (Finsupp.support_single_subset h)).trans e, Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul,
      norm_det_eq_one_of_maximalCompact κ.2, norm_det_eq_one_of_maximalCompact κ'.2, one_mul, mul_one, ← norm_pow]
    simp only [blockScalarDiagonal, det_diagonal]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hi]
  · simp only [e]
    rw [h.2.2 i hi, mul_assoc, inv_mul_cancel_left₀ hQ', ← aeval_esymm_eq_multiset_esymm (Fin m) ℂ]
    rfl
  · simp only [e]
    rw [hecke_whittaker_torus_sum hU hϖ w f hi hl, inv_mul_cancel_left₀ hQ', shift_esymm₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [show (fun j => (l + rho m) j + if j ∈ I then 1 else 0) = (fun j => l j + if j ∈ I then 1 else 0) + rho m from funext fun j => add_right_comm _ _ _]
    by_cases hI : Antitone fun j => l j + if j ∈ I then 1 else 0
    · rw [x _ hI, rho2_add, zpow_add₀ hQ, mul_assoc]
    · rw [alt_zero h hl I hI, zero_part (ps v) _ hϖ (ps_ne hU hϖ) w f _ hI, mul_zero, mul_zero]

lemma IsRealisedByHeckeOperator.inv : IsRealisedByHeckeOperator (m := m) ϖ (‖ϖ.val‖ ^ m)⁻¹ (fun α => (∏ i, α i)⁻¹) (fun A l => A fun i => l i - 1) := by
  have hz : ∀ x : AdicGeneralLinear v m, x * blockScalarDiagonal m ϖ = blockScalarDiagonal m ϖ * x := fun x => (Base.scalarMatrix_commute₃ ϖ x).eq.symm
  refine ⟨.single (blockScalarDiagonal m ϖ)⁻¹ 1, fun x h => ?_, fun W h x hx g => ?_, fun W α h g => ?_, fun A h σ l => h σ fun i => l i - 1, fun W A w f h x l hl => ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    exact (norm_det_scalarMatrix ϖ⁻¹).trans (by simp)
  · simp only [act_single]
    rw [mul_assoc, ← (Base.scalarMatrix_commute₃ ϖ x).inv_left.eq, ← mul_assoc, h x hx]
  · have o : MulAction.orbit (KO v m) ((blockScalarDiagonal m ϖ : AdicGeneralLinear v m) : _ ⧸ KO v m) = {((blockScalarDiagonal m ϖ : AdicGeneralLinear v m) : _ ⧸ KO v m)} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
      rintro _ ⟨κ, rfl⟩
      show ((κ.val * blockScalarDiagonal m ϖ : AdicGeneralLinear v m) : _ ⧸ KO v m) = _
      rw [hz, QuotientGroup.mk_mul_of_mem _ κ.2]
    have := h.2.2 m le_rfl (g * (blockScalarDiagonal m ϖ)⁻¹)
    obtain ⟨κ, e⟩ := QuotientGroup.mk_out_eq_mul (KO v m) (blockScalarDiagonal m ϖ : AdicGeneralLinear v m)
    rw [hk, o, finsum_mem_singleton, e, MonoidHom.id_apply, ← mul_assoc, h.2.1 _ κ.2, inv_mul_cancel_right, Finset.esymm_map_val,
      show Finset.powersetCard m (Finset.univ : Finset (Fin m)) = {Finset.univ} by simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))] at this
    simp only [act_single]
    rw [this]
    simp [Finset.prod_ne_zero_iff.2 fun i _ => h.1 i]
  · have := x (fun j => l j + -1) fun a b h => by simpa using hl h
    rw [rho2_add, rho2_const, add_zero] at this
    simp only [act_single, one_mul]
    convert this using 3
    · simp only [Pi.add_apply]; ring
    · rw [show ((blockScalarDiagonal m ϖ)⁻¹ : AdicGeneralLinear v m) = dg fun _ => ϖ⁻¹ from Units.ext (by simp [blockScalarDiagonal, dg]), ← diagonalUnits_mul₆]
      congr 1
      funext j
      simp [_root_.zpow_add]

lemma IsRealisedByHeckeOperator.invs (N : ℕ) : IsRealisedByHeckeOperator (m := m) ϖ ((‖ϖ.val‖ ^ m)⁻¹ ^ N) (fun α => (∏ i, α i)⁻¹ ^ N) (fun A l => A fun i => l i - N) := by
  induction N with
  | zero => simpa using IsRealisedByHeckeOperator.const 1
  | succ N h => simpa only [pow_succ, Nat.cast_succ, sub_sub] using h.mul IsRealisedByHeckeOperator.inv

lemma IsRealisedByHeckeOperator.sym (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) (hϖ : Unif v ϖ) {p : MvPolynomial (Fin m) ℂ} {d : ℕ} (hs : p.IsSymmetric) (hd : p.IsHomogeneous d) :
    IsRealisedByHeckeOperator ϖ (‖ϖ.val‖ ^ d) (fun α => eval α p) (sh p) := by
  refine gen (fun d p => IsRealisedByHeckeOperator ϖ (‖ϖ.val‖ ^ d) (fun α => eval α p) (sh p)) (fun d => ?_) (fun d p p' h h' => ?_) (fun a => ?_) (fun d d' p p' h h' => ?_)
    (fun i => IsRealisedByHeckeOperator.es hU hϖ) hs hd
  · simp only [map_zero]; exact IsRealisedByHeckeOperator.zero
  · simp only [map_add]; exact h.add h'
  · simp only [eval_C, algHom_C, pow_zero]; exact IsRealisedByHeckeOperator.const a
  · simp only [map_mul, pow_add]; exact h.mul h'
end HeckeLaurentPolynomials

open _root_.GeneralLinearForms.Converse.HeckeLaurentPolynomials in
theorem s_hecke (k : Type) [Field k] [NumberField k] : St_hecke k := by
  intro v m ϖ p hU hϖ hp
  obtain ⟨N, P, hs, hd, he, hT⟩ := laurent hp
  obtain ⟨ν, h1, h2, h3, -, h5⟩ := (IsRealisedByHeckeOperator.invs N).mul (IsRealisedByHeckeOperator.sym hU hϖ hs hd)
  have md : ∀ (H : Type) [Group H] (j : AdicGeneralLinear v m →* H) (φ : H → ℂ) g y, act (ν.mapDomain j) φ (g * j y) = act ν (fun x => φ (g * j x)) y := fun H _ j φ g y => by
    rw [act_mapDomain₂]; simp only [act, map_mul, mul_assoc]
  have fx : ∀ (H : Type) [Group H] (j : AdicGeneralLinear v m →* H) (φ : H → ℂ) g, Fix v j (KO v m) φ → LocalFunctionCondition fun x => φ (g * j x) := fun H _ j φ g h x hx y => by
    simp only [map_mul, ← mul_assoc, h x hx]
  refine ⟨ν, ⟨fun x hx => ?_, fun H _ j φ h x hx g => ?_, fun φ α hα h => funext fun g => ?_⟩, fun W A w f h x => ?_⟩
  · rw [h1 x hx, pow_mul, ← mul_pow, inv_mul_cancel₀ (by simp), one_pow]
  · rw [md, ← one_mul x, h2 _ (fx H j φ g h) x hx, ← md, map_one, mul_one]
  · have := h3 (fun x => φ (g * finitePlaceEmbedding v x)) α ⟨hα, fx _ _ φ g h.2.1, fun i hi y => by
      rw [← h.2.2 ϖ hϖ i hi]; simp only [hk, hecke, MonoidHom.id_apply, map_mul, mul_assoc]⟩ 1
    rw [← md, map_one, mul_one] at this
    exact this.trans (congrArg (· * φ g) (he α hα))
  · have := h5 W A w f h x (fun _ => 0) antitone_const
    rw [rho2_const, zpow_zero, one_mul, show (dg fun _ => ϖ ^ (0 : ℤ) : AdicGeneralLinear v m) = 1 from Units.ext (by simp [dg])] at this
    rw [← this, ← hT]
    simp

end GeneralLinearForms.Converse
