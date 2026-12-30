import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.AtkinOperatorPrincipalSeries
section
open Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace UnipotentHeckeOperator
open AutomorphicComparison (Rp)
open GT.PrincipalSeriesHeckeU (pp IsUltrametricField pow_small norm_div_le)
variable {H : Type} [Group H] {k : Type} [NormedField k] {P ι : Type} [Fintype ι]

structure RadicalContractionRelations (nn : (P → k) → H) (d : H) (ϖ : kˣ) : Prop where
  add : ∀ x y, nn x * nn y = nn (x + y)
  zero : nn 0 = 1
  dn : ∀ x, d * nn x = nn ((ϖ : k) • x) * d

def Ball (x : P → k) : Prop := ∀ p, ‖x p‖ ≤ 1
def IsResidueRepresentativeSystem (b : ι → P → k) : Prop := (∀ i, Ball (b i)) ∧ ∀ x, Ball x → ∃! i, ∀ p, ‖x p - b i p‖ < 1
def IsFixedByIntegralRadical (ρ : Rp H) (nn : (P → k) → H) (y : ρ.Y) : Prop := ∀ x, Ball x → ρ.π (nn x) y = y
def ContractingOperatorEnd (ρ : Rp H) (nn : (P → k) → H) (d : H) (b : ι → P → k) : Module.End ℂ ρ.Y := ∑ i, ρ.π (nn (b i) * d)
def W (ρ : Rp H) (nn : (P → k) → H) : Submodule ℂ ρ.Y :=
  Submodule.span ℂ {s | ∃ (u : P → k) (y : ρ.Y), s = ρ.π (nn u) y - y}

variable {nn : (P → k) → H} {d : H} {ϖ : kˣ} {b : ι → P → k} {ρ : Rp H}

theorem contractingOperatorEnd_apply (ρ : Rp H) (nn : (P → k) → H) (d : H) (b : ι → P → k) (y : ρ.Y) :
    ContractingOperatorEnd ρ nn d b y = ∑ i, ρ.π (nn (b i) * d) y := by
  simp [ContractingOperatorEnd, LinearMap.sum_apply]

theorem n_e (hA : RadicalContractionRelations nn d ϖ) (x : P → k) : nn x * d⁻¹ = d⁻¹ * nn ((ϖ : k) • x) := by
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hA.dn, mul_assoc, mul_inv_cancel, mul_one]

theorem n_epow (hA : RadicalContractionRelations nn d ϖ) (N : ℕ) (x : P → k) :
    nn x * (d⁻¹) ^ N = (d⁻¹) ^ N * nn (((ϖ : k) ^ N) • x) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', ← mul_assoc, n_e hA, mul_assoc, ih, mul_assoc, smul_smul, ← pow_succ]

theorem contractingOperatorEnd_unipotent (hA : RadicalContractionRelations nn d ϖ) (x : P → k) (y : ρ.Y) :
    ContractingOperatorEnd ρ nn d b (ρ.π (nn x) y) = ρ.π (nn ((ϖ : k) • x)) (ContractingOperatorEnd ρ nn d b y) := by
  simp only [contractingOperatorEnd_apply, map_sum, pp]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [mul_assoc, hA.dn, ← mul_assoc, ← mul_assoc, hA.add, hA.add, add_comm]

theorem contractingOperatorEnd_pow_unipotent (hA : RadicalContractionRelations nn d ϖ) (m : ℕ) (x : P → k) (y : ρ.Y) :
    (ContractingOperatorEnd ρ nn d b ^ m) (ρ.π (nn x) y) = ρ.π (nn (((ϖ : k) ^ m) • x)) ((ContractingOperatorEnd ρ nn d b ^ m) y) := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, contractingOperatorEnd_unipotent hA, ih, Module.End.mul_apply, smul_smul, ← pow_succ]

theorem nf_U (hA : RadicalContractionRelations nn d ϖ) (hu : IsUltrametricField k) (hb : IsResidueRepresentativeSystem b) (hϖ : GT.Unif ϖ) {y : ρ.Y} (hy : IsFixedByIntegralRadical ρ nn y) :
    IsFixedByIntegralRadical ρ nn (ContractingOperatorEnd ρ nn d b y) := by
  intro x hx
  simp only [contractingOperatorEnd_apply, map_sum, pp]
  have hball : ∀ i, Ball (x + b i) := fun i p => (hu _ _).trans (max_le (hx p) (hb.1 i p))
  choose σ hσ using fun i => (hb.2 (x + b i) (hball i)).exists
  have inj : Function.Injective σ := by
    intro i j hij
    have h1 : ∀ p, ‖b i p - b j p‖ < 1 := by
      intro p
      have h2 : b i p - b j p = ((x + b i) p - b (σ i) p) + -((x + b j) p - b (σ j) p) := by
        rw [hij]; simp only [Pi.add_apply]; ring
      rw [h2]
      exact (hu _ _).trans_lt (max_lt (hσ i p) (by rw [norm_neg]; exact hσ j p))
    exact (hb.2 (b i) (hb.1 i)).unique (by simp) h1
  refine Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 inj) _ _ fun i => ?_
  have ht : Ball fun p => ((x + b i) p - b (σ i) p) / (ϖ : k) := fun p => norm_div_le hϖ (hσ i p)
  have h3 : nn x * (nn (b i) * d) = nn (b (σ i)) * d * nn (fun p => ((x + b i) p - b (σ i) p) / (ϖ : k)) := by
    rw [mul_assoc, hA.dn, ← mul_assoc, ← mul_assoc, hA.add, hA.add]
    congr 2
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [h3, ← pp, hy _ ht]

theorem nf_U_pow (hA : RadicalContractionRelations nn d ϖ) (hu : IsUltrametricField k) (hb : IsResidueRepresentativeSystem b) (hϖ : GT.Unif ϖ) {y : ρ.Y} (hy : IsFixedByIntegralRadical ρ nn y) (m : ℕ) :
    IsFixedByIntegralRadical ρ nn ((ContractingOperatorEnd ρ nn d b ^ m) y) := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact nf_U hA hu hb hϖ ih

theorem nf_e (hA : RadicalContractionRelations nn d ϖ) {y : ρ.Y} {N : ℕ}
    (hy : ∀ t : P → k, (∀ p, ‖t p‖ ≤ ‖(ϖ : k)‖ ^ N) → ρ.π (nn t) y = y) :
    IsFixedByIntegralRadical ρ nn (ρ.π ((d⁻¹) ^ N) y) := by
  intro x hx
  rw [pp, n_epow hA, ← pp, hy]
  intro p
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (hx p)

theorem nf_e' (hA : RadicalContractionRelations nn d ϖ) (hϖ : GT.Unif ϖ) {y : ρ.Y} (hy : IsFixedByIntegralRadical ρ nn y) (N : ℕ) :
    IsFixedByIntegralRadical ρ nn (ρ.π ((d⁻¹) ^ N) y) :=
  nf_e hA fun t ht => hy t fun p => (ht p).trans (pow_le_one₀ (norm_nonneg _) hϖ.1.le)

theorem U_e {y : ρ.Y} (hy : IsFixedByIntegralRadical ρ nn y) (hb : IsResidueRepresentativeSystem b) :
    ContractingOperatorEnd ρ nn d b (ρ.π d⁻¹ y) = (Fintype.card ι : ℂ) • y := by
  simp only [contractingOperatorEnd_apply, pp, mul_inv_cancel_right]
  rw [Finset.sum_congr rfl fun i _ => hy _ (hb.1 i)]
  simp [Nat.cast_smul_eq_nsmul]

theorem U_pow_e (hA : RadicalContractionRelations nn d ϖ) (hb : IsResidueRepresentativeSystem b) (hϖ : GT.Unif ϖ) {y : ρ.Y} (hy : IsFixedByIntegralRadical ρ nn y) (N : ℕ) :
    (ContractingOperatorEnd ρ nn d b ^ N) (ρ.π ((d⁻¹) ^ N) y) = ((Fintype.card ι : ℂ) ^ N) • y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ (ContractingOperatorEnd ρ nn d b), Module.End.mul_apply, pow_succ', ← pp, U_e (nf_e' hA hϖ hy N) hb, map_smul, ih,
      smul_smul, pow_succ']

theorem U_pow_eig {y : ρ.Y} {a : ℂ} (hy : ContractingOperatorEnd ρ nn d b y = a • y) (m : ℕ) : (ContractingOperatorEnd ρ nn d b ^ m) y = (a ^ m) • y := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Module.End.mul_apply, hy, map_smul, ih, smul_smul, pow_succ']

theorem kill [Fintype P] (hA : RadicalContractionRelations nn d ϖ) (hu : IsUltrametricField k) (hb : IsResidueRepresentativeSystem b) (hϖ : GT.Unif ϖ) {ε : ℝ} (hε : 0 < ε) {y : ρ.Y}
    (hy : ∀ t : P → k, (∀ p, ‖t p‖ < ε) → ρ.π (nn t) y = y) (x : P → k) :
    ∃ N : ℕ, ∀ m ≥ N, (ContractingOperatorEnd ρ nn d b ^ (2 * m)) (ρ.π ((d⁻¹) ^ m) (ρ.π (nn x) y - y)) = 0 := by
  have hC : 0 < ∑ p, ‖x p‖ + 1 := by positivity
  obtain ⟨N₁, h₁⟩ := pow_small hϖ hε
  obtain ⟨N₂, h₂⟩ := pow_small hϖ (inv_pos.2 hC)
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  have hz : IsFixedByIntegralRadical ρ nn (ρ.π ((d⁻¹) ^ m) y) :=
    nf_e hA fun t ht => hy t fun p => (ht p).trans_lt (h₁ m (le_of_max_le_left hm))
  have hz' := nf_U_pow hA hu hb hϖ hz (2 * m)
  have hm0 := pow_ne_zero m ϖ.ne_zero
  have he : (d⁻¹) ^ m * nn x = nn ((((ϖ : k) ^ m)⁻¹) • x) * (d⁻¹) ^ m := by
    rw [n_epow hA, smul_smul, mul_inv_cancel₀ hm0, one_smul]
  rw [map_sub, map_sub, pp, he, ← pp, contractingOperatorEnd_pow_unipotent hA]
  have hx : Ball (((ϖ : k) ^ (2 * m)) • (((ϖ : k) ^ m)⁻¹) • x) := by
    intro p
    have h3 : ((ϖ : k) ^ (2 * m)) * (((ϖ : k) ^ m)⁻¹ * x p) = (ϖ : k) ^ m * x p := by
      rw [two_mul, pow_add]
      field_simp
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h3, norm_mul, norm_pow]
    have h4 := h₂ m (le_of_max_le_right hm)
    have h6 : ‖x p‖ ≤ ∑ p, ‖x p‖ + 1 := by
      have := Finset.single_le_sum (f := fun p => ‖x p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)
      linarith
    calc ‖(ϖ : k)‖ ^ m * ‖x p‖ ≤ (∑ p, ‖x p‖ + 1)⁻¹ * (∑ p, ‖x p‖ + 1) :=
          mul_le_mul h4.le h6 (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ hC.ne'
  rw [hz' _ hx, sub_self]

theorem card_ne (hb : IsResidueRepresentativeSystem b) : (Fintype.card ι : ℂ) ≠ 0 := by
  have : Nonempty ι := ⟨(hb.2 0 fun p => by simp).exists.choose⟩
  exact_mod_cast Fintype.card_ne_zero

theorem not_mem [Fintype P] (hA : RadicalContractionRelations nn d ϖ) (hu : IsUltrametricField k) (hb : IsResidueRepresentativeSystem b) (hϖ : GT.Unif ϖ)
    (hsm : ∀ ξ : ρ.Y, ∃ ε : ℝ, 0 < ε ∧ ∀ t : P → k, (∀ p, ‖t p‖ < ε) → ρ.π (nn t) ξ = ξ)
    {y : ρ.Y} (hy0 : y ≠ 0) (hy : IsFixedByIntegralRadical ρ nn y) {c : ℂ} (hc : c ≠ 0) (hU : ContractingOperatorEnd ρ nn d b y = c • y) :
    y ∉ W ρ nn := by
  intro hW
  have key : ∀ s ∈ W ρ nn, ∃ N : ℕ, ∀ m ≥ N, (ContractingOperatorEnd ρ nn d b ^ (2 * m)) (ρ.π ((d⁻¹) ^ m) s) = 0 := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s h =>
      obtain ⟨u, y', rfl⟩ := h
      obtain ⟨ε, hε, h⟩ := hsm y'
      exact kill hA hu hb hϖ hε h u
    | zero => exact ⟨0, fun m _ => by simp⟩
    | add s t _ _ h₁ h₂ =>
      obtain ⟨N₁, h₁⟩ := h₁
      obtain ⟨N₂, h₂⟩ := h₂
      refine ⟨max N₁ N₂, fun m hm => ?_⟩
      rw [map_add, map_add, h₁ m (le_of_max_le_left hm), h₂ m (le_of_max_le_right hm), add_zero]
    | smul c s _ h =>
      obtain ⟨N, h⟩ := h
      exact ⟨N, fun m hm => by rw [map_smul, map_smul, h m hm, smul_zero]⟩
  obtain ⟨N, hN⟩ := key y hW
  have h0 := hN (N + 1) (by omega)
  rw [two_mul, pow_add, Module.End.mul_apply, U_pow_e hA hb hϖ hy, map_smul, U_pow_eig hU, smul_smul] at h0
  rcases smul_eq_zero.1 h0 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero _ (card_ne hb))
    · exact hc (pow_eq_zero_iff (by omega) |>.1 h)
  · exact hy0 h

theorem mod_W (hb : IsResidueRepresentativeSystem b) {y : ρ.Y} {c : ℂ} (hU : ContractingOperatorEnd ρ nn d b y = c • y) :
    ρ.π d y - (c / (Fintype.card ι : ℂ)) • y ∈ W ρ nn := by
  have hq := card_ne hb
  have h1 : ρ.π d y - (c / (Fintype.card ι : ℂ)) • y =
      (Fintype.card ι : ℂ)⁻¹ • ∑ i, -(ρ.π (nn (b i)) (ρ.π d y) - ρ.π d y) := by
    have h2 : ∑ i, -(ρ.π (nn (b i)) (ρ.π d y) - ρ.π d y) = (Fintype.card ι : ℂ) • ρ.π d y - c • y := by
      rw [← hU, contractingOperatorEnd_apply]
      simp only [neg_sub, Finset.sum_sub_distrib, pp]
      simp [Nat.cast_smul_eq_nsmul]
    rw [h2, smul_sub, smul_smul, inv_mul_cancel₀ hq, one_smul, smul_smul, div_eq_inv_mul]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    Submodule.neg_mem _ (Submodule.subset_span ⟨_, _, rfl⟩))
end UnipotentHeckeOperator
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace UnipotentHeckeOperator
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
section ring
variable {A : Type} [CommRing A] {n i : ℕ}

theorem blk_add (x y : Blk n i → A) : blk (x + y) = blk x + blk y := by
  ext a b
  by_cases h : a.val < i ∧ i ≤ b.val <;> simp [blk, h]

theorem blk_zero : blk (0 : Blk n i → A) = 0 := by
  ext a b
  simp [blk]

theorem uni_add (x y : Blk n i → A) : (uni x : GL (Fin n) A) * uni y = uni (x + y) := by
  apply Units.ext
  show (1 + blk x) * (1 + blk y) = 1 + blk (x + y)
  rw [blk_add, mul_add, add_mul, add_mul, blk_mul]
  simp [add_assoc]

theorem uni_zero : (uni (0 : Blk n i → A) : GL (Fin n) A) = 1 := by
  apply Units.ext
  show 1 + blk (0 : Blk n i → A) = 1
  rw [blk_zero, add_zero]

theorem blockScalarDiagonal_mul_unipotentOfBlock (t : Aˣ) (x : Blk n i → A) :
    (blockScalarDiagonal i t : GL (Fin n) A) * uni x = uni ((t : A) • x) * blockScalarDiagonal i t := by
  apply Units.ext
  show diagonal (fun a : Fin n => if a.val < i then (t : A) else 1) * (1 + blk x) =
    (1 + blk ((t : A) • x)) * diagonal (fun a : Fin n => if a.val < i then (t : A) else 1)
  ext a b
  rw [mul_add, add_mul, mul_one, one_mul, Matrix.add_apply, Matrix.add_apply, diagonal_mul, mul_diagonal]
  congr 1
  by_cases h : a.val < i ∧ i ≤ b.val
  · have hb : ¬ b.val < i := not_lt.2 h.2
    simp [blk, h, hb]
  · simp [blk, h]
end ring

theorem uni_cont {k : Type} [NormedField k] {n i : ℕ} : Continuous (uni : (Blk n i → k) → GL (Fin n) k) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun a b => ?_
    show Continuous fun x : Blk n i → k => (1 + blk x : Matrix (Fin n) (Fin n) k) a b
    by_cases h : a.val < i ∧ i ≤ b.val <;> simp [blk, h, Matrix.add_apply] <;> fun_prop
  · refine continuous_matrix fun a b => ?_
    show Continuous fun x : Blk n i → k => (1 - blk x : Matrix (Fin n) (Fin n) k) a b
    by_cases h : a.val < i ∧ i ≤ b.val <;> simp [blk, h, Matrix.sub_apply] <;> fun_prop

theorem ball_of_open {k P X : Type} [NormedField k] [Fintype P] [TopologicalSpace X] {S : Set X} (hS : IsOpen S)
    {c : (P → k) → X} (hc : Continuous c) (h0 : c 0 ∈ S) : ∃ ε : ℝ, 0 < ε ∧ ∀ t, (∀ p, ‖t p‖ < ε) → c t ∈ S := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((hS.preimage hc).mem_nhds (show (0 : P → k) ∈ c ⁻¹' S from h0))
  exact ⟨ε, hε, fun t ht => h (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro p
    simpa using ht p)⟩

theorem reps_pi {k P ι₀ : Type} [NormedField k] {b₀ : ι₀ → k} (h : GT.Reps b₀) :
    IsResidueRepresentativeSystem (ι := P → ι₀) (P := P) fun f p => b₀ (f p) := by
  refine ⟨fun f p => h.1 _, fun x hx => ?_⟩
  choose g hg using fun p => (h.2 (x p) (hx p)).exists
  exact ⟨g, hg, fun f hf => funext fun p => (h.2 (x p) (hx p)).unique (hf p) (hg p)⟩

theorem card_blk {n i : ℕ} (hi : i ≤ n) : Fintype.card (Blk n i) = i * (n - i) := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivProd (p := fun a : Fin n => a.val < i)
    (q := fun b : Fin n => i ≤ b.val)), Fintype.card_prod]
  have h1 : Fintype.card {a : Fin n // a.val < i} = i := Fintype.card_fin_lt_of_le hi
  have h2 : Fintype.card {a : Fin n // i ≤ a.val} = n - i := by
    have := Fintype.card_subtype_compl (fun a : Fin n => a.val < i)
    simp only [not_lt, Fintype.card_fin, h1] at this
    exact this
  rw [h1, h2]
end UnipotentHeckeOperator
open UnipotentHeckeOperator
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)

theorem jacquetContractingOperatorEigenvalueBound_holds : JacquetContractingOperatorEigenvalueBound := by
  intro K _ _ n v ρ hsm hJ i c hi hin ⟨y, hy0, hfix, ϖ, hϖ, hU⟩
  by_cases hc : c = 0
  · subst hc
    simp only [norm_zero]
    positivity
  obtain ⟨hcard, hun, hO, ⟨hfin, hrep⟩, -⟩ := GT.locF K v
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hb₀ : GT.Reps fun b : 𝓞 K ⧸ v.asIdeal => algebraMap (𝓞 K) (Fv K v) b.out := hrep
  have hb := reps_pi (P := Blk n i) hb₀
  have hA : RadicalContractionRelations (uni : (Blk n i → Fv K v) → GLv (Fin n) v) (blockScalarDiagonal i ϖ) ϖ := ⟨uni_add, uni_zero, blockScalarDiagonal_mul_unipotentOfBlock ϖ⟩
  have hu := GT.PrincipalSeriesHeckeU.UM_completion_of_locF GT.locF K v
  have hϖ' : GT.Unif ϖ := (hun ϖ).2.2 hϖ
  have hNF : IsFixedByIntegralRadical ρ uni y := fun x hx => hfix fun p => ⟨x p, ((hO _).1).1 (hx p)⟩
  have hU' : ContractingOperatorEnd ρ uni (blockScalarDiagonal i ϖ) (fun (f : Blk n i → 𝓞 K ⧸ v.asIdeal) p => algebraMap (𝓞 K) (Fv K v) (f p).out) y = c • y := by
    rw [contractingOperatorEnd_apply, ← hU, finsum_eq_sum_of_fintype]
  have hsm' : ∀ ξ : ρ.Y, ∃ ε : ℝ, 0 < ε ∧ ∀ t : Blk n i → Fv K v, (∀ p, ‖t p‖ < ε) → ρ.π (uni t) ξ = ξ := fun ξ =>
    ball_of_open (hsm ξ) uni_cont (by simp [uni_zero])
  have hnm : y ∉ JacquetModuleKernel ρ i := not_mem hA hu hb hϖ' hsm' hy0 hNF hc hU'
  have hJ' := hJ i hi hin ϖ hϖ y _ hnm (mod_W hb hU')
  have hQ : (0 : ℝ) < q v := by
    have h := hcard _ _ hb₀
    have h' : 0 < Fintype.card (𝓞 K ⧸ v.asIdeal) := by
      have := (card_ne hb)
      have : Nonempty (𝓞 K ⧸ v.asIdeal) := ⟨0⟩
      exact Fintype.card_pos
    show (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ)
    rw [← h]
    exact_mod_cast h'
  have hC : ((Fintype.card (Blk n i → 𝓞 K ⧸ v.asIdeal) : ℕ) : ℂ) = ((q v ^ (i * (n - i)) : ℝ) : ℂ) := by
    rw [Fintype.card_fun, card_blk hin.le, hcard _ _ hb₀]
    simp [q]
  rw [hC, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hJ'
  have hs : 0 < √(q v) ^ (i * (n - i)) := pow_pos (Real.sqrt_pos.2 hQ) _
  have hss : q v ^ (i * (n - i)) = √(q v) ^ (i * (n - i)) * √(q v) ^ (i * (n - i)) := by
    rw [← mul_pow, Real.mul_self_sqrt hQ.le]
  rw [hss] at hJ'
  have h3 : ‖c‖ / (√(q v) ^ (i * (n - i)) * √(q v) ^ (i * (n - i))) * √(q v) ^ (i * (n - i)) =
      ‖c‖ / √(q v) ^ (i * (n - i)) := by
    field_simp
  rw [h3] at hJ'
  exact (div_le_one hs).1 hJ'
end RamanujanSelberg
end
end
