import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.LevelComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.VanishingMoments
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SmoothSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Majorant
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.PartialWhittaker
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
open CellEstimates (SIntegerRing₂ PrimeTo nrm cond den Omega Loc)
variable {K : Type} [Field K] [NumberField K]
abbrev Arch (K : Type) [Field K] (n : ℕ) := Fin n → ArchimedeanCompletionProduct K
abbrev SemilocalVectorSpace (S : Finset (Pl K)) (n : ℕ) := Arch K n × Loc S n
def emb (S : Finset (Pl K)) {n : ℕ} (r : Fin n → K) : SemilocalVectorSpace S n :=
  (fun i => (φK K (r i)).1, fun i v => toV v.1 (r i))
def Balanced (C₀ : ℝ) (D : 𝓞 K) : Prop := ∀ w : InfinitePlace K,
  C₀⁻¹ * nrm D ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤ w (D : K) ∧ w (D : K) ≤ C₀ * nrm D ^ ((Module.finrank ℚ K : ℝ)⁻¹)
def box (S : Finset (Pl K)) (n i₀ : ℕ) (Λ : ℝ) : Set (SemilocalVectorSpace S n) := {x | ‖x.1‖ ≤ Λ ∧ x.2 ∈ Omega S n i₀}
def Prop44 (S : Finset (Pl K)) (n : ℕ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → K) → P → ℂ) (C₀ C₂ C₃ : ℝ) (i₀ k₀ : ℕ) (ς b'' C M : ℝ) : Prop :=
  ∀ (D ν : 𝓞 K) (Y : ℝ), PrimeTo S D → Balanced C₀ D → PrimeTo S ν → nrm ν ≤ nrm D → 1 ≤ Y →
    ∃ (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) (G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → P → ℂ),
      (∀ θ ∈ Θ, IsOfFinOrder θ) ∧
      (∀ θ ∈ Θ, Continuous (Function.uncurry (G θ))) ∧
      (∀ θ ∈ Θ, ∀ x₂ p, ContDiff ℝ k₀ fun x₁ => G θ (x₁, x₂) p) ∧
      (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ ζ : Fin n → SIntegerRing₂ S,
        emb S (fun i => (ζ i : K) / D) ∈ box S n i₀ Λ →
        ‖c (fun i => (ζ i : K) / D) p - ∑ θ ∈ Θ, θ ζ * G θ (emb S fun i => (ζ i : K) / D) p‖
          ≤ C * Λ ^ M * (nrm D ^ b'' * (Y ^ (-ς / 2) + nrm D ^ (-ς)))) ∧
      (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∃ B : AddChar (Fin n → SIntegerRing₂ S) ℂ → ℝ,
        (∀ θ ∈ Θ, ∀ k ≤ k₀, ∀ x ∈ box S n i₀ Λ,
          ‖iteratedFDeriv ℝ k (fun x₁ => G θ (x₁, x.2) p) x.1‖ ≤ B θ) ∧
        ∑ θ ∈ Θ, B θ ≤ C * Λ ^ M * nrm D ^ b'') ∧
      (∀ θ ∈ Θ, ∃ β : Matrix (Fin n) (Fin n) K, den S ((ν : K) • β) ≤ cond θ ∧
        (Ideal.absNorm (den S β) : ℝ) ≤ C₂ * Y) ∧
      (∀ θ ∈ Θ, ∀ x₁ p, ∀ x₂ ∈ Omega S n i₀, ∀ x₂' ∈ Omega S n i₀,
        (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ (C₃ * Y)⁻¹) → G θ (x₁, x₂) p = G θ (x₁, x₂') p)
def Prop46 (S : Finset (Pl K)) (n : ℕ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → K) → P → ℂ) (M : ℝ) : Prop :=
  ∃ Cx : SemilocalVectorSpace S n → P → ℂ, Continuous (Function.uncurry Cx) ∧
    (∀ r p, Cx (emb S r) p = c r p) ∧ ∃ C : ℝ, ∀ x p, ‖Cx x p‖ ≤ C * (2 + ‖x.1‖ + sz p) ^ M
def TStep : Prop := ∀ (n d n₀ : ℕ) (b'' : ℝ), 1 ≤ n → 0 ≤ b'' → ∃ (k₀ : ℕ) (ς₁ : ℝ), ∀ ς ≥ ς₁, ∀ M ≥ (0 : ℝ),
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)), Module.finrank ℚ K = d → S.card = n₀ →
  ∃ C₀ : ℝ, ∀ (P : Type) [TopologicalSpace P] (sz : P → ℝ) (c : (Fin n → K) → P → ℂ) (C₂ C₃ : ℝ) (i₀ : ℕ) (C : ℝ),
    Continuous sz → (∀ p, 0 ≤ sz p) → 1 ≤ C₃ → (∀ r p, c r p ≠ 0 → (emb S r).2 ∈ Omega S n i₀) →
    Prop44 S n sz c C₀ C₂ C₃ i₀ k₀ ς b'' C M → Prop46 S n sz c M
def semilocalAddChar (S : Finset (Pl K)) (χ : AddChar (AdeleRingProduct K) ℂ) (x₁ : ArchimedeanCompletionProduct K) (x₂ : (v : S) → Fv K v.1) : ℂ :=
  χ (x₁, ∑ v : S, AutomorphicRepresentationsGL.upd v.1 0 (x₂ v))
def semilocalAddCharRational (S : Finset (Pl K)) (χ : AddChar (AdeleRingProduct K) ℂ) (q : K) : ℂ := semilocalAddChar S χ (φK K q).1 fun v => toV v.1 q
def IsTrivialOnIntegralOutside (S : Finset (Pl K)) (χ : AddChar (AdeleRingProduct K) ℂ) : Prop :=
  ∀ y : AutomorphicRepresentationsGL.FiniteAdeles₄ K, (∀ v ∈ S, AutomorphicRepresentationsGL.ev v y = 0) → (∀ v, ‖AutomorphicRepresentationsGL.ev v y‖ ≤ 1) → χ (0, y) = 1
def nA {ι : Type} [Fintype ι] (x : ι → K) : ℝ := ‖fun i => ((φK K (x i)).1 : ArchimedeanCompletionProduct K)‖
def Cells (S : Finset (Pl K)) (n : ℕ) (χ : AddChar (AdeleRingProduct K) ℂ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → K) → P → ℂ) (i₀ : ℕ) (ς b'' C M : ℝ) : Prop :=
  ∀ D ν : 𝓞 K, PrimeTo S D → PrimeTo S ν → nrm ν ≤ nrm D →
    ∃ (I : Type) (wt δ : I → ℝ) (t : I → P → ℂ) (f β : I → Fin n → K) (m : I → ℕ),
      (∀ i, 0 ≤ wt i) ∧ Summable wt ∧ ∑' i, wt i ≤ C ∧ (∀ i, Continuous (t i)) ∧
      (∀ i, 1 ≤ δ i ∧ 1 ≤ m i ∧ (m i : ℝ) ≤ C * δ i ∧ (∀ j, (m i : K) ^ 2 * β i j ∈ SIntegerRing₂ S) ∧
        ∀ j, ∀ v ∈ S, ‖toV v (f i j)‖ ≤ C * δ i) ∧
      (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ i,
        ‖t i p‖ ≤ Λ ^ M * nrm D ^ b'' * wt i * (δ i * max 1 (nA (f i))) ^ (-ς)) ∧
      ∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ ζ : Fin n → SIntegerRing₂ S, emb S (fun j => (ζ j : K) / D) ∈ box S n i₀ Λ →
        ‖c (fun j => (ζ j : K) / D) p - ∑' i, semilocalAddCharRational S χ (∑ j, (ζ j : K) / D * f i j) *
          semilocalAddCharRational S χ (ν * ∑ j, (ζ j : K) * β i j) * t i p‖ ≤ C * Λ ^ M * nrm D ^ (b'' - ς)
def TCells : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)) (n : ℕ)
  (χ : AddChar (AdeleRingProduct K) ℂ) (P : Type) [TopologicalSpace P] (sz : P → ℝ) (c : (Fin n → K) → P → ℂ) (i₀ k₀ : ℕ)
  (ς b'' C M C₀ : ℝ), LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ → IsTrivialOnIntegralOutside S χ → Continuous sz → 2 * (k₀ : ℝ) ≤ ς → 0 ≤ M →
  Cells S n χ sz c i₀ ς b'' C M →
  ∃ C₂ C₃ C' : ℝ, 1 ≤ C₃ ∧ Prop44 S n sz c C₀ C₂ C₃ i₀ k₀ (ς / Module.finrank ℚ K) b'' C' M
def hf (S : Finset (Pl K)) {ι : Type} [Fintype ι] (x : ι → K) : ℝ :=
  ∏ᶠ v : SymplecticTransfer.Pf K S, max 1 ‖fun i => toV v.1 (x i)‖
def CommonDenominatorHeightBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)) (ι : Type) [Fintype ι] (x : ι → K),
  1 ≤ hf S x ∧ ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ hf S x ∧ ∀ i, (m : K) * x i ∈ SIntegerRing₂ S
def NorthcottSummable : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι],
  Summable fun x : ι → K => (hf ∅ x * max 1 (nA x)) ^ (-(3 * Module.finrank ℚ K * Fintype.card ι + 3 : ℝ))
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.P
open CellEstimates
open AdelicSymplecticBasics (toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)
variable {F : Type} [Field F] [NumberField F]

def φ : F →+* ArchimedeanCompletionProduct F := (RingHom.fst _ _).comp (φK F)
theorem φ_eq (x : F) : (φK F x).1 = φ x := rfl
theorem absv_eq_norm (v : FinitePrime F) (x : F) : finitePlaceAbs₂ v x = ‖toV v x‖ := CellEstimates.finitePlaceAbs_eq_norm_embedding v x
theorem norm_φ_le {x : F} {r : ℝ} (hr : 0 ≤ r) (h : ∀ w : InfinitePlace F, w x ≤ r) : ‖φ x‖ ≤ r := by
  refine max_le ((pi_norm_le_iff_of_nonneg hr).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg hr).2 fun w => ?_)
  · exact (norm_embedding_of_isReal w.2 x).trans_le (h _)
  · exact (norm_embedding_eq w.1 x).trans_le (h _)
theorem le_norm_φ (x : F) (w : InfinitePlace F) : w x ≤ ‖φ x‖ := by
  rcases w.isReal_or_isComplex with h | h
  · exact (norm_embedding_of_isReal h x).ge.trans ((norm_le_pi_norm (φ x).1 ⟨w, h⟩).trans (norm_fst_le _))
  · exact (norm_embedding_eq w x).ge.trans ((norm_le_pi_norm (φ x).2 ⟨w, h⟩).trans (norm_snd_le _))
theorem dir_prod (x : 𝓞 F) : ∏ w : InfinitePlace F, w (x : F) ^ w.mult = nrm x := by
  rw [prod_eq_abs_norm (x : F), ← Algebra.coe_norm_int, nrm]
  simp
theorem nrm_le (a : 𝓞 F) : nrm a ≤ ‖φ (a : F)‖ ^ Module.finrank ℚ F := by
  rw [← dir_prod, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) (le_norm_φ _ w) _

theorem exists_rbasis : ∃ B : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ (ArchimedeanCompletionProduct F),
    ∀ i, B i = φ ((RingOfIntegers.basis F i : 𝓞 F) : F) :=
  ⟨mixedEmbedding.latticeBasis F, fun i => by
    rw [mixedEmbedding.latticeBasis_apply, integralBasis_apply]; rfl⟩

theorem exists_near_int : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ArchimedeanCompletionProduct F, ∃ a : 𝓞 F, ‖φ (a : F) - x‖ ≤ C := by
  obtain ⟨B, hB⟩ := exists_rbasis (F := F)
  refine ⟨1 + ∑ i, ‖B i‖, by simp [Finset.sum_nonneg], fun x => ?_⟩
  refine ⟨∑ i, ⌊B.repr x i⌋ • RingOfIntegers.basis F i, ?_⟩
  have h2 : φ ((∑ i, ⌊B.repr x i⌋ • RingOfIntegers.basis F i : 𝓞 F) : F) =
      ∑ i, (⌊B.repr x i⌋ : ℝ) • B i := by
    simp only [hB, RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [h2]
  conv_lhs => arg 1; arg 2; rw [← B.sum_repr x]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (le_add_of_nonneg_left zero_le_one))
  rw [← sub_smul, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_le]; constructor <;>
    linarith [Int.floor_le (B.repr x i), Int.lt_floor_add_one (B.repr x i)]

theorem exists_near_rep : ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Ideal (𝓞 F)), I ≠ ⊥ → ∀ (b : 𝓞 F)
    (x : ArchimedeanCompletionProduct F), ∃ a : 𝓞 F, a - b ∈ I ∧ ‖φ (a : F) - x‖ ≤ C * Ideal.absNorm I := by
  obtain ⟨C, hC, h⟩ := exists_near_int (F := F)
  refine ⟨C, hC, fun I hI b x => ?_⟩
  have hN := one_le_absNorm hI
  obtain ⟨a, ha⟩ := h ((Ideal.absNorm I : ℝ)⁻¹ • (x - φ (b : F)))
  refine ⟨b + Ideal.absNorm I * a, by simpa using I.mul_mem_right a (Ideal.absNorm_mem I), ?_⟩
  have : φ ((b + Ideal.absNorm I * a : 𝓞 F) : F) - x =
      (Ideal.absNorm I : ℝ) • (φ (a : F) - (Ideal.absNorm I : ℝ)⁻¹ • (x - φ (b : F))) := by
    have : (Ideal.absNorm I : ℝ) ≠ 0 := by linarith
    rw [smul_sub, smul_inv_smul₀ this, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_natCast]; ring
  rw [this, norm_smul, Real.norm_natCast, mul_comm]
  gcongr

theorem dir_log : ∃ R : ℝ, 0 ≤ R ∧ ∀ D : 𝓞 F, D ≠ 0 → ∃ u : (𝓞 F)ˣ,
    ∀ w : InfinitePlace F, |Real.log (w (((u : 𝓞 F) * D : 𝓞 F) : F)) -
      Real.log (nrm D) / Module.finrank ℚ F| ≤ R := by
  classical
  obtain ⟨R, hR, h⟩ := dir_lattice (F := F)
  refine ⟨R + Fintype.card {w : InfinitePlace F // w ≠ w₀} * R, by positivity, fun D hD => ?_⟩
  obtain ⟨u, hu⟩ := h fun w => w.1.mult * (Real.log (w.1 (D : F)) - Real.log (nrm D) / Module.finrank ℚ F)
  refine ⟨u, ?_⟩
  set f : InfinitePlace F → ℝ := fun w => w.mult * (Real.log (w (((u : 𝓞 F) * D : 𝓞 F) : F)) -
      Real.log (nrm D) / Module.finrank ℚ F) with hf
  have hDF : (D : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hD
  have huF : ((u : 𝓞 F) : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 u.ne_zero
  have huD : (((u : 𝓞 F) * D : 𝓞 F) : F) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.2 (mul_ne_zero u.ne_zero hD)
  have h1 : ∀ w : {w : InfinitePlace F // w ≠ w₀}, |f w.1| ≤ R := by
    intro w
    have := (norm_le_pi_norm _ w).trans hu
    rw [Pi.add_apply, logEmbedding_component, Real.norm_eq_abs] at this
    have e : w.1 (((u : 𝓞 F) * D : 𝓞 F) : F) = w.1 ((u : 𝓞 F) : F) * w.1 (D : F) := by
      rw [← map_mul]; simp
    refine le_of_eq_of_le (congrArg _ ?_) this
    simp only [hf]
    rw [e, Real.log_mul (pos_iff.2 huF).ne' (pos_iff.2 hDF).ne']
    change _ = _ + _ * Real.log (w.1 ((u : 𝓞 F) : F))
    ring
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h2 : ∑ w, f w = 0 := by
    simp only [hf, mul_sub, Finset.sum_sub_distrib, ← Real.log_pow]
    rw [← Real.log_prod fun w _ => (pow_pos (pos_iff.2 huD) _).ne', dir_prod, dir_nrm_unit,
      ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq]
    field_simp
    ring
  intro w
  refine le_trans (b := |f w|) ?_ ?_
  · simp only [hf]
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) one_le_mult
  by_cases hw : w = w₀
  · subst hw
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at h2
    have : f w₀ = -∑ w : {w : InfinitePlace F // w ≠ w₀}, f w.1 := by linarith
    rw [this, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ R fun w _ => h1 w).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    linarith
  · have := h1 ⟨w, hw⟩
    have h3 : (0 : ℝ) ≤ Fintype.card {w : InfinitePlace F // w ≠ w₀} * R := by positivity
    linarith

variable (F) in
theorem dirichlet : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ D : 𝓞 F, D ≠ 0 → ∃ u : (𝓞 F)ˣ, Balanced C₀ ((u : 𝓞 F) * D) := by
  obtain ⟨R, hR, h⟩ := dir_log (F := F)
  refine ⟨Real.exp R, Real.one_le_exp hR, fun D hD => ?_⟩
  obtain ⟨u, hu⟩ := h D hD
  refine ⟨u, fun w => ?_⟩
  have h1 := hu w
  have hpos : 0 < w (((u : 𝓞 F) * D : 𝓞 F) : F) :=
    pos_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 (mul_ne_zero u.ne_zero hD))
  have hN := nrm_pos hD
  rw [abs_le] at h1
  rw [dir_nrm_unit, Real.rpow_def_of_pos hN, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_log hpos, Real.exp_le_exp, Real.exp_le_exp, ← div_eq_mul_inv]
  constructor <;> linarith [h1.1, h1.2]

theorem norm_inv_le_of_balanced {C₀ : ℝ} {D : 𝓞 F} (hC : 1 ≤ C₀) (hD : D ≠ 0) (h : Balanced C₀ D) :
    ‖φ (D : F)⁻¹‖ ≤ C₀ * (nrm D ^ (Module.finrank ℚ F : ℝ)⁻¹)⁻¹ := by
  have := nrm_pos hD
  refine norm_φ_le (by positivity) fun w => ?_
  rw [map_inv₀, ← inv_inv C₀, ← mul_inv]
  exact inv_anti₀ (by positivity) (h w).1

def BalancedSmoothFamilyBound (S : Finset (FinitePrime F)) (n : ℕ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → F) → P → ℂ) (C₀ C₃ : ℝ) (i₀ K : ℕ) (ε b'' C M : ℝ) : Prop :=
  ∀ D : 𝓞 F, PrimeTo S D → Balanced C₀ D → ∃ G : SemilocalVectorSpace S n → P → ℂ,
    Continuous (Function.uncurry G) ∧ (∀ x₂ p, ContDiff ℝ K fun x₁ => G (x₁, x₂) p) ∧
    (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ ζ : Fin n → SIntegerRing₂ S,
      emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
      ‖c (fun i => (ζ i : F) / D) p - G (emb S fun i => (ζ i : F) / D) p‖ ≤ C * Λ ^ M * (nrm D)⁻¹) ∧
    (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ k ≤ K, ∀ x ∈ box S n i₀ Λ,
      ‖iteratedFDeriv ℝ k (fun x₁ => G (x₁, x.2) p) x.1‖ ≤ C * Λ ^ M * nrm D ^ b'') ∧
    (∀ x₁ p, ∀ x₂ ∈ Omega S n i₀, ∀ x₂' ∈ Omega S n i₀,
      (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ (C₃ * nrm D ^ ε)⁻¹) → G (x₁, x₂) p = G (x₁, x₂') p)

def StStep1 : Prop :=
  ∀ (n d n₀ : ℕ) (b'' : ℝ), 1 ≤ n → 0 ≤ b'' → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∃ (K₀ : ℕ) (ς₁ : ℝ), ∀ K ≥ K₀, ∀ ς ≥ ς₁, ∀ M ≥ (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → S.card = n₀ → ∀ (P : Type) [TopologicalSpace P] (sz : P → ℝ)
      (c : (Fin n → F) → P → ℂ) (C₀ C₂ C₃ : ℝ) (i₀ : ℕ) (C : ℝ), 1 ≤ C₀ → 1 ≤ C₃ →
      Prop44 S n sz c C₀ C₂ C₃ i₀ K ς b'' C M → ∃ C', BalancedSmoothFamilyBound S n sz c C₀ C₃ i₀ K ε b'' C' M

def StStep2 : Prop :=
  ∀ (n d n₀ : ℕ) (b'' : ℝ), 1 ≤ n → 0 ≤ b'' → ∃ (ε₀ : ℝ) (K₀ : ℕ), 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ K ≥ K₀, ∀ M ≥ (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → S.card = n₀ → ∀ (P : Type) [TopologicalSpace P] (sz : P → ℝ)
      (c : (Fin n → F) → P → ℂ) (C₀ C₃ : ℝ) (i₀ : ℕ) (C : ℝ), Continuous sz → (∀ p, 0 ≤ sz p) →
      1 ≤ C₀ → (∀ D : 𝓞 F, D ≠ 0 → ∃ u : (𝓞 F)ˣ, Balanced C₀ ((u : 𝓞 F) * D)) → 1 ≤ C₃ →
      (∀ r p, c r p ≠ 0 → (emb S r).2 ∈ Omega S n i₀) →
      BalancedSmoothFamilyBound S n sz c C₀ C₃ i₀ K ε b'' C M → Prop46 S n sz c M

end UnitaryConverseTheorem.P
end
end
section
open NumberField IsDedekindDomain 
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.P
open CellEstimates
open AdelicSymplecticBasics (toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

theorem exists_nu (S : Finset (FinitePrime F)) (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ θ : AddChar (Fin n → SIntegerRing₂ S) ℂ, θ ≠ 1 → cond θ ≠ ⊥ → ∀ X : ℝ, 1 ≤ X → ∃ ν : 𝓞 F,
      PrimeTo S ν ∧ nrm ν ≤ C * X ^ Module.finrank ℚ F ∧
      ∀ β : Matrix (Fin n) (Fin n) F, den S ((ν : F) • β) ≤ cond θ →
        X < Ideal.absNorm (den S β) := by
  obtain ⟨C, hC, hrep⟩ := exists_near_rep (F := F)
  obtain ⟨_, -, hu⟩ := exists_small_unit S
  obtain ⟨π, hπ, hπ1, -⟩ := hu 2 one_le_two
  have hπv : ∀ v ∈ S, π ∈ v.asIdeal := fun v hv =>
    (absValue_lt_one_iff_mem_asIdeal v π).1 ((hπ1 v hv).trans_lt (by norm_num))
  have hπn := one_le_nrm hπ.1
  refine ⟨(3 * C * nrm π) ^ Module.finrank ℚ F, one_le_pow₀ (by nlinarith), fun θ h1 h0 X hX => ?_⟩
  have hq : (1 : ℝ) < Ideal.absNorm (cond θ) := by
    have h2 : Ideal.absNorm (cond θ) ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.1 h)
    have h3 : Ideal.absNorm (cond θ) ≠ 1 := fun h => cond_ne_top h1 (Ideal.absNorm_eq_one_iff.1 h)
    exact_mod_cast (by omega : 1 < Ideal.absNorm (cond θ))
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hX hq
  obtain ⟨b, hb⟩ := hπ.inv_mod h0
  set I : Ideal (𝓞 F) := cond θ ^ j * Ideal.span {π} with hI
  have hI0 : I ≠ ⊥ := mul_ne_zero (pow_ne_zero _ h0) (by simpa using hπ.1)
  have hIn : (Ideal.absNorm I : ℝ) ≤ X * nrm π := by
    rw [hI, map_mul, map_pow, nrm_eq_absNorm]; push_cast; gcongr
  have hI1 := one_le_absNorm hI0
  obtain ⟨ν, hν, hν1⟩ := hrep I hI0 ((b * π - 1) ^ j) ((2 * (C * Ideal.absNorm I)) • 1)
  have hCI : 0 < C * Ideal.absNorm I := by positivity
  have hx : ‖(2 * (C * Ideal.absNorm I)) • (1 : ArchimedeanCompletionProduct F)‖ = 2 * (C * Ideal.absNorm I) := by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
  have hνd : ν ∈ cond θ ^ j := by
    simpa using add_mem (Ideal.mul_le_left hν) (Ideal.pow_mem_pow hb j)
  refine ⟨ν, ⟨fun h => ?_, fun v hv h => ?_⟩, ?_, fun β hβ => ?_⟩
  · rw [h] at hν1
    simp only [map_zero, zero_sub, norm_neg, RingOfIntegers.coe_eq_algebraMap] at hν1
    linarith
  · have h2 : ν - (b * π - 1) ^ j ∈ v.asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).2 (hπv v hv) (Ideal.mul_le_right hν)
    have h3 : (b * π - 1) ^ j ∈ v.asIdeal := by simpa using sub_mem h h2
    have h4 := sub_mem (Ideal.mul_mem_left _ b (hπv v hv)) (v.isPrime.mem_of_pow_mem _ h3)
    rw [sub_sub_cancel] at h4
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h4)
  · rw [← mul_pow]
    refine (nrm_le ν).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    have := norm_le_norm_add_norm_sub' (φ (ν : F)) ((2 * (C * Ideal.absNorm I)) • 1)
    have h2 : C * Ideal.absNorm I ≤ C * (X * nrm π) := by gcongr
    nlinarith
  · have h2 := le_pow_succ_of_colon (𝔟 := den S β) hνd fun a ha => hβ (mem_den_smul ha)
    refine hj2.trans_le ?_
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 =>
      a2_den_ne_bot β (Ideal.absNorm_eq_zero_iff.1 h0)) (Ideal.absNorm_dvd_absNorm_of_le h2)
    rw [map_pow] at this
    exact_mod_cast this

structure Fam (D : 𝓞 F) (c : (Fin n → F) → ℂ) (i₀ K : ℕ) (Λ E Bt X η₀ : ℝ)
    (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) (G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → ℂ) : Prop where
  smooth : ∀ θ ∈ Θ, ∀ x₂, ContDiff ℝ K fun x₁ => G θ (x₁, x₂)
  approx : ∀ ζ : Fin n → SIntegerRing₂ S, emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
    ‖c (fun i => (ζ i : F) / D) - ∑ θ ∈ Θ, θ ζ * G θ (emb S fun i => (ζ i : F) / D)‖ ≤ E
  deriv : ∃ B : AddChar (Fin n → SIntegerRing₂ S) ℂ → ℝ, (∀ θ ∈ Θ, ∀ k ≤ K, ∀ x ∈ box S n i₀ Λ,
    ‖iteratedFDeriv ℝ k (fun x₁ => G θ (x₁, x.2)) x.1‖ ≤ B θ) ∧ ∑ θ ∈ Θ, B θ ≤ Bt
  cnd : ∀ θ ∈ Θ, cond θ ≠ ⊥ ∧ (Ideal.absNorm (cond θ) : ℝ) ≤ X
  inv : ∀ θ ∈ Θ, ∀ x₁, ∀ x₂ ∈ Omega S n i₀, ∀ x₂' ∈ Omega S n i₀,
    (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ η₀) → G θ (x₁, x₂) = G θ (x₁, x₂')

def archimedeanQuotientEmbedding (S : Finset (FinitePrime F)) (n : ℕ) (D : 𝓞 F) : (Fin n → SIntegerRing₂ S) →+ Arch F n where
  toFun ζ := (emb S fun i => (ζ i : F) / D).1
  map_zero' := by funext i; change φ _ = _; simp
  map_add' x y := by funext i; change φ _ = φ _ + φ _; simp [add_div]

theorem norm_iota_gen {a D : 𝓞 F} {h : ℝ} (h0 : 0 ≤ h)
    (ha : ∀ k, ‖φ ((a : F) * (RingOfIntegers.basis F k : 𝓞 F) / D)‖ ≤ h)
    (k : GenIx F n) : ‖archimedeanQuotientEmbedding S n D (gen S a k)‖ ≤ h := by
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
  change ‖φ ((gen S a k i : F) / D)‖ ≤ h
  by_cases hi : i = k.1
  · subst hi
    simpa only [gen, Pi.single_eq_same, Subalgebra.coe_algebraMap, map_mul (algebraMap (𝓞 F) F),
      ← RingOfIntegers.coe_eq_algebraMap] using ha k.2
  · simpa [gen, Pi.single_eq_of_ne hi] using h0

theorem Fam.shift {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → ℂ}
    (hF : Fam D c i₀ K Λ E Bt X η₀ Θ G) (hD : PrimeTo S D) (hη1 : η₀ ≤ 1) (ζ l : Fin n → SIntegerRing₂ S)
    (hζ : (emb S fun i => (ζ i : F) / D).2 ∈ Omega S n i₀)
    (hl : ∀ i, ∀ v ∈ S, finitePlaceAbs₂ v (l i : F) ≤ η₀)
    (hΛ : ‖(emb S fun i => (ζ i : F) / D).1 + archimedeanQuotientEmbedding S n D l‖ ≤ Λ) :
    ‖c (fun i => ((ζ + l) i : F) / D) - ∑ θ ∈ Θ, θ (ζ + l) *
      G θ ((emb S fun i => (ζ i : F) / D).1 + archimedeanQuotientEmbedding S n D l, (emb S fun i => (ζ i : F) / D).2)‖ ≤ E := by
  have h1 : (emb S fun i => ((ζ + l) i : F) / D).1 =
      (emb S fun i => (ζ i : F) / D).1 + archimedeanQuotientEmbedding S n D l := (archimedeanQuotientEmbedding S n D).map_add ζ l
  have h0 : ∀ i (v : S), finitePlaceAbs₂ v.1 (((ζ + l) i : F) / D - (ζ i : F) / D) ≤ η₀ := by
    intro i v
    rw [← sub_div, finitePlaceAbs₂_div, hD.absValue_eq_one_of_primeTo v.2, div_one]
    simpa using hl i v.1 v.2
  have h3 : ∀ i (v : S), ‖(emb S fun i => ((ζ + l) i : F) / D).2 i v -
      (emb S fun i => (ζ i : F) / D).2 i v‖ ≤ η₀ := by
    intro i v
    have := h0 i v
    rw [absv_eq_norm, map_sub] at this
    exact this
  have h4 : (emb S fun i => ((ζ + l) i : F) / D).2 ∈ Omega S n i₀ := by
    intro i v
    have h5 : finitePlaceAbs₂ v.1 ((ζ i : F) / D) ≤ (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀ := by
      rw [absv_eq_norm]; exact hζ i v
    have h6 : finitePlaceAbs₂ v.1 (((ζ + l) i : F) / D) ≤ (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀ := by
      rw [← sub_add_cancel (((ζ + l) i : F) / D) ((ζ i : F) / D)]
      refine (finitePlaceAbs₂_add_le _ _ _).trans (max_le ((h0 i v).trans (hη1.trans ?_)) h5)
      exact one_le_pow₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.1).le)
    rw [absv_eq_norm] at h6
    exact h6
  have h7 := hF.approx (ζ + l) ⟨by rw [h1]; exact hΛ, h4⟩
  have h8 : ∀ θ ∈ Θ, θ (ζ + l) * G θ (emb S fun i => ((ζ + l) i : F) / D) = θ (ζ + l) *
      G θ ((emb S fun i => (ζ i : F) / D).1 + archimedeanQuotientEmbedding S n D l, (emb S fun i => (ζ i : F) / D).2) :=
    fun θ hθ => by rw [← h1, ← hF.inv θ hθ _ _ h4 _ hζ h3]
  rwa [Finset.sum_congr rfl h8] at h7

theorem step1_core (S : Finset (FinitePrime F)) (n K : ℕ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) (D a : 𝓞 F) (c : (Fin n → F) → ℂ) (i₀ : ℕ) (Λ Λ' E Bt X η₀ h : ℝ)
      (Θ Θ' : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ))
      (G G' : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → ℂ) (θ₀ : AddChar (Fin n → SIntegerRing₂ S) ℂ)
      (ζ : Fin n → SIntegerRing₂ S), 1 ≤ L → PrimeTo S D → SU S a → (∀ v ∈ S, finitePlaceAbs₂ v (a : F) ≤ η₀) →
      0 ≤ η₀ → η₀ ≤ 1 → 0 ≤ h → 0 < X →
      (∀ k, ‖φ ((a : F) * (RingOfIntegers.basis F k : 𝓞 F) / D)‖ ≤ h) →
      Λ + (n * Module.finrank ℚ F : ℕ) * K ^ 2 * L * h ≤ Λ' →
      Fam D c i₀ K Λ' E Bt X η₀ Θ G → Fam D c i₀ K Λ' E Bt X η₀ Θ' G' → θ₀ ∈ Θ → θ₀ ∉ Θ' →
      emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
      ‖G θ₀ (emb S fun i => (ζ i : F) / D)‖ ≤ C * (E + (X ^ 2 / L + L * h) ^ K * Bt) := by
  classical
  obtain ⟨C, hC, H⟩ := avg_family K (n * Module.finrank ℚ F) hK
  refine ⟨2 * C, by positivity, fun L D a c i₀ Λ Λ' E Bt X η₀ h Θ Θ' G G' θ₀ ζ hL hD ha ha1 hη0 hη1
    hh hX ha2 hΛ hF hF' hθ hθ' hζ => ?_⟩
  obtain ⟨ω, H⟩ := H L hL
  let q : Fin (n * Module.finrank ℚ F) ≃ GenIx F n :=
    (Fintype.equivFinOfCardEq card_genIx).symm
  let e : Fin (n * Module.finrank ℚ F) → Fin n → SIntegerRing₂ S := fun j => gen S a (q j)
  have he : ∀ j, ‖archimedeanQuotientEmbedding S n D (e j)‖ ≤ h := fun j => norm_iota_gen hh ha2 _
  set x := emb S (fun i => (ζ i : F) / D) with hx
  have h₀ := hF.cnd θ₀ hθ
  have key : ∀ (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) G, Fam D c i₀ K Λ' E Bt X η₀ Θ G →
      ‖∑ k, ω k * (θ₀ (∑ j, (k j : ℕ) • e j))⁻¹ *
        c (fun i => ((ζ + ∑ j, (k j : ℕ) • e j) i : F) / D) -
        (if θ₀ ∈ Θ then θ₀ ζ * G θ₀ x else 0)‖ ≤ C * (E + (X ^ 2 / L + L * h) ^ K * Bt) := by
    intro Θ G hF
    obtain ⟨B, hB, hBt⟩ := hF.deriv
    refine (H (Arch F n) _ (archimedeanQuotientEmbedding S n D) e h (X ^ 2)⁻¹ E x.1 ζ
      (fun l => c (fun i => ((ζ + l) i : F) / D)) θ₀ Θ (fun θ y => G θ (y, x.2)) B hh
      (by positivity) he (fun θ hθ => hF.smooth θ hθ _) (fun θ hθ i hi y hy => ?_)
      (norm_char h₀.1) (fun θ hθ => norm_char (hF.cnd θ hθ).1) (fun θ hθ hne => ?_)
      (fun k => ?_)).trans ?_
    · refine hB θ hθ i hi (y, x.2) ⟨?_, hζ.2⟩
      have h1 := norm_le_norm_add_norm_sub' y x.1
      have h2 := mem_closedBall_iff_norm.1 hy
      have h3 : ‖x.1‖ ≤ Λ := hζ.1
      change ‖y‖ ≤ Λ'
      linarith
    · obtain ⟨k, hk⟩ := sep_char ha (hF.cnd θ hθ) h₀ hne
      exact ⟨q.symm k, by simpa [e] using hk⟩
    · set l := ∑ j, (k j : ℕ) • e j with hl
      have h2 : ‖archimedeanQuotientEmbedding S n D l‖ ≤ (n * Module.finrank ℚ F : ℕ) * (K ^ 2 * L : ℕ) * h := by
        have := avg_point_mem (fun j => archimedeanQuotientEmbedding S n D (e j)) he k
        simpa only [hl, map_sum, map_nsmul, Nat.cast_smul_eq_nsmul] using this
      refine hF.shift hD hη1 ζ l hζ.2 (fun i v hv => absv_sum_nsmul_le e hη0 v
        (fun j i => absv_gen_le hη0 v (ha1 v hv) _ i) _ i) ?_
      have h3 : ‖x.1‖ ≤ Λ := hζ.1
      have := norm_add_le x.1 (archimedeanQuotientEmbedding S n D l)
      rw [Nat.cast_mul (K ^ 2), Nat.cast_pow, ← mul_assoc] at h2
      linarith
    · have : 1 / (L * (X ^ 2)⁻¹) = X ^ 2 / L := by field_simp
      rw [this]
      gcongr
  have k1 := key Θ G hF
  have k2 := key Θ' G' hF'
  rw [if_pos hθ] at k1
  rw [if_neg hθ', sub_zero] at k2
  have k3 := norm_sub_norm_le (θ₀ ζ * G θ₀ x) (∑ k, ω k * (θ₀ (∑ j, (k j : ℕ) • e j))⁻¹ *
        c (fun i => ((ζ + ∑ j, (k j : ℕ) • e j) i : F) / D))
  rw [norm_sub_rev, norm_mul, norm_char h₀.1, one_mul] at k3
  linarith
end UnitaryConverseTheorem.P
end
end
section
open NumberField IsDedekindDomain 
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.P
open CellEstimates
open AdelicSymplecticBasics (toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

theorem exists_balanced_sUnit (S : Finset (FinitePrime F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∃ a : 𝓞 F, SU S a ∧ (∀ v ∈ S, finitePlaceAbs₂ v (a : F) ≤ Y⁻¹) ∧
      ∀ k, ‖φ ((a : F) * (RingOfIntegers.basis F k : 𝓞 F))‖ ≤ C * Y ^ S.card := by
  obtain ⟨C₀, hC₀, hD⟩ := dirichlet F
  obtain ⟨C, hC, hu⟩ := exists_small_unit S
  obtain ⟨Cb, hCb⟩ := Finite.exists_le fun x : Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
    ‖φ ((RingOfIntegers.basis F x : 𝓞 F) : F)‖
  refine ⟨C₀ * C * |Cb|, by positivity, fun Y hY => ?_⟩
  obtain ⟨a, ha, ha1, ha2⟩ := hu Y hY
  obtain ⟨u, hb⟩ := hD a ha.1
  refine ⟨u * a, (SU.unit u).mul ha, fun v hv => ?_, fun k => ?_⟩
  · push_cast
    rw [finitePlaceAbs₂_mul]
    exact (mul_le_of_le_one_left (finitePlaceAbs₂_nonneg _ _) (finitePlaceAbs₂_int_le_one _ _)).trans (ha1 v hv)
  · have := nrm_nonneg ((u : 𝓞 F) * a)
    have h1 := norm_φ_le (by positivity) fun w => (hb w).2
    rw [nrm_mul, nrm_unit, one_mul] at h1
    have h2 : nrm a ^ ((Module.finrank ℚ F : ℝ)⁻¹) ≤ nrm a := by
      refine Real.rpow_le_self_of_one_le (one_le_nrm ha.1) (inv_le_one_of_one_le₀ ?_)
      exact_mod_cast finrank_pos'
    rw [map_mul]
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ (C₀ * (C * Y ^ S.card)) * |Cb| :=
          mul_le_mul (h1.trans (by gcongr; exact h2.trans ha2)) ((hCb k).trans (le_abs_self _))
            (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem Fam.mono {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E E' Bt Bt' X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) (hE : E ≤ E') (hB : Bt ≤ Bt') :
    Fam D c i₀ K Λ E' Bt' X η₀ Θ G :=
  ⟨h.smooth, fun ζ hζ => (h.approx ζ hζ).trans hE,
    h.deriv.imp fun _ hB' => ⟨hB'.1, hB'.2.trans hB⟩, h.cnd, h.inv⟩

open Classical in
theorem Fam.split {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) (ζ : Fin n → SIntegerRing₂ S)
    (hζ : emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ) :
    ‖c (fun i => (ζ i : F) / D) - if 1 ∈ Θ then G 1 (emb S fun i => (ζ i : F) / D) else 0‖ ≤
      E + ∑ θ ∈ Θ.erase 1, ‖G θ (emb S fun i => (ζ i : F) / D)‖ := by
  have h1 := h.approx ζ hζ
  set x := emb S fun i => (ζ i : F) / D
  have h2 : ∑ θ ∈ Θ, θ ζ * G θ x = (if 1 ∈ Θ then G 1 x else 0) + ∑ θ ∈ Θ.erase 1, θ ζ * G θ x := by
    split_ifs with h3
    · rw [← Finset.add_sum_erase _ _ h3]; simp
    · rw [Finset.erase_eq_of_notMem h3, zero_add]
  have h3 : ‖∑ θ ∈ Θ.erase 1, θ ζ * G θ x‖ ≤ ∑ θ ∈ Θ.erase 1, ‖G θ x‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ hθ => by
      rw [norm_mul, norm_char (h.cnd θ (Finset.mem_of_mem_erase hθ)).1, one_mul])
  rw [h2, ← sub_sub] at h1
  have := norm_le_norm_add_norm_sub' (c (fun i => (ζ i : F) / D) - if 1 ∈ Θ then G 1 x else 0)
    (∑ θ ∈ Θ.erase 1, θ ζ * G θ x)
  linarith

open Classical in
theorem Fam.sum_le {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) {x : SemilocalVectorSpace S n} (hx : x ∈ box S n i₀ Λ) :
    ∑ θ ∈ Θ.erase 1, ‖G θ x‖ ≤ Bt := by
  obtain ⟨B, hB, hBt⟩ := h.deriv
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun _ _ _ => norm_nonneg _).trans ((Finset.sum_le_sum fun θ hθ => ?_).trans hBt)
  simpa using hB θ hθ 0 (Nat.zero_le _) x hx

theorem Fam.deriv_le {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) {x : SemilocalVectorSpace S n} (hx : x ∈ box S n i₀ Λ) {θ} (hθ : θ ∈ Θ)
    {k : ℕ} (hk : k ≤ K) : ‖iteratedFDeriv ℝ k (fun x₁ => G θ (x₁, x.2)) x.1‖ ≤ Bt := by
  obtain ⟨B, hB, hBt⟩ := h.deriv
  exact (hB θ hθ k hk x hx).trans ((Finset.single_le_sum
    (fun θ hθ => le_trans (by positivity) (hB θ hθ k hk x hx)) hθ).trans hBt)

theorem Fam.card_le {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) (hX : 0 ≤ X) :
    (Θ.card : ℝ) ≤ X ^ (2 * (n * Module.finrank ℚ F)) := by
  obtain ⟨T, hT, hc⟩ := exists_chars_finset S n ⌊X⌋₊
  have h1 : Θ ⊆ T := fun θ hθ => (hT θ).2 ⟨(h.cnd θ hθ).1, Nat.le_floor (h.cnd θ hθ).2⟩
  have h2 : (Θ.card : ℝ) ≤ (⌊X⌋₊ : ℝ) ^ (2 * (n * Module.finrank ℚ F)) := by
    exact_mod_cast (Finset.card_le_card h1).trans hc
  exact h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hX) _)

theorem _root_.UnitaryConverseTheorem.Prop44.fam {P : Type} [TopologicalSpace P] {sz : P → ℝ} {c : (Fin n → F) → P → ℂ}
    {C₀ C₂ C₃ : ℝ} {i₀ K : ℕ} {ε ς b'' C M : ℝ} (h : Prop44 S n sz c C₀ C₂ C₃ i₀ K ς b'' C M)
    (hε : 0 < ε) (hb : 0 ≤ b'') (hς : 2 * (b'' + 2) / ε + (b'' + 2) ≤ ς)
    {D ν : 𝓞 F} (hD : PrimeTo S D) (hB : Balanced C₀ D) (hν : PrimeTo S ν) (hn : nrm ν ≤ nrm D) :
    ∃ (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) (G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → P → ℂ),
      (∀ θ ∈ Θ, Continuous (Function.uncurry (G θ))) ∧
      (∀ θ ∈ Θ, ∃ β : Matrix (Fin n) (Fin n) F, den S ((ν : F) • β) ≤ cond θ ∧
        (Ideal.absNorm (den S β) : ℝ) ≤ max 1 C₂ * nrm D ^ ε) ∧
      ∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → Fam D (fun r => c r p) i₀ K Λ (|C| * Λ ^ M * (2 * (nrm D ^ 2)⁻¹))
        (|C| * Λ ^ M * nrm D ^ b'') (max 1 C₂ * nrm D ^ ε) (C₃ * nrm D ^ ε)⁻¹ Θ
        fun θ x => G θ x p := by
  have hN := one_le_nrm hD.1
  have hY := Real.one_le_rpow hN hε.le
  obtain ⟨Θ, G, -, h1, h2, h3, h4, h5, h6⟩ := h D ν _ hD hB hν hn hY
  have h7 : ∀ θ ∈ Θ, ∃ β : Matrix (Fin n) (Fin n) F, den S ((ν : F) • β) ≤ cond θ ∧
      (Ideal.absNorm (den S β) : ℝ) ≤ max 1 C₂ * nrm D ^ ε := fun θ hθ => by
    obtain ⟨β, h7, h8⟩ := h5 θ hθ
    exact ⟨β, h7, h8.trans (by gcongr; exact le_max_right _ _)⟩
  refine ⟨Θ, G, h1, h7, fun Λ p hΛ hp => ⟨fun θ hθ x₂ => h2 θ hθ x₂ p, fun ζ hζ => ?_, ?_,
    fun θ hθ => ?_, fun θ hθ x₁ => h6 θ hθ x₁ p⟩⟩
  · refine (h3 Λ p hΛ hp ζ hζ).trans ?_
    have : 0 ≤ Λ ^ M := by positivity
    exact mul_le_mul (by gcongr; exact le_abs_self _) (rpow_mul_rpow_neg_add_le_two_mul_inv_sq hN hε hb hς) (by positivity)
      (by positivity)
  · obtain ⟨B, hB1, hB2⟩ := h4 Λ p hΛ hp
    exact ⟨B, hB1, hB2.trans (by gcongr; exact le_abs_self _)⟩
  · obtain ⟨β, h8, h9⟩ := h7 θ hθ
    exact ⟨(cond_of_den h8).1, (cond_of_den h8).2.trans h9⟩
end UnitaryConverseTheorem.P
end
end
section
open NumberField IsDedekindDomain 
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.P
open CellEstimates
open AdelicSymplecticBasics (toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

set_option maxHeartbeats 800000 in
theorem step1_small {P : Type} [TopologicalSpace P]
    {sz : P → ℝ} {c : (Fin n → F) → P → ℂ} {C₀ C₂ C₃ : ℝ} {i₀ K : ℕ} {ε ς b'' C M : ℝ}
    (h : Prop44 S n sz c C₀ C₂ C₃ i₀ K ς b'' C M) (hε : 0 < ε) (hb : 0 ≤ b'') (hM : 0 ≤ M)
    (hς : 2 * (b'' + 2) / ε + (b'' + 2) ≤ ς) (hK1 : 1 ≤ K)
    (hK : 4 * (Module.finrank ℚ F : ℝ) * (b'' + 2) ≤ K)
    (hε1 : ε * (4 * (Module.finrank ℚ F : ℝ) * (S.card + 2)) ≤ 1) (hC₀ : 1 ≤ C₀) (hC₃ : 1 ≤ C₃) :
    ∃ N₀ W R : ℝ, 1 ≤ N₀ ∧ 0 ≤ W ∧ 0 ≤ R ∧ ∀ D : 𝓞 F, PrimeTo S D → Balanced C₀ D → N₀ ≤ nrm D →
      ∀ (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) (G : AddChar (Fin n → SIntegerRing₂ S) ℂ → SemilocalVectorSpace S n → ℂ) Λ p,
      2 ≤ Λ → sz p ≤ Λ →
      Fam D (fun r => c r p) i₀ K (Λ + R) (|C| * (Λ + R) ^ M * (2 * (nrm D ^ 2)⁻¹))
        (|C| * (Λ + R) ^ M * nrm D ^ b'') (max 1 C₂ * nrm D ^ ε) (C₃ * nrm D ^ ε)⁻¹ Θ G →
      ∀ θ₀ ∈ Θ, θ₀ ≠ 1 → ∀ ζ : Fin n → SIntegerRing₂ S, emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
        ‖G θ₀ (emb S fun i => (ζ i : F) / D)‖ ≤ W * Λ ^ M * (nrm D ^ 2)⁻¹ := by
  obtain ⟨Cc, hCc, hcore⟩ := step1_core S n K hK1
  obtain ⟨Cν, hCν, hν⟩ := exists_nu S n
  obtain ⟨Cu, hCu, hu⟩ := exists_balanced_sUnit S
  set d := Module.finrank ℚ F with hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast finrank_pos'
  set c₂ := max 1 C₂ with hc₂
  have hc₂1 : 1 ≤ c₂ := le_max_left _ _
  set ch := Cu * C₃ ^ S.card * C₀ with hch
  have hch0 : 0 ≤ ch := by positivity
  set R : ℝ := (n * d : ℕ) * K ^ 2 * (2 * ch) with hR
  have hR0 : 0 ≤ R := by positivity
  have hN₀ : 1 ≤ Cν * c₂ ^ d := one_le_mul_of_one_le_of_one_le hCν (one_le_pow₀ hc₂1)
  refine ⟨(Cν * c₂ ^ d) ^ 2, Cc * (|C| * (1 + R) ^ M * (2 + (c₂ ^ 2 + 2 * ch) ^ K)), R,
    one_le_pow₀ hN₀, by positivity, hR0, fun D hD hB hN Θ G Λ p hΛ hp hF θ₀ hθ₀ hne ζ hζ => ?_⟩
  have hN1 := one_le_nrm hD.1
  have hN0 : 0 < nrm D := by linarith
  set Y := nrm D ^ ε with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hN1 hε.le
  have hn₀ : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  obtain ⟨ν, hν1, hν2, hν3⟩ := hν θ₀ hne (hF.cnd θ₀ hθ₀).1 (c₂ * Y)
    (one_le_mul_of_one_le_of_one_le hc₂1 hY1)
  have hνD : nrm ν ≤ nrm D := by
    have h1 : (Y ^ d) ^ 2 ≤ nrm D := by
      rw [hY, ← pow_mul, ← Real.rpow_mul_natCast hN0.le]
      refine Real.rpow_le_self_of_one_le hN1 ?_
      push_cast
      nlinarith [mul_nonneg (mul_nonneg hε.le (zero_le_one.trans hd1)) hn₀, mul_pos hε (zero_lt_one.trans_le hd1)]
    refine hν2.trans (le_of_sq_le_sq ?_ hN0.le)
    calc _ = (Cν * c₂ ^ d) ^ 2 * (Y ^ d) ^ 2 := by rw [mul_pow c₂]; ring
      _ ≤ nrm D * nrm D := by gcongr
      _ = _ := by ring
  obtain ⟨Θ', G', -, h5, hF'⟩ := h.fam hε hb hς hD hB hν1 hνD
  have hθ' : θ₀ ∉ Θ' := fun hh => by
    obtain ⟨β, h6, h7⟩ := h5 θ₀ hh
    exact absurd (hν3 β h6) (not_lt.2 h7)
  have hY3 : 1 ≤ C₃ * Y := one_le_mul_of_one_le_of_one_le hC₃ hY1
  obtain ⟨a, ha, ha1, ha2⟩ := hu (C₃ * Y) hY3
  set s := nrm D ^ (4 * (d : ℝ))⁻¹ with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by positivity)
  have hs4 : s ^ 4 = nrm D ^ (d : ℝ)⁻¹ := by
    rw [hs, ← Real.rpow_mul_natCast hN0.le]; congr 1; push_cast; field_simp
  have hYs : Y ^ (S.card + 2) ≤ s := by
    rw [hY, ← Real.rpow_mul_natCast hN0.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    push_cast; linarith
  have hsK : nrm D ^ b'' * nrm D ^ 2 ≤ s ^ K := by
    rw [hs, ← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add_natCast hN0.ne']
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast; linarith
  obtain ⟨n1, n2⟩ := ceil_sq_mul_div_pow_four_le_and_sq_div_ceil_le (c₂ := c₂) hs1 hY1 hch0 hYs
  have hL : 1 ≤ ⌈s ^ 2⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have key := hcore ⌈s ^ 2⌉₊ D a _ i₀ Λ (Λ + R) _ _ _ _ (ch * Y ^ S.card / s ^ 4) Θ Θ' G _ θ₀ ζ hL hD
    ha ha1 (by positivity) (inv_le_one_of_one_le₀ hY3) (by positivity) (by positivity)
    (fun k => ?_) ?_ hF (hF' (Λ + R) p (by linarith) (by linarith)) hθ₀ hθ' hζ
  · refine key.trans ?_
    have h1 : (Λ + R) ^ M ≤ (1 + R) ^ M * Λ ^ M := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) hM
    have h2 : ((c₂ * Y) ^ 2 / ⌈s ^ 2⌉₊ + ⌈s ^ 2⌉₊ * (ch * Y ^ S.card / s ^ 4)) ^ K * nrm D ^ b'' ≤
        (c₂ ^ 2 + 2 * ch) ^ K * (nrm D ^ 2)⁻¹ := by
      calc _ ≤ ((c₂ ^ 2 + 2 * ch) / s) ^ K * nrm D ^ b'' := by
            gcongr; rw [add_div]; exact add_le_add n2 n1
        _ = (c₂ ^ 2 + 2 * ch) ^ K * (nrm D ^ b'' / s ^ K) := by rw [div_pow]; ring
        _ ≤ _ := by
            gcongr
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc _ = Cc * (|C| * (Λ + R) ^ M * (2 * (nrm D ^ 2)⁻¹ +
          ((c₂ * Y) ^ 2 / ⌈s ^ 2⌉₊ + ⌈s ^ 2⌉₊ * (ch * Y ^ S.card / s ^ 4)) ^ K * nrm D ^ b'')) := by ring
      _ ≤ Cc * (|C| * ((1 + R) ^ M * Λ ^ M) * (2 * (nrm D ^ 2)⁻¹ +
          (c₂ ^ 2 + 2 * ch) ^ K * (nrm D ^ 2)⁻¹)) := by gcongr
      _ = _ := by ring
  · have h1 := norm_inv_le_of_balanced hC₀ hD.1 hB
    rw [← hd, ← hs4] at h1
    rw [div_eq_mul_inv, map_mul]
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ Cu * (C₃ * Y) ^ S.card * (C₀ * (s ^ 4)⁻¹) := by gcongr; exact ha2 k
      _ = _ := by rw [hch, mul_pow]; field_simp
  · rw [mul_assoc, hR]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (n1.trans (div_le_self (by positivity) hs1)) (by positivity))

theorem step1 : StStep1 := by
  classical
  intro n d n₀ b'' hn hb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(4 * (d + 1) * (n₀ + 2) * n : ℝ)⁻¹, by positivity, fun ε hε hε0 => ?_⟩
  refine ⟨⌈4 * (d : ℝ) * (b'' + 2)⌉₊ + 1, 2 * (b'' + 2) / ε + (b'' + 2), ?_⟩
  intro K hK ς hς M hM F _ _ S hd hS P _ sz c C₀ C₂ C₃ i₀ C hC₀ hC₃ h
  subst hd hS
  set d := Module.finrank ℚ F with hd
  have hε1 : ε * (4 * (d + 1) * (S.card + 2) * n) ≤ 1 := by
    rwa [inv_eq_one_div, le_div_iff₀ (by positivity)] at hε0
  have hε2 : ε * (4 * (d : ℝ) * (S.card + 2)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) hε1
    calc _ = 4 * (d : ℝ) * (S.card + 2) * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  have hε3 : ε * (2 * (n * d) : ℕ) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) hε1
    push_cast
    calc _ = 2 * (d : ℝ) * 1 * n := by ring
      _ ≤ _ := by
        have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        gcongr <;> linarith
  obtain ⟨N₀, W, R, hN₀, hW, hR, hsm⟩ := step1_small h hε hb hM hς (by omega)
    ((Nat.le_ceil _).trans (Nat.cast_le.2 ((Nat.le_succ _).trans hK))) hε2 hC₀ hC₃
  set C₁ := |C| * N₀ ^ (b'' + 1) + max 1 C₂ ^ (2 * (n * d)) * W with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨2 * |C| + C₁, fun D hD hB => ?_⟩
  have hN1 := one_le_nrm hD.1
  have hN0 : 0 < nrm D := by linarith
  obtain ⟨Θ, G, h1, -, hF⟩ := h.fam hε hb hς hD hB primeTo_one (by rwa [nrm_one])
  refine ⟨fun x p => if 1 ∈ Θ then G 1 x p else 0, ?_, fun x₂ p => ?_, fun Λ p hΛ hp ζ hζ => ?_,
    fun Λ p hΛ hp k hk x hx => ?_, fun x₁ p x₂ h₂ x₂' h₂' hh => ?_⟩
  · by_cases h0 : 1 ∈ Θ
    · simpa only [if_pos h0] using h1 1 h0
    · simp only [if_neg h0]; exact continuous_const
  · by_cases h0 : 1 ∈ Θ
    · simpa only [if_pos h0] using (hF _ p (le_max_left _ _) (le_max_right _ _)).smooth 1 h0 x₂
    · simp only [if_neg h0]; exact contDiff_const
  · refine ((hF Λ p hΛ hp).split ζ hζ).trans ?_
    have hΛM : 0 ≤ Λ ^ M := by positivity
    rw [add_mul, add_mul]
    refine add_le_add ?_ ?_
    · calc _ = 2 * |C| * Λ ^ M * (nrm D ^ 2)⁻¹ := by ring
        _ ≤ _ := by gcongr; nlinarith
    rw [hC₁, add_mul, add_mul]
    rcases le_total N₀ (nrm D) with hN | hN
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      refine (Finset.sum_le_card_nsmul _ _ _ fun θ hθ => hsm D hD hB hN Θ _ Λ p hΛ hp
        (hF (Λ + R) p (by linarith) (by linarith)) θ (Finset.mem_of_mem_erase hθ)
        (Finset.ne_of_mem_erase hθ) ζ hζ).trans ?_
      have h2 := (hF Λ p hΛ hp).card_le (by positivity)
      have h3 : ((Θ.erase 1).card : ℝ) ≤ Θ.card := by exact_mod_cast Finset.card_erase_le
      have h4 : (nrm D ^ ε) ^ (2 * (n * d)) ≤ nrm D := by
        rw [← Real.rpow_mul_natCast hN0.le]
        exact Real.rpow_le_self_of_one_le hN1 hε3
      rw [mul_pow] at h2
      rw [nsmul_eq_mul]
      calc _ ≤ (max 1 C₂ ^ (2 * (n * d)) * nrm D) * (W * Λ ^ M * (nrm D ^ 2)⁻¹) := by
            gcongr; exact h3.trans (h2.trans (by gcongr))
        _ = _ := by field_simp
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      refine ((hF Λ p hΛ hp).sum_le hζ).trans ?_
      have h2 : nrm D ^ b'' ≤ N₀ ^ (b'' + 1) * (nrm D)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hN0, ← Real.rpow_add_one hN0.ne']
        gcongr
      calc _ ≤ |C| * Λ ^ M * (N₀ ^ (b'' + 1) * (nrm D)⁻¹) := by gcongr
        _ = _ := by ring
  · by_cases h0 : 1 ∈ Θ
    · simp only [if_pos h0]
      refine ((hF Λ p hΛ hp).deriv_le hx h0 hk).trans ?_
      gcongr
      linarith [abs_nonneg C]
    · simp only [if_neg h0, iteratedFDeriv_fun_zero, Pi.zero_apply]
      exact le_trans (le_of_eq (ContinuousMultilinearMap.opNorm_zero)) (by positivity)
  · by_cases h0 : 1 ∈ Θ
    · simpa only [if_pos h0] using
        (hF _ p (le_max_left _ _) (le_max_right _ _)).inv 1 h0 x₁ x₂ h₂ x₂' h₂' hh
    · simp only [if_neg h0]

end UnitaryConverseTheorem.P
end
end
section
open NumberField IsDedekindDomain 
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.P
open CellEstimates
open AdelicSymplecticBasics (toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)}

theorem exists_grid (S : Finset (FinitePrime F)) (n : ℕ) : ∃ Cb : ℝ, 0 ≤ Cb ∧
    ∀ (D : 𝓞 F) (m : ℕ) (η ρ : ℝ) (x : SemilocalVectorSpace S n), PrimeTo S D → 1 ≤ m → 0 < η → 0 ≤ ρ →
      (∀ v ∈ S, finitePlaceAbs₂ v (m : F) ≤ η) → ‖φ (D : F)⁻¹‖ ≤ ρ →
      ∃ (x₀ : Arch F n) (b : GIx F n → Arch F n) (t : GIx F n → ℝ), (∀ j, ‖b j‖ ≤ Cb * m * ρ) ∧
        (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ x.1 = x₀ + ∑ j, t j • b j ∧
        ∀ k : GIx F n → ℕ, ∃ ζ : Fin n → SIntegerRing₂ S,
          (emb S fun i => (ζ i : F) / D).1 = x₀ + ∑ j, (k j : ℝ) • b j ∧
          ∀ i v, ‖(emb S fun i => (ζ i : F) / D).2 i v - x.2 i v‖ ≤ η := by
  classical
  obtain ⟨B, hB⟩ := exists_rbasis (F := F)
  refine ⟨‖fun l => B l‖, norm_nonneg _, fun D m η ρ x hD hm hη hρ hmv hρD => ?_⟩
  choose z hz hz' using fun i => exists_sInteger_div_approx_completions hD (x.2 i) hη
  have hD0 := hD.coe_ne_zero
  have hσ : φ (D : F) * φ (D : F)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hD0, map_one]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  set s : GIx F n → ℝ := fun j =>
    B.repr ((m : ℝ)⁻¹ • (φ (D : F) * x.1 j.1 - φ (z j.1))) j.2 with hs
  set b : GIx F n → Arch F n := fun j i =>
    if j.1 = i then (m : ℝ) • (B j.2 * φ (D : F)⁻¹) else 0 with hb
  have hsum : ∀ (u : GIx F n → ℝ) i, (∑ j, u j • b j) i =
      ((m : ℝ) • ∑ l, u (i, l) • B l) * φ (D : F)⁻¹ := fun u i => by
    simp only [Finset.sum_apply, Pi.smul_apply, hb, Fintype.sum_prod_type_right,
      smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.smul_sum,
      Finset.sum_mul, smul_mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  refine ⟨fun i => φ (z i) * φ (D : F)⁻¹ + (∑ j, (⌊s j⌋ : ℝ) • b j) i, b, fun j => Int.fract (s j),
    fun j => ?_, fun j => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, fun k => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    simp only [hb]
    split_ifs
    · rw [norm_smul, Real.norm_natCast, mul_comm _ (m : ℝ), mul_assoc]
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact norm_le_pi_norm (fun l => B l) j.2
    · rw [norm_zero]; positivity
  · funext i
    have e : ∑ l, (⌊s (i, l)⌋ : ℝ) • B l + ∑ l, Int.fract (s (i, l)) • B l =
        (m : ℝ)⁻¹ • (φ (D : F) * x.1 i - φ (z i)) := by
      rw [← B.sum_repr ((m : ℝ)⁻¹ • (φ (D : F) * x.1 i - φ (z i))), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [← add_smul, Int.floor_add_fract]
    simp only [Pi.add_apply, hsum]
    rw [add_assoc, ← add_mul, ← smul_add, e, smul_inv_smul₀ hm0]
    linear_combination (-x.1 i) * hσ
  · set a : Fin n → 𝓞 F := fun i => ∑ l, (⌊s (i, l)⌋ + k (i, l) : ℤ) • RingOfIntegers.basis F l
      with ha
    refine ⟨fun i => ⟨z i + m * a i, add_mem (hz i) (mul_mem (natCast_mem _ _) (coe_ringOfIntegers_mem_sIntegerRing _))⟩,
      ?_, fun i v => norm_sub_le_max' _ _ _ ?_ (hz' i v)⟩
    · funext i
      have e : φ (a i : F) = ∑ l, (⌊s (i, l)⌋ : ℝ) • B l + ∑ l, (k (i, l) : ℝ) • B l := by
        rw [← Finset.sum_add_distrib]
        simp only [ha, hB, RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul]
        exact Finset.sum_congr rfl fun l _ => by
          rw [← add_smul, ← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl
      change φ _ = _
      simp only [Pi.add_apply, hsum, div_eq_mul_inv, map_add, map_mul, map_natCast, e,
        Nat.cast_smul_eq_nsmul ℝ m, nsmul_eq_mul]
      ring
    · change ‖toV v.1 _ - toV v.1 _‖ ≤ _
      have : (z i + m * a i) / D - z i / D = (m : F) * a i / D := by ring
      rw [← map_sub, ← absv_eq_norm, this, finitePlaceAbs₂_div, hD.absValue_eq_one_of_primeTo v.2, div_one, finitePlaceAbs₂_mul]
      exact (mul_le_mul (hmv v v.2) (finitePlaceAbs₂_int_le_one _ _) (finitePlaceAbs₂_nonneg _ _) hη.le).trans
        (by rw [mul_one])

theorem _root_.UnitaryConverseTheorem.denseRange_emb (S : Finset (FinitePrime F)) (n : ℕ) :
    DenseRange (emb S (n := n)) := by
  obtain ⟨Cb, hCb, h⟩ := exists_grid S n
  obtain ⟨C, -, hm⟩ := exists_small_nat S
  obtain ⟨l, hl, hl'⟩ := exists_prime_isPrimeToExceptionalSet S
  refine Metric.denseRange_iff.2 fun x ε hε => ?_
  obtain ⟨m, hm1, hm, -⟩ := hm (1 + (ε / 2)⁻¹) (by simp; positivity)
  have hη : (1 + (ε / 2)⁻¹)⁻¹ ≤ ε / 2 := inv_le_of_inv_le₀ (by positivity) (by linarith)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Fintype.card (GIx F n) * (Cb * m) / ε) hl1
  obtain ⟨x₀, b, t, hb, ht, hx, H⟩ := h ((l ^ k : ℕ) : 𝓞 F) m (ε / 2) ((l : ℝ) ^ k)⁻¹ x (hl'.pow k) hm1
    (by positivity) (by positivity) (fun v hv => (hm v hv).trans hη) (norm_φ_le (by positivity) fun w => by simp)
  obtain ⟨ζ, h1, h2⟩ := H 0
  refine ⟨fun i => (ζ i : F) / ((l ^ k : ℕ) : 𝓞 F), ?_⟩
  rw [Prod.dist_eq]
  refine max_lt ?_ (lt_of_le_of_lt (b := ε / 2) ((dist_pi_le_iff (by positivity)).2 fun i =>
    (dist_pi_le_iff (by positivity)).2 fun v => by rw [dist_comm, dist_eq_norm]; exact h2 i v)
    (by linarith))
  rw [h1, hx]
  simp only [Pi.zero_apply, Nat.cast_zero, zero_smul, Finset.sum_const_zero, add_zero,
    dist_self_add_left]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => Cb * m * ((l : ℝ) ^ k)⁻¹)
    fun j _ => ?_)).trans_lt ?_
  · rw [norm_smul, Real.norm_of_nonneg (ht j).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht j).2).trans (hb j)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
      div_lt_iff₀ (by positivity), mul_comm ε]
    rwa [div_lt_iff₀ hε] at hk
end UnitaryConverseTheorem.P
end
end
section
open NumberField IsDedekindDomain 
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.P
open CellEstimates
open AdelicSymplecticBasics (toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)
variable {F : Type} [Field F] [NumberField F]

def Lvl (S : Finset (FinitePrime F)) (n : ℕ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → F) → P → ℂ) (C₃ : ℝ) (i₀ K : ℕ) (ε b'' C M : ℝ) (D : 𝓞 F)
    (G : SemilocalVectorSpace S n → P → ℂ) : Prop :=
    Continuous (Function.uncurry G) ∧ (∀ x₂ p, ContDiff ℝ K fun x₁ => G (x₁, x₂) p) ∧
    (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ ζ : Fin n → SIntegerRing₂ S,
      emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
      ‖c (fun i => (ζ i : F) / D) p - G (emb S fun i => (ζ i : F) / D) p‖ ≤ C * Λ ^ M * (nrm D)⁻¹) ∧
    (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ k ≤ K, ∀ x ∈ box S n i₀ Λ,
      ‖iteratedFDeriv ℝ k (fun x₁ => G (x₁, x.2) p) x.1‖ ≤ C * Λ ^ M * nrm D ^ b'') ∧
    (∀ x₁ p, ∀ x₂ ∈ Omega S n i₀, ∀ x₂' ∈ Omega S n i₀,
      (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ (C₃ * nrm D ^ ε)⁻¹) → G (x₁, x₂) p = G (x₁, x₂') p)

variable {S : Finset (FinitePrime F)} {n : ℕ} {P : Type} [TopologicalSpace P] {sz : P → ℝ}
    {c : (Fin n → F) → P → ℂ} {C₀ C₃ : ℝ} {i₀ K : ℕ} {ε b'' C M : ℝ}

theorem Lvl.abs {D : 𝓞 F} {G : SemilocalVectorSpace S n → P → ℂ} (h : Lvl S n sz c C₃ i₀ K ε b'' C M D G) :
    Lvl S n sz c C₃ i₀ K ε b'' |C| M D G := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := nrm_nonneg D
  refine ⟨h1, h2, fun Λ p hΛ hp ζ hζ => (h3 Λ p hΛ hp ζ hζ).trans ?_,
    fun Λ p hΛ hp k hk x hx => (h4 Λ p hΛ hp k hk x hx).trans ?_, h5⟩ <;>
  · gcongr; exact le_abs_self C

theorem cmp_levels (hK : 1 ≤ K) (hC₀ : 1 ≤ C₀) (hC₃ : 1 ≤ C₃) (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (hb : 0 ≤ b'') (hC : 0 ≤ C)
    (hεd : 2 * ε * S.card ≤ (Module.finrank ℚ F : ℝ)⁻¹ / 2)
    (hKd : 2 * b'' + 1 ≤ (Module.finrank ℚ F : ℝ)⁻¹ / 2 * K) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (D₁ E : 𝓞 F) (G₁ G : SemilocalVectorSpace S n → P → ℂ), PrimeTo S D₁ → Balanced C₀ D₁ →
      E ≠ 0 → nrm (D₁ * E) ≤ nrm D₁ ^ 2 → Lvl S n sz c C₃ i₀ K ε b'' C M D₁ G₁ →
      Lvl S n sz c C₃ i₀ K ε b'' C M (D₁ * E) G → ∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ x ∈ box S n i₀ Λ,
      ‖G x p - G₁ x p‖ ≤ C' * Λ ^ M * (nrm D₁)⁻¹ := by
  obtain ⟨Ci, hCi, hint⟩ := interp' hK (GIx F n)
  obtain ⟨Cb, hCb, hgrid⟩ := exists_grid S n
  obtain ⟨C₁, hC₁, hsm⟩ := exists_small_nat S
  set d := Module.finrank ℚ F
  set q : ℝ := (Fintype.card (GIx F n) : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  set c₄ : ℝ := Cb * C₀ * (C₁ * C₃ ^ S.card) with hc₄
  have hc₄0 : 0 ≤ c₄ := by positivity
  refine ⟨Ci * (2 * C * (1 + q * K * c₄) ^ M) * (1 + c₄ ^ K), by positivity,
    fun D₁ E G₁ G hD hbal hE hN2 ⟨_, a2, a3, a4, a5⟩ ⟨_, b2, b3, b4, b5⟩ Λ p hΛ hp x hx => ?_⟩
  have hN := one_le_nrm hD.1
  have hNN : nrm D₁ ≤ nrm (D₁ * E) := by
    rw [nrm_mul]; exact le_mul_of_one_le_right (by linarith) (one_le_nrm hE)
  set N := nrm D₁
  set N' := nrm (D₁ * E)
  have hN0 : 0 < N := by linarith
  have hY : 1 ≤ C₃ * N' ^ ε := one_le_mul_of_one_le_of_one_le hC₃ (Real.one_le_rpow (by linarith) hε)
  obtain ⟨m, hm1, hmv, hm⟩ := hsm _ hY
  have hmesh := mesh_le hN (by linarith) hN2 hε hC₃ hC₁ hεd hm
  obtain ⟨x₀, b, t, hbh, ht, hx₀, hpt⟩ := hgrid D₁ m _ (C₀ * (N ^ (d : ℝ)⁻¹)⁻¹) x hD hm1
    (by positivity) (by positivity) hmv (norm_inv_le_of_balanced hC₀ hD.1 hbal)
  set h := c₄ * N ^ (-((d : ℝ)⁻¹ / 2)) with hh
  have hh0 : 0 ≤ h := by positivity
  have hbh' : ∀ j, ‖b j‖ ≤ h := fun j => (hbh j).trans (by
    calc _ = Cb * C₀ * (m * (N ^ (d : ℝ)⁻¹)⁻¹) := by ring
      _ ≤ Cb * C₀ * (C₁ * C₃ ^ S.card * N ^ (-((d : ℝ)⁻¹ / 2))) := by gcongr
      _ = _ := by rw [hh, hc₄]; ring)
  have hhc : h ≤ c₄ := mul_le_of_le_one_right hc₄0
    (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.2 (by positivity)))
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set Λ' := (1 + q * K * c₄) * Λ with hΛ'
  have hqc : 0 ≤ q * K * c₄ := by positivity
  have hΛΛ : Λ ≤ Λ' := le_mul_of_one_le_left (by linarith) (by linarith)
  have hball : ∀ y ∈ Metric.closedBall x₀ (q * K * h), ‖y‖ ≤ Λ' := fun y hy => by
    have h1 := norm_sum_smul_le b t hbh' (T := K) fun j => ⟨(ht j).1, (ht j).2.trans hK'⟩
    have h2 : ‖y‖ ≤ ‖x.1‖ + ‖∑ j, t j • b j‖ + ‖y - x₀‖ := by
      have : y = x.1 - ∑ j, t j • b j + (y - x₀) := by rw [hx₀]; abel
      conv_lhs => rw [this]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    have h3 : q * K * h ≤ q * K * c₄ := by gcongr
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    nlinarith [hx.1]
  set A := C * Λ' ^ M with hA
  have hA0 : 0 ≤ A := by have : 0 ≤ Λ' := by linarith
                         positivity
  have key := hint (Arch F n) (fun y => G (y, x.2) p - G₁ (y, x.2) p) b x₀ h (2 * A * N ^ (2 * b''))
    (2 * A * N⁻¹) t ((b2 _ _).sub (a2 _ _)) hh0 hbh' ht (fun i hi y hy => by
      have hi' : (i : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
      rw [fun_iteratedFDeriv_sub_apply ((b2 _ _).of_le hi').contDiffAt
        ((a2 _ _).of_le hi').contDiffAt]
      have e1 := b4 Λ' p (by linarith) (by linarith) i hi (y, x.2) ⟨hball y hy, hx.2⟩
      have e2 := a4 Λ' p (by linarith) (by linarith) i hi (y, x.2) ⟨hball y hy, hx.2⟩
      have e3 : N' ^ b'' ≤ N ^ (2 * b'') := by
        rw [Real.rpow_mul hN0.le]
        exact Real.rpow_le_rpow (by linarith) (by simpa using hN2) hb
      have e4 : N ^ b'' ≤ N ^ (2 * b'') := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      have e5 := norm_sub_le (iteratedFDeriv ℝ i (fun x₁ => G (x₁, x.2) p) y)
        (iteratedFDeriv ℝ i (fun x₁ => G₁ (x₁, x.2) p) y)
      linarith [mul_le_mul_of_nonneg_left e3 hA0, mul_le_mul_of_nonneg_left e4 hA0])
    (fun k hk => by
      obtain ⟨ζ, z1, z2⟩ := hpt k
      have hΩ := Omega_near hx.2 fun i v => (z2 i v).trans (inv_le_one_of_one_le₀ hY)
      have hbox : emb S (fun i => (ζ i : F) / D₁) ∈ box S n i₀ Λ' := ⟨hball _ (by
        rw [z1, Metric.mem_closedBall, dist_self_add_left]
        exact norm_sum_smul_le b _ hbh' fun j => ⟨Nat.cast_nonneg _, by exact_mod_cast hk j⟩), hΩ⟩
      have hE' : (E : F) ≠ 0 := by simpa using hE
      have hr : (fun i => ((E • ζ i : SIntegerRing₂ S) : F) / (D₁ * E : 𝓞 F)) = fun i => (ζ i : F) / D₁ := by
        ext i
        have := hD.coe_ne_zero
        rw [Subalgebra.coe_smul, Algebra.smul_def]
        push_cast
        field_simp
      have e1 := b3 Λ' p (by linarith) (by linarith) (fun i => E • ζ i) (by rw [hr]; exact hbox)
      have e2 := a3 Λ' p (by linarith) (by linarith) ζ hbox
      rw [hr] at e1
      rw [← z1, ← b5 _ p _ hΩ _ hx.2 z2, ← a5 _ p _ hΩ _ hx.2 fun i v => (z2 i v).trans (by gcongr)]
      have e3 : A * N'⁻¹ ≤ A * N⁻¹ := by gcongr
      have := norm_sub_le (c (fun i => (ζ i : F) / D₁) p - G₁ (emb S fun i => (ζ i : F) / D₁) p)
        (c (fun i => (ζ i : F) / D₁) p - G (emb S fun i => (ζ i : F) / D₁) p)
      rw [sub_sub_sub_cancel_left] at this
      refine this.trans ?_
      linarith)
  rw [← hx₀] at key
  refine key.trans ?_
  have e : (N ^ (-((d : ℝ)⁻¹ / 2))) ^ K * N ^ (2 * b'') ≤ N⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← Real.rpow_neg_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have e' : h ^ K * (2 * A * N ^ (2 * b'')) ≤ c₄ ^ K * (2 * A) * N⁻¹ := by
    calc _ = c₄ ^ K * (2 * A) * ((N ^ (-((d : ℝ)⁻¹ / 2))) ^ K * N ^ (2 * b'')) := by
          rw [hh, mul_pow]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ Ci * (2 * A * N⁻¹ + c₄ ^ K * (2 * A) * N⁻¹) := by gcongr
    _ = _ := by rw [hA, hΛ', Real.mul_rpow (by linarith) (by linarith)]; ring
end UnitaryConverseTheorem.P
end
end
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.P
open CellEstimates
open AdelicSymplecticBasics (toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)}

theorem _root_.UnitaryConverseTheorem.Balanced.mul_nat {C₀ : ℝ} {D : 𝓞 F} (h : Balanced C₀ D) (m : ℕ) :
    Balanced C₀ ((m : 𝓞 F) * D) := fun σ => by
  have hd : Module.finrank ℚ F ≠ 0 := by have := finrank_pos' (F := F); omega
  have e : nrm ((m : 𝓞 F) * D) ^ (Module.finrank ℚ F : ℝ)⁻¹ =
      m * nrm D ^ (Module.finrank ℚ F : ℝ)⁻¹ := by
    rw [nrm_mul, nrm_natCast, Real.mul_rpow (by positivity) (nrm_nonneg _),
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hd]
  have e' : σ (((m : 𝓞 F) * D : 𝓞 F) : F) = m * σ (D : F) := by simp
  rw [e, e', mul_left_comm, mul_left_comm C₀]
  exact ⟨mul_le_mul_of_nonneg_left (h σ).1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (h σ).2 (Nat.cast_nonneg _)⟩

theorem balanced_nat {C₀ : ℝ} (h : 1 ≤ C₀) (m : ℕ) : Balanced C₀ (m : 𝓞 F) := by
  have : Balanced C₀ (1 : 𝓞 F) := fun σ => by
    simpa [nrm_one, h] using inv_le_one_of_one_le₀ h
  simpa using this.mul_nat m

theorem step2 : StStep2 := by
  intro n d n₀ b'' hn hb
  refine ⟨1 / (4 * (d + 1) * (n₀ + 1)), ⌈2 * d * (2 * b'' + 1)⌉₊ + 1, by positivity,
    fun ε hε hε' K hK M hM F _ _ S hd hS P _ sz c C₀ C₃ i₀ C hsz hsz0 hC₀ hbal hC₃ hsupp hE =>
      ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd ▸ finrank_pos' (F := F)
  obtain ⟨C', hC', cmp⟩ := cmp_levels (S := S) (n := n) (sz := sz) (c := c) (i₀ := i₀) (K := K)
    (C := |C|) (by omega) hC₀ hC₃ hε.le hM hb (abs_nonneg C) (by
      rw [hd, hS]
      rw [le_div_iff₀ (by positivity)] at hε'
      rw [le_div_iff₀ two_pos, ← one_div, le_div_iff₀ (by linarith)]
      have := Nat.cast_nonneg (α := ℝ) n₀
      nlinarith [mul_nonneg hε.le this, mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ d)]) (by
      rw [hd]
      have : (2 * d * (2 * b'' + 1) : ℝ) ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
      rw [show (d : ℝ)⁻¹ / 2 * K = K / (2 * d) by field_simp, le_div_iff₀ (by positivity)]
      linarith)
  have hE' : ∀ D : 𝓞 F, PrimeTo S D → Balanced C₀ D →
      ∃ G, Lvl S n sz c C₃ i₀ K ε b'' |C| M D G := fun D h1 h2 =>
    (hE D h1 h2).imp fun G hG => Lvl.abs hG
  choose! G hG using hE'
  obtain ⟨l, hl, hl'⟩ := exists_prime_isPrimeToExceptionalSet S
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
  set T : ℕ → 𝓞 F := fun i => ((l ^ (i + 1) : ℕ) : 𝓞 F) with hT
  have hTp : ∀ i, PrimeTo S (T i) := fun i => hl'.pow _
  have hTb : ∀ i, Balanced C₀ (T i) := fun i => balanced_nat hC₀ _
  have hTn : ∀ i, (2 : ℝ) ^ i ≤ nrm (T i) := fun i => by
    simp only [hT]
    rw [nrm_natCast]; push_cast
    rw [← pow_mul]
    refine (pow_le_pow_left₀ zero_le_two hl2 i).trans (pow_le_pow_right₀ (by linarith) ?_)
    nlinarith [finrank_pos' (F := F)]
  have hTi : ∀ i, (nrm (T i))⁻¹ ≤ (1 / 2) ^ i := fun i => by
    rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) (hTn i)
  have hTs : ∀ i, T (i + 1) = T i * l := fun i => by simp [hT, pow_succ]
  set Λ : SemilocalVectorSpace S n × P → ℝ := fun y => 2 + ‖y.1.1‖ + sz y.2 with hΛ
  have hΛ2 : ∀ y, 2 ≤ Λ y := fun y => by have := hsz0 y.2; have := norm_nonneg y.1.1; simp only [hΛ]; linarith
  have hΛs : ∀ y, sz y.2 ≤ Λ y := fun y => by have := norm_nonneg y.1.1; simp only [hΛ]; linarith
  have hΛb : ∀ y : SemilocalVectorSpace S n × P, y.1.2 ∈ Omega S n i₀ → y.1 ∈ box S n i₀ (Λ y) := fun y hy =>
    ⟨by have := hsz0 y.2; simp only [hΛ]; linarith, hy⟩
  have hw : ∀ y, 0 < Λ y ^ M := fun y => Real.rpow_pos_of_pos (by linarith [hΛ2 y]) _
  set U : Set (SemilocalVectorSpace S n × P) := (fun y => y.1.2) ⁻¹' Omega S n i₀ with hU
  have hUc : IsClopen U := (isClopen_Omega n i₀).preimage (by fun_prop)
  have hp0 : 0 ≤ |C| * nrm (T 0) ^ b'' := by have := nrm_nonneg (T 0); positivity
  obtain ⟨g, g1, g2, g3⟩ := exists_limit (fun i => U.indicator (Function.uncurry (G (T i))))
    (fun y => Λ y ^ M) (C := C' + |C| * nrm (T 0) ^ b'')
    (fun i => hUc.continuous_indicator (hG _ (hTp i) (hTb i)).1)
    (Continuous.rpow_const (by simp only [hΛ]; fun_prop) fun _ => Or.inr hM) hw
    (fun y => by
      have := hw y
      by_cases hy : y ∈ U
      · have := (hG _ (hTp 0) (hTb 0)).2.2.2.1 _ _ (hΛ2 y) (hΛs y) 0 (by omega) _ (hΛb y hy)
        rw [norm_iteratedFDeriv_zero] at this
        rw [Set.indicator_of_mem hy]
        refine this.trans ?_
        nlinarith [mul_nonneg hC' (hw y).le]
      · rw [Set.indicator_of_notMem hy, norm_zero]; positivity)
    (fun i y => by
      have := hw y
      by_cases hy : y ∈ U
      · have h := cmp (T i) l _ _ (hTp i) (hTb i) hl'.1 (by
          rw [nrm_mul, sq]
          refine mul_le_mul_of_nonneg_left ?_ (nrm_nonneg _)
          simp only [hT]
          rw [nrm_natCast, nrm_natCast]
          gcongr
          exact Nat.le_self_pow (by omega) _) (hG _ (hTp i) (hTb i))
          (hTs i ▸ hG _ (hTp (i + 1)) (hTb (i + 1))) _ _ (hΛ2 y) (hΛs y) _ (hΛb y hy)
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hTs i]
        refine h.trans ?_
        have := nrm_nonneg (T i)
        gcongr
        · linarith
        · exact hTi i
      · simp only [Set.indicator_of_notMem hy, sub_zero, norm_zero]; positivity)
  refine ⟨fun x p => g (x, p), g1, fun r p => ?_, _, fun x p => g3 (x, p)⟩
  refine tendsto_nhds_unique (g2 (emb S r, p)) ?_
  by_cases hy : (emb S r, p) ∈ U
  swap
  · simp only [Set.indicator_of_notMem hy]
    rw [show c r p = 0 by by_contra h; exact hy (hsupp r p h)]
    exact tendsto_const_nhds
  simp only [Set.indicator_of_mem hy, Function.uncurry_apply_pair]
  choose D₀ hD₀ hD₀' using fun i => exists_primeTo_den S (r i)
  have hP : PrimeTo S (∏ i, D₀ i) := Finset.prod_induction _ _ (fun _ _ => PrimeTo.mul) primeTo_one
    fun i _ => hD₀ i
  obtain ⟨u, hu⟩ := hbal _ hP.1
  set E := (u : 𝓞 F) * ∏ i, D₀ i with hEdef
  have hEp : PrimeTo S E := hP.unit_mul u
  have hEr : ∀ k i, ((T k * E : 𝓞 F) : F) * r i ∈ SIntegerRing₂ S := fun k i => by
    rw [hEdef, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc,
      RingOfIntegers.coe_eq_algebraMap, map_mul, mul_assoc]
    exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (hD₀' i)
  set y : SemilocalVectorSpace S n × P := (emb S r, p)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun k : ℕ => (C' + |C|) * Λ y ^ M * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul ((C' + |C|) * Λ y ^ M)
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
    (nrm E)] with k hk
  have hL := hG _ ((hTp k).mul hEp) (hu.mul_nat _)
  have h1 := cmp (T k) E _ _ (hTp k) (hTb k) hEp.1 (by
    rw [nrm_mul, sq]
    exact mul_le_mul_of_nonneg_left (hk.trans (hTn k)) (nrm_nonneg _)) (hG _ (hTp k) (hTb k)) hL
    _ _ (hΛ2 y) (hΛs y) _ (hΛb y hy)
  have hr : (fun i => ((⟨_, hEr k i⟩ : SIntegerRing₂ S) : F) / (T k * E : 𝓞 F)) = r := by
    ext i
    exact mul_div_cancel_left₀ _ ((hTp k).mul hEp).coe_ne_zero
  have h2 := hL.2.2.1 _ p (hΛ2 y) (hΛs y) (fun i => ⟨_, hEr k i⟩) (by rw [hr]; exact hΛb y hy)
  rw [hr] at h2
  have h3 : (nrm (T k * E))⁻¹ ≤ (1 / 2) ^ k := le_trans (inv_anti₀ (nrm_pos (hTp k).1) (by
    rw [nrm_mul]; exact le_mul_of_one_le_right (nrm_nonneg _) (one_le_nrm hEp.1))) (hTi k)
  have := hw y
  have h4 := norm_add_le (G (T k * E) (emb S r) p - G (T k) (emb S r) p)
    (c r p - G (T k * E) (emb S r) p)
  rw [sub_add_sub_cancel'] at h4
  rw [norm_sub_rev]
  refine h4.trans ((add_le_add h1 h2).trans ?_)
  rw [add_mul, add_mul]
  gcongr
  exact hTi k
end UnitaryConverseTheorem.P
end
end
section
open NumberField IsDedekindDomain 
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.P
open CellEstimates
open AdelicSymplecticBasics (toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)

theorem _root_.UnitaryConverseTheorem.tStep : TStep := by
  intro n d n₀ b'' hn hb''
  obtain ⟨ε₁, hε₁, h1⟩ := step1 n d n₀ b'' hn hb''
  obtain ⟨ε₂, K₂, hε₂, h2⟩ := step2 n d n₀ b'' hn hb''
  obtain ⟨K₁, ς₁, h1⟩ := h1 (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_left _ _)
  refine ⟨max K₁ K₂, ς₁, fun ς hς M hM F _ _ S hd hS => ?_⟩
  obtain ⟨C₀, hC₀, hbal⟩ := dirichlet F
  refine ⟨C₀, fun P _ sz c C₂ C₃ i₀ C hc h0 hC₃ hsupp hP => ?_⟩
  obtain ⟨C', h43⟩ := h1 _ (le_max_left _ _) ς hς M hM F S hd hS P sz c C₀ C₂ C₃ i₀ C hC₀ hC₃ hP
  exact h2 _ (lt_min hε₁ hε₂) (min_le_right _ _) _ (le_max_right _ _) M hM F S hd hS P sz c C₀ C₃ i₀ C'
    hc h0 hC₀ hbal hC₃ hsupp h43
end UnitaryConverseTheorem.P
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.Cell
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter)
open CellEstimates (SIntegerRing₂ cond den)
theorem char_lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : E → ℂ) (hc : Continuous ψ)
    (h1 : ∀ x, ‖ψ x‖ = 1) (h0 : ψ 0 = 1) (ha : ∀ x y, ψ (x + y) = ψ x * ψ y) :
    ∃ l : E →L[ℝ] ℝ, ∀ x, ψ x = Complex.exp (l x * Complex.I) := by
  let f : C(E, Circle) := ⟨fun x => ⟨ψ x, mem_sphere_zero_iff_norm.2 (h1 x)⟩, hc.subtype_mk _⟩
  obtain ⟨F, ⟨F0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0
    (Circle.ext (by rw [Circle.exp_zero]; exact h0.symm))
  have e : ∀ x, Circle.exp (F x) = f x := congrFun hF
  have add : ∀ x y, F (x + y) = F x + F y := fun x y => congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun x => F (x + y)) (g₂ := fun x => F x + F y)
      (by fun_prop) (by fun_prop) (funext fun x => by
        simp only [Function.comp, Circle.exp_add, e]; exact Circle.ext (ha x y)) 0 (by simp [F0])) x
  exact ⟨(AddMonoidHom.mk' F add).toRealLinearMap F.continuous, fun x =>
    (congrArg Subtype.val (e x)).symm.trans (Circle.coe_exp _)⟩
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {χ : AddChar (AdeleRingProduct K) ℂ} {n : ℕ}
theorem ev_u (z : (v : S) → Fv K v.1) (w : Pl K) :
    AutomorphicRepresentationsGL.ev w (∑ v : S, AutomorphicRepresentationsGL.upd v.1 0 (z v)) = open Classical in if h : w ∈ S then z ⟨w, h⟩ else 0 := by
  rw [map_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨w, h⟩ (fun v _ e => by
      rw [AutomorphicRepresentationsGL.ev_update_ne (fun e' => e (Subtype.ext e'.symm)), map_zero]) (by simp), AutomorphicRepresentationsGL.ev_update_self]
  · exact Finset.sum_eq_zero fun v _ => by rw [AutomorphicRepresentationsGL.ev_update_ne (fun e' : w = v.1 => h (e' ▸ v.2)), map_zero]
theorem semilocalAddChar_add (x y : ArchimedeanCompletionProduct K) (z w : (v : S) → Fv K v.1) :
    semilocalAddChar S χ (x + y) (z + w) = semilocalAddChar S χ x z * semilocalAddChar S χ y w := by
  rw [semilocalAddChar, semilocalAddChar, semilocalAddChar, ← AddChar.map_add_eq_mul, Prod.mk_add_mk]
  congr 2
  refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
  rw [map_add, ev_u, ev_u, ev_u]
  split_ifs <;> simp
theorem semilocalAddChar_zero : semilocalAddChar S χ 0 0 = 1 := by
  rw [semilocalAddChar, ← χ.map_zero_eq_one]
  congr 1
  refine Prod.ext rfl (AutomorphicRepresentationsGL.ext_ev fun v => ?_)
  rw [ev_u]
  split_ifs <;> simp
theorem continuous_semilocalAddChar₂ (h : IsNondegenerateAdeleCharacter χ) : Continuous fun p : ArchimedeanCompletionProduct K × ((v : S) → Fv K v.1) => semilocalAddChar S χ p.1 p.2 :=
  h.cont.comp (continuous_fst.prodMk (continuous_finsetSum _ fun v _ =>
    (AutomorphicRepresentationsGL.continuous_update_finiteAdele v.1 (zero_mem _)).comp ((continuous_apply v).comp continuous_snd)))
theorem semilocalAddCharRational_add (a b : K) : semilocalAddCharRational S χ (a + b) = semilocalAddCharRational S χ a * semilocalAddCharRational S χ b := by
  simp only [semilocalAddCharRational, map_add, Prod.fst_add]; exact semilocalAddChar_add _ _ _ _
theorem semilocalAddCharRational_of_mem_sIntegers (h : IsNondegenerateAdeleCharacter χ) (hO : IsTrivialOnIntegralOutside S χ) {q : K} (hq : q ∈ SIntegerRing₂ S) : semilocalAddCharRational S χ q = 1 := by
  have a := hO ((φK K q).2 - ∑ v : S, AutomorphicRepresentationsGL.upd v.1 0 (toV v.1 q)) (fun v hv => by
    rw [map_sub, ev_u, dif_pos hv]; exact sub_self _) fun v => by
      rw [map_sub, ev_u]
      split_ifs with hv
      · exact (congrArg norm (sub_self _)).trans_le (by simp)
      · rw [sub_zero]
        exact (CellEstimates.finitePlaceAbs_eq_norm_embedding v q).symm.trans_le ((CellEstimates.mem_sIntegerRing_iff_finitePlaceAbs_le_one q).1 hq v hv)
  have b := h.rat q
  rw [← mul_one (semilocalAddCharRational S χ q), ← b]
  conv_lhs => rw [b, ← a]
  rw [semilocalAddCharRational, semilocalAddChar, ← AddChar.map_add_eq_mul]
  congr 1
  exact Prod.ext (add_zero _) (add_sub_cancel _ _)
def ph (S : Finset (Pl K)) (χ : AddChar (AdeleRingProduct K) ℂ) (f : Fin n → K) (x : SemilocalVectorSpace S n) : ℂ :=
  semilocalAddChar S χ (∑ j, x.1 j * (φK K (f j)).1) fun v => ∑ j, x.2 j v * toV v.1 (f j)
theorem phase_emb_eq_char_sum (f r : Fin n → K) : ph S χ f (emb S r) = semilocalAddCharRational S χ (∑ j, r j * f j) := by
  simp only [ph, semilocalAddCharRational, emb, map_sum, map_mul, Prod.fst_sum, Prod.fst_mul]
theorem continuous_phase₃ (h : IsNondegenerateAdeleCharacter χ) (f : Fin n → K) : Continuous (ph S χ f) :=
  (continuous_semilocalAddChar₂ h).comp (f := fun x : SemilocalVectorSpace S n => (∑ j, x.1 j * (φK K (f j)).1, fun v => ∑ j, x.2 j v * toV v.1 (f j)))
    ((continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_fst).mul continuous_const).prodMk
      (continuous_pi fun v => continuous_finsetSum _ fun j _ =>
        (show Continuous fun a : SemilocalVectorSpace S n => a.2 j v by fun_prop).mul continuous_const))
theorem norm_phase_eq_one₂ (h : IsNondegenerateAdeleCharacter χ) (f : Fin n → K) (x) : ‖ph S χ f x‖ = 1 := h.nrm _
theorem norm_iteratedFDeriv_ph_le (h : IsNondegenerateAdeleCharacter χ) (S : Finset (Pl K)) (n k₀ : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : Fin n → K) x₂,
    (ContDiff ℝ k₀ fun x₁ => ph S χ f (x₁, x₂)) ∧ ∀ k ≤ k₀, ∀ x₁,
      ‖iteratedFDeriv ℝ k (fun x₁ => ph S χ f (x₁, x₂)) x₁‖ ≤ C * max 1 (nA f) ^ k₀ := by
  obtain ⟨l, hl⟩ := char_lin (fun x : ArchimedeanCompletionProduct K => semilocalAddChar S χ x 0)
    ((continuous_semilocalAddChar₂ h).comp (continuous_id.prodMk continuous_const)) (fun x => h.nrm _) semilocalAddChar_zero
    fun x y => by rw [← semilocalAddChar_add, add_zero]
  have hf : (1 : ℝ) ≤ k₀.factorial := by exact_mod_cast k₀.factorial_pos
  have hA : (1 : ℝ) ≤ 1 + ‖l‖ * n := le_add_of_nonneg_right (by positivity)
  refine ⟨k₀.factorial * (1 + ‖l‖ * n) ^ k₀, one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hA), fun f x₂ => ?_⟩
  set M := (1 + ‖l‖ * n) * max 1 (nA f) with hM
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA (le_max_left _ _)
  let p : Arch K n →L[ℝ] ℝ := l.comp (∑ j, ((ContinuousLinearMap.mul ℝ (ArchimedeanCompletionProduct K)).flip (φK K (f j)).1).comp
    (ContinuousLinearMap.proj j))
  have pa : ∀ x, p x = l (∑ j, x j * (φK K (f j)).1) := fun x => by simp [p, mul_comm]
  have pn : ‖p‖ ≤ M := p.opNorm_le_bound (by linarith) fun x => by
    rw [pa]
    refine (l.le_of_opNorm_le_of_le le_rfl (norm_sum_le_of_le (n := fun _ => ‖x‖ * max 1 (nA f)) _ fun j _ =>
      (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm x j) (le_max_of_le_right
        (norm_le_pi_norm (fun i => ((φK K (f i)).1 : ArchimedeanCompletionProduct K)) j)) (norm_nonneg _) (norm_nonneg _)))).trans ?_
    have : 0 ≤ ‖x‖ * max 1 (nA f) := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
    nlinarith
  have e : (fun x₁ => ph S χ f (x₁, x₂)) = fun x₁ => Complex.exp ((M * (M⁻¹ • p) x₁ : ℝ) * Complex.I) *
      semilocalAddChar S χ 0 fun v => ∑ j, x₂ j v * toV v.1 (f j) := funext fun x₁ => by
    rw [_root_.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by linarith), pa, ← hl, ← semilocalAddChar_add,
      add_zero, zero_add, ph]
  have db := fun x₁ => (CellEstimates.DerivativesBoundedAt.lin k₀ x₁ (M⁻¹ • p) (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith)]
    exact inv_mul_le_one_of_le₀ pn (by linarith))).const_mul (a := M) (A := M) (abs_of_nonneg (by linarith)).le
  rw [e]
  refine ⟨(((Complex.ofRealCLM.contDiff.comp (db 0).1).mul contDiff_const).cexp).mul contDiff_const,
    fun k hk x₁ => ((db x₁).cis (by linarith) (h.nrm _) hk).trans_eq ?_⟩
  rw [mul_one, hM, mul_pow, mul_assoc]
theorem phase_locally_constant_at_finite_places (h : IsNondegenerateAdeleCharacter χ) (S : Finset (Pl K)) (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : Fin n → K) (W : ℝ), 0 < W →
    (∀ j, ∀ v ∈ S, ‖toV v (f j)‖ ≤ W) → ∀ x₁ (x₂ x₂' : CellEstimates.Loc S n), (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ (C * W)⁻¹) →
      ph S χ f (x₁, x₂) = ph S χ f (x₁, x₂') := by
  have c : Continuous fun z : (v : S) → Fv K v.1 => semilocalAddChar S χ 0 z :=
    (continuous_semilocalAddChar₂ h).comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 (c.continuousAt (x := 0)) 1 one_pos
  have pw : ∀ z (k : ℕ), semilocalAddChar S χ 0 (k • z) = semilocalAddChar S χ 0 z ^ k := fun z k => by
    induction k with
    | zero => simp [semilocalAddChar_zero]
    | succ k ih => rw [succ_nsmul, pow_succ, ← ih, ← semilocalAddChar_add, add_zero]
  have tr : ∀ z, (∀ v, ‖z v‖ ≤ δ / 2) → semilocalAddChar S χ 0 z = 1 := fun z hz => AdelicSymplecticBasics.no_small (h.nrm _) fun k => by
    have := @hb (k • z) (by
      rw [dist_zero_right]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (r := δ / 2) (by positivity)).2 fun v => ?_) (by linarith)
      exact (IsUltrametricDist.norm_nsmul_le (z v) k).trans (hz v))
    rwa [pw, semilocalAddChar_zero, dist_eq_norm] at this
  refine ⟨1 + 2 / δ, le_add_of_nonneg_right (by positivity), fun f W hW hf x₁ x₂ x₂' hx => ?_⟩
  have := tr (fun v => ∑ j, (x₂ j v - x₂' j v) * toV v.1 (f j)) fun v =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => by
      rw [norm_mul]
      refine (mul_le_mul (hx j v) (hf j v.1 v.2) (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_inv, inv_mul_cancel_right₀ hW.ne', ← inv_div 2 δ]
      exact inv_anti₀ (by positivity) (by linarith)
  rw [← mul_one (ph S χ f (x₁, x₂')), ← this, ph, ph, ← semilocalAddChar_add, add_zero]
  congr 1
  funext v
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
def th (S : Finset (Pl K)) (χ : AddChar (AdeleRingProduct K) ℂ) (ν : K) (β : Fin n → K) : AddChar (Fin n → SIntegerRing₂ S) ℂ where
  toFun ζ := semilocalAddCharRational S χ (ν * ∑ j, (ζ j : K) * β j)
  map_zero_eq_one' := by simp [semilocalAddCharRational]; exact semilocalAddChar_zero
  map_add_eq_mul' a b := by
    rw [← semilocalAddCharRational_add, ← mul_add, ← Finset.sum_add_distrib]; simp [add_mul]
theorem th_cond (h : IsNondegenerateAdeleCharacter χ) (hO : IsTrivialOnIntegralOutside S χ) (ν : K) (β : Fin n → K) :
    den S (ν • diagonal β) ≤ cond (th S χ ν β) := fun a ha ζ => semilocalAddCharRational_of_mem_sIntegers h hO (by
  rw [Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  have := mul_mem (ζ j).2 (ha j j)
  convert this using 1
  simp [Algebra.smul_def]; ring)
theorem den_diag {β : Fin n → K} {m : ℕ} (hm : 1 ≤ m) (h : ∀ j, (m : K) ^ 2 * β j ∈ SIntegerRing₂ S) :
    (Ideal.absNorm (den S (diagonal β)) : ℝ) ≤ (m : ℝ) ^ (2 * Module.finrank ℚ K) := by
  have := CellEstimates.absNorm_le_nrm (I := den S (diagonal β)) (a := ((m ^ 2 : ℕ) : 𝓞 K))
    (Nat.cast_ne_zero.2 (by positivity)) fun i j => by
      by_cases e : i = j
      · subst e; simpa using h i
      · simp [diagonal_apply_ne _ e]
  rwa [CellEstimates.nrm_natCast, Nat.cast_pow, ← pow_mul] at this
end UnitaryConverseTheorem.Cell
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open Cell CellEstimates
theorem Cell.tail {δ N c Y ς : ℝ} {d : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ) (hN : 1 ≤ N) (hc : 1 ≤ c) (hY : 1 ≤ Y)
    (hς : 0 ≤ ς) (h : Y ≤ (c * δ) ^ (2 * d)) : (δ * N) ^ (-ς) ≤ c ^ ς * Y ^ (-(ς / d) / 2) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((c * δ) ^ (2 * d)) ^ (-(ς / d) / 2) ≤ Y ^ (-(ς / d) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h (by have := div_nonneg hς d0.le; linarith)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((2 * d : ℕ) : ℝ) * (-(ς / d) / 2) = -ς by push_cast; field_simp, Real.mul_rpow (by linarith) (by linarith),
    Real.rpow_neg (by linarith : 0 ≤ c), inv_mul_le_iff₀ (by positivity)] at h1
  exact (Real.rpow_le_rpow_of_nonpos (by linarith) (le_mul_of_one_le_right (by linarith) hN) (by linarith)).trans h1
theorem Cell.der {δ N ς : ℝ} {k : ℕ} (hδ : 1 ≤ δ) (hN : 1 ≤ N) (hς : 2 * (k : ℝ) ≤ ς) :
    (δ * N) ^ (-ς) * N ^ k ≤ 1 := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (δ * N) ^ (-ς) ≤ N ^ (-ς) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (le_mul_of_one_le_left (by linarith) hδ) (by linarith)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
set_option maxHeartbeats 800000 in
theorem tCells : TCells := by
  intro K _ _ S n χ P _ sz c i₀ k₀ ς b'' C M C₀ hχ hO hsz hk hM hC
  classical
  obtain ⟨Cp, hCp, hph⟩ := norm_iteratedFDeriv_ph_le hχ S n k₀
  obtain ⟨Cl, hCl, hloc⟩ := phase_locally_constant_at_finite_places hχ S n
  have hς : 0 ≤ ς := le_trans (by positivity) hk
  set d := Module.finrank ℚ K with hd
  have d1 : 1 ≤ d := finrank_pos'
  set c₁ := max 1 C with hc₁
  have c1 : 1 ≤ c₁ := le_max_left _ _
  have hCB : 0 ≤ Cp * c₁ := by positivity
  have hcς : 0 ≤ c₁ ^ ς := by positivity
  refine ⟨1, Cl, |c₁| + Cp * c₁ * (1 + c₁ ^ ς), hCl, fun D ν Y hD _ hν hνD hY => ?_⟩
  obtain ⟨I, wt, δ, t, f, β, m, w0, ws, wC, tc, hm, ht, hc⟩ := hC D ν hD hν hνD
  have hD1 : 1 ≤ nrm D := one_le_nrm hD.1
  let θ₀ : I → AddChar (Fin n → SIntegerRing₂ S) ℂ := fun i => th S χ ν (β i)
  let gh : I → AddChar (Fin n → SIntegerRing₂ S) ℂ → ℂ := fun i θ => if θ = θ₀ i then 1 else 0
  let small : I → Prop := fun i => (c₁ * δ i) ^ (2 * d) ≤ Y
  let φ : I → SemilocalVectorSpace S n → ℂ := fun i => ph S χ (f i)
  have hgh : ∀ i (Θ : Finset _), ∑ θ ∈ Θ, ‖gh i θ‖ ≤ 1 := fun i Θ => by
    simp only [gh, apply_ite norm, norm_one, norm_zero, Finset.sum_ite_eq']
    split_ifs <;> norm_num
  have cδ : ∀ i, C * δ i ≤ c₁ * δ i := fun i =>
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [(hm i).1])
  have hfin := finite_theta S n ν (1 * Y)
  have hw : ∀ Λ, 2 ≤ Λ → ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
      ∑' i, w i ≤ Cp * c₁ * Λ ^ M * nrm D ^ b'' ∧ ∀ i p, sz p ≤ Λ → (∀ k ≤ k₀, ∀ x : SemilocalVectorSpace S n,
        ‖t i p‖ * ‖iteratedFDeriv ℝ k (fun x₁ => φ i (x₁, x.2)) x.1‖ ≤ w i) ∧ ‖t i p‖ ≤ w i ∧
        (¬small i → ‖t i p‖ ≤ c₁ ^ ς * Y ^ (-(ς / d) / 2) * w i) := fun Λ hΛ => by
    have hA : 0 ≤ Λ ^ M * nrm D ^ b'' := by positivity
    refine ⟨fun i => Cp * (Λ ^ M * nrm D ^ b'' * wt i), fun i => by have := w0 i; positivity,
      (ws.mul_left _).mul_left _, ?_, fun i p hp => ?_⟩
    · rw [tsum_mul_left, tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wC.trans (le_max_right 1 C)) hA)
        (by linarith)).trans_eq (by ring)
    have h1 := ht Λ p hΛ hp i
    have hB : 0 ≤ Λ ^ M * nrm D ^ b'' * wt i := mul_nonneg hA (w0 i)
    set B := Λ ^ M * nrm D ^ b'' * wt i
    have N1 : 1 ≤ max 1 (nA (f i)) := le_max_left _ _
    set N := max 1 (nA (f i))
    have hδ := (hm i).1
    have hBC : B ≤ Cp * B := le_mul_of_one_le_left hB hCp
    refine ⟨fun k hk' x => ?_, h1.trans ((mul_le_of_le_one_right hB ?_).trans hBC), fun hi => h1.trans ?_⟩
    · refine (mul_le_mul h1 ((hph (f i) x.2).2 k hk' x.1) (norm_nonneg _) (by positivity)).trans ?_
      calc _ = Cp * B * ((δ i * N) ^ (-ς) * N ^ k₀) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (der hδ N1 hk)
    · exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_mul_of_one_le_of_one_le hδ N1) (by linarith)
    · rw [mul_comm]
      exact mul_le_mul (tail d1 hδ N1 c1 hY hς (not_le.1 hi).le) hBC hB (by positivity)
  obtain ⟨hG1, hG2, hG3⟩ := asm_smooth k₀ hsz small gh t φ (fun Λ => Cp * c₁ * Λ ^ M * nrm D ^ b'') hgh tc
    (fun i => continuous_phase₃ hχ _) (fun i x₂ => (hph _ x₂).1) fun Λ _ hΛ _ => by
      obtain ⟨w, h0, hs, hB, hw⟩ := hw Λ hΛ
      exact ⟨w, h0, hs, hB, fun i p hp _ k hk x _ => (hw i p hp).1 k hk x⟩
  refine ⟨hfin.toFinset, truncatedCharacterSeries small gh t φ, fun θ hθ => ?_, fun θ _ => hG1 θ,
    fun θ _ => hG2 θ, fun Λ p hΛ hp ζ hζ => ?_, fun Λ p hΛ hp => ?_,
    fun θ hθ => (hfin.mem_toFinset.1 hθ).imp fun _ h => h.2, fun θ _ x₁ p x₂ _ x₂' _ hxx => ?_⟩
  · obtain ⟨β, -, h, -⟩ := hfin.mem_toFinset.1 hθ
    exact isOfFinOrder_of_den_le h
  · obtain ⟨w, h0, hs, hB, hw⟩ := hw Λ hΛ
    have htail := asm_tail small gh t φ hgh (fun i x => norm_phase_eq_one₂ hχ _ x) hfin.toFinset
      (fun θ => θ ζ) (fun i => θ₀ i ζ) (emb S fun i => (ζ i : K) / D) p w (c₁ ^ ς * Y ^ (-(ς / d) / 2))
      (by positivity) h0 hs (fun i _ => (hw i p hp).2) (fun i => (hχ.nrm _).le)
      (fun i _ => ⟨θ₀ i, by simp [gh]⟩) fun i hi => by
        have : θ₀ i ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨diagonal (β i), isSymm_diagonal _, th_cond hχ hO _ _,
          (den_diag (hm i).2.1 (hm i).2.2.2.1).trans (by
            rw [one_mul]
            exact (pow_le_pow_left₀ (by positivity) ((hm i).2.2.1.trans (cδ i)) _).trans hi)⟩
        simp only [gh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos this]
    have hA := hc Λ p hΛ hp ζ hζ
    have heq : ∀ i, semilocalAddCharRational S χ (∑ j, (ζ j : K) / D * f i j) * semilocalAddCharRational S χ (ν * ∑ j, (ζ j : K) * β i j) * t i p =
        t i p * φ i (emb S fun i => (ζ i : K) / D) * θ₀ i ζ := fun i => by
      rw [← phase_emb_eq_char_sum, mul_assoc (t i p), mul_comm]; rfl
    rw [tsum_congr heq] at hA
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _) (final_a (by linarith) hD1
      (by positivity) hCB hcς le_rfl le_rfl le_rfl le_rfl (hA.trans ?_) (htail.trans ?_))
    · have : nrm D ^ (b'' - ς) ≤ nrm D ^ (b'' - ς / d) := Real.rpow_le_rpow_of_exponent_le hD1 (by
        have := div_le_self hς (show (1 : ℝ) ≤ d by exact_mod_cast d1); linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) this (by positivity)
        (by positivity)
    · gcongr
  · obtain ⟨Bd, h1, h2⟩ := hG3 hfin.toFinset Λ p hΛ hp
    exact ⟨Bd, fun θ _ k hk x hx => h1 θ k hk x hx.1, h2.trans (final_b (by linarith) hD1 hCB hcς le_rfl le_rfl)⟩
  · refine tsum_congr fun i => ?_
    by_cases hi : small i
    swap
    · simp [hi]
    congr 1
    refine hloc _ Y (by linarith) (fun j v hv => (((hm i).2.2.2.2 j v hv).trans (cδ i)).trans
      (le_trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le c1 (hm i).1) (by omega)) hi)) x₁ x₂ x₂' hxx
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
open CellEstimates (SIntegerRing₂)
variable {K : Type} [Field K] [NumberField K]
theorem norm_toV_eq_absv (v : Pl K) (x : K) : ‖toV v x‖ = CellEstimates.finitePlaceAbs₂ v x := (CellEstimates.finitePlaceAbs_eq_norm_embedding v x).symm
theorem norm_toV_natCast_le_one (v : Pl K) (m : ℕ) : ‖toV v (m : K)‖ ≤ 1 := by simpa using SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (m : 𝓞 K)
theorem loc_den (v : Pl K) {ι : Type} [Fintype ι] (X : ι → Fv K v) : ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ max 1 ‖X‖ ∧
    ∀ i, ‖toV v (N : K)‖ * ‖X i‖ ≤ 1 := by
  by_cases h : ∀ i, ‖X i‖ ≤ 1
  · exact ⟨1, le_rfl, by simp, by simpa using h⟩
  push Not at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖X i‖) ⟨j, Finset.mem_univ j⟩
  have h1 : 1 < ‖X i‖ := hj.trans_le (hi j (Finset.mem_univ j))
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow (x := X i) (by rintro e; rw [e, norm_zero] at h1; linarith)
  have q := SymplecticTransfer.one_lt_residueCard₇ v
  rw [hk, one_lt_zpow_iff_right₀ q] at h1
  lift k to ℕ using h1.le
  rw [zpow_natCast] at hk
  refine ⟨Ideal.absNorm v.asIdeal ^ k, Nat.one_le_pow _ _ (by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega), ?_, fun l => ?_⟩
  · push_cast
    exact le_max_of_le_right (hk.symm.trans_le (norm_le_pi_norm X i))
  · have a : ‖toV v ((Ideal.absNorm v.asIdeal : ℕ) : K)‖ ≤ (SymplecticTransfer.qv v)⁻¹ := by
      rw [← SymplecticTransfer.norm_lt_one_iff]
      simpa using (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K)).2 (Ideal.absNorm_mem _)
    rw [Nat.cast_pow, map_pow, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) a k) ((hi l (Finset.mem_univ l)).trans hk.le)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
theorem hf_fin (S : Finset (Pl K)) {ι : Type} [Fintype ι] (x : ι → K) :
    Function.HasFiniteMulSupport fun v : SymplecticTransfer.Pf K S => max 1 ‖fun i => toV v.1 (x i)‖ := by
  have : ∀ i, {v : Pl K | ¬‖toV v (x i)‖ ≤ 1}.Finite := fun i => by
    by_cases h : x i = 0
    · simp [h]
    · exact (CellEstimates.absValue_hasFiniteMulSupport h).subset fun v hv e => hv (by rw [norm_toV_eq_absv]; exact e.le)
  refine ((Set.finite_iUnion this).preimage Subtype.val_injective.injOn).subset fun v hv => ?_
  by_contra e
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at e
  exact hv (max_eq_left ((pi_norm_le_iff_of_nonneg zero_le_one).2 e))
theorem tDen : CommonDenominatorHeightBound := fun K _ _ S ι _ x => by
  classical
  have hfin := hf_fin S x
  choose N N1 N2 N3 using fun v : SymplecticTransfer.Pf K S => loc_den v.1 fun i => toV v.1 (x i)
  rw [hf, finprod_eq_prod _ hfin]
  refine ⟨Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => le_max_left _ _, ∏ v ∈ hfin.toFinset, N v,
    Finset.one_le_prod' fun v _ => N1 v, ?_, fun i => (CellEstimates.mem_sIntegerRing_iff_finitePlaceAbs_le_one _).2 fun v hv => ?_⟩
  · push_cast
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => N2 v
  · obtain ⟨c, hc⟩ : N ⟨v, hv⟩ ∣ ∏ v ∈ hfin.toFinset, N v := by
      by_cases e : ⟨v, hv⟩ ∈ hfin.toFinset
      · exact Finset.dvd_prod_of_mem _ e
      · have a := N2 ⟨v, hv⟩
        rw [show max 1 ‖fun i => toV v (x i)‖ = 1 from not_not.1 fun h => e (hfin.mem_toFinset.2 h)] at a
        rw [show N ⟨v, hv⟩ = 1 from le_antisymm (by exact_mod_cast a) (N1 _)]
        exact one_dvd _
    rw [hc, ← norm_toV_eq_absv, Nat.cast_mul, map_mul, map_mul, norm_mul, norm_mul, mul_right_comm]
    exact mul_le_one₀ (N3 ⟨v, hv⟩ i) (norm_nonneg _) (norm_toV_natCast_le_one v c)
theorem card_Icc_le {c A : ℝ} (hc : 0 ≤ c) (hA : 1 ≤ A) :
    ((Finset.Icc (-(⌈c * A⌉₊ : ℤ)) ⌈c * A⌉₊).card : ℝ) ≤ (2 * c + 3) * A := by
  rw [Int.card_Icc, show ((⌈c * A⌉₊ : ℤ) + 1 - -(⌈c * A⌉₊ : ℤ)).toNat = 2 * ⌈c * A⌉₊ + 1 by omega]
  have := (Nat.ceil_lt_add_one (show 0 ≤ c * A by positivity)).le
  push_cast; nlinarith
theorem count (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] : ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A →
    {x : ι → K | hf ∅ x * max 1 (nA x) ≤ A}.Finite ∧
    (Set.ncard {x : ι → K | hf ∅ x * max 1 (nA x) ≤ A} : ℝ) ≤ C * A ^ (Module.finrank ℚ K * Fintype.card ι + 1) := by
  classical
  let b : Module.Basis _ ℝ (ArchimedeanCompletionProduct K) := mixedEmbedding.latticeBasis K
  let e := b.equivFunL
  let c := ‖e.toContinuousLinearMap‖
  have c0 : 0 ≤ c := norm_nonneg _
  refine ⟨(2 * c + 3) ^ (Module.finrank ℚ K * Fintype.card ι), fun A hA => ?_⟩
  choose m m1 m2 m3 using fun x : ι → K => (tDen K ∅ ι x).2
  choose a ha using fun (x : ι → K) i => CellEstimates.exists_ringOfIntegers_eq_of_mem_sIntegerRing (m3 x i) (by simp)
  let J := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let f : (ι → K) → ℕ × (ι × J → ℤ) := fun x => (m x, fun p => (RingOfIntegers.basis K).repr (a x p.1) p.2)
  have inj : Function.Injective f := fun x y h => funext fun i => by
    have h1 : m x = m y := congrArg Prod.fst h
    have h2 : a x i = a y i := (RingOfIntegers.basis K).ext_elem fun j => congrFun (congrArg Prod.snd h) (i, j)
    have h3 := ha x i
    rw [h2, ha, h1] at h3
    exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 (by have := m1 y; omega)) h3).symm
  let T := Finset.Icc 1 ⌊A⌋₊ ×ˢ Fintype.piFinset fun _ : ι × J => Finset.Icc (-(⌈c * A⌉₊ : ℤ)) ⌈c * A⌉₊
  have mp : Set.MapsTo f {x : ι → K | hf ∅ x * max 1 (nA x) ≤ A} T := fun x hx => by
    have h1 := (tDen K ∅ ι x).1
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨m1 x, Nat.le_floor ((m2 x).trans
      ((le_mul_of_one_le_right (by linarith) (le_max_left _ _)).trans hx))⟩, Fintype.mem_piFinset.2 fun p => ?_⟩
    have h2 : ‖((φK K (a x p.1)).1 : ArchimedeanCompletionProduct K)‖ ≤ A := by
      rw [ha, map_mul, map_natCast, Prod.fst_mul, Prod.fst_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
        norm_smul, Real.norm_natCast]
      exact (mul_le_mul (m2 x) (le_max_of_le_right (norm_le_pi_norm (fun i => ((φK K (x i)).1 : ArchimedeanCompletionProduct K)) p.1))
        (norm_nonneg _) (by linarith)).trans hx
    have h3 := abs_le.1 (((norm_le_pi_norm _ p.2).trans (e.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl
      h2)).trans (Nat.le_ceil _))
    have h4 : e.toContinuousLinearMap (φK K (a x p.1)).1 p.2 = ((f x).2 p : ℝ) := by
      refine (mixedEmbedding.latticeBasis_repr_apply K (a x p.1) p.2).trans ?_
      rw [RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]; simp [f]
    rw [h4] at h3
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
  refine ⟨Set.Finite.of_injOn mp inj.injOn T.finite_toSet, (Nat.cast_le.2
    (Set.ncard_le_ncard_of_injOn _ mp inj.injOn T.finite_toSet)).trans ?_⟩
  have hJ : Fintype.card J = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  rw [Set.ncard_coe_finset, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, hJ, mul_comm (Fintype.card ι), pow_succ, ← mul_assoc, ← mul_pow, mul_comm, Nat.card_Icc]
  push_cast
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (card_Icc_le c0 hA) _) (by simpa using Nat.floor_le (by linarith))
    (by positivity) (by positivity)
theorem tNorth : NorthcottSummable := fun K _ _ ι _ => by
  obtain ⟨C, h⟩ := count K ι
  have h1 : ∀ x : ι → K, 1 ≤ hf ∅ x * max 1 (nA x) := fun x =>
    one_le_mul_of_one_le_of_one_le (tDen K ∅ ι x).1 (le_max_left _ _)
  refine (LocalHarmonicAnalysis.Four.sum_count (fun x => one_pos.trans_le (h1 x)) h).of_nonneg_of_le
    (fun x => Real.rpow_nonneg (by linarith [h1 x]) _) fun x => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith [h1 x])]
  refine Real.rpow_le_rpow_of_exponent_le (h1 x) ?_
  push_cast
  have : (0 : ℝ) ≤ Module.finrank ℚ K * Fintype.card ι := by positivity
  nlinarith
end UnitaryConverseTheorem
end
end
