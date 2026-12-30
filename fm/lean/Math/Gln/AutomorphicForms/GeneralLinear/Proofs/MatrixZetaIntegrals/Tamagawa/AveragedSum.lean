import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Tamagawa.CosetTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

section perm
variable {G Q : Type} [Group G] [MulAction G Q]
theorem perm_hasSum (g : G) (F : Q → ℂ) (s : ℂ) (h : HasSum F s) : HasSum (fun x => F (g • x)) s :=
  (Equiv.hasSum_iff (MulAction.toPerm g)).2 h
theorem perm_summable (g : G) (F : Q → ℝ) (h : Summable F) : Summable (fun x => F (g • x)) :=
  (Equiv.summable_iff (MulAction.toPerm g)).2 h
theorem perm_tsum (g : G) (F : Q → ℝ) : ∑' x, F (g • x) = ∑' x, F x :=
  (MulAction.toPerm g).tsum_eq F
end perm

theorem avg_sum (h1 : NumberFieldPlaces.St_q1) (hc : AdelicAnalysis.St_cmp) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) (hherm : MatrixZetaIntegrals.St_herm)
    {ϖ : (kv v)ˣ} (hU : Unif v ϖ) [MeasurableSpace (KO v n)] [BorelSpace (KO v n)] [CompactSpace (KO v n)]
    (ν : Measure (KO v n)) [IsProbabilityMeasure ν] (ω : GL (Fin n) (kv v) → ℂ) (hcont : Continuous ω)
    (hR : ∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g) (X s : ℂ) (hB : HasSum (BorelCosetSummand X ω) s)
    (hBn : Summable fun x => ‖BorelCosetSummand X ω x‖) :
    HasSum (BorelCosetSummand X (fun g => ∫ κ, ω (κ.1 * g) ∂ν)) s := by
  set S0 : Set (GL (Fin n) (kv v) ⧸ KO v n) := {x | MatrixZetaIntegrals.Inv x.out}
  have : Countable S0 := (countable_inv h1 hc hiwa hm hherm hU).to_subtype
  set f : (GL (Fin n) (kv v) ⧸ KO v n) → KO v n → ℂ := fun x κ =>
    if MatrixZetaIntegrals.Inv x.out then ω (κ.1 * x.out) * X ^ od (GeneralLinearGroup.det x.out).val else 0 with hf_def
  have hf : ∀ x κ, f x κ = BorelCosetSummand X ω (κ.1 • x) := fun x κ => (fs_smul hc hm hR X κ.2 x).symm
  have hint : ∀ x, BorelCosetSummand X (fun g => ∫ κ, ω (κ.1 * g) ∂ν) x = ∫ κ, f x κ ∂ν := by
    intro x
    simp only [BorelCosetSummand, hf_def]
    split_ifs
    · rw [integral_mul_const]
    · simp
  have hcontf : ∀ x, Continuous (f x) := by
    intro x
    simp only [hf_def]
    split_ifs
    · exact (hcont.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const
    · exact continuous_const
  have hintf : ∀ x, Integrable (f x) ν := fun x =>
    (hcontf x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hκ : ∀ κ : KO v n, HasSum (fun x => f x κ) s := by
    intro κ
    simp only [hf]
    exact perm_hasSum (κ.1 : GL (Fin n) (kv v)) (BorelCosetSummand X ω) s hB
  have hκn : ∀ κ : KO v n, ∑' x, ‖f x κ‖ = ∑' x, ‖BorelCosetSummand X ω x‖ := by
    intro κ
    simp only [hf]
    exact perm_tsum (κ.1 : GL (Fin n) (kv v)) (fun x => ‖BorelCosetSummand X ω x‖)
  have hκs : ∀ κ : KO v n, Summable fun x => ‖f x κ‖ := by
    intro κ
    simp only [hf]
    exact perm_summable (κ.1 : GL (Fin n) (kv v)) (fun x => ‖BorelCosetSummand X ω x‖) hBn
  have hsupp : ∀ κ : KO v n, Function.support (fun x => f x κ) ⊆ S0 := by
    intro κ x hx
    by_contra h
    exact hx (by simp only [hf_def]; exact if_neg h)
  have hsn : Summable fun i : S0 => ∫ κ, ‖f i.1 κ‖ ∂ν := by
    refine summable_of_sum_le (c := ∑' x, ‖BorelCosetSummand X ω x‖) (fun i => integral_nonneg (fun κ => norm_nonneg _)) (fun u => ?_)
    rw [← integral_finsetSum u (fun i _ => (hintf i.1).norm)]
    have hle : ∀ κ : KO v n, ∑ i ∈ u, ‖f i.1 κ‖ ≤ ∑' x, ‖BorelCosetSummand X ω x‖ := by
      intro κ
      rw [← hκn κ]
      have := Finset.sum_map u (Function.Embedding.subtype _) (fun x => ‖f x κ‖)
      simp only [Function.Embedding.coe_subtype] at this
      rw [← this]
      exact (hκs κ).sum_le_tsum _ (fun _ _ => norm_nonneg _)
    calc ∫ κ, ∑ i ∈ u, ‖f i.1 κ‖ ∂ν ≤ ∫ _κ, ∑' x, ‖BorelCosetSummand X ω x‖ ∂ν :=
          integral_mono (integrable_finset_sum _ fun i _ => (hintf i.1).norm) (integrable_const _) hle
      _ = ∑' x, ‖BorelCosetSummand X ω x‖ := by simp
  have hH := hasSum_integral_of_summable_integral_norm (F := fun i : S0 => f i.1) (fun i => hintf i.1) hsn
  have hval : ∫ κ, ∑' i : S0, f i.1 κ ∂ν = s := by
    have : ∀ κ : KO v n, ∑' i : S0, f i.1 κ = s := fun κ =>
      (tsum_subtype_eq_of_support_subset (hsupp κ)).trans (hκ κ).tsum_eq
    simp [this]
  rw [hval] at hH
  have hsF : Function.support (BorelCosetSummand X (fun g => ∫ κ, ω (κ.1 * g) ∂ν)) ⊆ S0 := by
    intro x hx
    by_contra h
    exact hx (by simp only [BorelCosetSummand]; exact if_neg h)
  refine (hasSum_subtype_iff_of_support_subset hsF).1 ?_
  have e : (BorelCosetSummand X (fun g => ∫ κ, ω (κ.1 * g) ∂ν) ∘ ((↑) : S0 → _)) = fun i : S0 => ∫ κ, f i.1 κ ∂ν :=
    funext fun i => hint i.1
  rw [e]
  exact hH

end GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
