import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.ExponentialSumRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.FractionFieldNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TwistNorm

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ} {io : ℂ_[p] →+* CC}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem nu_regroup (S : thickLeafComponentSetting io β r Ξ) (π : Fin (m + 1) → (Fin h → ℤ_[p]) → Fin h → ℤ_[p])
    (hπ : ∀ i a, π i a ∈ Ξ i ∧ r i * ‖β i (a - π i a)‖ < expConvergenceRadius p) {ι : Type} (s : Finset ι)
    (y : ι → Fin (m + 1) → Fin h → ℤ_[p]) (c : ι → PS m CC) (hc : ∀ x ∈ s, IsRestricted r (c x)) :
    ∃ G, isComponentDecomposition β r Ξ (∑ x ∈ s, ex (fun i => β i (y x i)) * c x) G ∧
      ∀ ξ, (∀ x ∈ s, (fun i => π i (y x i)) ≠ ξ) → G ξ = 0 := by
  classical
  let ρ : ι → Fin (m + 1) → Fin h → ℤ_[p] := fun a i => π i (y a i)
  refine ⟨fun ξ => ∑ a ∈ s.filter (fun a => ρ a = ξ), ex (fun i => β i (y a i - ρ a i)) * c a, ⟨?_, ?_⟩, ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := Fintype.piFinset Ξ) (g := ρ)
      (fun a _ => Fintype.mem_piFinset.mpr fun i => (hπ i (y a i)).1)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_assoc, expSeries_mul_expSeries, ← (Finset.mem_filter.mp ha).2]
    congr 2
    funext i
    simp [thickLeaf_beta_sub (Set_add S)]
  · intro ξ _
    refine Finset.sum_induction _ (IsRestricted r) (fun a b => isRestricted.add r) (isRestricted_zero r)
      fun a ha => ?_
    obtain ⟨K, -, hK⟩ := Le_of_restr (hc a (Finset.mem_filter.mp ha).1)
    exact (gaussLe_mul (Set_nn S) (gaussLe_expSeries_one (extendsPadicNorm_of_thickLeaf S) (Set_nn S) fun i => (hπ i (y a i)).2) hK).1
  · intro ξ hξ
    exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (hξ a (Finset.mem_filter.mp ha).1)

theorem nu_key (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hG : Gen β r) {ι : Type}
    (T : Finset ι) (y : ι → Fin (m + 1) → Fin h → ℤ_[p]) (g : ι → PS m CC) (hg : ∀ x ∈ T, IsRestricted r (g x))
    {K : ℝ} (hf : HLe β r (∑ x ∈ T, ex (fun i => β i (y x i)) * g x) K) (P : PS m CC → Prop) (P0 : P 0)
    (Pa : ∀ u v, P u → P v → P (u + v))
    (Pe : ∀ x ∈ T, ∀ v, HasGaussNormLe r v K → P (ex (fun i => β i (y x i)) * v)) :
    P (∑ x ∈ T, ex (fun i => β i (y x i)) * g x) := by
  classical
  obtain ⟨Ξ, S⟩ := Set_exists (β := β) (r := r) hio lin fun i => (hG i).1
  choose π hπ _ using S.rep
  obtain ⟨T', u, e, hu⟩ := hf
  let Q : (Fin (m + 1) → Fin h → ℤ_[p]) → Prop := fun b => ∃ x ∈ T, (fun i => π i (y x i)) = fun i => π i (b i)
  obtain ⟨G0, h0, z0⟩ := nu_regroup S π hπ T y g hg
  obtain ⟨G1, h1, z1⟩ := nu_regroup S π hπ (T'.filter Q) (fun b => b) u
    fun b hb => (hu b (Finset.mem_filter.mp hb).1).1
  obtain ⟨G2, h2, z2⟩ := nu_regroup S π hπ (T'.filter fun b => ¬ Q b) (fun b => b) u
    fun b hb => (hu b (Finset.mem_filter.mp hb).1).1
  have e' := e.trans (Finset.sum_filter_add_sum_filter_not T' Q _).symm
  have h3 : isComponentDecomposition β r Ξ (∑ x ∈ T, ex (fun i => β i (y x i)) * g x) (fun ξ => G1 ξ + G2 ξ) := by
    refine ⟨?_, fun a ha => isRestricted.add r (h1.2 a ha) (h2.2 a ha)⟩
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← h1.1, ← h2.1]
    exact e'
  have h4 : ∑ b ∈ T'.filter (fun b => ¬ Q b), ex (fun i => β i (b i)) * u b = 0 := by
    rw [h2.1]
    refine Finset.sum_eq_zero fun ξ hξ => ?_
    suffices G2 ξ = 0 by rw [this, mul_zero]
    by_cases hx : ∃ x ∈ T, (fun i => π i (y x i)) = ξ
    · refine z2 ξ fun b hb eb => (Finset.mem_filter.mp hb).2 ?_
      obtain ⟨x, hx, ex⟩ := hx
      exact ⟨x, hx, ex.trans eb.symm⟩
    · have a0 := z0 ξ fun x hx' e => hx ⟨x, hx', e⟩
      have a1 := z1 ξ fun b hb eb => by
        obtain ⟨x, hx', ex⟩ := (Finset.mem_filter.mp hb).2
        exact hx ⟨x, hx', ex.trans eb⟩
      have := Cmp_unique S hG h0 h3 ξ hξ
      simp only [a0, a1, zero_add] at this
      exact this.symm
  rw [e', h4, add_zero]
  refine Finset.sum_induction _ P Pa P0 fun b hb => ?_
  obtain ⟨hb1, x, hx, exb⟩ := Finset.mem_filter.mp hb
  have hs : ∀ i, r i * ‖β i (b i) - β i (y x i)‖ < expConvergenceRadius p := fun i => by
    have e1 : π i (y x i) = π i (b i) := congrFun exb i
    have a1 := (hπ i (b i)).2
    have a2 := (hπ i (y x i)).2
    rw [e1] at a2
    rw [thickLeaf_beta_sub (Set_add S)] at a1 a2
    have : ‖β i (b i) - β i (y x i)‖ ≤ max ‖β i (b i) - β i (π i (b i))‖ ‖β i (y x i) - β i (π i (b i))‖ := by
      have := IsUltrametricDist.norm_add_le_max (β i (b i) - β i (π i (b i))) (-(β i (y x i) - β i (π i (b i))))
      rwa [norm_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at this
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left this (S.pos i).le) ?_
    rw [mul_max_of_nonneg _ _ (S.pos i).le]
    exact max_lt a1 a2
  have := Pe x hx _ (by
    simpa using gaussLe_mul (Set_nn S) (gaussLe_expSeries_one (extendsPadicNorm_of_thickLeaf S) (Set_nn S) hs) (hu b hb1))
  rw [← mul_assoc, expSeries_mul_expSeries] at this
  convert this using 3
  funext i
  simp

omit [CharZero CC] in
theorem nu_Le_gauss {f : PS m CC} (hf : IsRestricted r f) : HasGaussNormLe r f (polyradiusGaussNorm r f) :=
  ⟨hf, fun I => by rw [← finsupp_prod_pow_eq_prod]; exact norm_coeff_mul_le_polyradiusGaussNorm hf I⟩

omit [CharZero CC] in
theorem nu_gauss_le (hr : ∀ i, 0 ≤ r i) {f : PS m CC} {K : ℝ} (hf : HasGaussNormLe r f K) : polyradiusGaussNorm r f ≤ K :=
  polyradiusGaussNorm_le_of_forall_le (Le_nonneg hr hf) fun t => by rw [finsupp_prod_pow_eq_prod]; exact hf.2 t

theorem Le_of_HLe_of_isRestricted (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hG : Gen β r) {f : PS m CC}
    (hf : IsRestricted r f) {K : ℝ} (hK : 0 ≤ K) (hH : HLe β r f K) : HasGaussNormLe r f K := by
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  have e1 : (ex (fun i => β i ((0 : Fin (m + 1) → Fin h → ℤ_[p]) i)) : PS m CC) = 1 :=
    bracket_zero_eq_one (additiveForm_apply_zero (beta_add_of_lin io lin))
  have := nu_key hio lin hG ({()} : Finset Unit) (fun _ => 0) (fun _ => f) (fun _ _ => hf) (K := K)
    (by rw [Finset.sum_singleton, e1, one_mul]; exact hH) (fun u => HasGaussNormLe r u K) (gaussLe_zero r hK)
    (fun u v hu hv => by simpa using gaussLe_add hr hu hv) (fun _ _ v hv => by rw [e1, one_mul]; exact hv)
  rwa [Finset.sum_singleton, e1, one_mul] at this

theorem DLe_of_HLe_sublattice (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hG : Gen β r) {h' : ℕ}
    {β' : Fin (m + 1) → (Fin h' → ℤ_[p]) → CC} (hb : ∀ i x, ∃ a, β' i x = β i a) {A' : Set (Fin h' → ℤ_[p])}
    {f : PS m CC} (hf : f ∈ CharacterSumFunctions β' A' r) {K : ℝ} (hK : 0 ≤ K) (hH : HLe β r f K) : DLe β' A' r f K := by
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  choose y hy using hb
  obtain ⟨K0, T, g, hT, rfl, hg⟩ := hf
  have e : ∀ x, br β' x = ex fun i => β i (y i x) := fun x => by
    rw [br]; congr 1; funext i; exact hy i x
  simp only [e] at hH ⊢
  exact nu_key hio lin hG T (fun x i => y i x) g (fun x hx => (hg x hx).1) hH (fun u => DLe β' A' r u K)
    DLe_zero_series (fun u v hu hv => by simpa using DLe_add_max hr hK hK hu hv)
    (fun x hx v hv => by rw [← e]; exact DLe_bracket_mul (hT x hx) hv)

omit [CharZero CC] in
theorem HLe_of_DLe_sublattice (hr : ∀ i, 0 ≤ r i) {h' : ℕ} {β' : Fin (m + 1) → (Fin h' → ℤ_[p]) → CC}
    (hb : ∀ i x, ∃ a, β' i x = β i a) {A' : Set (Fin h' → ℤ_[p])} {f : PS m CC} {K : ℝ}
    (hf : DLe β' A' r f K) : HLe β r f K := by
  choose y hy using hb
  obtain ⟨T, g, -, rfl, hg⟩ := hf
  refine Finset.sum_induction _ (fun f => HLe β r f K) (fun _ _ h1 h2 => by simpa using HLe_add hr h1 h2)
    HLe_zero fun x hx => ?_
  have e : br β' x = ex fun i => β i (y i x) := by
    rw [br]; congr 1; funext i; exact hy i x
  rw [e]
  exact HLe_ex (fun i => y i x) (hg x hx)

theorem nu_le_of_pow {a b C : ℝ} (hb : 0 ≤ b) (h : ∀ n : ℕ, a ^ (n + 1) ≤ C * b ^ (n + 1)) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    have := h 0
    simp at this
    linarith
  · have h1 : 1 < a / b := (one_lt_div hb0).mpr hab
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt h1).comp
      (Filter.tendsto_add_atTop_nat 1)).eventually_gt_atTop C).exists
    have := h n
    simp only [Function.comp, div_pow] at hn
    rw [lt_div_iff₀ (pow_pos hb0 _)] at hn
    linarith

theorem nu_cmp {R : Type} [Monoid R] (S : Set R) (hS : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) {μ μ' : R → ℝ}
    (h0 : ∀ f ∈ S, 0 ≤ μ f) (hm : ∀ f ∈ S, ∀ g ∈ S, μ (f * g) = μ f * μ g)
    (hm' : ∀ f ∈ S, ∀ g ∈ S, μ' (f * g) = μ' f * μ' g) {C : ℝ} (hC : ∀ f ∈ S, μ' f ≤ C * μ f) :
    ∀ f ∈ S, μ' f ≤ μ f := by
  intro f hf
  have : ∀ n : ℕ, f ^ (n + 1) ∈ S ∧ μ (f ^ (n + 1)) = μ f ^ (n + 1) ∧ μ' (f ^ (n + 1)) = μ' f ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [pow_succ f (n + 1), hm _ ih.1 _ hf, hm' _ ih.1 _ hf, ih.2.1, ih.2.2]
      exact ⟨hS _ ih.1 _ hf, (pow_succ _ _).symm, (pow_succ _ _).symm⟩
  refine nu_le_of_pow (C := C) (h0 f hf) fun n => ?_
  rw [← (this n).2.1, ← (this n).2.2]
  exact hC _ (this n).1

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
