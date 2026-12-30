import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.TestFunctions
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace IsobaricSumTheory.Dec1
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct aT matL d1 pI pF)
section gen
variable {A : Type} [CommRing A] {n j : ℕ}
theorem blk_add (x y : RamanujanSelberg.Blk n j → A) : RamanujanSelberg.blk (x + y) = RamanujanSelberg.blk x + RamanujanSelberg.blk y := by
  ext a b; simp only [RamanujanSelberg.blk, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
theorem uni_add (x y : RamanujanSelberg.Blk n j → A) : RamanujanSelberg.uni (x + y) = RamanujanSelberg.uni x * RamanujanSelberg.uni y := by
  apply Units.ext
  show (1 + RamanujanSelberg.blk (x + y) : Matrix (Fin n) (Fin n) A) = (1 + RamanujanSelberg.blk x) * (1 + RamanujanSelberg.blk y)
  rw [add_mul, one_mul, mul_add, mul_one, RamanujanSelberg.blk_mul, blk_add]; abel
theorem uni_zero : RamanujanSelberg.uni (fun _ : RamanujanSelberg.Blk n j => (0 : A)) = 1 := by
  apply Units.ext
  show (1 + RamanujanSelberg.blk (fun _ : RamanujanSelberg.Blk n j => (0 : A)) : Matrix (Fin n) (Fin n) A) = 1
  have : RamanujanSelberg.blk (fun _ : RamanujanSelberg.Blk n j => (0 : A)) = 0 := by
    ext a b; simp only [RamanujanSelberg.blk, of_apply, Matrix.zero_apply]; split_ifs <;> rfl
  rw [this, add_zero]
theorem uni_map {B : Type} [CommRing B] (f : A →+* B) (x : RamanujanSelberg.Blk n j → A) :
    GeneralLinearGroup.map f (RamanujanSelberg.uni x) = RamanujanSelberg.uni (fun p => f (x p)) := by
  apply Units.ext
  ext a b
  show f ((1 + RamanujanSelberg.blk x : Matrix (Fin n) (Fin n) A) a b) = (1 + RamanujanSelberg.blk (fun p => f (x p)) : Matrix (Fin n) (Fin n) B) a b
  simp only [Matrix.add_apply, RamanujanSelberg.blk, of_apply, one_apply]
  split_ifs <;> simp
theorem uni_triv (x : RamanujanSelberg.Blk n j → A) (h : ¬ (0 < j ∧ j < n)) : RamanujanSelberg.uni x = 1 := by
  apply Units.ext
  show (1 + RamanujanSelberg.blk x : Matrix (Fin n) (Fin n) A) = 1
  have : RamanujanSelberg.blk x = 0 := by
    ext a b; simp only [RamanujanSelberg.blk, of_apply, Matrix.zero_apply]
    rw [dif_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨by omega, by omega⟩
  rw [this, add_zero]
theorem uni_ent (x : RamanujanSelberg.Blk n j → A) (p : RamanujanSelberg.Blk n j) : (RamanujanSelberg.uni x).val p.1.1 p.1.2 = x p := by
  show (1 + RamanujanSelberg.blk x : Matrix (Fin n) (Fin n) A) p.1.1 p.1.2 = x p
  have hne : p.1.1 ≠ p.1.2 := fun e => by
    have h := p.2
    rw [e] at h
    omega
  rw [Matrix.add_apply, one_apply_ne hne, zero_add]
  simp only [RamanujanSelberg.blk, of_apply]
  rw [dif_pos p.2]
theorem blk_cont [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (RamanujanSelberg.blk : (RamanujanSelberg.Blk n j → A) → Matrix (Fin n) (Fin n) A) :=
  continuous_matrix fun a b => by
    simp only [RamanujanSelberg.blk, of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
theorem uni_cont [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (RamanujanSelberg.uni : (RamanujanSelberg.Blk n j → A) → GL (Fin n) A) :=
  Units.continuous_iff.2 ⟨continuous_const.add blk_cont, continuous_const.sub blk_cont⟩
theorem uni_rad (hj : 0 < j) (hjn : j < n) (x : RamanujanSelberg.Blk n j → A) :
    SymplecticTransfer.Rad (LocalHarmonicAnalysis.CuspFormDecay.wc (⟨j - 1, by omega⟩ : Fin n)) (RamanujanSelberg.uni x).val := by
  intro a b hab
  show (1 + RamanujanSelberg.blk x : Matrix (Fin n) (Fin n) A) a b = (1 : Matrix (Fin n) (Fin n) A) a b
  rw [Matrix.add_apply]
  simp only [RamanujanSelberg.blk, of_apply]
  rw [dif_neg, add_zero]
  rintro ⟨h1, h2⟩
  exact absurd hab (not_le.2 (LocalHarmonicAnalysis.CuspFormDecay.wc_lt_wc_iff.2 ⟨Fin.le_def.2 (by simp; omega), Fin.lt_def.2 (by simp; omega)⟩))
end gen
section grp
variable {K : Type} [Field K] [NumberField K] {n j : ℕ}
set_option maxHeartbeats 800000 in
theorem norm_matL_unipotent_le (x : RamanujanSelberg.Blk n j → AdeleRingProduct K) {b : ℝ} (hb : 0 ≤ b) (h : ∀ p, ‖(x p).1‖ ≤ b) :
    ‖matL (RamanujanSelberg.uni x :)‖ ≤ 1 + b := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun c => ?_
  show ‖((1 + RamanujanSelberg.blk x : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) a c).1‖ ≤ 1 + b
  rw [Matrix.add_apply, Prod.fst_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [one_apply]; split_ifs <;> simp
  · simp only [RamanujanSelberg.blk, of_apply]
    split_ifs
    · exact h _
    · simpa using hb
theorem norm_matL_conj_le (u X : GL (Fin n) (AdeleRingProduct K)) : ‖matL (u⁻¹ * X * u)‖ ≤
    (Fintype.card (Fin n) : ℝ) * ((Fintype.card (Fin n) : ℝ) * (‖matL u⁻¹‖ * ‖matL X‖) * ‖matL u‖) := by
  rw [LocalHarmonicAnalysis.FlathNumberField.archimedeanMatrix_mul₂, LocalHarmonicAnalysis.FlathNumberField.archimedeanMatrix_mul₂]
  refine (LocalHarmonicAnalysis.FlathNumberField.norm_matrixMul_le₂ _ _).trans ?_
  gcongr
  exact LocalHarmonicAnalysis.FlathNumberField.norm_matrixMul_le₂ _ _
theorem bound2 {S : Set (GL (Fin n) (AdeleRingProduct K))} (hS : IsCompact S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ S, ‖matL u‖ ≤ M ∧ ‖matL u⁻¹‖ ≤ M := by
  obtain ⟨a, ha⟩ := hS.exists_bound_of_continuousOn (f := fun u => matL u) LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂.continuousOn
  obtain ⟨b, hb⟩ := hS.exists_bound_of_continuousOn (f := fun u => matL u⁻¹)
    (LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂.comp continuous_inv).continuousOn
  exact ⟨max (max a b) 0, le_max_right _ _, fun u hu => ⟨(ha u hu).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hb u hu).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
theorem fin_part {Ω C : Set (GL (Fin n) (AdeleRingProduct K))} (hΩ : IsCompact Ω) (hC : IsCompact C) {W : Set (GL (Fin n) (AdeleRingProduct K))}
    (hWo : IsOpen W) (hW : (1 : GL (Fin n) (AdeleRingProduct K)) ∈ W) :
    ∃ N : RamanujanSelberg.Blk n j → Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ p, N p ∈ 𝓝 0) ∧ ∀ z : RamanujanSelberg.Blk n j → AutomorphicRepresentationsGL.FiniteAdeles₄ K, (∀ p, z p ∈ N p) →
      ∀ u ∈ Ω, ∀ k ∈ C, ∀ τ : Fin n → ℝ,
        (u * aT τ * k)⁻¹ * RamanujanSelberg.uni (fun p => ((0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K), z p)) * (u * aT τ * k) ∈ W := by
  let F : (RamanujanSelberg.Blk n j → AutomorphicRepresentationsGL.FiniteAdeles₄ K) × (GL (Fin n) (AdeleRingProduct K) × GL (Fin n) (AdeleRingProduct K)) → GL (Fin n) (AdeleRingProduct K) :=
    fun w => w.2.2⁻¹ * (w.2.1⁻¹ * RamanujanSelberg.uni (fun p => ((0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K), w.1 p)) * w.2.1) * w.2.2
  have h1 : Continuous fun w : (RamanujanSelberg.Blk n j → AutomorphicRepresentationsGL.FiniteAdeles₄ K) × (GL (Fin n) (AdeleRingProduct K) × GL (Fin n) (AdeleRingProduct K)) =>
      RamanujanSelberg.uni (fun p => ((0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K), w.1 p)) :=
    uni_cont.comp (continuous_pi fun p => continuous_const.prodMk ((continuous_apply p).comp continuous_fst))
  have hF : Continuous F := by
    simp only [F]
    fun_prop
  obtain ⟨U, Vv, hUo, -, h0, hsub, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : RamanujanSelberg.Blk n j → AutomorphicRepresentationsGL.FiniteAdeles₄ K))) (hΩ.prod hC) (hWo.preimage hF) (by
      rintro ⟨z, u, k⟩ ⟨hz, -⟩
      rw [Set.mem_singleton_iff] at hz
      subst hz
      show F (0, u, k) ∈ W
      simp only [F]
      rw [show (fun p : RamanujanSelberg.Blk n j => ((0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K), (0 : RamanujanSelberg.Blk n j → AutomorphicRepresentationsGL.FiniteAdeles₄ K) p)) = fun _ => (0 : AdeleRingProduct K) from rfl,
        uni_zero]
      simpa using hW)
  have hU : U ∈ 𝓝 (0 : RamanujanSelberg.Blk n j → AutomorphicRepresentationsGL.FiniteAdeles₄ K) := hUo.mem_nhds (h0 rfl)
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hIt⟩ := hU
  refine ⟨t, ht, fun z hz u hu k hk τ => ?_⟩
  have hFz : F (z, u, k) ∈ W := hUV ⟨hIt fun p _ => hz p, hsub ⟨hu, hk⟩⟩
  set X := RamanujanSelberg.uni (fun p => ((0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K), z p))
  have hX : pI X = 1 := by
    rw [uni_map]
    exact uni_zero
  have hY : pI (u⁻¹ * X * u) = 1 := by
    rw [map_mul, map_mul, hX, mul_one, map_inv, inv_mul_cancel]
  have hc := LocalHarmonicAnalysis.FlathNumberField.fin_comm (LocalHarmonicAnalysis.FlathNumberField.aT_F (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (R := LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) τ) hY
  have e : (u * aT τ * k)⁻¹ * X * (u * aT τ * k) = F (z, u, k) := by
    calc (u * aT τ * k)⁻¹ * X * (u * aT τ * k) = k⁻¹ * ((aT τ)⁻¹ * ((u⁻¹ * X * u) * aT τ)) * k := by group
      _ = F (z, u, k) := by rw [hc]; show _ = k⁻¹ * (u⁻¹ * X * u) * k; group
  rw [e]
  exact hFz
end grp
end IsobaricSumTheory.Dec1
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace IsobaricSumTheory.Dec2
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct aT matL d1 pI pF)
open IsobaricSumTheory.Dec1
variable {K : Type} [Field K] [NumberField K] {n j : ℕ}
theorem arch_part (hj : 0 < j) (hjn : j < n) {Ω C : Set (GL (Fin n) (AdeleRingProduct K))} (hΩ : IsCompact Ω) (hC : IsCompact C)
    (hU : ∀ u ∈ Ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) {W : Set (GL (Fin n) (AdeleRingProduct K))} (hW : W ∈ 𝓝 1) (b : ℝ) (hb : 0 ≤ b) :
    ∃ T : ℝ, ∀ z : RamanujanSelberg.Blk n j → LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K, (∀ p, ‖z p‖ ≤ b) → ∀ u ∈ Ω, ∀ k ∈ C, ∀ τ : Fin n → ℝ,
      (∀ a c : Fin n, a.val < j → j ≤ c.val → T ≤ τ a - τ c) →
      (u * aT τ * k)⁻¹ * RamanujanSelberg.uni (fun p => (z p, (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ K))) * (u * aT τ * k) ∈ W := by
  obtain ⟨δ, hδ, hV⟩ := LocalHarmonicAnalysis.FlathNumberField.near_L hW
  obtain ⟨Mu, hMu0, hMu⟩ := bound2 hΩ
  obtain ⟨Mk, hMk0, hMk⟩ := bound2 hC
  set m : ℝ := (Fintype.card (Fin n) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set P : ℝ := m * (m * (Mk * (m * (m * (Mu * (1 + b)) * Mu))) * Mk) with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨Real.log ((P + 1) / δ), fun z hz u hu k hk τ hτ => ?_⟩
  set X := RamanujanSelberg.uni (fun p => (z p, (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ K))) with hXd
  set Y := u⁻¹ * X * u with hYd
  set Z := (aT τ)⁻¹ * Y * aT τ with hZd
  have e : (u * aT τ * k)⁻¹ * X * (u * aT τ * k) = k⁻¹ * Z * k := by
    rw [hZd, hYd]; group
  rw [e]
  have hcY : SymplecticTransfer.Rad (LocalHarmonicAnalysis.CuspFormDecay.wc (⟨j - 1, by omega⟩ : Fin n)) Y.val := LocalHarmonicAnalysis.FlathNumberField.conj_U (hU u hu) (uni_rad hj hjn _)
  have hZ : d1 Z ≤ Real.exp (-Real.log ((P + 1) / δ)) * ‖matL Y‖ := by
    refine LocalHarmonicAnalysis.FlathNumberField.contract hcY fun a c h => ?_
    obtain ⟨h1, h2⟩ := LocalHarmonicAnalysis.CuspFormDecay.wc_lt_wc_iff.1 h
    rw [Fin.le_def] at h1
    rw [Fin.lt_def] at h2
    simp only at h1 h2
    exact hτ a c (by omega) (by omega)
  have hX : ‖matL X‖ ≤ 1 + b := norm_matL_unipotent_le _ hb hz
  have hY : ‖matL Y‖ ≤ m * (m * (Mu * (1 + b)) * Mu) := by
    refine (norm_matL_conj_le u X).trans ?_
    rw [← hm]
    gcongr
    · exact (hMu u hu).2
    · exact (hMu u hu).1
  have hXF : pF X = 1 := by
    rw [uni_map]
    exact uni_zero
  apply hV
  · rw [hZd, hYd]
    simp only [map_mul, map_inv, hXF, LocalHarmonicAnalysis.FlathNumberField.aT_F, inv_one, mul_one, inv_mul_cancel]
  · have hd : 0 ≤ d1 Z := norm_nonneg _
    have ex : Real.exp (-Real.log ((P + 1) / δ)) = δ / (P + 1) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [ex] at hZ
    calc d1 (k⁻¹ * Z * k) ≤ m * (m * (‖matL k⁻¹‖ * d1 Z) * ‖matL k‖) := LocalHarmonicAnalysis.FlathNumberField.d1_conj k Z
      _ ≤ m * (m * (Mk * (δ / (P + 1) * (m * (m * (Mu * (1 + b)) * Mu)))) * Mk) := by
          gcongr
          · exact (hMk k hk).2
          · exact hZ.trans (by gcongr)
          · exact (hMk k hk).1
      _ = δ / (P + 1) * P := by rw [hP]; ring
      _ ≤ δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
theorem core (hj : 0 < j) (hjn : j < n) {Ω C : Set (GL (Fin n) (AdeleRingProduct K))} (hΩ : IsCompact Ω) (hC : IsCompact C)
    (hU : ∀ u ∈ Ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) {W : Set (GL (Fin n) (AdeleRingProduct K))} (hW : W ∈ 𝓝 1) :
    ∃ N : RamanujanSelberg.Blk n j → Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ p, N p ∈ 𝓝 0) ∧ ∀ b : ℝ, 0 ≤ b → ∃ T : ℝ, ∀ x : RamanujanSelberg.Blk n j → AdeleRingProduct K,
      (∀ p, (x p).2 ∈ N p) → (∀ p, ‖(x p).1‖ ≤ b) → ∀ u ∈ Ω, ∀ k ∈ C, ∀ τ : Fin n → ℝ,
        (∀ a c : Fin n, a.val < j → j ≤ c.val → T ≤ τ a - τ c) →
        (u * aT τ * k)⁻¹ * RamanujanSelberg.uni x * (u * aT τ * k) ∈ W := by
  obtain ⟨W1, hW1o, hW1, hW1W⟩ := exists_open_nhds_one_mul_subset hW
  obtain ⟨N, hN, hNf⟩ := fin_part (j := j) hΩ hC hW1o hW1
  refine ⟨N, hN, fun b hb => ?_⟩
  obtain ⟨T, hT⟩ := arch_part hj hjn hΩ hC hU (hW1o.mem_nhds hW1) b hb
  refine ⟨T, fun x hx1 hx2 u hu k hk τ hτ => ?_⟩
  have e : RamanujanSelberg.uni x = RamanujanSelberg.uni (fun p => ((x p).1, (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ K))) *
      RamanujanSelberg.uni (fun p => ((0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K), (x p).2)) := by
    rw [← uni_add]
    congr 1
    funext p
    ext <;> simp
  rw [e, show ∀ a c y : GL (Fin n) (AdeleRingProduct K), y⁻¹ * (a * c) * y = (y⁻¹ * a * y) * (y⁻¹ * c * y) from
    fun a c y => by group]
  exact hW1W (Set.mul_mem_mul (hT _ (fun p => hx2 p) u hu k hk τ hτ) (hNf _ hx1 u hu k hk τ))
end IsobaricSumTheory.Dec2
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.Dec3
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT φK)
variable {K : Type} [Field K] [NumberField K] {n j : ℕ}
theorem approxF {N : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)} (hN : N ∈ 𝓝 0) {E : Set (AdeleRingProduct K)} (hE : IsCompact E) :
    ∃ (t : Finset K) (b : ℝ), 0 ≤ b ∧ ∀ x ∈ E, (∃ r ∈ t, (x - φK K r).2 ∈ interior N) ∧
      ∀ r ∈ t, ‖(x - φK K r).1‖ ≤ b := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin 1)
  have hd : DenseRange fun q : K => (φK K q).2 := (LocalHarmonicAnalysis.FlathNumberField.adK χ).dense
  obtain ⟨t, ht⟩ := hE.elim_finite_subcover (fun q : K => {x : AdeleRingProduct K | (x - φK K q).2 ∈ interior N})
    (fun q => isOpen_interior.preimage (by fun_prop)) fun x _ => Set.mem_iUnion.2
      (hd.exists_mem_open (s := {y | x.2 - y ∈ interior N}) (isOpen_interior.preimage (by fun_prop))
        ⟨x.2, by simpa using mem_interior_iff_mem_nhds.2 hN⟩)
  obtain ⟨b, hb⟩ := hE.exists_bound_of_continuousOn (f := fun x : AdeleRingProduct K => x.1) (by fun_prop)
  refine ⟨t, max b 0 + ∑ q ∈ t, ‖(φK K q).1‖, by positivity, fun x hx => ⟨?_, fun r hr => ?_⟩⟩
  · obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact ⟨q, hq, h⟩
  · rw [Prod.fst_sub]
    exact (norm_sub_le _ _).trans (add_le_add ((hb x hx).trans (le_max_left _ _))
      (Finset.single_le_sum (f := fun q => ‖(φK K q).1‖) (fun _ _ => norm_nonneg _) hr))
def chooseIndex (t : Finset K) (β : t → Bool) : K := if h : ∃ r, β r = true then (Classical.choose h).1 else 0
theorem chooseIndex_spec (t : Finset K) (β : t → Bool) (h : ∃ r, β r = true) : ∃ r : t, β r = true ∧ chooseIndex t β = r.1 :=
  ⟨Classical.choose h, Classical.choose_spec h, by rw [chooseIndex, dif_pos h]⟩
def chosenRationalUnipotent (t : RamanujanSelberg.Blk n j → Finset K) (O : RamanujanSelberg.Blk n j → K → Set (RankinSelbergTheory.G K n)) (g : RankinSelbergTheory.G K n) : GL (Fin n) K :=
  RamanujanSelberg.uni fun p => - chooseIndex (t p) fun r => decide (g ∈ O p r.1)
theorem measurable_rational_qfun (t : RamanujanSelberg.Blk n j → Finset K) (O : RamanujanSelberg.Blk n j → K → Set (RankinSelbergTheory.G K n))
    (hO : ∀ p r, MeasurableSet (O p r)) : Measurable fun g => AutomorphicRepresentationsGL.rationalToAdelicGL₄ K (Fin n) (chosenRationalUnipotent t O g) := by
  let β : RankinSelbergTheory.G K n → ((p : RamanujanSelberg.Blk n j) → t p → Bool) := fun g p r => decide (g ∈ O p r.1)
  have hβ : Measurable β := CompatibilityTheory.measurable_pi_lambda _ fun p => CompatibilityTheory.measurable_pi_lambda _ fun r =>
    measurable_to_bool (by
      convert hO p r.1 using 1
      ext g
      simp [β])
  exact (measurable_of_countable (fun v : (p : RamanujanSelberg.Blk n j) → t p → Bool =>
    AutomorphicRepresentationsGL.rationalToAdelicGL₄ K (Fin n) (RamanujanSelberg.uni fun p => - chooseIndex (t p) (v p)))).comp hβ
theorem jG_qfun_mul_unipotent (t : RamanujanSelberg.Blk n j → Finset K) (O : RamanujanSelberg.Blk n j → K → Set (RankinSelbergTheory.G K n)) (g : RankinSelbergTheory.G K n)
    (x : RamanujanSelberg.Blk n j → AdeleRingProduct K) : jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K (Fin n) (chosenRationalUnipotent t O g) * tG (RamanujanSelberg.uni x)) =
      RamanujanSelberg.uni fun p => x p - φK K (chooseIndex (t p) fun r => decide (g ∈ O p r.1)) := by
  rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, chosenRationalUnipotent, IsobaricSumTheory.Dec1.uni_map, ← IsobaricSumTheory.Dec1.uni_add]
  congr 1
  funext p
  simp only [Pi.add_apply, map_neg]
  abel
end IsobaricSumTheory.Dec3
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace IsobaricSumTheory
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT φK)
theorem dec_main : IsobaricSumTheory.Dec := by
  intro hBas K _ _ n Ω Ck Q c j hSie hQ V hV
  by_cases hj : 0 < j ∧ j < n
  swap
  · refine ⟨0, fun _ => 1, measurable_const, fun x _ y _ => ?_⟩
    have h1 : tG (1 : GL (Fin n) (AdeleRingProduct K)) = (1 : RankinSelbergTheory.G K n) :=
      LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, map_one])
    rw [map_one, one_mul, IsobaricSumTheory.adelicUnipotent, IsobaricSumTheory.Dec1.uni_triv x hj, h1, mul_one, inv_mul_cancel]
    exact mem_of_mem_nhds hV
  obtain ⟨hj0, hjn⟩ := hj
  obtain ⟨hΩ, hCk, hUT⟩ := hSie
  have hV' : V ∈ comap jG (𝓝 (jG (1 : RankinSelbergTheory.G K n))) := by
    rw [← LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.nhds_eq_comap]
    exact hV
  obtain ⟨V', hV'1, hV'V⟩ := mem_comap.1 hV'
  rw [map_one] at hV'1
  obtain ⟨N, hN, hT⟩ := IsobaricSumTheory.Dec2.core hj0 hjn (hΩ.image LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous)
    (hCk.image LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous) (by rintro _ ⟨u, hu, rfl⟩; exact hUT u hu) hV'1
  let ent : RamanujanSelberg.Blk n j → RankinSelbergTheory.G K n → AdeleRingProduct K := fun p g => (jG g).val p.1.1 p.1.2
  have hent : ∀ p, Continuous (ent p) := fun p =>
    (SymplecticTransfer.gl_entry_cont _ _).comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous
  choose t b hb0 hb using fun p => IsobaricSumTheory.Dec3.approxF (hN p) (hQ.image (hent p))
  let O : RamanujanSelberg.Blk n j → K → Set (RankinSelbergTheory.G K n) := fun p r => {g | (ent p g - φK K r).2 ∈ interior (N p)}
  have hO : ∀ p r, MeasurableSet (O p r) := fun p r =>
    (isOpen_interior.preimage (continuous_snd.comp ((hent p).sub continuous_const))).measurableSet
  obtain ⟨T, hT'⟩ := hT (∑ p, b p) (Finset.sum_nonneg fun p _ => hb0 p)
  refine ⟨T, IsobaricSumTheory.Dec3.chosenRationalUnipotent t O, IsobaricSumTheory.Dec3.measurable_rational_qfun t O hO, fun x hx y hy => ?_⟩
  obtain ⟨τ, ⟨u, hu, k, hk, -, rfl⟩, hgap⟩ := hy
  apply hV'V
  have hxe : ∀ p, ent p (tG (RamanujanSelberg.uni x)) = x p := fun p => by
    simp only [ent, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
    exact IsobaricSumTheory.Dec1.uni_ent x p
  have hs : ∀ p, ∃ r : t p, decide (tG (RamanujanSelberg.uni x) ∈ O p r.1) = true ∧
      IsobaricSumTheory.Dec3.chooseIndex (t p) (fun r => decide (tG (RamanujanSelberg.uni x) ∈ O p r.1)) = r.1 := fun p =>
    IsobaricSumTheory.Dec3.chooseIndex_spec _ _ (by
      obtain ⟨r, hr, h⟩ := (hb p (ent p (tG (RamanujanSelberg.uni x))) ⟨_, hx, rfl⟩).1
      exact ⟨⟨r, hr⟩, by simpa [O] using h⟩)
  show jG _ ∈ V'
  rw [show ∀ a z : RankinSelbergTheory.G K n, jG (a⁻¹ * z * a) = (jG a)⁻¹ * jG z * jG a from
    fun a z => by rw [map_mul, map_mul, map_inv]]
  rw [IsobaricSumTheory.adelicUnipotent, IsobaricSumTheory.Dec3.jG_qfun_mul_unipotent, map_mul, map_mul, IsobaricSumTheory.splitTorusElement, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
  refine hT' _ (fun p => ?_) (fun p => ?_) _ ⟨u, hu, rfl⟩ _ ⟨k, hk, rfl⟩ τ hgap
  · obtain ⟨r, hr, he⟩ := hs p
    rw [he]
    have h2 : (ent p (tG (RamanujanSelberg.uni x)) - φK K r.1).2 ∈ interior (N p) := by simpa [O] using hr
    rw [hxe] at h2
    exact interior_subset h2
  · obtain ⟨r, -, he⟩ := hs p
    rw [he]
    have h2 := (hb p (ent p (tG (RamanujanSelberg.uni x))) ⟨_, hx, rfl⟩).2 r.1 r.2
    rw [hxe] at h2
    exact h2.trans (Finset.single_le_sum (f := b) (fun p _ => hb0 p) (Finset.mem_univ p))
end IsobaricSumTheory
end
end
