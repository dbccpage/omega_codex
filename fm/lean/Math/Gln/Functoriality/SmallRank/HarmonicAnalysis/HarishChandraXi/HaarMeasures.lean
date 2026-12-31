import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.IntegrableIdempotents
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductHaarMeasure
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.HarishChandraXiBounds
section
open MeasureTheory Filter Topology
open Matrix hiding gram
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {n : ℕ}
def F0 (g : Sp n ℝ) : ℝ≥0∞ := ENNReal.ofReal (dhalf g)
theorem F0_meas : Measurable (F0 : Sp n ℝ → _) := dhalf_cont.measurable.ennreal_ofReal
def Bd (I : Sp n ℝ → ℝ≥0∞) : Prop := ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ g, I g ≤ ENNReal.ofReal (C * σR g ^ d) * F0 g
theorem Bd.mono {I J : Sp n ℝ → ℝ≥0∞} (h : Bd J) {c : ℝ≥0∞} (hc : c ≠ 0) (e : ∀ g, c * I g ≤ J g) : Bd I := by
  obtain ⟨C, d, c0, h⟩ := h
  refine ⟨c⁻¹.toReal * C, d, by positivity, fun g => ?_⟩
  by_cases t : c = ⊤
  · by_cases z : I g = 0
    · simp [z]
    · have := (e g).trans (h g)
      rw [t, ENNReal.top_mul z, top_le_iff] at this
      exact absurd this (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hc), mul_assoc,
    ← ENNReal.inv_mul_cancel_left (b := I g) hc t]
  exact mul_le_mul_right ((e g).trans (h g)) _
theorem Bd.add {I J : Sp n ℝ → ℝ≥0∞} (h : Bd I) (h' : Bd J) : Bd fun g => I g + J g := by
  obtain ⟨C, d, c0, h⟩ := h
  obtain ⟨C', d', c1, h'⟩ := h'
  refine ⟨C + C', d + d', by positivity, fun g => (add_le_add (h g) (h' g)).trans ?_⟩
  have := HeightCountXiIntegral.one_le_σR g
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  gcongr <;> omega
theorem bd_F0 : Bd (F0 : Sp n ℝ → _) := ⟨1, 0, zero_le_one, by simp⟩
theorem Bd.comp {X : Type} [MeasurableSpace X] {τ : Measure X} {φ : X → Sp n ℝ} {Ω} (hΩ : IsCompact Ω)
    (hφ : ∀ᵐ x ∂τ, φ x ∈ Ω) {I : Sp n ℝ → ℝ≥0∞} (h : Bd I) (h' : Bd fun g => ∫⁻ x, F0 (φ x * g) ∂τ) :
    Bd fun g => ∫⁻ x, I (φ x * g) ∂τ := by
  obtain ⟨C, d, c0, h⟩ := h
  obtain ⟨C', d', c1, h'⟩ := h'
  obtain ⟨B, b1, hB⟩ := σ_cpt hΩ
  refine ⟨C * B ^ d * C', d + d', by positivity, fun g => ?_⟩
  have := σ_pos g
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (C * (B * σR g) ^ d) * F0 (φ x * g) ∂τ := lintegral_mono_ae (hφ.mono fun x hx =>
        (h _).trans (by have := σ_pos (φ x * g); gcongr; exact (hB _ hx g).1))
    _ ≤ ENNReal.ofReal (C * (B * σR g) ^ d) * (ENNReal.ofReal (C' * σR g ^ d') * F0 g) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact h' g
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
theorem gram_quad {v : ℝ → Sp n ℝ} {Y : Mat n ℝ} (hv : ∀ t, (v t).val = 1 + t • Y) (j : Fin n)
    (h2 : ∀ i < j, ∀ c, Y (.inr i) c = 0) (g : Sp n ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ ∀ t, gram j (v t * g) = A * t ^ 2 + 2 * B * t + gram j g := by
  have N0 : (0 : ℝ) < Fintype.card (Equiv.Perm {i : Fin n // i ≤ j}) := by exact_mod_cast Fintype.card_pos
  have aff : ∀ f : {i : Fin n // i ≤ j} → Fin n ⊕ Fin n, ∃ a b : ℝ, ∀ t,
      ((lowerRowsUpTo j (v t * g)).submatrix id f).det = a + t * b := fun f => by
    refine ⟨((lowerRowsUpTo j g).submatrix id f).det, (((lowerRowsUpTo j g).submatrix id f).updateRow ⟨j, le_rfl⟩
      fun c => (Y * g.val) (.inr j) (f c)).det, fun t => ?_⟩
    rw [← det_updateRow_smul, ← updateRow_eq_self ((lowerRowsUpTo j g).submatrix id f) ⟨j, le_rfl⟩, updateRow_idem,
      ← det_updateRow_add]
    congr 1; ext i c
    simp only [lowerRowsUpTo, submatrix_apply, Submonoid.coe_mul, hv, add_mul, one_mul, Matrix.smul_mul, id, updateRow_apply]
    split_ifs with e
    · subst e; simp
    · simp [mul_apply, h2 i (lt_of_le_of_ne i.2 fun e' => e (Subtype.ext e'))]
  choose a b hab using aff
  have q : ∀ t, gram j (v t * g) = (∑ f, b f ^ 2) / Fintype.card (Equiv.Perm {i : Fin n // i ≤ j}) * t ^ 2 +
      2 * ((∑ f, a f * b f) / Fintype.card (Equiv.Perm {i : Fin n // i ≤ j})) * t +
      (∑ f, a f ^ 2) / Fintype.card (Equiv.Perm {i : Fin n // i ≤ j}) := fun t => by
    have := cauchy_binet (lowerRowsUpTo j (v t * g)) (lowerRowsUpTo j (v t * g))ᵀ
    have e : ∀ f, ((lowerRowsUpTo j (v t * g))ᵀ.submatrix f id).det = ((lowerRowsUpTo j (v t * g)).submatrix id f).det :=
      fun f => det_transpose ((lowerRowsUpTo j (v t * g)).submatrix id f)
    simp only [e, hab] at this
    field_simp
    rw [gram, mul_comm, this]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  have v0 : v 0 = 1 := Subtype.ext (by simp [hv])
  have q0 := q 0
  simp only [v0, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at q0
  exact ⟨_, _, div_nonneg (Finset.sum_nonneg fun f _ => sq_nonneg (b f)) N0.le, fun t => by rw [q0]; exact q t⟩
theorem bd_lintegral_Icc_rank_one {v : ℝ → Sp n ℝ} {Y : Mat n ℝ} (hv : ∀ t, (v t).val = 1 + t • Y) (j : Fin n)
    (h1 : ∀ j' ≠ j, ∀ t g, gram j' (v t * g) = gram j' g) (h2 : ∀ i < j, ∀ c, Y (.inr i) c = 0) {T : ℝ} (hT : 0 < T) :
    Bd fun g => ∫⁻ t in Set.Icc (-T) T, F0 (v t * g) := by
  have vc : Continuous v := continuous_symplectic_of_entries fun a b => by simp only [hv]; fun_prop
  obtain ⟨B, b1, hB⟩ := σ_cpt ((isCompact_Icc (a := -T) (b := T)).image vc)
  obtain ⟨D, d0, hD⟩ := gram_bd n
  refine ⟨24 * T * (1 + D + D * B), 1, by positivity, fun g => ?_⟩
  obtain ⟨A, B', a0, q⟩ := gram_quad hv j h2 g
  obtain ⟨t0, a1, a2⟩ := quad hT (fun t => q t ▸ (gram_pos j _).le) a0
  simp only [← q] at a2
  have s := HeightCountXiIntegral.one_le_σR g
  have := log_int (Q := fun t => gram j (v t * g)) (m := Real.exp (-(D * B * σR g))) hT (Real.exp_pos _)
    (gram_pos j g) a1 (fun t ht => by
      rw [← Real.le_log_iff_exp_le (gram_pos _ _)]
      have := (abs_le.1 (hD j (v t * g))).1
      linarith [mul_le_mul_of_nonneg_left (hB _ ⟨t, abs_le.1 ht, rfl⟩ g).1 d0]) a2
  have sp : ∀ g : Sp n ℝ, dhalf g = (∏ i ∈ Finset.univ.erase j, gram i g ^ (-1 / 2 : ℝ)) * gram j g ^ (-1 / 2 : ℝ) :=
    fun g => by rw [dhalf_eq, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have pp : 0 ≤ ∏ i ∈ Finset.univ.erase j, gram i g ^ (-1 / 2 : ℝ) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (gram_pos _ _).le _
  have e : ∀ t, F0 (v t * g) = ENNReal.ofReal (∏ i ∈ Finset.univ.erase j, gram i g ^ (-1 / 2 : ℝ)) *
      ENNReal.ofReal (gram j (v t * g) ^ (-1 / 2 : ℝ)) := fun t => by
    rw [F0, sp, ENNReal.ofReal_mul' (Real.rpow_nonneg (gram_pos _ _).le _),
      Finset.prod_congr rfl fun i hi => by rw [h1 i (Finset.ne_of_mem_erase hi)]]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, F0, sp g, ← ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right this _).trans ?_
  rw [← ENNReal.ofReal_mul pp, ← mul_assoc, mul_comm]
  have := Real.rpow_nonneg (gram_pos j g).le (-1 / 2 : ℝ)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (mul_nonneg pp this))
  rw [Real.log_div (gram_pos _ _).ne' (Real.exp_ne_zero _), Real.log_exp, sub_neg_eq_add, pow_one, mul_assoc (24 * T) _ (σR g)]
  have := (abs_add_le _ (D * B * σR g)).trans (add_le_add (hD j g) (abs_of_nonneg (by positivity)).le)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith
section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
def subgroupOfContinuousMulEquiv {A H : Subgroup Γ} (h : A ≤ H) : A ≃ₜ* A.subgroupOf H :=
  { (Subgroup.subgroupOfEquivOfLe h).symm with
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
theorem prodH {H A B : Subgroup Γ} (hH : IsClosed (H : Set Γ)) (hA : IsClosed (A : Set Γ)) (hB : IsClosed (B : Set Γ))
    (a : A ≤ H) (b : B ≤ H) (hC : IsCompact ((A ⊓ B : Subgroup Γ) : Set Γ)) {O : Set Γ} (hO : IsOpen O)
    (e : ∀ g ∈ H, g ∈ O ↔ ∃ x ∈ A, ∃ y ∈ B, g = x * y) (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (α : Measure A) [α.IsHaarMeasure] (β : Measure B) [β.IsHaarMeasure] : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    ∀ φ : Γ → ℝ≥0∞, Measurable φ → ∫⁻ g, O.indicator φ g.1 ∂η = c * ∫⁻ x, ∫⁻ y, φ (x.1 * (y.1)⁻¹) ∂β ∂α := by
  have := locallyCompactSpace_closed_subgroup hH
  have := locallyCompactSpace_closed_subgroup hA
  have := locallyCompactSpace_closed_subgroup hB
  have e' : {g : H | ∃ x ∈ A.subgroupOf H, ∃ y ∈ B.subgroupOf H, g = x * y} = Subtype.val ⁻¹' O := Set.ext fun g =>
    ⟨fun ⟨x, p, y, q, r⟩ => (e g g.2).2 ⟨x, p, y, q, congrArg _ r⟩, fun h =>
      let ⟨x, p, y, q, r⟩ := (e g g.2).1 h; ⟨⟨x, a p⟩, p, ⟨y, b q⟩, q, Subtype.ext r⟩⟩
  have o := hO.preimage (continuous_subtype_val (p := (· ∈ H)))
  have c1 : IsClosed (A.subgroupOf H : Set H) := hA.preimage continuous_subtype_val
  have c2 : IsClosed (B.subgroupOf H : Set H) := hB.preimage continuous_subtype_val
  obtain ⟨c, c0, ct, h⟩ := inProdHaar H _ _ η (α.map (subgroupOfContinuousMulEquiv a)) (β.map (subgroupOfContinuousMulEquiv b)) c1 c2
    (hH.isClosedEmbedding_subtypeVal.isCompact_preimage hC) (e' ▸ o) inferInstance inferInstance
    ((subgroupOfContinuousMulEquiv a).isHaarMeasure_map α) ((subgroupOfContinuousMulEquiv b).isHaarMeasure_map β)
  refine ⟨c, c0, ct, fun φ hφ => ?_⟩
  have := h (fun g => φ g.1) (hφ.comp measurable_subtype_coe)
  rw [e', ← lintegral_indicator o.measurableSet, show ∀ f : _ → ℝ≥0∞, ∫⁻ y, f y ∂α.map (subgroupOfContinuousMulEquiv a) = ∫⁻ y, f (subgroupOfContinuousMulEquiv a y) ∂α from
    (subgroupOfContinuousMulEquiv a).toHomeomorph.measurableEmbedding.lintegral_map] at this
  simp only [show ∀ f : _ → ℝ≥0∞, ∫⁻ y, f y ∂β.map (subgroupOfContinuousMulEquiv b) = ∫⁻ y, f (subgroupOfContinuousMulEquiv b y) ∂β from
    (subgroupOfContinuousMulEquiv b).toHomeomorph.measurableEmbedding.lintegral_map] at this
  exact this
end
end LocalHarmonicAnalysis.HarishChandraXi₂
end
end
section
open MeasureTheory Filter Topology
open Matrix hiding gram
open scoped ENNReal Pointwise NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {n N : ℕ} {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
abbrev mK (K : Subgroup Γ) : Measure K := normalizedHaar K Set.univ
def GK (ι : Γ →* Sp n ℝ) (K : Subgroup Γ) : Prop := Bd fun g => ∫⁻ k : K, F0 (ι k * g) ∂mK K
structure VectorSubgroupData (ι : Γ →* Sp n ℝ) (K : Subgroup Γ) (v : (Fin N → ℝ) → Γ) (ρ : K → (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ)
    (X : Fin N → ℝ) : Prop where
  ic : Continuous ι
  cpt : IsCompact (K : Set Γ)
  emb : IsClosedEmbedding v
  add : ∀ x y, v (x + y) = v x * v y
  conj : ∀ (k : K) y, k * v y * (k : Γ)⁻¹ = v (ρ k y)
  span : Submodule.span ℝ (Set.range fun k => ρ k X) = ⊤
  r1 : ∀ T > (0 : ℝ), Bd fun g => ∫⁻ t in Set.Icc (-T) T, F0 (ι (v (t • X)) * g)
variable {ι : Γ →* Sp n ℝ} {K : Subgroup Γ} {v : (Fin N → ℝ) → Γ} {ρ : K → (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ}
  {X : Fin N → ℝ}
theorem VectorSubgroupData.v0 (D : VectorSubgroupData ι K v ρ X) : v 0 = 1 := by simpa using D.add 0 0
theorem VectorSubgroupData.ρc (D : VectorSubgroupData ι K v ρ X) : Continuous fun p : K × (Fin N → ℝ) => ρ p.1 p.2 :=
  D.emb.isInducing.continuous_iff.2 (by
    have := D.emb.continuous
    simp only [Function.comp_def, ← D.conj]; fun_prop)
theorem VectorSubgroupData.ρmul (D : VectorSubgroupData ι K v ρ X) (k k' : K) : ρ (k * k') = ρ k * ρ k' := LinearMap.ext fun y => D.emb.injective (by
  rw [Module.End.mul_apply, ← D.conj, ← D.conj, ← D.conj]; simp [mul_assoc])
theorem VectorSubgroupData.mp (D : VectorSubgroupData ι K v ρ X) (k : K) : MeasurePreserving (ρ k) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 D.cpt
  have r1 : ρ 1 = 1 := LinearMap.ext fun y => D.emb.injective (by rw [← D.conj]; simp)
  let χ : K →* ℝ≥0 := ⟨⟨fun k => ‖LinearMap.det (ρ k)‖₊, by simp [r1]⟩, fun a b => by simp [D.ρmul]⟩
  have c : Continuous χ := by
    have : Continuous fun k => (LinearMap.toMatrix' (ρ k)).det := Continuous.matrix_det (continuous_matrix fun i j =>
      (continuous_apply i).comp (D.ρc.comp (continuous_id.prodMk continuous_const)))
    simp only [LinearMap.det_toMatrix'] at this
    exact this.nnnorm
  obtain ⟨B, hB⟩ := (isCompact_range c).bddAbove
  have d : |LinearMap.det (ρ k)| = 1 := congrArg NNReal.toReal (char_one χ (B := B) fun j => hB ⟨_, rfl⟩)
  refine ⟨(ρ k).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (fun e => by simp [e] at d), abs_inv, d]; simp
abbrev τ1 (K : Subgroup Γ) (T : ℝ) : Measure (K × ℝ) := (mK K).prod (volume.restrict (Set.Icc (-T) T))
def sm (ρ : K → (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ) (X : Fin N → ℝ) {j : ℕ} (ω : Fin j → K × ℝ) : Fin N → ℝ :=
  ∑ i, (ω i).2 • ρ (ω i).1 X
theorem VectorSubgroupData.ρX (D : VectorSubgroupData ι K v ρ X) : Continuous fun k => ρ k X :=
  D.ρc.comp (f := fun k => (k, X)) (by fun_prop)
theorem VectorSubgroupData.sc (D : VectorSubgroupData ι K v ρ X) (j : ℕ) : Continuous (sm ρ X : (Fin j → K × ℝ) → _) :=
  continuous_finsetSum _ fun i _ => Continuous.smul (f := fun ω : Fin j → K × ℝ => (ω i).2) (by fun_prop)
    (D.ρX.comp (f := fun ω : Fin j → K × ℝ => (ω i).1) (by fun_prop))
theorem VectorSubgroupData.iter (D : VectorSubgroupData ι K v ρ X) (G : GK ι K) {T : ℝ} (hT : 0 < T) (j : ℕ) :
    Bd fun g => ∫⁻ ω : Fin j → K × ℝ, ∫⁻ k : K, F0 (ι (k * v (sm ρ X ω)) * g) ∂mK K ∂Measure.pi fun _ => τ1 K T := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 D.cpt
  have ic := D.ic
  have vc := D.emb.continuous
  have m := F0_meas (n := n)
  induction j with
  | zero => simpa [sm, D.v0, GK] using G
  | succ j ih =>
    have sc := D.sc j
    have P : Bd fun z => ∫⁻ t in Set.Icc (-T) T, ∫⁻ k : K, F0 (ι k * (ι (v (t • X)) * z)) ∂mK K :=
      Bd.comp (φ := fun t => ι (v (t • X))) ((isCompact_Icc (a := -T) (b := T)).image (by fun_prop))
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ⟨t, ht, rfl⟩) G (D.r1 T hT)
    have bx : IsCompact (Set.univ.pi fun _ : Fin j => (Set.univ : Set K) ×ˢ Set.Icc (-T) T) :=
      isCompact_univ_pi fun _ => isCompact_univ.prod isCompact_Icc
    have ae : ∀ᵐ ω ∂Measure.pi fun _ : Fin j => τ1 K T, ω ∈ Set.univ.pi fun _ => (Set.univ : Set K) ×ˢ Set.Icc (-T) T :=
      Measure.ae_pi_le_pi (Filter.pi_mem_pi Set.finite_univ fun _ _ =>
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)).mono fun _ h => ⟨trivial, h⟩)
    have c : Continuous fun p : (Fin j → K × ℝ) × K => ι (p.2 * v (sm ρ X p.1)) := by fun_prop
    have Q := Bd.comp (τ := (Measure.pi fun _ : Fin j => τ1 K T).prod (mK K)) ((bx.prod isCompact_univ).image c)
      ((Measure.quasiMeasurePreserving_fst.ae ae).mono fun p h => ⟨p, ⟨h, trivial⟩, rfl⟩) P
      (ih.mono one_ne_zero fun g => by
        rw [one_mul]; exact (lintegral_prod _ (m.comp (c.mul continuous_const).measurable).aemeasurable).le)
    refine Q.mono one_ne_zero fun g => le_of_eq ?_
    have mm : Measurable fun p : (ℝ × K) × ((Fin j → K × ℝ) × K) =>
        F0 (ι p.1.2 * (ι (v (p.1.1 • X)) * (ι (p.2.2 * v (sm ρ X p.2.1)) * g))) := m.comp (Continuous.measurable (by fun_prop))
    set Φ : ℝ → (Fin j → K × ℝ) → K → ℝ≥0∞ := fun t ω k =>
      ∫⁻ k0 : K, F0 (ι k0 * (ι (v (t • X)) * (ι (k * v (sm ρ X ω)) * g))) ∂mK K
    have mΦ : Measurable fun p : ℝ × (Fin j → K × ℝ) × K => Φ p.1 p.2.1 p.2.2 := Measurable.lintegral_prod_right'
      (f := fun q : (ℝ × (Fin j → K × ℝ) × K) × K => F0 (ι q.2 * (ι (v (q.1.1 • X)) * (ι (q.1.2.2 * v (sm ρ X q.1.2.1)) * g))))
      (m.comp (Continuous.measurable (by fun_prop)))
    rw [one_mul, ← ((measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => τ1 K T) 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    have e : ∀ p : (K × ℝ) × (Fin j → K × ℝ), ∫⁻ k : K, F0 (ι (k * v (sm ρ X
        ((MeasurableEquiv.piFinSuccAbove (fun _ => K × ℝ) 0).symm p))) * g) ∂mK K = Φ p.1.2 p.2 p.1.1⁻¹ := fun p => by
      simp only [Φ]
      rw [← lintegral_mul_right_eq_self (fun k0 : K => F0 (ι k0 * _)) p.1.1]
      refine lintegral_congr fun k => ?_
      have : sm ρ X ((MeasurableEquiv.piFinSuccAbove (fun _ => K × ℝ) 0).symm p) = ρ p.1.1 (p.1.2 • X) + sm ρ X p.2 := by
        simp [sm, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove]
      rw [this, D.add, ← D.conj]; simp [mul_assoc]
    simp only [e]
    show _ = ∫⁻ x : (Fin j → K × ℝ) × K, (∫⁻ t in Set.Icc (-T) T, Φ t x.1 x.2) ∂_
    clear e; clear_value Φ
    have m1 : Measurable fun p : (K × ℝ) × (Fin j → K × ℝ) => Φ p.1.2 p.2 p.1.1⁻¹ :=
      mΦ.comp (f := fun p : (K × ℝ) × (Fin j → K × ℝ) => (p.1.2, p.2, p.1.1⁻¹)) (by fun_prop)
    have m2 : Measurable fun p : ((Fin j → K × ℝ) × K) × ℝ => Φ p.2 p.1.1 p.1.2 := mΦ.comp measurable_swap
    rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ (Measurable.lintegral_prod_right' m1).aemeasurable,
      lintegral_inv_eq_self (fun k => ∫⁻ t in Set.Icc (-T) T, ∫⁻ ω, Φ t ω k ∂Measure.pi fun _ => τ1 K T),
      lintegral_prod_symm _ (Measurable.lintegral_prod_right' m2).aemeasurable]
    exact lintegral_congr fun k => lintegral_lintegral_swap (f := fun t ω => Φ t ω k)
      (mΦ.comp (f := fun p : ℝ × (Fin j → K × ℝ) => (p.1, p.2, k)) (by fun_prop)).aemeasurable
theorem VectorSubgroupData.low (D : VectorSubgroupData ι K v ρ X) {r : ℝ} (hr : 0 < r) : ∃ T > 0, ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ f : (Fin N → ℝ) → ℝ≥0∞,
    Measurable f → c * ∫⁻ y in Metric.closedBall 0 r, f y ≤ ∫⁻ ω, f (sm ρ X ω) ∂Measure.pi fun _ : Fin N => τ1 K T := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 D.cpt
  let M : (Fin N → K) → Matrix (Fin N) (Fin N) ℝ := fun k => of fun a i => ρ (k i) X a
  have Mc : Continuous M := continuous_matrix fun a i => (continuous_apply a).comp
    (D.ρX.comp (continuous_apply i))
  have Mt : ∀ k t, M k *ᵥ t = sm ρ X fun i => (k i, t i) := fun k t => by
    ext a; simp [M, sm, mulVec, dotProduct, mul_comm]
  obtain ⟨b, b1, b2, b3⟩ := exists_linearIndependent ℝ (Set.range fun k => ρ k X)
  let B := Module.Basis.mk b3 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, b2, D.span])
  let e := B.indexEquiv (Pi.basisFun ℝ (Fin N))
  choose κ hκ using fun i => b1 (e.symm i).2
  have d0 : (M κ).det ≠ 0 := by
    have := (Pi.basisFun ℝ (Fin N)).isUnit_det (B.reindex e)
    rw [Module.Basis.det_apply] at this
    convert this.ne_zero using 2
    ext a i; simp [M, B, Module.Basis.toMatrix_apply, hκ]
  let W : ℕ → Set (Fin N → K) := fun R => {k | (M k).det ≠ 0 ∧ |(M k).det| ≤ R + 1 ∧ ∀ y, ‖(M k)⁻¹ *ᵥ y‖ ≤ (R + 1) * ‖y‖}
  obtain ⟨R, hR⟩ : ∃ R, Measure.pi (fun _ => mK K) (W R) ≠ 0 := by
    by_contra! z
    refine ((isOpen_ne_fun Mc.matrix_det continuous_const).measure_pos (Measure.pi fun _ => mK K) ⟨κ, d0⟩).ne'
      (measure_mono_null (fun k hk => ?_) (measure_iUnion_null z))
    let L := LinearMap.toContinuousLinearMap (toLin' (M k)⁻¹)
    obtain ⟨R, h⟩ := exists_nat_ge (max |(M k).det| ‖L‖)
    exact Set.mem_iUnion.2 ⟨R, hk, by linarith [le_max_left |(M k).det| ‖L‖], fun y => (L.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_right |(M k).det| ‖L‖]) (norm_nonneg _))⟩
  refine ⟨(R + 1) * r, by positivity, Measure.pi (fun _ => mK K) (W R) * ENNReal.ofReal (R + 1 : ℝ)⁻¹,
    mul_ne_zero hR (by simp; positivity), fun f hf => ?_⟩
  have mf : Measurable fun p : (Fin N → K) × (Fin N → ℝ) => f (M p.1 *ᵥ p.2) :=
    hf.comp ((Mc.comp continuous_fst).matrix_mulVec continuous_snd).measurable
  rw [← (measurePreserving_arrowProdEquivProdArrow K ℝ (Fin N) (fun _ => mK K) fun _ =>
    volume.restrict (Set.Icc (-((R + 1) * r)) ((R + 1) * r))).symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine le_trans ?_ (le_of_eq ((lintegral_prod _ mf.aemeasurable).symm.trans (lintegral_congr fun p => by rw [Mt]; rfl)))
  rw [mul_assoc, mul_comm]
  refine le_trans (mul_le_mul_right (measure_mono fun k hk => ?_) _)
    (mul_meas_ge_le_lintegral (Measurable.lintegral_prod_right' mf) _)
  obtain ⟨h1, h2, h3⟩ := hk
  have := lintegral_map (μ := volume) (hf.indicator (measurableSet_closedBall (x := 0) (ε := r)))
    (toLin' (M k)).continuous_of_finiteDimensional.measurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi h1, lintegral_smul_measure,
    lintegral_indicator measurableSet_closedBall] at this
  rw [Set.mem_ofPred_eq, ← Measure.restrict_pi_pi, ← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (this.le.trans (lintegral_mono fun t => ?_))
  · rw [abs_inv]; exact inv_anti₀ (abs_pos.2 h1) h2
  · by_cases ht : toLin' (M k) t ∈ Metric.closedBall (0 : Fin N → ℝ) r
    · have := h3 (M k *ᵥ t)
      rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit h1), one_mulVec] at this
      have b : ‖t‖ ≤ (R + 1) * r := this.trans (by gcongr; exact mem_closedBall_zero_iff.1 ht)
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_univ_pi.2 fun i => Set.mem_Icc.2 (abs_le.1 ((norm_le_pi_norm t i).trans b)))]; rfl
    · rw [Set.indicator_of_notMem ht]; exact zero_le
theorem VectorSubgroupData.ball (D : VectorSubgroupData ι K v ρ X) (G : GK ι K) {r : ℝ} (hr : 0 < r) :
    Bd fun g => ∫⁻ y in Metric.closedBall 0 r, ∫⁻ k : K, F0 (ι (k * v y) * g) ∂mK K := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 D.cpt
  obtain ⟨T, hT, c, c0, h⟩ := D.low hr
  have ic := D.ic
  have vc := D.emb.continuous
  exact (D.iter G hT N).mono c0 fun g => h _ (Measurable.lintegral_prod_right'
    (f := fun q : (Fin N → ℝ) × K => F0 (ι (q.2 * v q.1) * g)) (F0_meas.comp (Continuous.measurable (by fun_prop))))
end LocalHarmonicAnalysis.HarishChandraXi₂
end
end
section
open MeasureTheory Filter Topology
open Matrix hiding gram
open scoped ENNReal Pointwise NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {n N : ℕ} {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  {ι : Γ →* Sp n ℝ} {K' : Subgroup Γ} {v : (Fin N → ℝ) → Γ} {ρ : K' → (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ} {X : Fin N → ℝ}
theorem ind_congr {A B : Type} {s : Set A} {t : Set B} {f : A → ℝ≥0∞} {g : B → ℝ≥0∞} {a b} (h : a ∈ s ↔ b ∈ t)
    (e : f a = g b) : s.indicator f a = t.indicator g b := by
  by_cases k : b ∈ t
  · rw [Set.indicator_of_mem k, Set.indicator_of_mem (h.2 k), e]
  · rw [Set.indicator_of_notMem k, Set.indicator_of_notMem (mt h.1 k)]
def VectorSubgroupData.Q (D : VectorSubgroupData ι K' v ρ X) : Subgroup Γ where
  carrier := (K' : Set Γ) * Set.range v
  one_mem' := ⟨1, one_mem _, 1, ⟨0, D.v0⟩, mul_one _⟩
  mul_mem' := by
    rintro _ _ ⟨k, hk, _, ⟨y, rfl⟩, rfl⟩ ⟨k', hk', _, ⟨y', rfl⟩, rfl⟩
    exact ⟨k * k', mul_mem hk hk', _, ⟨ρ ⟨k', hk'⟩⁻¹ y + y', rfl⟩, by rw [D.add, ← D.conj]; simp [mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨k, hk, _, ⟨y, rfl⟩, rfl⟩
    refine ⟨k⁻¹, inv_mem hk, _, ⟨ρ ⟨k, hk⟩ (-y), rfl⟩, ?_⟩
    have : v (-y) = (v y)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← D.add, neg_add_cancel, D.v0])
    rw [← D.conj]; simp [this, mul_assoc]
theorem VectorSubgroupData.isClosed_Q (D : VectorSubgroupData ι K' v ρ X) : IsClosed (D.Q : Set Γ) := D.emb.isClosed_range.mul_left_of_isCompact D.cpt
def VectorSubgroupData.ψ (D : VectorSubgroupData ι K' v ρ X) (p : K' × (Fin N → ℝ)) : D.Q := ⟨_, inv_mem (show p.1 * v p.2 ∈ D.Q from ⟨_, p.1.2, _, ⟨_, rfl⟩, rfl⟩)⟩
theorem VectorSubgroupData.ψc (D : VectorSubgroupData ι K' v ρ X) : Continuous D.ψ := by have := D.emb.continuous; unfold VectorSubgroupData.ψ; fun_prop
theorem VectorSubgroupData.haar (D : VectorSubgroupData ι K' v ρ X) : (((mK K').prod volume).map D.ψ).IsHaarMeasure := by
  have : CompactSpace K' := isCompact_iff_compactSpace.1 D.cpt
  have m := D.ψc.measurable
  have sj : Function.Surjective D.ψ := fun q => by
    obtain ⟨k, hk, _, ⟨y, rfl⟩, e⟩ := inv_mem q.2
    exact ⟨(⟨k, hk⟩, y), Subtype.ext (by simp only [VectorSubgroupData.ψ]; rw [show k * v y = _ from e, inv_inv])⟩
  have := D.ψc.isOpenPosMeasure_map (μ := (mK K').prod volume) sj
  refine { lt_top_of_isCompact := fun C hC => ?_, map_mul_left_eq_self := fun q => ?_ }
  · rw [Measure.map_apply m hC.measurableSet]
    refine (measure_mono fun p hp => ?_).trans_lt ((isCompact_univ.prod (D.emb.isCompact_preimage
      (D.cpt.mul (hC.image continuous_subtype_val).inv))).measure_lt_top)
    exact ⟨trivial, _, inv_mem p.1.2, _, Set.inv_mem_inv.2 ⟨_, hp, rfl⟩, by simp [VectorSubgroupData.ψ]⟩
  · obtain ⟨⟨k, y⟩, rfl⟩ := sj q
    have mp : MeasurePreserving (Prod.map (· * k) fun x => ρ k⁻¹ x + y) ((mK K').prod volume) ((mK K').prod volume) :=
      (measurePreserving_mul_right _ k).prod ((measurePreserving_add_right _ y).comp (D.mp k⁻¹))
    rw [Measure.map_map (measurable_const_mul _) m, ← mp.map_eq, Measure.map_map m mp.measurable, mp.map_eq]
    congr 1; funext p
    exact Subtype.ext (by simp [VectorSubgroupData.ψ, D.add, ← D.conj, mul_assoc])
structure IwasawaSubgroupData (ι : Γ →* Sp n ℝ) (H B K K' : Subgroup Γ) (v : (Fin N → ℝ) → Γ) (χ : Γ → ℝ) (O E : Set Γ) : Prop where
  hH : IsClosed (H : Set Γ)
  hB : IsClosed (B : Set Γ)
  cK : IsCompact (K : Set Γ)
  BorelLe : B ≤ H
  KH : K ≤ H
  KK : K' ≤ K
  vH : ∀ y, v y ∈ H
  uni : ∀ η : Measure H, η.IsHaarMeasure → η.IsMulRightInvariant
  iwasawaDecomposition₂ : ∀ g ∈ H, ∃ x ∈ B, ∃ y ∈ K, g = x * y
  hO : IsOpen O
  cell : ∀ g ∈ H, g ∈ O ↔ ∃ x ∈ B, ∃ k ∈ K', ∃ y, g = x * (k * v y)
  BQ : ∀ k ∈ K', ∀ y, k * v y ∈ B → y = 0
  χc : ContinuousOn χ B
  χp : ∀ b ∈ B, 0 < χ b
  eqv : ∀ b ∈ B, ∀ g, dhalf (ι b * g) = χ b * dhalf g
  gen : ∀ L : Subgroup Γ, (∀ᶠ h : H in 𝓝 1, h.1 ∈ L) → K' ≤ L → K ≤ L
  Em : MeasurableSet E
  EB : ∀ b ∈ B, ∀ g, b * g ∈ E ↔ g ∈ E
  Ev : ∀ y g, g * v y ∈ E ↔ g ∈ E
variable {H B K : Subgroup Γ} {χ : Γ → ℝ} {O E : Set Γ}
theorem IwasawaSubgroupData.fK (S : IwasawaSubgroupData ι H B K K' v χ O E) (η : Measure H) [η.IsHaarMeasure] (α : Measure B) [α.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : Γ → ℝ≥0∞, Measurable φ →
      ∫⁻ g, φ g.1 ∂η = c * ∫⁻ x, ∫⁻ k : K, φ (x.1 * k.1) ∂mK K ∂α := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 S.cK
  have := S.uni η ‹_›
  obtain ⟨c, a, b, h⟩ := prodH S.hH S.hB S.cK.isClosed S.BorelLe S.KH (S.cK.inter_left S.hB) isOpen_univ
    (fun g hg => ⟨fun _ => S.iwasawaDecomposition₂ g hg, fun _ => trivial⟩) η α (mK K)
  refine ⟨c, a, b, fun φ hφ => ?_⟩
  have := h φ hφ
  simp only [Set.indicator_univ] at this
  rw [this]; congr 1
  exact lintegral_congr fun x => lintegral_inv_eq_self (fun k : K => φ (x.1 * k.1))
theorem IwasawaSubgroupData.exists_lintegral_indicator_eq_iterated (S : IwasawaSubgroupData ι H B K K' v χ O E) (D : VectorSubgroupData ι K' v ρ X) (η : Measure H) [η.IsHaarMeasure] (α : Measure B)
    [α.IsHaarMeasure] : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : Γ → ℝ≥0∞, Measurable φ →
      ∫⁻ g, O.indicator φ g.1 ∂η = c * ∫⁻ x, ∫⁻ y, ∫⁻ k : K', φ (x.1 * (k.1 * v y)) ∂mK K' ∂volume ∂α := by
  have : CompactSpace K' := isCompact_iff_compactSpace.1 D.cpt
  have := S.uni η ‹_›
  have := D.haar
  have vc := D.emb.continuous
  obtain ⟨c, a, b, h⟩ := prodH (B := D.Q) S.hH S.hB D.isClosed_Q S.BorelLe
    (by rintro _ ⟨k, hk, _, ⟨y, rfl⟩, rfl⟩; exact mul_mem (S.KH (S.KK hk)) (S.vH y))
    (D.cpt.of_isClosed_subset (S.hB.inter D.isClosed_Q) (by
      rintro _ ⟨h, k, hk, _, ⟨y, rfl⟩, rfl⟩; simpa [S.BQ k hk y h, D.v0] using hk)) S.hO
    (fun g hg => (S.cell g hg).trans ⟨fun ⟨x, p, k, q, y, r⟩ => ⟨x, p, _, ⟨k, q, _, ⟨y, rfl⟩, rfl⟩, r⟩,
      by rintro ⟨x, p, _, ⟨k, q, _, ⟨y, rfl⟩, rfl⟩, r⟩; exact ⟨x, p, k, q, y, r⟩⟩) η α (((mK K').prod volume).map D.ψ)
  refine ⟨c, a, b, fun φ hφ => (h φ hφ).trans (congrArg _ (lintegral_congr fun x => ?_))⟩
  rw [lintegral_map (f := fun y : D.Q => φ (x.1 * (y.1)⁻¹)) (hφ.comp (Continuous.measurable (by fun_prop))) D.ψc.measurable]
  simp only [VectorSubgroupData.ψ, inv_inv]
  exact lintegral_prod_symm _ (hφ.comp (Continuous.measurable (by fun_prop))).aemeasurable
theorem IwasawaSubgroupData.pos (S : IwasawaSubgroupData ι H B K K' v χ O E) (D : VectorSubgroupData ι K' v ρ X) (h : mK K' {k | k.1 ∈ E} ≠ 0) :
    mK K {k | k.1 ∈ E} ≠ 0 := fun z => by
  have := locallyCompactSpace_closed_subgroup S.hH
  have := locallyCompactSpace_closed_subgroup S.hB
  obtain ⟨c, -, -, e⟩ := S.fK Measure.haar Measure.haar
  obtain ⟨c', c0, -, e'⟩ := S.exists_lintegral_indicator_eq_iterated D Measure.haar Measure.haar
  have m := measurable_one.indicator (f := (1 : Γ → ℝ≥0∞)) S.Em
  have q : ∀ (J : Subgroup Γ) (x : B) y, ∫⁻ k : J, E.indicator 1 (x.1 * (k.1 * v y)) ∂mK J = mK J {k | k.1 ∈ E} :=
    fun J x y => by
      rw [← lintegral_indicator_one (s := {k : J | k.1 ∈ E}) (measurable_subtype_coe S.Em)]
      exact lintegral_congr fun k => ind_congr ((S.EB _ x.2 _).trans (S.Ev _ _)) rfl
  have h1 := e _ m
  have h2 := e' _ m
  have q' := fun x => q K x 0
  simp only [D.v0, mul_one] at q'
  simp only [q', z, lintegral_zero, mul_zero] at h1
  simp only [q, lintegral_const] at h2
  have := (lintegral_mono fun g : H => Set.indicator_le_self O _ g.1).trans h1.le
  rw [h2, nonpos_iff_eq_zero] at this
  simp [c0, h, NeZero.ne] at this
def IsLocallyXiBounded (ι : Γ →* Sp n ℝ) (η : Measure H) (h : H) : Prop := ∃ U ∈ 𝓝 h, Bd fun g => ∫⁻ z in U, F0 (ι z * g) ∂η
theorem IsLocallyXiBounded.mul (ic : Continuous ι) [LocallyCompactSpace H] {η : Measure H} [η.IsHaarMeasure] [η.IsMulRightInvariant]
    {h : H} (G : IsLocallyXiBounded ι η h) {Y : Type} [MeasurableSpace Y] {τ : Measure Y} [SFinite τ] {φ : Y → H} (mφ : Measurable φ)
    {Ω : Set H} (hΩ : IsCompact Ω) (ae : ∀ᵐ y ∂τ, φ y ∈ Ω) (b : Bd fun g => ∫⁻ y, F0 (ι (φ y) * g) ∂τ) {x : H}
    (p : ∀ W ∈ 𝓝 x, τ (φ ⁻¹' W) ≠ 0) : IsLocallyXiBounded ι η (h * x) := by
  obtain ⟨U, hU, G⟩ := G
  have c : Continuous fun p : H × H => p.1 * p.2⁻¹ := by fun_prop
  obtain ⟨U', h1, W, h2, e⟩ := mem_nhds_prod_iff.1 (c.continuousAt (x := (h * x, x)).preimage_mem_nhds
    (t := interior U) (by simpa using hU))
  refine ⟨interior U', interior_mem_nhds.2 h1, (Bd.comp (φ := fun y => ι (φ y)) (hΩ.image (f := fun z : H => ι z) (by fun_prop)) (ae.mono fun y hy => ⟨_, hy, rfl⟩) G b).mono
    (p _ (interior_mem_nhds.2 h2)) fun g => ?_⟩
  rw [mul_comm, ← lintegral_indicator_const (mφ isOpen_interior.measurableSet)]
  refine lintegral_mono fun y => Set.indicator_apply_le' (fun hy => ?_) fun _ => zero_le
  refine le_trans ?_ (lintegral_mono_set interior_subset)
  rw [← lintegral_indicator isOpen_interior.measurableSet, ← lintegral_indicator isOpen_interior.measurableSet,
    ← lintegral_mul_right_eq_self _ (φ y)]
  refine lintegral_mono fun z => Set.indicator_apply_le' (fun hz => ?_) fun _ => zero_le
  have := e (Set.mk_mem_prod (interior_subset hz) (interior_subset hy))
  rw [Set.indicator_of_mem (by simpa using this)]; simp [mul_assoc]
theorem inv_le_aux {a b c : ℝ≥0∞} (t : a ≠ ⊤) (h : b ≤ a * c) : a⁻¹ * b ≤ c := by
  by_cases z : a = 0
  · simp_all
  · exact (ENNReal.inv_mul_le_iff z t).2 h
theorem IwasawaSubgroupData.step (S : IwasawaSubgroupData ι H B K K' v χ O E) (D : VectorSubgroupData ι K' v ρ X) (G : GK ι K') : GK ι K := by
  have := locallyCompactSpace_closed_subgroup S.hH
  have := locallyCompactSpace_closed_subgroup S.hB
  have : CompactSpace K' := isCompact_iff_compactSpace.1 D.cpt
  have : CompactSpace K := isCompact_iff_compactSpace.1 S.cK
  let η : Measure H := Measure.haar
  let α : Measure B := Measure.haar
  have := S.uni η inferInstance
  have ic := D.ic
  have vc := D.emb.continuous
  have mF : ∀ g, Measurable fun z : Γ => F0 (ι z * g) := fun g => F0_meas.comp (Continuous.measurable (by fun_prop))
  have eF : ∀ (x : B) z g, F0 (ι (x.1 * z) * g) = ENNReal.ofReal (χ x) * F0 (ι z * g) := fun x z g => by
    rw [map_mul, mul_assoc, F0, S.eqv _ x.2, ENNReal.ofReal_mul (S.χp _ x.2).le, F0]
  have χc : Continuous fun x : B => χ x := S.χc.domRestrict
  have emb := S.hH.isClosedEmbedding_subtypeVal
  have G1 : IsLocallyXiBounded ι η 1 := by
    obtain ⟨c, -, ct, e⟩ := S.exists_lintegral_indicator_eq_iterated D η α
    have o : (Subtype.val ⁻¹' O : Set H) ∈ 𝓝 1 := (S.hO.preimage continuous_subtype_val).mem_nhds
      ((S.cell 1 (one_mem _)).2 ⟨1, one_mem _, 1, one_mem _, 0, by simp [D.v0]⟩)
    obtain ⟨U, u1, u2, u3⟩ := local_compact_nhds o
    have hBc : IsClosed (B.subgroupOf H : Set H) := S.hB.preimage continuous_subtype_val
    obtain ⟨P, d1, d2, d3⟩ := GeometricLemmaDoubleCoset.baire (B.subgroupOf H) (D.Q.subgroupOf H) hBc (D.isClosed_Q.preimage continuous_subtype_val) 1
      (Subtype.val ⁻¹' O) (fun g => by
        refine (S.cell g g.2).trans ⟨fun ⟨x, p, k, q, y, r⟩ => ⟨⟨x, S.BorelLe p⟩, p, ⟨k * v y, mul_mem (S.KH (S.KK q)) (S.vH y)⟩,
          ⟨k, q, _, ⟨y, rfl⟩, rfl⟩, Subtype.ext (by simpa using r)⟩, ?_⟩
        rintro ⟨x, p, z, ⟨k, q, _, ⟨y, rfl⟩, r⟩, rfl⟩
        exact ⟨x, p, k, q, y, by simp [show k * v y = _ from r]⟩)
      (S.hO.preimage continuous_subtype_val).isLocallyClosed U u3 u2
    have cP := d1.image continuous_subtype_val
    have cU := u3.image continuous_subtype_val
    obtain ⟨r, r0, hr⟩ := (D.emb.isCompact_preimage (D.cpt.mul cP)).isBounded.subset_closedBall_lt 0 0
    have cV := D.cpt.mul ((isCompact_closedBall (0 : Fin N → ℝ) r).image vc)
    have cB := S.hB.isClosedEmbedding_subtypeVal.isCompact_preimage (cU.mul cV.inv)
    obtain ⟨M, hM⟩ := cB.bddAbove_image χc.continuousOn
    set Bc := (Subtype.val ⁻¹' (Subtype.val '' U * ((K' : Set Γ) * v '' Metric.closedBall 0 r)⁻¹) : Set B)
    have t : c * (ENNReal.ofReal M * α Bc) ≠ ⊤ :=
      ENNReal.mul_ne_top ct (ENNReal.mul_ne_top ENNReal.ofReal_ne_top cB.measure_lt_top.ne)
    refine ⟨U, u1, (D.ball G r0).mono (ENNReal.inv_ne_zero.2 t) fun g => ?_⟩
    refine inv_le_aux t ?_
    have := e _ ((mF g).indicator cU.measurableSet)
    rw [Set.indicator_indicator, Set.inter_eq_right.2 (by rintro _ ⟨z, hz, rfl⟩; exact u2 hz)] at this
    rw [← lintegral_indicator u3.measurableSet]
    refine (lintegral_congr fun z => ind_congr Subtype.val_injective.mem_set_image.symm rfl).trans_le (this.trans_le ?_)
    rw [mul_assoc, mul_right_comm, ← lintegral_indicator_const (s := Bc) cB.measurableSet]
    refine mul_le_mul_right (lintegral_mono fun x => ?_) _
    have key : ∀ (k : K') y, x.1 * (k.1 * v y) ∈ Subtype.val '' U → y ∈ Metric.closedBall 0 r ∧ x ∈ Bc := by
      rintro k y ⟨z, hz, ez⟩
      obtain ⟨a, ha, d, hd, e⟩ := d3 z hz
      obtain ⟨k', hk', _, ⟨y', rfl⟩, e'⟩ := d2 hd
      have e1 : x.1 * (k * v y) = a * (k' * v y') := by
        rw [← ez, e, show k' * v y' = _ from e']; simp
      have y0 := S.BQ (k' * k.1⁻¹) (mul_mem hk' (inv_mem k.2)) (ρ k (y' - y)) (by
        have : v y' = v (y' - y) * v y := by rw [← D.add, sub_add_cancel]
        have : k' * k.1⁻¹ * v (ρ k (y' - y)) = (a : Γ)⁻¹ * x := by
          rw [← D.conj, eq_inv_mul_iff_mul_eq, ← mul_left_inj (k.1 * v y), e1, this]; simp [mul_assoc]
        rw [this]; exact mul_mem (inv_mem ha) x.2)
      have y1 : y' = y := by
        have := D.conj k (y' - y)
        rw [y0, D.v0, mul_inv_eq_one, mul_eq_left, ← D.v0] at this
        exact sub_eq_zero.1 (D.emb.injective this)
      have b : y ∈ Metric.closedBall 0 r := hr ⟨_, inv_mem hk', _, ⟨d, hd, rfl⟩, by
        have : k' * v y' = d.1 := e'
        rw [← y1, ← this]; simp⟩
      exact ⟨b, _, ⟨z, hz, rfl⟩, _, Set.inv_mem_inv.2 ⟨_, k.2, _, ⟨y, b, rfl⟩, rfl⟩, by rw [ez]; exact mul_inv_cancel_right _ _⟩
    by_cases hx : x ∈ Bc
    · rw [Set.indicator_of_mem hx, ← lintegral_indicator measurableSet_closedBall,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Metric.closedBall 0 r
      · rw [Set.indicator_of_mem hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun k => (Set.indicator_le_self _ _ _).trans ?_
        rw [eF]; gcongr; exact hM ⟨x, hx, rfl⟩
      · exact (lintegral_congr fun k => Set.indicator_of_notMem (fun h => hy (key k y h).1) _).trans_le (by simp)
    · exact (lintegral_congr fun y => lintegral_congr fun k =>
        Set.indicator_of_notMem (fun h => hx (key k y h).2) _).trans_le (by simp)
  let L : Subgroup H :=
    { carrier := {x | ∀ h, IsLocallyXiBounded ι η h ↔ IsLocallyXiBounded ι η (h * x)}
      one_mem' := fun h => by rw [mul_one]
      mul_mem' := fun a b h => by rw [← mul_assoc]; exact (a h).trans (b _)
      inv_mem' := fun {x} a h => by rw [a (h * x⁻¹), inv_mul_cancel_right] }
  have mL : ∀ x : H, (∀ h, IsLocallyXiBounded ι η h → IsLocallyXiBounded ι η (h * x)) → (∀ h, IsLocallyXiBounded ι η h → IsLocallyXiBounded ι η (h * x⁻¹)) → x ∈ L :=
    fun x a b h => ⟨a h, fun e => by simpa using b _ e⟩
  have all : ∀ k : K, IsLocallyXiBounded ι η ⟨k, S.KH k.2⟩ := fun k => by
    obtain ⟨U, u1, u2⟩ := id G1
    obtain ⟨U', a1, a2, a3⟩ := local_compact_nhds u1
    have s1 : ∀ x ∈ interior U', ∀ h, IsLocallyXiBounded ι η h → IsLocallyXiBounded ι η (h * x) := fun x hx h G =>
      G.mul ic (τ := η.restrict U') measurable_id a3 (ae_restrict_mem a3.measurableSet)
        (u2.mono one_ne_zero fun g => by rw [one_mul]; exact lintegral_mono_set a2) fun W hW => by
          rw [Measure.restrict_apply' a3.measurableSet]
          exact (Measure.measure_pos_of_mem_nhds η (inter_mem hW (mem_interior_iff_mem_nhds.1 hx))).ne'
    let φ : K' → H := fun k => ⟨k, S.KH (S.KK k.2)⟩
    have φc : Continuous φ := continuous_subtype_val.subtype_mk _
    have s2 : ∀ (x : K') h, IsLocallyXiBounded ι η h → IsLocallyXiBounded ι η (h * φ x) := fun x h G' =>
      G'.mul ic φc.measurable (isCompact_range φc) (.of_forall fun y => ⟨y, rfl⟩) G fun W hW =>
        (Measure.measure_pos_of_mem_nhds _ (φc.continuousAt hW)).ne'
    obtain ⟨x, hx, e⟩ := S.gen (L.map H.subtype) (by
      filter_upwards [interior_mem_nhds.2 a1, inv_mem_nhds_one _ (interior_mem_nhds.2 a1)] with x a b
      exact ⟨x, mL x (s1 x a) (s1 _ b), rfl⟩) (fun x hx => ⟨φ ⟨x, hx⟩, mL _ (s2 _) (s2 ⟨x, hx⟩⁻¹), rfl⟩) k.2
    simpa [show x = ⟨k, S.KH k.2⟩ from Subtype.ext e] using (hx 1).1 G1
  let φ : K → H := fun k => ⟨k, S.KH k.2⟩
  have φc : Continuous φ := continuous_subtype_val.subtype_mk _
  obtain ⟨U, u1, u2⟩ : ∃ U ∈ 𝓝ˢ (Set.range φ), Bd fun g => ∫⁻ z in U, F0 (ι z * g) ∂η :=
    (isCompact_range φc).induction_on (p := fun s => ∃ U ∈ 𝓝ˢ s, Bd fun g => ∫⁻ z in U, F0 (ι z * g) ∂η)
      ⟨∅, by simp, bd_F0.mono one_ne_zero (by simp)⟩ (fun s t h ⟨U, a, b⟩ => ⟨U, nhdsSet_mono h a, b⟩)
      (fun s t ⟨U, a, b⟩ ⟨U', a', b'⟩ => ⟨U ∪ U', union_mem_nhdsSet a a', (b.add b').mono one_ne_zero fun g => by
        rw [one_mul]; exact lintegral_union_le _ _ _⟩) (by
      rintro _ ⟨k, rfl⟩
      obtain ⟨U, a, b⟩ := all k
      exact ⟨interior U, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 a), U,
        mem_nhdsSet_iff_forall.2 fun _ => mem_interior_iff_mem_nhds.1, b⟩)
  obtain ⟨U', o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 u1
  obtain ⟨c, c0, -, e⟩ := S.fK η α
  have oU : MeasurableSet (Subtype.val '' U' : Set Γ) := emb.measurableEmbedding.measurableSet_image.2 o1.measurableSet
  have ev : ∀ᶠ x : B in 𝓝 1, (∀ k : K, x.1 * k.1 ∈ Subtype.val '' U') ∧ χ (1 : B) / 2 ≤ χ x := by
    refine Eventually.and ?_ (χc.continuousAt.eventually_const_le (half_lt_self (S.χp _ (one_mem _))))
    refine (isCompact_univ.eventually_forall_of_forall_eventually (P := fun (x : B) (k : K) =>
      (⟨x, S.BorelLe x.2⟩ * φ k : H) ∈ U') fun k _ => ?_).mono fun x h k => ⟨_, h k trivial, rfl⟩
    exact Continuous.continuousAt (f := fun p : B × K => (⟨p.1, S.BorelLe p.1.2⟩ * φ p.2 : H)) (by fun_prop)
      (x := (1, k)) (o1.mem_nhds (o2 ⟨k, Subtype.ext (by simp [φ])⟩))
  obtain ⟨W, w1, w2, w3⟩ := mem_nhds_iff.1 ev
  refine u2.mono (c := c * (ENNReal.ofReal (χ (1 : B) / 2) * α W)) (mul_ne_zero c0 (mul_ne_zero
    (by simpa using S.χp _ (one_mem _)) (w2.measure_pos α ⟨1, w3⟩).ne')) fun g => ?_
  refine le_trans ?_ (lintegral_mono_set o3)
  rw [← lintegral_indicator o1.measurableSet]
  refine le_trans ?_ ((e _ ((mF g).indicator oU)).symm.trans_le (lintegral_mono fun z =>
    (ind_congr Subtype.val_injective.mem_set_image rfl).le))
  rw [mul_assoc, mul_right_comm, ← lintegral_indicator_const w2.measurableSet]
  refine mul_le_mul_right (lintegral_mono fun x => Set.indicator_apply_le' (fun hx => ?_) fun _ => zero_le) _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun k => ?_
  rw [Set.indicator_of_mem ((w1 hx).1 k), eF]; gcongr; exact (w1 hx).2
end LocalHarmonicAnalysis.HarishChandraXi₂
end
end
section
open MeasureTheory Filter Topology
open Matrix hiding gram
open scoped ENNReal Pointwise NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals G1
variable {n : ℕ}
def Pw (l : Fin n → ℤ) : Subgroup (Sp n ℝ) where
  carrier := {g | IntegrableIdempotent.Par (wtL l) g}
  one_mem' := fun a b h => one_apply_ne (by rintro rfl; omega)
  mul_mem' := IntegrableIdempotent.Par.mul
  inv_mem' := fun ha a b h => by rw [symplectic_inv_apply, ha _ _ (by simpa [doubledWeight_swap] using h), mul_zero]
def CocharacterCentralizer (l : Fin n → ℤ) : Subgroup (Sp n ℝ) := Pw l ⊓ Pw (-l)
theorem wtL_neg (l : Fin n → ℤ) (a) : wtL (-l) a = -wtL l a := by cases a <;> rfl
theorem mem_cocharacterCentralizer_iff {l : Fin n → ℤ} {g : Sp n ℝ} : g ∈ CocharacterCentralizer l ↔ ∀ a b, wtL l a ≠ wtL l b → g.val a b = 0 :=
  ⟨fun h a b e => e.lt_or_gt.elim (h.1 a b) fun e => h.2 a b (by simpa [wtL_neg] using e),
    fun h => ⟨fun a b e => h a b e.ne, fun a b e => h a b (by simp only [wtL_neg] at e; omega)⟩⟩
theorem isClosed_Pw (l : Fin n → ℤ) : IsClosed (Pw l : Set (Sp n ℝ)) := by
  simp only [Pw, IntegrableIdempotent.Par, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (continuous_symplectic_entry a b) continuous_const
theorem isClosed_Zw (l : Fin n → ℤ) : IsClosed (CocharacterCentralizer l : Set (Sp n ℝ)) := (isClosed_Pw _).inter (isClosed_Pw _)
def lB (n : ℕ) : Fin n → ℤ := fun i => n - i
theorem wtL_lB : wtL (lB n) = wtB n := funext fun a => by cases a <;> simp [wtL, lB, wtB]
abbrev SymplecticBorel (n : ℕ) := Pw (lB n)
theorem wtB_ne_of_ne {a b : Fin n ⊕ Fin n} (h : a ≠ b) : wtB n a ≠ wtB n b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [wtB, Fin.ext_iff] at h ⊢ <;> omega
theorem mem_cocharacterCentralizer_of_isDiag {g : Sp n ℝ} (h : g.val.IsDiag) (l) : g ∈ CocharacterCentralizer l := mem_cocharacterCentralizer_iff.2 fun a b e => h (by rintro rfl; exact e rfl)
theorem mem_cocharacterCentralizer_of_compact {l : Fin n → ℤ} {k} (hk : k ∈ Kre n) (h : k ∈ Pw l) : k ∈ CocharacterCentralizer l := ⟨h, fun a b e => by
  have : (k⁻¹).val = k.valᵀ := by
    rw [← Matrix.mul_one (k⁻¹).val, ← mem_Kre.1 hk, ← Matrix.mul_assoc, ← Submonoid.coe_mul]; simp
  have h' := inv_mem h b a (by simpa [wtL_neg] using e)
  rwa [this] at h'⟩
def Dom (l : Fin n → ℤ) : Prop := Antitone l ∧ ∀ i, 0 ≤ l i
theorem Dom.le {l : Fin n → ℤ} (d : Dom l) : SymplecticBorel n ≤ Pw l := fun g h a b e => h a b (by
  rw [wtL_lB]
  rcases a with a | a <;> rcases b with b | b <;> simp only [wtL, wtB, Sum.elim_inl, Sum.elim_inr] at e ⊢
  · have : ¬ a ≤ b := fun k => by have := d.1 k; omega
    omega
  · have := d.2 a; have := d.2 b; omega
  · omega
  · have : ¬ b ≤ a := fun k => by have := d.1 k; omega
    omega)
theorem N_Bor {x} (h : x ∈ NN n) : x ∈ SymplecticBorel n := fun a b e => by
  rw [mem_unipotentRadicalSp.1 h a b (by rw [← wtL_lB]; exact e.le), one_apply_ne (by rintro rfl; omega)]
theorem exists_iwasawa_of_mem_Pw {l : Fin n → ℤ} (d : Dom l) {p} (h : p ∈ Pw l) :
    ∃ x ∈ NN n, ∃ T, ∃ k ∈ Kre n ⊓ CocharacterCentralizer l, p = x * dgR T * k := by
  obtain ⟨x, T, k, hk, e⟩ := HeightCountXiIntegral.iwasawa_decomposition_sp_real p
  refine ⟨x, x.2, T, k, ⟨hk, mem_cocharacterCentralizer_of_compact hk ?_⟩, by rw [e, mul_assoc]⟩
  rw [show k = (dgR T)⁻¹ * (x.1⁻¹ * p) by rw [e]; group]
  exact mul_mem (inv_mem (mem_cocharacterCentralizer_of_isDiag (isDiag_splitTorusElement T) l).1) (mul_mem (inv_mem (d.le (N_Bor x.2))) h)
theorem dom_lB₂ : Dom (lB n) := ⟨fun a b h => by simp only [lB]; omega, fun i => by simp only [lB]; omega⟩
theorem isDiag_of_mem_centralizer_lB {k : Sp n ℝ} (h : k ∈ CocharacterCentralizer (lB n)) : k.val.IsDiag := fun a b e => mem_cocharacterCentralizer_iff.1 h a b (wtL_lB ▸ wtB_ne_of_ne e)
theorem dhalf_mul_of_mem_Bor {b} (h : b ∈ SymplecticBorel n) (g) : dhalf (b * g) = dhalf b * dhalf g := by
  obtain ⟨x, hx, T, k, hk, rfl⟩ := exists_iwasawa_of_mem_Pw dom_lB₂ h
  simp only [mul_assoc, halfModulus_unipotent_mul hx, halfModulus_splitTorusElement_mul, halfModulus_diagonal_mul (isDiag_of_mem_centralizer_lB hk.2) g]
theorem xa_Bor {x} (hx : x ∈ NN n) (T) : x * dgR T ∈ SymplecticBorel n := mul_mem (N_Bor hx) (mem_cocharacterCentralizer_of_isDiag (isDiag_splitTorusElement T) _).1
theorem w_conj (g : Sp n ℝ) (a b) : (wSp n ℝ * g * (wSp n ℝ)⁻¹).val a b = sg ℝ a * sg ℝ b * g.val a.swap b.swap := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, wSp_inv_val, wSp_val]
  rcases a with a | a <;> rcases b with b | b <;> simp [mul_apply, Fintype.sum_sum_type, one_apply, sg]
theorem wSp_conj_dgR (T : Fin n → ℝ) : wSp n ℝ * dgR T * (wSp n ℝ)⁻¹ = dgR (-T) := Subtype.ext (by
  ext a b; rw [w_conj]
  rcases a with a | a <;> rcases b with b | b <;> simp [WhittakerFunctionals.realDiagonalSp_val, sg, wtL, diagonal_apply])
theorem tS_diagonal (wt) (s : ℝˣ) : (tS (n := n) wt s).val.IsDiag := by
  rw [tS, siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_transpose, fromBlocks_diagonal]; exact isDiag_diagonal _
theorem isMulRightInvariant_centralizer {l : Fin n → ℤ} (d : Dom l) (η : Measure (CocharacterCentralizer l)) (_ : η.IsHaarMeasure) : η.IsMulRightInvariant := by
  have := locallyCompactSpace_closed_subgroup (isClosed_Zw l)
  have emb := (isClosed_Zw l).isClosedEmbedding_subtypeVal
  refine right_of_mod η fun g => ?_
  obtain ⟨x, hx, T, k, hk, e⟩ := exists_iwasawa_of_mem_Pw d g.2.1
  have aZ := fun T => mem_cocharacterCentralizer_of_isDiag (isDiag_splitTorusElement T) l
  have xZ : x ∈ CocharacterCentralizer l := by
    rw [show x = g * k⁻¹ * (dgR T)⁻¹ by rw [e]; group]; exact mul_mem (mul_mem g.2 (inv_mem hk.2)) (inv_mem (aZ T))
  obtain ⟨s, hs⟩ := seq_field ℝ
  obtain ⟨V, hV, h1⟩ := exists_compact_mem_nhds (1 : Sp n ℝ)
  obtain ⟨B, hB⟩ := mod_bdd (H := CocharacterCentralizer l) (emb.isCompact_preimage hV)
  have e1 : Measure.modularCharacter (⟨x, xZ⟩ : CocharacterCentralizer l) = 1 := char_one _ (B := B) fun j => by
    obtain ⟨m, hm⟩ := ((tendsto_tS_conj_one (wtB n) hs (Subgroup.zpow_mem _ hx j)).eventually h1).exists
    rw [← chi_conj _ ⟨_, mem_cocharacterCentralizer_of_isDiag (tS_diagonal (wtB n) (s m)) l⟩]; exact hB _ hm
  have cw : ∀ u, u ∈ CocharacterCentralizer l ↔ wSp n ℝ * u * (wSp n ℝ)⁻¹ ∈ CocharacterCentralizer l := fun u => by
    simp only [mem_cocharacterCentralizer_iff, w_conj]
    refine ⟨fun h a b e => by rw [h _ _ (by simpa [doubledWeight_swap] using e), mul_zero], fun h a b e => ?_⟩
    have := h a.swap b.swap (by simpa [doubledWeight_swap] using e)
    rcases a with a | a <;> rcases b with b | b <;> simpa [sg] using this
  have e2 : Measure.modularCharacter (⟨_, aZ T⟩ : CocharacterCentralizer l) = 1 := by
    have h := mod_aut (conjSubgroupEquiv₂ (wSp n ℝ) cw) ⟨_, aZ T⟩
    refine (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 ?_
    rw [sq]; nth_rw 2 [← h]
    rw [← map_mul]
    refine (congrArg _ ?_).trans (map_one _)
    exact Subtype.ext (by show dgR T * (wSp n ℝ * dgR T * (wSp n ℝ)⁻¹) = 1; rw [wSp_conj_dgR, ← realDiagonal_add]; simp)
  have e3 : Measure.modularCharacter (⟨k, hk.2⟩ : CocharacterCentralizer l) = 1 :=
    mod_compact (K := (Kre n).subgroupOf _) (emb.isCompact_preimage Kre_compact) hk.1
  rw [show g = ⟨x, xZ⟩ * ⟨_, aZ T⟩ * ⟨k, hk.2⟩ from Subtype.ext e, map_mul, map_mul, e1, e2, e3]; simp
theorem one_par {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : V → Sp n ℝ} (c : Continuous v)
    (a : ∀ x y, v (x + y) = v x * v y) {H L : Subgroup (Sp n ℝ)} (h : ∀ y, v y ∈ H) (hL : ∀ᶠ h : H in 𝓝 1, h.1 ∈ L) (y) :
    v y ∈ L := by
  have v0 : v 0 = 1 := by simpa using a 0 0
  have t : Tendsto (fun m : ℕ => (⟨v ((1 / ((m : ℝ) + 1)) • y), h _⟩ : H)) atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    exact (c.tendsto' 0 _ v0).comp (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y)
  obtain ⟨m, hm⟩ := (t.eventually hL).exists
  have : ∀ j : ℕ, v ((j : ℝ) • (1 / ((m : ℝ) + 1)) • y) ∈ L := fun j => by
    induction j with
    | zero => simp [v0]
    | succ j ih => rw [Nat.cast_succ, add_smul, one_smul, a]; exact mul_mem ih hm
  have e := this (m + 1)
  rwa [smul_smul, Nat.cast_succ, mul_one_div_cancel (by positivity), one_smul] at e
theorem continuous_dgR : Continuous (dgR : (Fin n → ℝ) → _) := continuous_symplectic_of_entries fun a b => by
  simp only [WhittakerFunctionals.realDiagonalSp_val, diagonal_apply]; split_ifs
  · cases a <;> simp only [wtL, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  · fun_prop
theorem borel_inf_centralizer_le {l l' : Fin n → ℤ} {L : Subgroup (Sp n ℝ)} (hL : ∀ᶠ h : CocharacterCentralizer l in 𝓝 1, h.1 ∈ L) (hK : Kre n ⊓ CocharacterCentralizer l' ≤ L) :
    SymplecticBorel n ⊓ CocharacterCentralizer l ≤ L := by
  have aZ := fun T => mem_cocharacterCentralizer_of_isDiag (isDiag_splitTorusElement T) l
  have a := one_par continuous_dgR realDiagonal_add aZ hL
  have dg : ∀ p : Sp n ℝ, p.val.IsDiag → p ∈ L := fun p hp => by
    obtain ⟨x, hx, T, k, hk, e⟩ := exists_iwasawa_of_mem_Pw dom_lB₂ (mem_cocharacterCentralizer_of_isDiag hp _).1
    have : x ∈ CocharacterCentralizer (lB n) := by
      rw [show x = p * k⁻¹ * (dgR T)⁻¹ by rw [e]; group]
      exact mul_mem (mul_mem (mem_cocharacterCentralizer_of_isDiag hp _) (inv_mem hk.2)) (inv_mem (mem_cocharacterCentralizer_of_isDiag (isDiag_splitTorusElement T) _))
    have : x = 1 := Subtype.ext (by
      ext a b
      by_cases e : a = b
      · exact mem_unipotentRadicalSp.1 hx a b (e ▸ le_rfl)
      · rw [isDiag_of_mem_centralizer_lB this e]; exact (one_apply_ne e).symm)
    rw [e, this, one_mul]; exact mul_mem (a T) (hK ⟨hk.1, mem_cocharacterCentralizer_of_isDiag (isDiag_of_mem_centralizer_lB hk.2) _⟩)
  intro b hb
  obtain ⟨x, hx, T, k, hk, e⟩ := exists_iwasawa_of_mem_Pw dom_lB₂ hb.1
  have xZ : x ∈ CocharacterCentralizer l := by
    rw [show x = b * k⁻¹ * (dgR T)⁻¹ by rw [e]; group]
    exact mul_mem (mul_mem hb.2 (inv_mem (mem_cocharacterCentralizer_of_isDiag (isDiag_of_mem_centralizer_lB hk.2) _))) (inv_mem (aZ T))
  obtain ⟨s, hs⟩ := seq_field ℝ
  have tZ := fun m => mem_cocharacterCentralizer_of_isDiag (tS_diagonal (n := n) (wtB n) (s m)) l
  have t : Tendsto (fun m => (⟨_, mul_mem (mul_mem (tZ m) xZ) (inv_mem (tZ m))⟩ : CocharacterCentralizer l)) atTop (𝓝 1) :=
    tendsto_subtype_rng.2 (tendsto_tS_conj_one (wtB n) hs hx)
  obtain ⟨m, hm⟩ := (t.eventually hL).exists
  have q := dg _ (tS_diagonal (n := n) (wtB n) (s m))
  rw [e]
  exact mul_mem (mul_mem ((L.mul_mem_cancel_left q).1 ((L.mul_mem_cancel_right (inv_mem q)).1 hm)) (a T))
    (dg _ (isDiag_of_mem_centralizer_lB hk.2))
abbrev OppositeUnipotentRadical (n : ℕ) := unipotentRadicalSp (-wtB n) ℝ
def SymplecticBigCell (n : ℕ) : Set (Sp n ℝ) := Set.range fun p : SymplecticBorel n × OppositeUnipotentRadical n => p.1.1 * p.2.1
theorem measurableSet_symplecticBigCell : MeasurableSet (SymplecticBigCell n) := by
  have := locallyCompactSpace_closed_subgroup (isClosed_Pw (lB n))
  have := locallyCompactSpace_closed_subgroup (unipotentRadicalSp_closed (n := n) (A := ℝ) (-wtB n))
  obtain ⟨K, hK, e⟩ := isSigmaCompact_range (f := fun p : SymplecticBorel n × OppositeUnipotentRadical n => p.1.1 * p.2.1) (by fun_prop)
  rw [SymplecticBigCell, ← e]; exact .iUnion fun i => (hK i).measurableSet
theorem mkHD {N : ℕ} {l l' : Fin n → ℤ} (d : Dom l) (d' : Dom l') (le : CocharacterCentralizer l' ≤ CocharacterCentralizer l) {v : (Fin N → ℝ) → Sp n ℝ}
    (vc : Continuous v) (va : ∀ x y, v (x + y) = v x * v y) (vH : ∀ y, v y ∈ CocharacterCentralizer l) (vN : ∀ y, v y ∈ OppositeUnipotentRadical n)
    (vP : ∀ y, v y ∈ Pw l' → y = 0) {O : Set (Sp n ℝ)} (hO : IsOpen O)
    (cell : ∀ g ∈ CocharacterCentralizer l, g ∈ O ↔ ∃ p ∈ Pw l', ∃ y, g = p * v y)
    (gen : ∀ L : Subgroup (Sp n ℝ), (∀ g ∈ CocharacterCentralizer l, g ∈ O → g ∈ L) → CocharacterCentralizer l ≤ L) :
    IwasawaSubgroupData (MonoidHom.id _) (CocharacterCentralizer l) (SymplecticBorel n ⊓ CocharacterCentralizer l) (Kre n ⊓ CocharacterCentralizer l) (Kre n ⊓ CocharacterCentralizer l') v dhalf O (SymplecticBigCell n) := by
  have c : ∀ g ∈ CocharacterCentralizer l, g ∈ O ↔ ∃ x ∈ SymplecticBorel n ⊓ CocharacterCentralizer l, ∃ k ∈ Kre n ⊓ CocharacterCentralizer l', ∃ y, g = x * (k * v y) := fun g hg => by
    refine (cell g hg).trans ⟨fun ⟨p, hp, y, e⟩ => ?_, fun ⟨x, hx, k, hk, y, e⟩ =>
      ⟨x * k, mul_mem (d'.le hx.1) hk.2.1, y, by rw [e, mul_assoc]⟩⟩
    obtain ⟨x, hx, T, k, hk, rfl⟩ := exists_iwasawa_of_mem_Pw d' hp
    refine ⟨_, Subgroup.mem_inf.2 ⟨xa_Bor hx T, ?_⟩, k, hk, y, by rw [e, mul_assoc]⟩
    rw [show x * dgR T = g * (v y)⁻¹ * k⁻¹ by rw [e]; group]
    exact mul_mem (mul_mem hg (inv_mem (vH y))) (inv_mem (le (Subgroup.mem_inf.1 hk).2))
  exact {
    hH := isClosed_Zw l, hB := (isClosed_Pw _).inter (isClosed_Zw l), cK := Kre_compact.inter_right (isClosed_Zw l)
    BorelLe := inf_le_right, KH := inf_le_right, KK := inf_le_inf_left _ le, vH := vH, uni := isMulRightInvariant_centralizer d, hO := hO, cell := c
    iwasawaDecomposition₂ := fun g hg => by
      obtain ⟨x, hx, T, k, hk, e⟩ := exists_iwasawa_of_mem_Pw d hg.1
      exact ⟨_, Subgroup.mem_inf.2 ⟨xa_Bor hx T, by
        rw [← mul_inv_eq_iff_eq_mul.2 e]; exact mul_mem hg (inv_mem (Subgroup.mem_inf.1 hk).2)⟩, k, hk, e⟩
    BQ := fun k hk y h => vP y (((Pw l').mul_mem_cancel_left hk.2.1).1 (d'.le h.1))
    χc := dhalf_cont.continuousOn, χp := fun b _ => halfModulus_pos b, eqv := fun b hb => dhalf_mul_of_mem_Bor hb.1
    gen := fun L hL hK => inf_le_right.trans (gen L fun g hg o => by
      obtain ⟨x, hx, k, hk, y, rfl⟩ := (c g hg).1 o
      exact mul_mem (borel_inf_centralizer_le hL hK hx) (mul_mem (hK hk) (one_par vc va vH hL y)))
    Em := measurableSet_symplecticBigCell
    EB := fun b hb g => ⟨fun ⟨p, e⟩ => ⟨(⟨b, hb.1⟩⁻¹ * p.1, p.2), by simp [mul_assoc, show p.1.1 * p.2.1 = _ from e]⟩,
      fun ⟨p, e⟩ => ⟨(⟨b, hb.1⟩ * p.1, p.2), by simp [mul_assoc, show p.1.1 * p.2.1 = _ from e]⟩⟩
    Ev := fun y g => ⟨fun ⟨p, e⟩ => ⟨(p.1, p.2 * ⟨_, vN y⟩⁻¹), by simp [← mul_assoc, show p.1.1 * p.2.1 = _ from e]⟩,
      fun ⟨p, e⟩ => ⟨(p.1, p.2 * ⟨_, vN y⟩), by simp [← mul_assoc, show p.1.1 * p.2.1 = _ from e]⟩⟩ }
end LocalHarmonicAnalysis.HarishChandraXi₂
end
end
section
open MeasureTheory Filter Topology
open Matrix hiding gram
open scoped ENNReal Pointwise NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals G1
variable {n : ℕ}
def lm (n m : ℕ) : Fin n → ℤ := fun i => n - max (i : ℕ) m
theorem dom_lm {m : ℕ} (h : m < n) : Dom (lm n m) :=
  ⟨fun a b e => by have : (a : ℕ) ≤ b := e; simp only [lm]; omega, fun i => by simp only [lm]; omega⟩
def CentralizerChainProperty (l : Fin n → ℤ) : Prop := GK (MonoidHom.id _) (Kre n ⊓ CocharacterCentralizer l) ∧ mK (Kre n ⊓ CocharacterCentralizer l) {k | k.1 ∈ SymplecticBigCell n} ≠ 0
theorem st0 : CentralizerChainProperty (lm n 0) := by
  have e : lm n 0 = lB n := funext fun i => by simp [lm, lB]
  have : CompactSpace (Kre n ⊓ CocharacterCentralizer (lB n) : Subgroup _) :=
    isCompact_iff_compactSpace.1 (Kre_compact.inter_right (isClosed_Zw _))
  rw [e]
  refine ⟨bd_F0.mono one_ne_zero fun g => ?_, ?_⟩
  · have : ∀ k : (Kre n ⊓ CocharacterCentralizer (lB n) : Subgroup _), F0 (k.1 * g) = F0 g := fun k => by
      rw [F0, halfModulus_diagonal_mul (isDiag_of_mem_centralizer_lB k.2.2), ← one_mul k.1, halfModulus_mul_maximalCompact _ k.2.1, halfModulus_one, one_mul, F0]
    simp [this]
  · rw [Set.eq_univ_of_forall (s := {k : (Kre n ⊓ CocharacterCentralizer (lB n) : Subgroup _) | k.1 ∈ SymplecticBigCell n}) fun k : (Kre n ⊓ CocharacterCentralizer (lB n) : Subgroup _) =>
      (⟨(⟨k, k.2.2.1⟩, 1), mul_one _⟩ : k.1 ∈ SymplecticBigCell n)]; simp
theorem exists_eq_mS_of_mem_centralizer {m : ℕ} (h : m < n) {g : Sp n ℝ} (hg : g ∈ CocharacterCentralizer (lm n m)) : ∃ a, g = mS a := by
  have z := mem_cocharacterCentralizer_iff.1 hg
  obtain ⟨a, b, rfl⟩ := exists_eq_siegelLevi_mul_siegelUnipotent (g := g) (by
    ext i j; exact z (.inr i) (.inl j) (by simp only [wtL, lm, Sum.elim_inl, Sum.elim_inr]; omega))
  have : a.val * b.1 = 0 := by
    ext i j
    have := z (.inl i) (.inr j) (by simp only [wtL, lm, Sum.elim_inl, Sum.elim_inr]; omega)
    rwa [siegelLevi_mul_siegelUnipotent_val] at this
  obtain rfl : b = 0 := Subtype.ext ((Units.mul_right_eq_zero a).1 this)
  exact ⟨a, by simp⟩
theorem mS_mem_Pw {l : Fin n → ℤ} (d : Dom l) {a : GL (Fin n) ℝ} (h : ∀ i j, l i < l j → a.val i j = 0) : mS a ∈ Pw l := by
  have bt : BlockTriangular a.val fun i => -l i := fun i j e => h i j (by simpa using e)
  have := a.invertible
  have bi := blockTriangular_inv_of_blockTriangular bt
  rintro (i | i) (j | j) e <;> simp only [wtL, Sum.elim_inl, Sum.elim_inr] at e
  · exact h i j e
  · rfl
  · rfl
  · simpa [siegelLevi_val] using bi (i := j) (j := i) (by simpa using e)
theorem mS_mem_Zw {l : Fin n → ℤ} {a : GL (Fin n) ℝ} (h : ∀ i j, l i ≠ l j → a.val i j = 0) : mS a ∈ CocharacterCentralizer l := by
  have := a.invertible
  have b1 := blockTriangular_inv_of_blockTriangular (M := a.val) (b := l) fun i j e => h i j e.ne'
  have b2 := blockTriangular_inv_of_blockTriangular (M := a.val) (b := fun i => -l i) fun i j e => h i j (by
    intro k; simp [k] at e)
  rw [mem_cocharacterCentralizer_iff]
  rintro (i | i) (j | j) e <;> simp only [wtL, Sum.elim_inl, Sum.elim_inr] at e
  · exact h i j e
  · rfl
  · rfl
  · rcases lt_or_gt_of_ne e with e | e
    · simpa [siegelLevi_val] using b2 (i := j) (j := i) e
    · simpa [siegelLevi_val] using b1 (i := j) (j := i) (by simpa using e)
section
variable {m : ℕ} (h : m + 1 < n)
def pp : Fin n := ⟨m + 1, h⟩
def ex (y : Fin (m + 1) → ℝ) : Fin n → ℝ := fun j => if e : (j : ℕ) < m + 1 then y ⟨j, e⟩ else 0
theorem ex_add (x y : Fin (m + 1) → ℝ) : ex (n := n) (x + y) = ex x + ex y := funext fun j => by
  simp only [ex, Pi.add_apply]; split_ifs <;> simp
theorem ex_smul (c : ℝ) (y : Fin (m + 1) → ℝ) : ex (n := n) (c • y) = c • ex y := funext fun j => by
  simp only [ex, Pi.smul_apply]; split_ifs <;> simp
def RR (y : Fin (m + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ := vecMulVec (Pi.single (pp h) 1) (ex y)
theorem RR_mul_RR (x y) : RR h x * RR h y = 0 := by
  rw [RR, RR, vecMulVec_mul_vecMulVec]; simp [ex, pp]
def uu (y : Fin (m + 1) → ℝ) : GL (Fin n) ℝ := ⟨1 + RR h y, 1 - RR h y, by simp [add_mul, mul_sub, RR_mul_RR],
  by simp [sub_mul, mul_add, RR_mul_RR]⟩
def vv (y : Fin (m + 1) → ℝ) : Sp n ℝ := mS (uu h y)
theorem RR_apply₂ (y i j) : RR h y i j = if i = pp h then ex y j else 0 := by
  simp [RR, vecMulVec_apply, Pi.single_apply]
theorem unipotentParam_add₃ (x y) : vv h (x + y) = vv h x * vv h y := by
  rw [vv, vv, vv, ← siegelLevi_mul]; congr 1
  exact Units.ext (by simp [uu, add_mul, mul_add, RR_mul_RR]; simp [RR, ex_add, vecMulVec_add]; abel)
theorem continuous_unipotentParam : Continuous (vv h) := by
  have : Continuous (RR h) := continuous_matrix fun i j => by simp only [RR_apply₂, ex]; split_ifs <;> fun_prop
  exact continuous_siegelLevi₂.comp (Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩)
def up' (j : Fin (m + 1)) : Fin n := ⟨j, by omega⟩
theorem vv_entry (y j) : (vv h y).val (.inl (pp h)) (.inl (up' h j)) = y j := by
  have : pp h ≠ up' h j := fun e => by have := congrArg Fin.val e; simp [pp, up'] at this; omega
  simp only [vv, siegelLevi_val, uu, fromBlocks_apply₁₁, Matrix.add_apply, RR_apply₂]
  rw [one_apply_ne this, if_pos trivial, zero_add]; exact dif_pos j.2
def ρρ (k : (Kre n ⊓ CocharacterCentralizer (lm n m) : Subgroup _)) : (Fin (m + 1) → ℝ) →ₗ[ℝ] Fin (m + 1) → ℝ where
  toFun y j := k.1.val (.inl (pp h)) (.inl (pp h)) * (ex y ᵥ* (k.1⁻¹).val.toBlocks₁₁) (up' h j)
  map_add' x y := by funext j; simp [ex_add, add_vecMul, mul_add]
  map_smul' c y := by funext j; simp [ex_smul, smul_vecMul, mul_left_comm]
theorem vd : VectorSubgroupData (MonoidHom.id _) (Kre n ⊓ CocharacterCentralizer (lm n m)) (vv h) (ρρ h) (Pi.single (Fin.last m) 1) where
  ic := continuous_id
  cpt := Kre_compact.inter_right (isClosed_Zw _)
  emb := Function.LeftInverse.isClosedEmbedding (f := fun g j => g.val (.inl (pp h)) (.inl (up' h j)))
    (fun y => funext (vv_entry h y)) (continuous_pi fun j => continuous_symplectic_entry _ _) (continuous_unipotentParam h)
  add := unipotentParam_add₃ h
  conj := by
    rintro ⟨k, hk⟩ y
    obtain ⟨a, rfl⟩ := exists_eq_mS_of_mem_centralizer (by omega) hk.2
    have z := fun i j => mem_cocharacterCentralizer_iff.1 hk.2 (.inl i) (.inl j)
    have z' := fun i j => mem_cocharacterCentralizer_iff.1 (inv_mem hk.2) (.inl i) (.inl j)
    simp only [← siegelLevi_inv, siegelLevi_val, fromBlocks_apply₁₁, wtL, Sum.elim_inl, lm] at z z'
    simp only [vv, ← siegelLevi_inv, ← siegelLevi_mul]; congr 1
    refine Units.ext ?_
    simp only [Units.val_mul, uu, mul_add, add_mul, mul_one, Units.mul_inv, RR, mul_vecMulVec, vecMulVec_mul]
    congr 1; ext i j
    simp only [vecMulVec_apply, mulVec_single_one, col_apply, ρρ, LinearMap.coe_mk, AddHom.coe_mk, ← siegelLevi_inv, siegelLevi_val,
      toBlocks_fromBlocks₁₁, fromBlocks_apply₁₁, Pi.single_apply, ex]
    by_cases e : i = pp h
    · subst e
      simp only [if_true]
      split_ifs with e1
      · simp [up']
      · rw [vecMul, dotProduct, Finset.sum_eq_zero fun c _ => ?_]; · simp
        unfold ex; split_ifs
        · rw [z' c j (by omega), mul_zero]
        · simp
    · rw [z i _ (by have := Fin.val_ne_of_ne e; simp only [pp] at this ⊢; omega)]; simp [e]
  span := by
    refine eq_top_iff.2 ((Pi.basisFun ℝ (Fin (m + 1))).span_eq ▸ Submodule.span_mono ?_)
    rintro _ ⟨j, rfl⟩
    let σ := Equiv.swap (up' h j) (up' h (Fin.last m))
    have s1 : ∀ i, lm n m (σ i) = lm n m i := fun i => by
      simp only [σ, Equiv.swap_apply_def]; split_ifs with a b
      · have := j.2; simp [a, lm, up']; omega
      · have := j.2; simp [b, lm, up']; omega
      · rfl
    have s2 : σ (pp h) = pp h := Equiv.swap_apply_of_ne_of_ne (by have := j.2; simp [pp, up', Fin.ext_iff]; omega)
      (by simp [pp, up', Fin.ext_iff])
    have v1 : (permGL ℝ σ).val = (1 : Matrix _ _ ℝ).submatrix id σ := rfl
    have v2 : ((permGL ℝ σ)⁻¹).val = (1 : Matrix _ _ ℝ).submatrix σ id := rfl
    have t : (permGL ℝ σ).valᵀ = ((permGL ℝ σ)⁻¹).val := by rw [v1, v2, transpose_submatrix, transpose_one]
    refine ⟨⟨mS (permGL ℝ σ), mem_Kre.2 ?_, mS_mem_Zw fun a b e => one_apply_ne fun k => e (by rw [← s1 b]; exact congrArg _ k)⟩, ?_⟩
    · simp only [siegelLevi_val, fromBlocks_transpose, fromBlocks_multiply, transpose_transpose, t]
      rw [← t, transpose_transpose, t]; simp
    · funext i
      have : ex (n := n) (Pi.single (Fin.last m) (1 : ℝ)) = Pi.single (up' h (Fin.last m)) 1 := funext fun a => by
        simp only [ex, Pi.single_apply, Fin.ext_iff, up', Fin.val_last]; split_ifs <;> first | rfl | omega
      simp only [ρρ, LinearMap.coe_mk, AddHom.coe_mk, ← siegelLevi_inv, siegelLevi_val, toBlocks_fromBlocks₁₁, fromBlocks_apply₁₁, this,
        v1, v2, single_one_vecMul, submatrix_apply, s2, row_apply]
      rw [show σ (up' h (Fin.last m)) = up' h j from Equiv.swap_apply_right _ _]
      show (1 : Matrix _ _ ℝ) (pp h) (σ (pp h)) * (1 : Matrix _ _ ℝ) (up' h j) (up' h i) = _
      rw [s2]; simp [one_apply, Pi.single_apply, up', Fin.ext_iff, eq_comm]
  r1 := fun T hT => by
    have xv : ∀ (t : ℝ) j, ex (n := n) (t • Pi.single (Fin.last m) (1 : ℝ)) j = if (j : ℕ) = m then t else 0 := fun t j => by
      simp only [ex, Pi.smul_apply, Pi.single_apply, Fin.ext_iff, Fin.val_last]; split_ifs <;> first | simp | omega
    have lo : ∀ (t : ℝ) i j, (vv h (t • Pi.single (Fin.last m) 1)).val (.inr i) (.inr j) =
        (1 : Matrix _ _ ℝ) i j - if j = pp h then if (i : ℕ) = m then t else 0 else 0 := fun t i j => by
      simp only [vv, siegelLevi_val, fromBlocks_apply₂₂, transpose_apply, uu, Units.inv_mk, Matrix.sub_apply, RR_apply₂, xv, one_apply,
        eq_comm]
    refine bd_lintegral_Icc_rank_one (Y := fromBlocks (RR h (Pi.single (Fin.last m) 1)) 0 0 (-(RR h (Pi.single (Fin.last m) 1))ᵀ))
      (fun t => ?_) (up' h (Fin.last m)) (fun j hj t g => ?_) (fun i hi c => ?_) hT
    · have : RR h (t • Pi.single (Fin.last m) 1) = t • RR h (Pi.single (Fin.last m) 1) := by
        simp [RR, ex_smul, vecMulVec_smul]
      simp [vv, siegelLevi_val, uu, this, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add, sub_eq_add_neg]
    · have hj : (j : ℕ) ≠ m := fun e => hj (Fin.ext e)
      rw [MonoidHom.id_apply, gram_left j fun i hi c hc => ?_, det_of_isUpperTriangular fun a b (e : b < a) => ?_,
        Finset.prod_eq_one fun a _ => ?_]
      · simp
      · simp only [submatrix_apply, lo, one_apply_eq]; split_ifs with a b
        · rw [a] at b; simp [pp] at b
        all_goals simp
      · have e' : (b.1 : ℕ) < a.1 := e
        simp only [submatrix_apply, lo, one_apply_ne (ne_of_gt (show b.1 < a.1 from e))]; split_ifs with a b
        · rw [a] at e'; simp [pp] at e'; omega
        all_goals simp
      · rcases c with c | c
        · rfl
        have : ¬ c ≤ j := fun e => hc c e rfl
        rw [lo, one_apply_ne (by rintro rfl; exact this hi)]; split_ifs with a b
        · rw [a] at this; simp only [pp, Fin.le_def] at this hi; omega
        all_goals simp
    · have : (i : ℕ) < m := hi
      have e := xv 1 i
      rw [one_smul] at e
      rcases c with c | c
      · rfl
      · simp [RR_apply₂, e, this.ne]
include h in
theorem st_succ (s : CentralizerChainProperty (lm n m)) : CentralizerChainProperty (lm n (m + 1)) := by
  have vZ : ∀ y, vv h y ∈ CocharacterCentralizer (lm n (m + 1)) := fun y => mS_mem_Zw fun i j e => by
    have ne : i ≠ j := by rintro rfl; exact e rfl
    simp only [uu, Matrix.add_apply, one_apply_ne ne, RR_apply₂, ex]; split_ifs with a b
    · subst a; simp only [lm, pp] at e; omega
    all_goals simp
  have S := mkHD (dom_lm h) (dom_lm (by omega : m < n)) (fun g hg => mem_cocharacterCentralizer_iff.2 fun a b e => mem_cocharacterCentralizer_iff.1 hg a b (by
      rcases a with a | a <;> rcases b with b | b <;> simp only [wtL, lm, Sum.elim_inl, Sum.elim_inr] at e ⊢ <;> omega))
    (continuous_unipotentParam h) (unipotentParam_add₃ h) vZ (fun y => mem_unipotentRadicalSp.2 (by
      rintro (i | i) (j | j) e <;> simp only [wtB, Pi.neg_apply, Sum.elim_inl, Sum.elim_inr] at e <;>
        simp only [vv, siegelLevi_val, uu, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Units.inv_mk, transpose_apply, Matrix.add_apply, Matrix.sub_apply, RR_apply₂, ex, one_apply, pp, Fin.ext_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, Matrix.zero_apply] <;>
        split_ifs <;> first | omega | simp))
    (fun y hy => funext fun j => (vv_entry h y j).symm.trans (hy _ _ (by
      have := j.2; simp only [wtL, lm, Sum.elim_inl, pp, up']; omega)))
    (O := {g | g.val (.inl (pp h)) (.inl (pp h)) ≠ 0}) (isOpen_ne_fun (continuous_symplectic_entry _ _) continuous_const)
    (fun g hg => ?_) fun L hL g hg => ?_
  · exact ⟨S.step (vd h) s.1, S.pos (vd h) s.2⟩
  · obtain ⟨a, rfl⟩ := exists_eq_mS_of_mem_centralizer h hg
    have z := fun i j => mem_cocharacterCentralizer_iff.1 hg (.inl i) (.inl j)
    simp only [siegelLevi_val, fromBlocks_apply₁₁, wtL, Sum.elim_inl, lm] at z
    refine ⟨fun o => ?_, fun ⟨p, hp, y, e⟩ o => ?_⟩
    · have o : a.val (pp h) (pp h) ≠ 0 := o
      let y : Fin (m + 1) → ℝ := fun j => a.val (pp h) (up' h j) / a.val (pp h) (pp h)
      refine ⟨mS (a * uu h (-y)), mS_mem_Pw (dom_lm (by omega)) fun i j e => ?_, y, by
        rw [siegelLevi_mul, mul_assoc, ← vv, ← unipotentParam_add₃]; simp [vv, uu, RR, show ex (n := n) (0 : Fin (m + 1) → ℝ) = 0 from
          funext fun j => by simp [ex], show (⟨1, 1, by simp, by simp⟩ : GL (Fin n) ℝ) = 1 from rfl]⟩
      simp only [lm] at e
      simp only [Units.val_mul, uu, mul_add, mul_one, RR, mul_vecMulVec, Matrix.add_apply, vecMulVec_apply,
        mulVec_single_one, col_apply, ex]
      by_cases k : i = pp h
      · subst k
        rw [dif_pos (by simp only [pp] at e; omega)]; simp only [y, Pi.neg_apply, up']; field_simp; simp
      · have := Fin.val_ne_of_ne k
        simp only [pp] at this
        rw [z i j (by omega), z i _ (by simp only [pp]; omega)]; simp
    · obtain ⟨b, rfl⟩ : ∃ b, p = mS b := ⟨a * (uu h y)⁻¹, by rw [siegelLevi_mul, siegelLevi_inv, e, vv]; simp⟩
      have zb := fun j => hp (.inl (pp h)) (.inl j)
      simp only [siegelLevi_val, fromBlocks_apply₁₁, wtL, Sum.elim_inl, lm, pp] at zb
      obtain rfl : b = a * uu h (-y) := siegelLevi_injective (by rw [siegelLevi_mul, e, mul_assoc, ← vv, ← unipotentParam_add₃]; simp [(vd h).v0])
      have o : a.val (pp h) (pp h) = 0 := o
      refine a.det_ne_zero (det_eq_zero_of_row_eq_zero (pp h) fun j => ?_)
      rcases lt_trichotomy (j : ℕ) (m + 1) with k | k | k
      · have := zb j (by omega)
        simpa [uu, mul_add, RR, mul_vecMulVec, vecMulVec_apply, ← pp.eq_1 h, o] using this
      · rwa [show j = pp h from Fin.ext k]
      · exact z _ _ (by simp only [pp]; omega)
  · obtain ⟨a, rfl⟩ := exists_eq_mS_of_mem_centralizer h hg
    have z := fun i j => mem_cocharacterCentralizer_iff.1 hg (.inl i) (.inl j)
    simp only [siegelLevi_val, fromBlocks_apply₁₁, wtL, Sum.elim_inl, lm] at z
    obtain ⟨j, hj⟩ : ∃ j, a.val (pp h) j ≠ 0 := by
      by_contra! k; exact a.det_ne_zero (det_eq_zero_of_row_eq_zero _ k)
    have jm : (j : ℕ) ≤ m + 1 := not_lt.1 fun k => hj (z _ _ (by simp only [pp]; omega))
    by_cases o : a.val (pp h) (pp h) = 0
    swap; · exact hL _ hg o
    have ne : j ≠ pp h := by rintro rfl; exact hj o
    let u : GL (Fin n) ℝ := ⟨transvection j (pp h) 1, transvection j (pp h) (-1),
      by simp [transvection_mul_transvection_same _ _ ne], by simp [transvection_mul_transvection_same _ _ ne]⟩
    have uZ : mS u ∈ CocharacterCentralizer (lm n (m + 1)) := mS_mem_Zw fun a b e => by
      have n1 : a ≠ b := by rintro rfl; exact e rfl
      have : ¬ (j = a ∧ pp h = b) := by rintro ⟨rfl, rfl⟩; simp only [lm, pp] at e; omega
      simp [u, transvection, one_apply_ne n1, single_apply, this]
    refine (L.mul_mem_cancel_right (hL _ uZ ?_)).1 (hL _ (mul_mem hg uZ) ?_)
    · simp [siegelLevi_val, u, transvection, single_apply, ne]
    · simpa [← siegelLevi_mul, siegelLevi_val, u, o] using hj
end
theorem st_all (m : ℕ) (h : m < n) : CentralizerChainProperty (lm n m) := by
  induction m with
  | zero => exact st0
  | succ m ih => exact st_succ h (ih (by omega))
end LocalHarmonicAnalysis.HarishChandraXi₂
end
end
section
open MeasureTheory Filter Topology
open Matrix hiding gram
open scoped ENNReal Pointwise NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals G1
variable {m : ℕ}
abbrev SymmetricMatrixDim (n : ℕ) := Fintype.card (S2 n)
def sl (n : ℕ) : (Fin (SymmetricMatrixDim n) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun y := (sy (y ∘ Fintype.equivFin (S2 n))).1
  map_add' x y := by ext i j; simp only [sy, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c y := by ext i j; simp only [sy, of_apply, Matrix.smul_apply]; split_ifs <;> rfl
def cl (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (SymmetricMatrixDim n) → ℝ) where
  toFun b i := b ((Fintype.equivFin (S2 n)).symm i).1.1 ((Fintype.equivFin (S2 n)).symm i).1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem cl_ap {n : ℕ} (b) (p : S2 n) : cl n b (Fintype.equivFin (S2 n) p) = b p.1.1 p.1.2 := by
  show b _ _ = _
  rw [Equiv.symm_apply_apply]
theorem cl_sl {n : ℕ} (y) : cl n (sl n y) = y := funext fun i =>
  (congrFun (coords_symmetricMatrix_of_coords (y ∘ Fintype.equivFin (S2 n))) _).trans (by simp)
theorem sl_cl {n : ℕ} (b : Sym n ℝ) : sl n (cl n b.1) = b.1 := by
  conv_rhs => rw [← sy_cs_eq_self b]
  exact congrArg (fun z => (sy z).1) (funext fun p => by
    show b.1 _ _ = _
    rw [Equiv.symm_apply_apply]; rfl)
def sS {n : ℕ} (y : Fin (SymmetricMatrixDim n) → ℝ) : Sym n ℝ := sy (y ∘ Fintype.equivFin (S2 n))
def vS {n : ℕ} (y : Fin (SymmetricMatrixDim n) → ℝ) : Sp n ℝ := wSp n ℝ * nS (sS y) * (wSp n ℝ)⁻¹
theorem vS_val_eq_fromBlocks {n : ℕ} (y : Fin (SymmetricMatrixDim n) → ℝ) : (vS y).val = fromBlocks 1 0 (-sl n y) 1 := by
  rw [vS, Submonoid.coe_mul, Submonoid.coe_mul, wSp_inv_val, wSp_val, siegelUnipotent_val]
  simp [fromBlocks_multiply]; rfl
theorem vS_add_eq_mul {n : ℕ} (x y : Fin (SymmetricMatrixDim n) → ℝ) : vS (x + y) = vS x * vS y := Subtype.ext (by
  simp [vS_val_eq_fromBlocks, fromBlocks_multiply, add_comm])
theorem continuous_vS {n : ℕ} : Continuous (vS : (Fin (SymmetricMatrixDim n) → ℝ) → _) := by
  have := (sl n).continuous_of_finiteDimensional
  refine Continuous.subtype_mk (continuous_subtype_val.comp (?_ : Continuous vS)) _ |>.congr fun _ => rfl
  exact (continuous_const.mul (continuous_siegelUnipotent.comp (continuous_symmetricMatrix_of_coords.comp (by fun_prop)))).mul continuous_const
def ρS {n : ℕ} {K : Subgroup (Sp n ℝ)} (k : K) : (Fin (SymmetricMatrixDim n) → ℝ) →ₗ[ℝ] Fin (SymmetricMatrixDim n) → ℝ where
  toFun y := cl n (k.1.val.toBlocks₂₂ * sl n y * k.1.val.toBlocks₂₂ᵀ)
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c y := by simp
theorem lm_last (i : Fin (m + 1)) : lm (m + 1) m i = 1 := by have := i.2; simp only [lm]; omega
theorem orth_K {n : ℕ} {a : GL (Fin n) ℝ} (t : a.valᵀ = (a⁻¹).val) : mS a ∈ Kre n := mem_Kre.2 (by
  simp only [siegelLevi_val, fromBlocks_transpose, fromBlocks_multiply, transpose_transpose, t]
  rw [← t, transpose_transpose, t]; simp)
theorem vdS : VectorSubgroupData (MonoidHom.id _) (Kre (m + 1) ⊓ CocharacterCentralizer (lm (m + 1) m)) vS ρS
    (cl _ (vecMulVec (Pi.single (Fin.last m) 1) (Pi.single (Fin.last m) 1))) where
  ic := continuous_id
  cpt := Kre_compact.inter_right (isClosed_Zw _)
  emb := Function.LeftInverse.isClosedEmbedding (f := fun g => cl _ (-g.val.toBlocks₂₁))
    (fun y => by simp [vS_val_eq_fromBlocks, cl_sl]) ((cl _).continuous_of_finiteDimensional.comp
      (continuous_matrix fun _ _ => continuous_symplectic_entry _ _ : Continuous fun g : Sp (m + 1) ℝ => g.val.toBlocks₂₁).neg) continuous_vS
  add := vS_add_eq_mul
  conj := by
    rintro ⟨k, hk⟩ y
    obtain ⟨a, rfl⟩ := exists_eq_mS_of_mem_centralizer (by omega) hk.2
    have := sl_cl (symCongruence ((a⁻¹).valᵀ) (sS y))
    refine Subtype.ext ?_
    simp only [Submonoid.coe_mul, ← siegelLevi_inv, vS_val_eq_fromBlocks, siegelLevi_val, ρS, LinearMap.coe_mk, AddHom.coe_mk, toBlocks_fromBlocks₂₂]
    rw [show (a⁻¹).valᵀ * sl _ y * (a⁻¹).valᵀᵀ = (symCongruence ((a⁻¹).valᵀ) (sS y)).1 from rfl, this]
    simp [fromBlocks_multiply, symCongruence, ← transpose_mul]; rfl
  span := by
    set S : Submodule ℝ (Fin (SymmetricMatrixDim (m + 1)) → ℝ) := Submodule.span ℝ _
    have s0 : ∀ y : Fin (m + 1) → ℝ, sl _ (cl _ (vecMulVec y y)) = vecMulVec y y := fun y =>
      sl_cl ⟨vecMulVec y y, by simp [IsSymm, transpose_vecMulVec]⟩
    have s1 : ∀ y : Fin (m + 1) → ℝ, y ⬝ᵥ y = 1 → cl _ (vecMulVec y y) ∈ S := fun y hy => by
      obtain ⟨d, d1, d2, d3⟩ : ∃ d : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, dᵀ = d ∧ d * d = 1 ∧
          d *ᵥ Pi.single (Fin.last m) 1 = y := by
        by_cases e : Pi.single (Fin.last m) 1 = y
        · exact ⟨1, by simp, by simp, by rw [one_mulVec, e]⟩
        set u := Pi.single (Fin.last m) 1 - y with hu
        have u0 : u ⬝ᵥ u ≠ 0 := fun z => e (sub_eq_zero.1 (dotProduct_self_eq_zero.1 z))
        have u1 : u ⬝ᵥ u = 2 * (u ⬝ᵥ Pi.single (Fin.last m) 1) := by
          simp only [hu, sub_dotProduct, dotProduct_sub, hy, dotProduct_comm y]; simp; ring
        refine ⟨1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u, by simp [transpose_vecMulVec], ?_, ?_⟩
        · simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
            vecMulVec_smul, smul_sub, smul_smul]
          rw [show 2 / (u ⬝ᵥ u) * (2 / (u ⬝ᵥ u) * (u ⬝ᵥ u)) = 2 / (u ⬝ᵥ u) + 2 / (u ⬝ᵥ u) by field_simp; ring, add_smul]; abel
        · rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, div_mul_eq_mul_div, ← u1,
            div_self u0, one_smul, hu, sub_sub_cancel]
      let a : GL (Fin (m + 1)) ℝ := ⟨d, d, d2, d2⟩
      refine Submodule.subset_span ⟨⟨mS a, orth_K d1, mS_mem_Zw fun i j e => absurd (by simp [lm_last]) e⟩, ?_⟩
      simp only [ρS, LinearMap.coe_mk, AddHom.coe_mk, s0, siegelLevi_val, toBlocks_fromBlocks₂₂, a, Units.inv_mk, d1,
        mul_vecMulVec, vecMulVec_mul, d3]
      rw [← d1, vecMul_transpose, d3]
    have s2 : ∀ y : Fin (m + 1) → ℝ, cl _ (vecMulVec y y) ∈ S := fun y => by
      by_cases e : y ⬝ᵥ y = 0
      · simp [dotProduct_self_eq_zero.1 e]
      have p : 0 < y ⬝ᵥ y := lt_of_le_of_ne (dotProduct_self_star_nonneg y) (Ne.symm e)
      have q := Real.mul_self_sqrt p.le
      have r := (Real.sqrt_pos.2 p).ne'
      have := S.smul_mem (y ⬝ᵥ y) (s1 ((Real.sqrt (y ⬝ᵥ y))⁻¹ • y) (by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp; linarith))
      rwa [smul_vecMulVec, vecMulVec_smul, map_smul, map_smul, smul_smul, smul_smul,
        show y ⬝ᵥ y * (Real.sqrt (y ⬝ᵥ y))⁻¹ * (Real.sqrt (y ⬝ᵥ y))⁻¹ = 1 by field_simp; linarith, one_smul] at this
    refine eq_top_iff.2 ((Pi.basisFun ℝ (Fin (SymmetricMatrixDim (m + 1)))).span_eq ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := (Fintype.equivFin (S2 (m + 1))).surjective i
    rcases (show a ≤ b from h).eq_or_lt with rfl | l
    · refine (congrArg (· ∈ S) ?_).mp (s2 (Pi.single a 1))
      funext j
      obtain ⟨⟨⟨c, d⟩, h'⟩, rfl⟩ := (Fintype.equivFin (S2 (m + 1))).surjective j
      simp only [cl_ap, vecMulVec_apply, Pi.single_apply, Pi.basisFun_apply, EmbeddingLike.apply_eq_iff_eq,
        Subtype.mk.injEq, Prod.mk.injEq, ite_and]
      split_ifs <;> simp
    · refine (congrArg (· ∈ S) ?_).mp
        (S.sub_mem (S.sub_mem (s2 (Pi.single a 1 + Pi.single b 1)) (s2 (Pi.single a 1))) (s2 (Pi.single b 1)))
      funext j
      obtain ⟨⟨⟨c, d⟩, h'⟩, rfl⟩ := (Fintype.equivFin (S2 (m + 1))).surjective j
      have : c ≤ d := h'
      simp only [Pi.sub_apply, Pi.add_apply, cl_ap, vecMulVec_apply, Pi.single_apply, Pi.basisFun_apply,
        EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq, Prod.mk.injEq, ite_and]
      split_ifs <;> first | omega | simp
  r1 := fun T hT => by
    set Y := vecMulVec (Pi.single (Fin.last m) (1 : ℝ)) (Pi.single (Fin.last m) 1)
    have s0 : sl _ (cl _ Y) = Y := sl_cl ⟨Y, by simp [Y, IsSymm, transpose_vecMulVec]⟩
    have y0 : ∀ i, i ≠ Fin.last m → ∀ c, Y i c = 0 := fun i hi c => by simp [Y, vecMulVec_apply, hi]
    refine bd_lintegral_Icc_rank_one (Y := fromBlocks 0 0 (-Y) 0) (fun t => ?_) (Fin.last m) (fun j hj t g => ?_) (fun i hi c => ?_) hT
    · simp [vS_val_eq_fromBlocks, s0, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    · rw [MonoidHom.id_apply, gram_left j fun i hi c hc => ?_, vS_val_eq_fromBlocks,
        show (fromBlocks 1 0 _ 1 : Mat (m + 1) ℝ).submatrix (fun i : {i // i ≤ j} => .inr i.1) (fun i : {i // i ≤ j} => .inr i.1)
          = 1 from submatrix_one _ Subtype.val_injective]
      · simp
      · rcases c with c | c
        · simp [vS_val_eq_fromBlocks, s0, y0 i (ne_of_lt (hi.trans_lt (Fin.lt_last_iff_ne_last.2 hj)))]
        · simp [vS_val_eq_fromBlocks, one_apply_ne fun e : i = c => hc i hi (e ▸ rfl)]
    · rcases c with c | c
      · simp [y0 i hi.ne]
      · rfl
theorem Z0 {n : ℕ} : CocharacterCentralizer (0 : Fin n → ℤ) = ⊤ := eq_top_iff.2 fun g _ => mem_cocharacterCentralizer_iff.2 fun a b e =>
  absurd (by cases a <;> cases b <;> simp [wtL]) e
theorem stG : CentralizerChainProperty (0 : Fin (m + 1) → ℤ) := by
  have s := st_all (n := m + 1) m (by omega)
  have P : ∀ p : Sp (m + 1) ℝ, p ∈ Pw (lm (m + 1) m) ↔ p.val.toBlocks₂₁ = 0 := fun p =>
    ⟨fun h => by ext i j; exact h (.inr i) (.inl j) (by simp [wtL, lm_last]), fun h => by
      rintro (i | i) (j | j) e <;> simp [wtL, lm_last] at e
      exact congrFun₂ h i j⟩
  have S := mkHD (l := 0) ⟨fun _ _ _ => le_rfl, fun _ => le_rfl⟩ (dom_lm (by omega : m < m + 1)) (Z0 ▸ le_top)
    continuous_vS vS_add_eq_mul (fun _ => Z0 ▸ trivial) (fun y => mem_unipotentRadicalSp.2 (by
      rintro (i | i) (j | j) e <;> simp only [wtB, Pi.neg_apply, Sum.elim_inl, Sum.elim_inr] at e <;>
        first | omega | simp [vS_val_eq_fromBlocks, one_apply]))
    (fun y hy => by
      have := congrArg (cl _) ((P _).1 hy)
      simpa [vS_val_eq_fromBlocks, cl_sl] using this)
    (O := {g | g.val.toBlocks₂₂.det ≠ 0}) (isOpen_ne_fun (Continuous.matrix_det
      (continuous_matrix fun _ _ => continuous_symplectic_entry _ _)) continuous_const) (fun g _ => ?_) fun L hL g _ => ?_
  · exact ⟨S.step vdS s.1, S.pos vdS s.2⟩
  · refine ⟨fun o => ?_, ?_⟩
    · have o : IsUnit (g * wSp _ ℝ).val.toBlocks₂₁ := by
        have : (g * wSp _ ℝ).val.toBlocks₂₁ = -g.val.toBlocks₂₂ := by
          rw [Submonoid.coe_mul, wSp_val, ← fromBlocks_toBlocks g.val, fromBlocks_multiply]; simp
        rw [this]; exact ((isUnit_iff_isUnit_det _).2 (Ne.isUnit o)).neg
      obtain ⟨a, b, β, e⟩ := exists_bigcell o
      refine ⟨mS a * nS b, (P _).2 (by rw [siegelLevi_mul_siegelUnipotent_val]; simp), cl _ β.1, ?_⟩
      rw [vS, show sS (cl _ β.1) = β from Subtype.ext (sl_cl β), ← mul_assoc, ← mul_assoc, ← e]; simp
    · rintro ⟨p, hp, y, rfl⟩
      obtain ⟨a, b, rfl⟩ := exists_eq_siegelLevi_mul_siegelUnipotent ((P p).1 hp)
      simp [siegelLevi_mul_siegelUnipotent_val, siegelLevi_val, siegelUnipotent_val, vS_val_eq_fromBlocks, fromBlocks_multiply, a.det_ne_zero]
  · have h := fun g => hL g (Z0 ▸ trivial)
    have h1 : ∀ b, nS b ∈ L := fun b => h _ (by simp [siegelUnipotent_val])
    refine mem_of_siegelParabolic_weyl_mem L (fun a => h _ (by simp [siegelLevi_val, a.det_ne_zero])) h1 ?_ g
    let o : Sym (m + 1) ℝ := ⟨1, isSymm_one⟩
    refine (L.mul_mem_cancel_right (h1 o)).1 (h _ ?_)
    simp [wSp_val, siegelUnipotent_val, fromBlocks_multiply, o, det_neg]
theorem xi_lint {n : ℕ} (g : Sp n ℝ) : ∫⁻ k : Kre n, F0 (k.1 * g) ∂mK (Kre n) = ENNReal.ofReal (HarishChandraXi g) :=
  (ofReal_integral_eq_lintegral_ofReal ((dhalf_cont.comp (by fun_prop)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (.of_forall fun _ => (halfModulus_pos _).le)).symm
theorem xi_up : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ g : Sp (m + 1) ℝ, HarishChandraXi g ≤ C * σR g ^ d * dhalf g := by
  have := (stG (m := m)).1
  rw [Z0, inf_top_eq] at this
  obtain ⟨C, d, c0, h⟩ := this
  refine ⟨C, d, c0, fun g => ?_⟩
  have : ∫⁻ k : Kre (m + 1), F0 (k.1 * g) ∂mK _ ≤ _ := h g
  have s := σ_pos g
  have s' := halfModulus_pos g
  rwa [xi_lint, F0,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
theorem measure_compact_symplecticBigCell_ne_zero : mK (Kre (m + 1)) {k | k.1 ∈ SymplecticBigCell (m + 1)} ≠ 0 := by
  have := (stG (m := m)).2
  rwa [Z0, inf_top_eq] at this
end LocalHarmonicAnalysis.HarishChandraXi₂
end
end
section
open MeasureTheory Filter Topology
open Matrix hiding gram
open scoped ENNReal Pointwise NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals G1
variable {n : ℕ}
theorem unipotent_mul_diagonal_eq_diagonal_mul_conj (T : Fin n → ℝ) (x : NN n) : x.1 * dgR T = dgR T * (cj (-T) x).1 := by
  simp [cj, ← IntegrableIdempotent.realDiagonal_inv, mul_assoc]
theorem ax_diag (T : Fin n → ℝ) {x} (hx : x ∈ NN n) (a) : (dgR T * x).val a a = Real.exp (wtL T a) := by
  rw [Submonoid.coe_mul, WhittakerFunctionals.realDiagonalSp_val, diagonal_mul, mem_unipotentRadicalSp.1 hx a a le_rfl]; simp
def B0 (n : ℕ) : Subgroup (Sp n ℝ) where
  carrier := {g | ∃ T, ∃ x ∈ NN n, g = dgR T * x}
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨T, x, hx, rfl⟩ ⟨T', x', hx', rfl⟩
    exact ⟨T + T', _, mul_mem (cj (-T') ⟨x, hx⟩).2 hx', by
      rw [realDiagonal_add, mul_assoc, ← mul_assoc x, unipotent_mul_diagonal_eq_diagonal_mul_conj T' ⟨x, hx⟩]; simp only [mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨T, x, hx, rfl⟩
    exact ⟨-T, _, (cj (- -T) ⟨x, hx⟩⁻¹).2, by rw [← unipotent_mul_diagonal_eq_diagonal_mul_conj, ← IntegrableIdempotent.realDiagonal_inv]; simp⟩
theorem sq_M {k : Sp n ℝ} (hk : k ∈ Kre n ⊓ CocharacterCentralizer (lB n)) (a) : k.val a a = 1 ∨ k.val a a = -1 := by
  have := congrFun₂ (mem_Kre.1 hk.1) a a
  rw [mul_apply, Finset.sum_eq_single a (fun b _ e => by rw [isDiag_of_mem_centralizer_lB hk.2 e.symm, zero_mul]) (by simp)] at this
  exact mul_self_eq_one_iff.1 (by simpa using this)
theorem mem_B0 {g : Sp n ℝ} : g ∈ B0 n ↔ g ∈ SymplecticBorel n ∧ ∀ a, 0 ≤ g.val a a := by
  refine ⟨?_, fun ⟨h, p⟩ => ?_⟩
  · rintro ⟨T, x, hx, rfl⟩
    exact ⟨mul_mem (mem_cocharacterCentralizer_of_isDiag (isDiag_splitTorusElement T) _).1 (N_Bor hx), fun a => by rw [ax_diag T hx]; positivity⟩
  obtain ⟨x, hx, T, k, hk, rfl⟩ := exists_iwasawa_of_mem_Pw dom_lB₂ h
  rw [unipotent_mul_diagonal_eq_diagonal_mul_conj T ⟨x, hx⟩] at p ⊢
  have : k = 1 := Subtype.ext (by
    ext a b
    by_cases e : a = b
    · subst e
      have := p a
      rw [Submonoid.coe_mul, mul_apply, Finset.sum_eq_single a (fun b _ e => by rw [isDiag_of_mem_centralizer_lB hk.2 e, mul_zero]) (by simp),
        ax_diag T (cj _ _).2] at this
      rcases sq_M hk a with e | e
      · simpa using e
      · rw [e] at this; linarith [Real.exp_pos (wtL T a)]
    · rw [isDiag_of_mem_centralizer_lB hk.2 e]; exact (one_apply_ne e).symm)
  exact ⟨T, _, (cj _ _).2, by rw [this, mul_one]⟩
theorem B0_closed : IsClosed (B0 n : Set (Sp n ℝ)) := by
  rw [show (B0 n : Set (Sp n ℝ)) = (SymplecticBorel n : Set (Sp n ℝ)) ∩ ⋂ a, {g | 0 ≤ g.val a a} by ext g; simp [mem_B0]]
  exact (isClosed_Pw _).inter (isClosed_iInter fun a => isClosed_le continuous_const (continuous_symplectic_entry a a))
def lg (g : Sp n ℝ) : Fin n → ℝ := fun i => Real.log (g.val (.inl i) (.inl i))
theorem lg_dgR_mul (T : Fin n → ℝ) {x} (hx : x ∈ NN n) : lg (dgR T * x) = T := funext fun i => by
  rw [lg, ax_diag T hx, Real.log_exp]; rfl
def e0 (n : ℕ) : (Fin n → ℝ) × NN n ≃ₜ B0 n where
  toFun p := ⟨dgR p.1 * p.2, p.1, p.2, p.2.2, rfl⟩
  invFun b := (lg b.1, ⟨(dgR (lg b.1))⁻¹ * b.1, by obtain ⟨_, T, x, hx, rfl⟩ := b; simpa [lg_dgR_mul T hx] using hx⟩)
  left_inv p := by ext1 <;> simp [lg_dgR_mul _ p.2.2]
  right_inv b := Subtype.ext (by simp)
  continuous_toFun := by have := continuous_dgR (n := n); fun_prop
  continuous_invFun := by
    have : Continuous fun b : B0 n => lg b.1 := continuous_pi fun i =>
      ((continuous_symplectic_entry _ _).comp continuous_subtype_val).log fun ⟨_, T, x, hx, e⟩ => by
        simp only [Function.comp, e, ax_diag T hx]; positivity
    exact this.prodMk (((continuous_dgR.comp this).inv.mul continuous_subtype_val).subtype_mk _)
instance : LocallyCompactSpace (B0 n) := locallyCompactSpace_closed_subgroup B0_closed
variable (ν : Measure (NN n)) [ν.IsHaarMeasure]
instance : ν.IsMulRightInvariant := rad_right (seq_field ℝ) _ ν inferInstance
def α0 : Measure (B0 n) := ((volume : Measure (Fin n → ℝ)).prod ν).map (e0 n)
instance : (α0 ν).IsHaarMeasure where
  lt_top_of_isCompact := fun K hK => by
    rw [α0, Measure.map_apply (e0 n).measurable hK.measurableSet]
    exact ((e0 n).isCompact_preimage.2 hK).measure_lt_top
  open_pos := ((e0 n).continuous.isOpenPosMeasure_map (e0 n).surjective).open_pos
  map_mul_left_eq_self := fun b => by
    obtain ⟨⟨T, x⟩, rfl⟩ := (e0 n).surjective b
    have c : Continuous fun S : Fin n → ℝ => cj (-S) x := by have := continuous_dgR (n := n); unfold cj; fun_prop
    have m : MeasurePreserving (fun p : (Fin n → ℝ) × NN n => (T + p.1, cj (-p.1) x * p.2)) (volume.prod ν) (volume.prod ν) :=
      (measurePreserving_add_left volume T).skew_product (g := fun S y => cj (-S) x * y)
        ((c.comp continuous_fst).mul continuous_snd).measurable (.of_forall fun y => map_mul_left_eq_self _ _)
    rw [α0, Measure.map_map (measurable_const_mul _) (e0 n).measurable]
    conv_rhs => rw [← m.map_eq, Measure.map_map (e0 n).measurable m.measurable]
    congr 1; funext p
    refine Subtype.ext ?_
    show dgR T * x.1 * (dgR p.1 * p.2.1) = dgR (T + p.1) * ((cj (-p.1) x).1 * p.2.1)
    rw [realDiagonal_add, mul_assoc, ← mul_assoc x.1, unipotent_mul_diagonal_eq_diagonal_mul_conj]; simp only [mul_assoc]
theorem lint_α {f : Sp n ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ b, f b.1 ∂α0 ν = ∫⁻ T, ∫⁻ x : NN n, f (dgR T * x.1) ∂ν := by
  have := continuous_dgR (n := n)
  rw [α0, lintegral_map (f := fun b : B0 n => f b.1) (hf.comp measurable_subtype_coe) (e0 n).measurable]
  exact lintegral_prod _ (hf.comp (Continuous.measurable (f := fun p : (Fin n → ℝ) × NN n => dgR p.1 * p.2.1)
    (by fun_prop))).aemeasurable
theorem lintegral_torusConj_unipotent {f : NN n → ℝ≥0∞} (hf : Measurable f) (T) :
    ∫⁻ x, f (cj T x) ∂ν = ENNReal.ofReal (Real.exp (-(2 * rho T))) * ∫⁻ x, f x ∂ν := by
  rw [← lintegral_map hf (continuous_torusConj T).measurable, haar_map_torusConj, lintegral_smul_measure, smul_eq_mul]
theorem rho_add (S T : Fin n → ℝ) : rho (S + T) = rho S + rho T := by
  simp [rho, AutomorphicComparison.weylVectorEval, mul_add, Finset.sum_add_distrib]
theorem rho_neg (T : Fin n → ℝ) : rho (-T) = -rho T := by simp [rho, AutomorphicComparison.weylVectorEval]
theorem F0_B0 {b} (hb : b ∈ B0 n) (g) : F0 (b * g) = F0 b * F0 g := by
  rw [F0, dhalf_mul_of_mem_Bor (mem_B0.1 hb).1, ENNReal.ofReal_mul (halfModulus_pos _).le, F0, F0]
theorem F0_ax (T : Fin n → ℝ) {x} (hx : x ∈ NN n) : F0 (dgR T * x) = ENNReal.ofReal (Real.exp (rho T)) := by
  rw [F0, halfModulus_splitTorusElement_mul, ← mul_one x, halfModulus_unipotent_mul hx, halfModulus_one, mul_one]
theorem α_right {f : Sp n ℝ → ℝ≥0∞} (hf : Measurable f) {b'} (hb : b' ∈ B0 n) :
    ∫⁻ b, f (b.1 * b') * (F0 b.1 * F0 b.1) ∂α0 ν = ∫⁻ b, f b.1 * (F0 b.1 * F0 b.1) ∂α0 ν := by
  obtain ⟨S, y, hy, rfl⟩ := hb
  have m := F0_meas (n := n)
  rw [lint_α ν (f := fun b => f (b * _) * (F0 b * F0 b)) ((hf.comp (measurable_mul_const _)).mul (m.mul m)),
    lint_α ν (f := fun b => f b * (F0 b * F0 b)) (hf.mul (m.mul m)),
    ← lintegral_add_right_eq_self (fun T => ∫⁻ x : NN n, f (dgR T * x.1) * (F0 (dgR T * x.1) * F0 (dgR T * x.1)) ∂ν) S]
  refine lintegral_congr fun T => ?_
  have mf : Measurable fun x : NN n => f (dgR (T + S) * x.1) := hf.comp (Continuous.measurable (by fun_prop))
  have e : ∀ x : NN n, dgR T * x.1 * (dgR S * y) = dgR (T + S) * (cj (-S) x * ⟨y, hy⟩).1 := fun x => by
    rw [realDiagonal_add, mul_assoc, ← mul_assoc x.1, unipotent_mul_diagonal_eq_diagonal_mul_conj]; simp only [mul_assoc, Subgroup.coe_mul]
  simp only [e, fun (T : Fin n → ℝ) (x : NN n) => F0_ax T x.2]
  rw [lintegral_mul_const _ mf, lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    lintegral_torusConj_unipotent ν (f := fun x => f (dgR (T + S) * (x * ⟨y, hy⟩).1)) (mf.comp (measurable_mul_const _)),
    lintegral_mul_right_eq_self (fun x : NN n => f (dgR (T + S) * x.1)), mul_comm (ENNReal.ofReal _), mul_assoc]
  congr 1
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, rho_add, rho_neg]; congr 2; ring
variable (μ : Measure (Sp n ℝ)) [μ.IsHaarMeasure]
theorem lintegral_iwasawa_Sp : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : Sp n ℝ → ℝ≥0∞, Measurable φ →
    ∫⁻ g, φ g ∂μ = c * ∫⁻ b, ∫⁻ k : Kre n, φ (b.1 * k.1) ∂mK _ ∂α0 ν := by
  obtain ⟨c, a, b, h⟩ := inProdHaar _ (B0 n) (Kre n) μ (α0 ν) (mK _) B0_closed Kre_compact.isClosed
    (Kre_compact.inter_left B0_closed) (by
      convert isOpen_univ
      refine Set.eq_univ_of_forall fun g => ?_
      obtain ⟨x, T, k, hk, rfl⟩ := HeightCountXiIntegral.iwasawa_decomposition_sp_real g
      exact ⟨_, ⟨T, _, (cj (-T) x).2, rfl⟩, k, hk, by rw [← unipotent_mul_diagonal_eq_diagonal_mul_conj, mul_assoc]⟩) inferInstance
    (symplecticReal_haar_isMulRightInvariant μ inferInstance) inferInstance inferInstance
  refine ⟨c, a, b, fun φ hφ => ?_⟩
  have := h φ hφ
  rw [show {g : Sp n ℝ | ∃ a ∈ B0 n, ∃ b ∈ Kre n, g = a * b} = Set.univ from Set.eq_univ_of_forall fun g => by
    obtain ⟨x, T, k, hk, rfl⟩ := HeightCountXiIntegral.iwasawa_decomposition_sp_real g
    exact ⟨_, ⟨T, _, (cj (-T) x).2, rfl⟩, k, hk, by rw [← unipotent_mul_diagonal_eq_diagonal_mul_conj, mul_assoc]⟩, Measure.restrict_univ] at this
  rw [this]; congr 1
  exact lintegral_congr fun x => lintegral_inv_eq_self (fun k : Kre n => φ (x.1 * k.1))
theorem w_N {x : Sp n ℝ} : x ∈ NN n ↔ wSp n ℝ * x * (wSp n ℝ)⁻¹ ∈ OppositeUnipotentRadical n := by
  simp only [mem_unipotentRadicalSp, Rad, w_conj, ← wtL_lB, Pi.neg_apply]
  refine ⟨fun h a b e => ?_, fun h a b e => ?_⟩
  · rw [h _ _ (by simpa [doubledWeight_swap] using e)]
    rcases a with a | a <;> rcases b with b | b <;> simp [sg, one_apply]
  · have := h a.swap b.swap (by simpa [doubledWeight_swap] using e)
    rcases a with a | a <;> rcases b with b | b <;> simpa [sg, one_apply] using this
theorem cell_le (h : mK (Kre n) {k | k.1 ∈ SymplecticBigCell n} ≠ 0) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ φ : Sp n ℝ → ℝ≥0∞, Measurable φ →
    c * ∫⁻ b, ∫⁻ x : NN n, φ (b.1 * (wSp n ℝ * x.1)) ∂ν ∂α0 ν ≤ ∫⁻ g, φ g ∂μ := by
  have := symplecticReal_haar_isMulRightInvariant μ inferInstance
  have := haar_inv_of_right ν
  have : PolishSpace (Mat n ℝ) := inferInstanceAs (PolishSpace (_ → _ → ℝ))
  have : PolishSpace (Sp n ℝ) := isClosedEmbedding_symplectic_val.polishSpace
  have : PolishSpace (B0 n) := B0_closed.polishSpace
  have : PolishSpace (NN n) := (unipotentRadicalSp_closed _).polishSpace
  let j : B0 n × NN n → Sp n ℝ := fun p => p.1.1 * (wSp n ℝ * (p.2.1)⁻¹)
  have jc : Continuous j := by fun_prop
  have ji : Function.Injective j := fun p q e => by
    have e1 : (q.1⁻¹ * p.1).1 = wSp n ℝ * (q.2⁻¹ * p.2).1 * (wSp n ℝ)⁻¹ := by
      have e : p.1.1 * (wSp n ℝ * (p.2.1)⁻¹) = q.1.1 * (wSp n ℝ * (q.2.1)⁻¹) := e
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [eq_mul_inv_of_mul_eq e]; group
    have e2 : (q.1⁻¹ * p.1).1 = 1 := Subtype.ext (by
      ext a b
      rcases le_or_gt (wtB n b) (wtB n a) with k | k
      · exact mem_unipotentRadicalSp.1 (e1 ▸ w_N.1 (q.2⁻¹ * p.2).2) a b (neg_le_neg k)
      · rw [(mem_B0.1 (q.1⁻¹ * p.1).2).1 a b (wtL_lB ▸ k)]; exact (one_apply_ne (by rintro rfl; omega)).symm)
    rw [e2, eq_mul_inv_iff_mul_eq, one_mul, left_eq_mul] at e1
    exact Prod.ext (inv_mul_eq_one.1 (Subtype.ext e2)).symm (inv_mul_eq_one.1 (Subtype.ext e1)).symm
  have em := jc.measurableEmbedding ji
  have : IsFiniteMeasureOnCompacts (μ.comap j) := ⟨fun K hK => by
    rw [em.comap_apply]; exact (hK.image jc).measure_lt_top⟩
  have : (μ.comap j).IsMulLeftInvariant := ⟨fun p => Measure.ext fun s hs => by
    rw [Measure.map_apply (measurable_const_mul _) hs, em.comap_apply, em.comap_apply,
      ← measure_preimage_mul_right μ (p.2.1)⁻¹ (j '' s), ← measure_preimage_mul μ p.1.1 (_ ⁻¹' (j '' s))]
    congr 1; ext g
    refine ⟨fun ⟨q, a, b⟩ => ⟨p * q, a, by simp [j, ← b, mul_assoc]⟩, fun ⟨q, a, b⟩ => ⟨p⁻¹ * q, by simpa using a, ?_⟩⟩
    have b : q.1.1 * (wSp n ℝ * (q.2.1)⁻¹) = p.1.1 * g * (p.2.1)⁻¹ := b
    simp only [j, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [eq_mul_inv_of_mul_eq b]; group⟩
  have e := Measure.isMulLeftInvariant_eq_smul (μ.comap j) ((α0 ν).prod ν)
  refine ⟨Measure.haarScalarFactor (μ.comap j) ((α0 ν).prod ν), fun z => ?_, fun φ hφ => ?_⟩
  · rw [ENNReal.coe_eq_zero.1 z, zero_smul] at e
    have z1 : μ (Set.range j) = 0 := by rw [← Set.image_univ, ← em.comap_apply, e]; rfl
    have fin : Finite (Kre n ⊓ CocharacterCentralizer (lB n) : Subgroup _) := Finite.of_injective (fun k a => k.1.val a a = 1) fun k k' e =>
      Subtype.ext (Subtype.ext (by
        ext a b
        by_cases q : a = b
        · subst q
          have : k.1.val a a = 1 ↔ k'.1.val a a = 1 := iff_of_eq (congrFun e a)
          rcases sq_M k.2 a with s | s <;> rcases sq_M k'.2 a with s' | s' <;> rw [s, s'] at this ⊢ <;> norm_num at this
        · rw [isDiag_of_mem_centralizer_lB k.2.2 q, isDiag_of_mem_centralizer_lB k'.2.2 q]))
    have z2 : μ (SymplecticBigCell n) = 0 := measure_mono_null (t := ⋃ k : (Kre n ⊓ CocharacterCentralizer (lB n) : Subgroup _),
        (fun g => g * wSp n ℝ) ⁻¹' ((fun g => (k.1)⁻¹ * g) ⁻¹' Set.range j)) (by
      rintro _ ⟨⟨⟨b, hb⟩, y⟩, rfl⟩
      obtain ⟨x, hx, T, k, hk, rfl⟩ := exists_iwasawa_of_mem_Pw dom_lB₂ hb
      have d := isDiag_of_mem_centralizer_lB hk.2
      have kB : k⁻¹ * (x * dgR T) * k ∈ B0 n := mem_B0.2 ⟨mul_mem (mul_mem (inv_mem hk.2.1) (xa_Bor hx T)) hk.2.1, fun a => by
        have d' := isDiag_of_mem_centralizer_lB (inv_mem hk.2)
        rw [Submonoid.coe_mul, Submonoid.coe_mul, ← d.diagonal_diag, ← d'.diagonal_diag, mul_diagonal, diagonal_mul,
          unipotent_mul_diagonal_eq_diagonal_mul_conj T ⟨x, hx⟩, ax_diag T (cj _ _).2, mul_right_comm]
        have : (k⁻¹ * k).val a a = 1 := by simp
        rw [Submonoid.coe_mul, ← d.diagonal_diag, ← d'.diagonal_diag, diagonal_mul_diagonal, diagonal_apply_eq] at this
        rw [this]; positivity⟩
      refine Set.mem_iUnion.2 ⟨⟨k, hk⟩, (⟨_, kB⟩, ⟨(wSp n ℝ)⁻¹ * y.1 * wSp n ℝ, w_N.2 (by simp [mul_assoc])⟩⁻¹), ?_⟩
      simp [j, mul_assoc]) (measure_iUnion_null fun k => by rw [measure_preimage_mul_right, measure_preimage_mul, z1])
    obtain ⟨c, c0, -, f⟩ := lintegral_iwasawa_Sp ν μ
    have := f _ (measurable_one.indicator measurableSet_symplecticBigCell)
    have q : ∀ b : B0 n, ∫⁻ k : Kre n, (SymplecticBigCell n).indicator 1 (b.1 * k.1) ∂mK _ = mK (Kre n) {k | k.1 ∈ SymplecticBigCell n} := fun b => by
      rw [← lintegral_indicator_one (s := {k : Kre n | k.1 ∈ SymplecticBigCell n}) (measurable_subtype_coe measurableSet_symplecticBigCell)]
      have hb := (mem_B0.1 b.2).1
      exact lintegral_congr fun k => ind_congr
        ⟨fun ⟨p, e⟩ => ⟨(⟨b, hb⟩⁻¹ * p.1, p.2), by simp [mul_assoc, show p.1.1 * p.2.1 = _ from e]⟩,
          fun ⟨p, e⟩ => ⟨(⟨b, hb⟩ * p.1, p.2), by simp [mul_assoc, show p.1.1 * p.2.1 = _ from e]⟩⟩ rfl
    rw [lintegral_indicator_one measurableSet_symplecticBigCell, z2] at this
    simp only [q, lintegral_const] at this
    simp [c0, h, NeZero.ne] at this
  · refine le_trans (le_of_eq ?_) ((em.lintegral_map (μ := μ.comap j) φ).symm.trans_le (by
      rw [em.map_comap]; exact lintegral_mono' Measure.restrict_le_self le_rfl))
    conv_rhs => rw [e, lintegral_smul_measure, lintegral_prod (fun p => φ (j p)) (hφ.comp jc.measurable).aemeasurable]
    congr 1
    exact lintegral_congr fun b => (lintegral_inv_eq_self (fun x : NN n => φ (b.1 * (wSp n ℝ * x.1)))).symm
theorem cell_xi (h : mK (Kre n) {k | k.1 ∈ SymplecticBigCell n} ≠ 0) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ g,
    c * ∫⁻ x : NN n, F0 (wSp n ℝ * x.1) * F0 (wSp n ℝ * x.1 * g) ∂ν ≤ ENNReal.ofReal (HarishChandraXi g) := by
  let μ : Measure (Sp n ℝ) := Measure.haar
  obtain ⟨c, c0, h1⟩ := cell_le ν μ h
  obtain ⟨c', -, ct, h2⟩ := lintegral_iwasawa_Sp ν μ
  obtain ⟨U, u1, u2⟩ := exists_compact_mem_nhds (1 : Sp n ℝ)
  have cS := u1.mul (Kre_compact (n := n))
  set ψ := (U * (Kre n : Set (Sp n ℝ))).indicator (1 : Sp n ℝ → ℝ≥0∞)
  have mψ : Measurable ψ := measurable_one.indicator cS.measurableSet
  have ψK : ∀ g, ∀ k ∈ Kre n, ψ (g * k) = ψ g := fun g k hk => ind_congr
    ⟨fun ⟨a, p, b, q, e⟩ => ⟨a, p, b * k⁻¹, mul_mem q (inv_mem hk), by simp [← mul_assoc, show a * b = _ from e]⟩,
      fun ⟨a, p, b, q, e⟩ => ⟨a, p, b * k, mul_mem q hk, by simp [← mul_assoc, show a * b = _ from e]⟩⟩ rfl
  have m := F0_meas (n := n)
  set P := ∫⁻ b, ψ b.1 * (F0 b.1 * F0 b.1) ∂α0 ν with hP
  have mP : Measurable fun b : B0 n => ψ b.1 * (F0 b.1 * F0 b.1) := (mψ.mul (m.mul m)).comp measurable_subtype_coe
  have P0 : P ≠ 0 := fun z => by
    refine (Measure.measure_pos_of_mem_nhds (α0 ν) (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (x := (1 : B0 n)) u2)).ne' (measure_mono_null (fun b hb => ?_) ((lintegral_eq_zero_iff mP).1 z))
    have : ψ b.1 = 1 := Set.indicator_of_mem (show b.1 ∈ U * (Kre n : Set _) from ⟨_, hb, 1, one_mem _, mul_one _⟩) _
    simp [this, F0, halfModulus_pos]
  have Pt : P ≠ ⊤ := by
    have cB := B0_closed.isClosedEmbedding_subtypeVal.isCompact_preimage cS
    obtain ⟨M, hM⟩ := cS.bddAbove_image dhalf_cont.continuousOn
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M))
      (ENNReal.ofReal_ne_top (r := M))) (cB.measure_lt_top (μ := α0 ν)).ne) ?_
    rw [← lintegral_indicator_const cB.measurableSet]
    refine lintegral_mono fun b => ?_
    by_cases hb : b.1 ∈ U * (Kre n : Set _)
    · have := ENNReal.ofReal_le_ofReal (hM ⟨_, hb, rfl⟩)
      rw [Set.indicator_of_mem (by exact hb), show ψ b.1 = 1 from Set.indicator_of_mem hb _, one_mul]
      exact mul_le_mul' this this
    · simp [show ψ b.1 = 0 from Set.indicator_of_notMem hb _]
  refine ⟨(c' * P)⁻¹ * (c * P), mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top ct Pt)) (mul_ne_zero c0 P0),
    fun g => ?_⟩
  have mφ : Measurable fun z => ψ z * (F0 z * F0 (z * g)) := mψ.mul (m.mul (m.comp (measurable_mul_const g)))
  rw [mul_assoc]
  refine inv_le_aux (ENNReal.mul_ne_top ct Pt) (le_trans (le_of_eq ?_) ((h1 _ mφ).trans_eq ((h2 _ mφ).trans ?_)))
  · rw [mul_assoc, lintegral_lintegral_swap (f := fun (b : B0 n) (x : NN n) => ψ (b.1 * (wSp n ℝ * x.1)) *
      (F0 (b.1 * (wSp n ℝ * x.1)) * F0 (b.1 * (wSp n ℝ * x.1) * g))) (mφ.comp (Continuous.measurable
      (f := fun p : B0 n × NN n => p.1.1 * (wSp n ℝ * p.2.1)) (by fun_prop))).aemeasurable,
      ← lintegral_const_mul' _ _ Pt]
    congr 1
    refine lintegral_congr fun x => ?_
    obtain ⟨y, T, k, hk, e⟩ := HeightCountXiIntegral.iwasawa_decomposition_sp_real (wSp n ℝ * x.1)
    have hb : y.1 * dgR T ∈ B0 n := ⟨T, _, (cj (-T) y).2, unipotent_mul_diagonal_eq_diagonal_mul_conj T y⟩
    rw [hP, ← α_right ν mψ hb, ← lintegral_mul_const' (F0 _ * F0 _) _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun b => ?_
    rw [mul_assoc b.1 _ g, F0_B0 b.2, F0_B0 b.2, show ψ (b.1 * (wSp n ℝ * x.1)) = ψ (b.1 * (y.1 * dgR T)) by
      rw [e, ← mul_assoc y.1, ← mul_assoc b.1, ψK _ _ hk]]; ring
  · rw [mul_assoc, ← xi_lint, hP, ← lintegral_mul_const _ mP]
    congr 1
    refine lintegral_congr fun b => ?_
    rw [← lintegral_const_mul (f := fun k : Kre n => F0 (k.1 * g)) _
      (m.comp (Continuous.measurable (f := fun k : Kre n => k.1 * g) (by fun_prop)))]
    refine lintegral_congr fun k => ?_
    rw [ψK _ _ k.2, mul_assoc b.1, F0_B0 b.2 (k.1 * g), show F0 (b.1 * k.1) = F0 b.1 by rw [F0, halfModulus_mul_maximalCompact _ k.2, F0]]
    ring
end LocalHarmonicAnalysis.HarishChandraXi₂
end
end
section
open MeasureTheory Filter Topology
open Matrix hiding gram
open scoped ENNReal Pointwise NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals G1
variable {n : ℕ}
theorem xi_L {k} (hk : k ∈ Kre n) (g) : HarishChandraXi (k * g) = HarishChandraXi g := by
  simp only [HarishChandraXi, ← mul_assoc]
  exact integral_mul_right_eq_self (μ := mK (Kre n)) (fun x : Kre n => dhalf (x.1 * g)) ⟨k, hk⟩
theorem xi_R (g) {k} (hk : k ∈ Kre n) : HarishChandraXi (g * k) = HarishChandraXi g := by simp only [HarishChandraXi, ← mul_assoc, halfModulus_mul_maximalCompact _ hk]
theorem w_K : wSp n ℝ ∈ Kre n := mem_Kre.2 (by simp [wSp_val, fromBlocks_transpose, fromBlocks_multiply])
theorem w_a (T : Fin n → ℝ) (g) : wSp n ℝ * (dgR T * g) = dgR (-T) * (wSp n ℝ * g) := by rw [← wSp_conj_dgR]; group
theorem xi_cont : Continuous (HarishChandraXi : Sp n ℝ → ℝ) := by
  have := continuous_parametric_integral_of_continuous (μ := mK (Kre n)) (f := fun (g : Sp n ℝ) (k : Kre n) => dhalf (k.1 * g))
    (dhalf_cont.comp (by fun_prop)) isCompact_univ
  simp only [Measure.restrict_univ] at this
  exact this
def Up (n : ℕ) : Prop := ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ g : Sp n ℝ, HarishChandraXi g ≤ C * σR g ^ d * dhalf g
theorem Up.c1 (h : Up n) : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ H : Fin n → ℝ, HarishChandraXi (dgR H) ≤ C * Real.exp (-rho H) * (1 + ‖H‖) ^ d := by
  obtain ⟨C, d, c0, h⟩ := h
  obtain ⟨B, b0, hB⟩ := HeightCountXiIntegral.σR_le n
  refine ⟨C * B ^ d, d, by positivity, fun H => ?_⟩
  have := hB 1 (one_mem _) 1 (one_mem _) (-H)
  rw [one_mul, mul_one, norm_neg] at this
  have s := (σ_pos (dgR (-H))).le
  rw [← xi_R _ (inv_mem w_K), ← xi_L w_K, ← mul_assoc, wSp_conj_dgR]
  refine (h _).trans ?_
  rw [dhalf_dgR_eq_exp_rho, rho_neg]
  calc _ ≤ C * (B * (1 + ‖H‖)) ^ d * Real.exp (-rho H) := by gcongr
    _ = _ := by rw [mul_pow]; ring
theorem exists_le_dhalf_wSp_mul (n : ℕ) : ∃ c > 0, ∀ g : Sp n ℝ, matrixEntrySupNorm g.val ≤ 1 → c ≤ dhalf (wSp n ℝ * g) := by
  obtain ⟨D, d0, hD⟩ := gram_bd n
  obtain ⟨B, b1, hB⟩ := σ_cpt (Kre_compact (n := n))
  refine ⟨∏ _j : Fin n, Real.exp (D * (B * 2)) ^ (-1 / 2 : ℝ), by positivity, fun g hg => ?_⟩
  rw [dhalf_eq]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
    Real.rpow_le_rpow_of_nonpos (gram_pos _ _) ?_ (by norm_num)
  rw [← Real.log_le_iff_le_exp (gram_pos _ _)]
  have : σR g ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos (mnorm_nonneg' g.val))
    unfold σR; linarith
  exact (le_abs_self _).trans ((hD _ _).trans (by gcongr; exact (hB _ w_K g).1.trans (by gcongr)))
variable (ν : Measure (NN n)) [ν.IsHaarMeasure]
theorem Up.layer (h : Up n) (e : mK (Kre n) {k | k.1 ∈ SymplecticBigCell n} ≠ 0) : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
    ∫⁻ x in {x : NN n | σR x.1 ≤ s}, F0 (wSp n ℝ * x.1) ∂ν ≤ ENNReal.ofReal (C * (1 + s) ^ d) := by
  obtain ⟨C, d, c0, h⟩ := h.c1
  obtain ⟨c, c1, hc⟩ := cell_xi ν e
  obtain ⟨b, b0, hb⟩ := exists_le_dhalf_wSp_mul n
  have t : (c * ENNReal.ofReal b)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (mul_ne_zero c1 (by simpa using b0))
  refine ⟨(c * ENNReal.ofReal b)⁻¹.toReal * (C * (1 + n) ^ d), d, by positivity, fun s hs => ?_⟩
  let H : Fin n → ℝ := fun i => s * (n - i)
  have wH : ∀ a, wtL H a = s * wtB n a := fun a => by
    cases a <;> simp only [wtL, H, wtB, Sum.elim_inl, Sum.elim_inr] <;> push_cast <;> ring
  have nH : ‖H‖ ≤ n * s := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have : (i : ℝ) ≤ n := by exact_mod_cast i.2.le
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hs (by linarith))]; nlinarith
  have ms : MeasurableSet {x : NN n | σR x.1 ≤ s} :=
    (isClosed_le (σ_cont.comp continuous_subtype_val) continuous_const).measurableSet
  have key : c * ENNReal.ofReal b * (∫⁻ x in {x : NN n | σR x.1 ≤ s}, F0 (wSp n ℝ * x.1) ∂ν) *
      ENNReal.ofReal (Real.exp (-rho H)) ≤ ENNReal.ofReal (C * (1 + n) ^ d * (1 + s) ^ d) * ENNReal.ofReal (Real.exp (-rho H)) := by
    refine le_trans ?_ ((hc (dgR H)).trans ?_)
    · rw [mul_assoc, mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator ms]
      refine mul_le_mul_right (lintegral_mono fun x => Set.indicator_apply_le' (fun hx => ?_) fun _ => zero_le) _
      rw [mul_assoc (wSp n ℝ), unipotent_mul_diagonal_eq_diagonal_mul_conj, w_a, mul_left_comm, F0, F0, halfModulus_splitTorusElement_mul, rho_neg, ENNReal.ofReal_mul (Real.exp_pos _).le,
        mul_comm (ENNReal.ofReal b)]
      gcongr
      refine hb _ ((mnorm_le_iff zero_le_one).2 fun a a' => ?_)
      rcases le_or_gt (wtB n a) (wtB n a') with k | k
      · rw [mem_unipotentRadicalSp.1 (cj (-H) x).2 a a' k, one_apply]; split_ifs <;> simp
      have hx : σR x.1 ≤ s := hx
      have m1 : matrixEntrySupNorm x.1.val ≤ Real.exp s := by
        have := (Real.log_le_iff_le_exp (add_pos_of_pos_of_nonneg one_pos (mnorm_nonneg' x.1.val))).1
          (show _ ≤ s by unfold σR at hx; linarith)
        linarith
      have wn : ∀ a, wtL (-H) a = -(s * wtB n a) := fun a => by rw [← wH]; cases a <;> simp [wtL]
      simp only [cj, IntegrableIdempotent.realDiagonal_inv, neg_neg, Submonoid.coe_mul, WhittakerFunctionals.realDiagonalSp_val, mul_diagonal, diagonal_mul, wn, wH, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [mul_right_comm, ← Real.exp_add]
      refine (mul_le_mul_of_nonneg_left ((le_mnorm _ a a').trans m1) (Real.exp_pos _).le).trans ?_
      have : (wtB n a' : ℝ) + 1 ≤ wtB n a := by exact_mod_cast k
      rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((h H).trans ?_)
      rw [mul_right_comm, mul_assoc C ((1 + n) ^ d), ← mul_pow]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      gcongr; nlinarith
  rw [ENNReal.mul_le_mul_iff_left (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top] at key
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal t]
  by_cases ct : c * ENNReal.ofReal b = ⊤
  · by_cases z : ∫⁻ x in {x : NN n | σR x.1 ≤ s}, F0 (wSp n ℝ * x.1) ∂ν = 0
    · simp [z]
    · rw [ct, ENNReal.top_mul z, top_le_iff] at key; exact absurd key ENNReal.ofReal_ne_top
  · rw [← ENNReal.inv_mul_cancel_left (b := ∫⁻ x in _, _ ∂ν) (ENNReal.inv_ne_top.1 t) ct]
    exact mul_le_mul_right key _
theorem Up.hc (h : Up n) (e : mK (Kre n) {k | k.1 ∈ SymplecticBigCell n} ≠ 0) : ∃ d : ℕ,
    ∫⁻ x : NN n, F0 (wSp n ℝ * x.1) * ENNReal.ofReal ((σR x.1 ^ d)⁻¹) ∂ν ≠ ⊤ := by
  obtain ⟨C, d, c0, h⟩ := h.layer ν e
  refine ⟨d + 2, ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal (C * 3 ^ d * (1 / ((k : ℝ) + 1) ^ 2))) ?_ ?_⟩
  · have : Summable fun k : ℕ => C * 3 ^ d * (1 / ((k : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      exact Summable.mul_left _ (by exact_mod_cast this)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) this]; exact ENNReal.ofReal_ne_top
  have sc := σ_cont.comp (continuous_subtype_val (p := (· ∈ NN n)))
  rw [← setLIntegral_univ, show (Set.univ : Set (NN n)) = ⋃ k : ℕ, {x | (k : ℝ) + 1 ≤ σR x.1 ∧ σR x.1 ≤ k + 2} from
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⌊σR x.1 - 1⌋₊, And.intro (by
      have := Nat.floor_le (sub_nonneg.2 (HeightCountXiIntegral.one_le_σR x.1)); linarith) (by
      have := Nat.lt_floor_add_one (σR x.1 - 1); linarith)⟩).symm]
  refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun k => ?_)
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc _ ≤ ∫⁻ x in {x : NN n | (k : ℝ) + 1 ≤ σR x.1 ∧ σR x.1 ≤ k + 2},
        F0 (wSp n ℝ * x.1) * ENNReal.ofReal ((((k : ℝ) + 1) ^ (d + 2))⁻¹) ∂ν :=
        setLIntegral_mono' ((isClosed_le continuous_const sc).inter (isClosed_le sc continuous_const)).measurableSet
          fun x hx => by gcongr; exact hx.1
    _ ≤ ENNReal.ofReal (C * (1 + (k + 2)) ^ d) * ENNReal.ofReal ((((k : ℝ) + 1) ^ (d + 2))⁻¹) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_left ((lintegral_mono_set fun x hx => hx.2).trans (h _ (by positivity))) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (1 + (k + 2) : ℝ) ^ d ≤ (3 * (k + 1)) ^ d := by gcongr; linarith
        calc _ ≤ C * (3 * (k + 1)) ^ d * (((k : ℝ) + 1) ^ (d + 2))⁻¹ := by gcongr
          _ = _ := by rw [mul_pow]; field_simp; ring
theorem Up.c2 (h : Up n) (e : mK (Kre n) {k | k.1 ∈ SymplecticBigCell n} ≠ 0) : ∃ (C : ℝ) (d : ℕ), ∀ T : Fin n → ℝ,
    ∫⁻ x, ENNReal.ofReal (HarishChandraXi (x.1 * dgR T) / σR (x.1 * dgR T) ^ d) ∂ν ≤ ENNReal.ofReal (C * dhalf (dgR T)) := by
  obtain ⟨d', t⟩ := h.hc ν e
  obtain ⟨C, d, c0, h⟩ := h
  obtain ⟨B, b1, hB⟩ := σ_cpt (Kre_compact (n := n))
  obtain ⟨A, a0, hA⟩ := HeightCountXiIntegral.σR_le n
  set I := ∫⁻ x : NN n, F0 (wSp n ℝ * x.1) * ENNReal.ofReal ((σR x.1 ^ d')⁻¹) ∂ν
  have l : 0 ≤ Real.log (1 + 2 * n) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set D := Real.log (1 + 2 * n) + 2 * A + 1
  refine ⟨C * B ^ d * D ^ d' * I.toReal, d + d', fun T => ?_⟩
  have sy : ∀ y : NN n, σR y.1 ≤ D * σR (dgR T * y.1) := fun y => by
    have s1 := HeightCountXiIntegral.one_le_σR (dgR T * y.1)
    have nT : ‖T‖ ≤ σR (dgR T * y.1) := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => by
      have q : ∀ a, wtL T a ≤ σR (dgR T * y.1) := fun a => by
        have := le_mnorm (dgR T * y.1).val a a
        rw [ax_diag T y.2, Real.norm_of_nonneg (Real.exp_pos _).le] at this
        have h := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos (wtL T a)])).2
          (this.trans (le_add_of_nonneg_left zero_le_one))
        unfold σR; linarith
      exact abs_le.2 ⟨neg_le.1 (q (.inr i)), q (.inl i)⟩
    have a1 := σ_add (dgR (-T)) (dgR T * y.1)
    have a2 := hA 1 (one_mem _) 1 (one_mem _) (-T)
    rw [← IntegrableIdempotent.realDiagonal_inv, inv_mul_cancel_left, IntegrableIdempotent.realDiagonal_inv] at a1
    rw [one_mul, mul_one, norm_neg] at a2
    nlinarith [mul_le_mul_of_nonneg_left nT a0, mul_le_mul_of_nonneg_left s1 a0, mul_le_mul_of_nonneg_left s1 l]
  have mf : Measurable fun y : NN n => F0 (wSp n ℝ * y.1) * ENNReal.ofReal ((σR y.1 ^ d')⁻¹) :=
    (F0_meas.comp (Continuous.measurable (by fun_prop))).mul
      (((σ_cont.comp continuous_subtype_val).measurable.pow_const _).inv.ennreal_ofReal)
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (C * B ^ d * D ^ d' * Real.exp (-rho T)) *
        (F0 (wSp n ℝ * (cj (-T) x).1) * ENNReal.ofReal ((σR (cj (-T) x).1 ^ d')⁻¹)) ∂ν := lintegral_mono fun x => by
        rw [unipotent_mul_diagonal_eq_diagonal_mul_conj, F0, ← ENNReal.ofReal_mul (halfModulus_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        generalize cj (-T) x = y
        have p1 := σ_pos (dgR T * y.1)
        have p2 := σ_pos y.1
        have p3 := halfModulus_pos (wSp n ℝ * y.1)
        have p4 := (σ_pos (wSp n ℝ * (dgR T * y.1))).le
        have h1 := h (wSp n ℝ * (dgR T * y.1))
        rw [xi_L w_K] at h1
        have h2 : σR (wSp n ℝ * (dgR T * y.1)) ^ d ≤ (B * σR (dgR T * y.1)) ^ d := by gcongr; exact (hB _ w_K _).1
        have h3 : σR y.1 ^ d' ≤ (D * σR (dgR T * y.1)) ^ d' := by gcongr; exact sy y
        rw [div_le_iff₀ (by positivity)]
        refine h1.trans ?_
        nth_rw 2 [w_a]
        rw [halfModulus_splitTorusElement_mul, rho_neg]
        calc _ ≤ C * (B * σR (dgR T * y.1)) ^ d * (Real.exp (-rho T) * dhalf (wSp n ℝ * y.1)) *
              ((σR y.1 ^ d')⁻¹ * (D * σR (dgR T * y.1)) ^ d') := by
              refine le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) ?_)
              rwa [le_inv_mul_iff₀ (by positivity), mul_one]
          _ = _ := by ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_torusConj_unipotent ν mf,
          show ∫⁻ x : NN n, F0 (wSp n ℝ * x.1) * ENNReal.ofReal ((σR x.1 ^ d')⁻¹) ∂ν = ENNReal.ofReal I.toReal from
            (ENNReal.ofReal_toReal t).symm,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), dhalf_dgR_eq_exp_rho, rho_neg]
        congr 1
        rw [show Real.exp (rho T) = Real.exp (-rho T) * Real.exp (-(2 * -rho T)) by rw [← Real.exp_add]; congr 1; ring]; ring
theorem Up.c3 (h : Up n) (e : mK (Kre n) {k | k.1 ∈ SymplecticBigCell n} ≠ 0) (μ : Measure (Sp n ℝ)) [μ.IsHaarMeasure] {ε : ℝ}
    (hε : 0 < ε) : Integrable (fun g => HarishChandraXi g ^ (2 + ε)) μ := by
  let ν := ν0 n
  obtain ⟨C2, d2, h2⟩ := h.c2 ν e
  obtain ⟨C, d, c0, h1⟩ := h.c1
  obtain ⟨A, a0, hA⟩ := HeightCountXiIntegral.σR_le n
  obtain ⟨C1, p1, q1⟩ := HeightCountXiIntegral.poly_exp d (ε := ε / 4 / (1 + ε)) (by positivity)
  obtain ⟨C3, p3, q3⟩ := HeightCountXiIntegral.poly_exp d2 (ε := ε / 4) (by positivity)
  have key : ∀ x ∈ NN n, ∀ T, HarishChandraXi (x * dgR T) ^ (2 + ε) ≤ (C * C1) ^ (1 + ε) * (A ^ d2 * C3) *
      (Real.exp (rho T) * Real.exp (-(ε / 2) * ∑ i, |T i|)) * (HarishChandraXi (x * dgR T) / σR (x * dgR T) ^ d2) := fun x hx T => by
    obtain ⟨k, hk, k', hk', H, a, p, eq⟩ := exists_cartan_kak_decomposition_Sp (x * dgR T)
    have hT := HeightCountXiIntegral.hull_le p (kostant_convexity_symplectic x hx T H k hk k' hk' eq)
    have hρ : ∑ i, H i ≤ rho H := Finset.sum_le_sum fun i _ => by
      have : ((i : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast i.2
      nlinarith [p i]
    have s0 : 0 ≤ ∑ i, H i := Finset.sum_nonneg fun i _ => p i
    have hN : ‖H‖ ≤ rho H := ((pi_norm_le_iff_of_nonneg s0).2 fun i => by
      rw [Real.norm_of_nonneg (p i)]; exact Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ i)).trans hρ
    have r0 := s0.trans hρ
    have lo : -rho H ≤ rho T := by
      have := HarishChandraAdmissibility.dhalf_low hk ⟨a, p⟩
      rwa [← halfModulus_mul_maximalCompact _ hk', ← eq, halfModulus_unipotent_mul hx, dhalf_dgR_eq_exp_rho, Real.exp_le_exp] at this
    have x0 := HeightCountXiIntegral.xi_nonneg (x * dgR T)
    have sp := σ_pos (x * dgR T)
    have b1 : HarishChandraXi (x * dgR T) ≤ C * C1 * Real.exp ((ε / 4 / (1 + ε) - 1) * rho H) := by
      rw [eq, xi_R _ hk', xi_L hk]
      calc _ ≤ _ := h1 H
        _ ≤ C * Real.exp (-rho H) * (C1 * Real.exp (ε / 4 / (1 + ε) * rho H)) := by
          gcongr; exact le_trans (by gcongr) (q1 _ r0)
        _ = _ := by rw [sub_mul _ 1, Real.exp_sub, one_mul, Real.exp_neg]; ring
    have b2 : σR (x * dgR T) ^ d2 ≤ A ^ d2 * C3 * Real.exp (ε / 4 * rho H) := by
      calc _ ≤ (A * (1 + rho H)) ^ d2 := by gcongr; rw [eq]; exact (hA k hk k' hk' H).trans (by gcongr)
        _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr; exact q3 _ r0
    rw [show 2 + ε = (1 + ε) + 1 by ring, Real.rpow_add_one' x0 (by positivity), mul_div_assoc', le_div_iff₀ (by positivity),
      mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ x0
    calc _ ≤ (C * C1 * Real.exp ((ε / 4 / (1 + ε) - 1) * rho H)) ^ (1 + ε) * (A ^ d2 * C3 * Real.exp (ε / 4 * rho H)) := by
          gcongr
      _ = (C * C1) ^ (1 + ε) * (A ^ d2 * C3) * Real.exp (-rho H + -(ε / 2) * rho H) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, show -rho H + -(ε / 2) * rho H =
            (ε / 4 / (1 + ε) - 1) * rho H * (1 + ε) + ε / 4 * rho H by field_simp; ring, Real.exp_add]; ring
      _ ≤ _ := by rw [← Real.exp_add]; gcongr _ * Real.exp ?_; nlinarith
  have xc : Continuous fun g : Sp n ℝ => HarishChandraXi g ^ (2 + ε) := xi_cont.rpow_const fun _ => Or.inr (by positivity)
  refine ⟨xc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun g =>
    Real.rpow_nonneg (HeightCountXiIntegral.xi_nonneg g) _)).2 ?_⟩
  obtain ⟨c, -, ct, f⟩ := lintegral_iwasawa_Sp ν μ
  have m := xc.measurable.ennreal_ofReal
  rw [f _ m]
  have : ∀ b : B0 n, ∫⁻ k : Kre n, ENNReal.ofReal (HarishChandraXi (b.1 * k.1) ^ (2 + ε)) ∂mK _ = ENNReal.ofReal (HarishChandraXi b.1 ^ (2 + ε)) :=
    fun b => by simp [fun k : Kre n => xi_R b.1 k.2]
  simp only [this]
  rw [lint_α ν m]
  refine ENNReal.mul_lt_top ct.lt_top ?_
  set K := (C * C1) ^ (1 + ε) * (A ^ d2 * C3)
  have K0 : 0 ≤ K := by positivity
  have i : Integrable fun T : Fin n → ℝ => K * |C2| * ∏ i, Real.exp (-(ε / 2) * |T i|) :=
    (Integrable.fintype_prod (f := fun _ t => Real.exp (-(ε / 2) * |t|)) fun _ => by
      have a := exp_neg_integrableOn_Ioi 0 (half_pos hε)
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      refine IntegrableOn.union ?_ (a.congr_fun (fun t (ht : 0 < t) => by simp only [abs_of_pos ht]) measurableSet_Ioi)
      exact (integrableOn_exp_mul_Iic (half_pos hε) 0).congr_fun (fun t (ht : t ≤ 0) => by
        simp only [abs_of_nonpos ht]; congr 1; ring) measurableSet_Iic).const_mul _
  refine lt_of_le_of_lt (lintegral_mono fun T => ?_) i.lintegral_lt_top
  have e1 : ∀ x : NN n, dgR T * x.1 = (cj T x).1 * dgR T := fun x => by simp [cj]
  simp only [e1]
  rw [lintegral_torusConj_unipotent ν (f := fun x => ENNReal.ofReal (HarishChandraXi (x.1 * dgR T) ^ (2 + ε))) (m.comp (Continuous.measurable (by fun_prop)))]
  refine (mul_le_mul_right ((lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (key _ x.2 T)).trans_eq
    (ENNReal.ofReal_mul (by positivity))).trans ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le
      (mul_le_mul_right ((h2 T).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C2)
        (halfModulus_pos _).le))) _))) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), dhalf_dgR_eq_exp_rho, ← Real.exp_sum, ← Finset.mul_sum,
    show -(2 * rho T) = -rho T + -rho T by ring, Real.exp_add, Real.exp_neg]
  congr 1; field_simp
end LocalHarmonicAnalysis.HarishChandraXi₂
theorem LocalHarmonicAnalysis.inXi' {n : ℕ} (hn : 1 ≤ n) : WhittakerFunctionals.InXi' n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have u : LocalHarmonicAnalysis.HarishChandraXi₂.Up (m + 1) := LocalHarmonicAnalysis.HarishChandraXi₂.xi_up
  exact ⟨let ⟨C, d, _, h⟩ := u.c1; ⟨C, d, fun H _ _ => h H⟩, fun ν _ => u.c2 ν LocalHarmonicAnalysis.HarishChandraXi₂.measure_compact_symplecticBigCell_ne_zero,
    fun μ _ _ h => u.c3 LocalHarmonicAnalysis.HarishChandraXi₂.measure_compact_symplecticBigCell_ne_zero μ h⟩
end
end
