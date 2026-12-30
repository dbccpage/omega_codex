import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] {Γ : Subgroup H} [Countable Γ]
  {𝒩 : Set (Subgroup H)} {μ : Measure H} [μ.IsHaarMeasure] {D : Set H} {θ : H ≃ₜ* H}
theorem inv_mp (μ : Measure H) [μ.IsHaarMeasure] (h : ∀ x, θ (θ x) = x) : MeasurePreserving θ μ μ := by
  have := θ.isHaarMeasure_map μ
  have hm : Measurable θ := θ.continuous.measurable
  obtain ⟨c, hc, e⟩ := haar_eq_smul (μ.map θ) μ
  have e2 : μ = (c * c) • μ := by
    conv_lhs => rw [← Measure.map_id (μ := μ), show (id : H → H) = θ ∘ θ from funext fun x => (h x).symm,
      ← Measure.map_map hm hm, e, Measure.map_smul (hf := hm.aemeasurable), e, smul_smul]
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : H)
  have h0 : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ h1).ne'
  have e3 : μ K = ((c * c : ℝ≥0) : ℝ≥0∞) * μ K := congrArg (· K) e2
  have e4 : c * c = 1 := by
    have := (ENNReal.mul_left_inj h0 hK.measure_lt_top.ne).1 ((one_mul _).trans e3)
    exact_mod_cast this.symm
  have e5 : c = 1 := by
    have : (c : ℝ) * c = 1 := by exact_mod_cast e4
    have h2 := c.2
    ext; show (c : ℝ) = 1; nlinarith
  exact ⟨hm, by rw [e, e5, one_smul]⟩
theorem lint_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    {f : H → ℝ≥0∞} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) :
    ∫⁻ g in D, f (θ g) ∂μ = ∫⁻ g in D, f g ∂μ := by
  have mp := inv_mp μ h
  have hD' : IsFundamentalDomain Γ (θ ⁻¹' D) μ :=
    hD.preimage_of_equiv (e := fun γ : Γ => (⟨θ γ.1, hΓ _ γ.2⟩ : Γ)) mp.quasiMeasurePreserving
      (Function.Involutive.bijective fun γ => Subtype.ext (h _)) fun γ x => by
        show θ (θ γ.1 * x) = γ.1 * θ x
        rw [map_mul, h]
  rw [hD.setLIntegral_eq hD' f fun γ x => hf _ γ.2 x,
    ← mp.setLIntegral_comp_preimage_emb θ.toHomeomorph.measurableEmbedding fun g => f (θ g)]
  simp only [h]
theorem eLp_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    {f : H → ℂ} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) :
    eLpNorm (f ∘ θ) 2 (μ.restrict D) = eLpNorm f 2 (μ.restrict D) := by
  have mp := inv_mp μ h
  have hD' : IsFundamentalDomain Γ (θ ⁻¹' D) μ :=
    hD.preimage_of_equiv (e := fun γ : Γ => (⟨θ γ.1, hΓ _ γ.2⟩ : Γ)) mp.quasiMeasurePreserving
      (Function.Involutive.bijective fun γ => Subtype.ext (h _)) fun γ x => by
        show θ (θ γ.1 * x) = γ.1 * θ x
        rw [map_mul, h]
  have hi : AEStronglyMeasurable (f ∘ θ) (μ.restrict D) ↔ AEStronglyMeasurable f (μ.restrict D) := by
    have he : MeasurableEmbedding θ := θ.toHomeomorph.measurableEmbedding
    rw [hD.aestronglyMeasurable_on_iff hD' (f := f) fun γ x => hf _ γ.2 x,
      ← (mp.restrict_preimage_emb he D).aestronglyMeasurable_comp_iff he,
      show (f ∘ θ) ∘ θ = f from funext fun x => congrArg f (h x)]
  by_cases hm : AEStronglyMeasurable f (μ.restrict D)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable (mt hi.1 hm)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hi.2 hm),
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  exact congrArg (· ^ _) (lint_θ (f := fun g => ‖f g‖ₑ ^ (2 : ℝ≥0∞).toReal) hD h hΓ fun γ hγ g => by
    simp only [hf γ hγ])
theorem C2_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    (hN : ∀ U ∈ 𝒩, ∃ U' ∈ 𝒩, LocallyCompactSpace U ∧ LocallyCompactSpace U' ∧ ∀ u, u ∈ U ↔ θ u ∈ U')
    {φ : H → ℂ} (hφ : φ ∈ C2 Γ 𝒩 μ D) : φ ∘ θ ∈ C2 Γ 𝒩 μ D := by
  obtain ⟨h1, h2, h3, h4⟩ := hφ
  have hc := h1.comp θ.continuous
  refine ⟨hc, fun γ hγ g => by simp [h2 _ (hΓ γ hγ)], memLp_iff.2 ?_, fun U hU ν E q g => ?_⟩
  · rw [eLp_θ hD h hΓ h2]; exact h3
  obtain ⟨U', hU', _, _, e⟩ := hN U hU
  let t : U ≃ₜ* U' :=
    { toFun := fun u => ⟨θ u.1, (e _).1 u.2⟩
      invFun := fun u => ⟨θ u.1, (e _).2 (by rw [h]; exact u.2)⟩
      left_inv := fun u => Subtype.ext (h _)
      right_inv := fun u => Subtype.ext (h _)
      map_mul' := fun a b => Subtype.ext (map_mul θ a.1 b.1)
      continuous_toFun := (θ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (θ.continuous.comp continuous_subtype_val).subtype_mk _ }
  have := h4 U' hU' _ _ (q.iso (Γ' := Γ) t fun u => ⟨hΓ _, fun a => h u.1 ▸ hΓ _ a⟩) (θ g)
  rw [show (t : U → U') = t.toHomeomorph from rfl, integral_transport] at this
  simp only [Function.comp, map_mul]; exact this
def pull (θ : H → H) (ρ : Submodule ℂ (H → ℂ)) : Submodule ℂ (H → ℂ) := ρ.comap (LinearMap.funLeft ℂ ℂ θ)
theorem mem_pull {θ : H → H} {ρ : Submodule ℂ (H → ℂ)} {φ} : φ ∈ pull θ ρ ↔ φ ∘ θ ∈ ρ := Iff.rfl
theorem pull_pull (h : ∀ x, θ (θ x) = x) (ρ : Submodule ℂ (H → ℂ)) : pull θ (pull θ ρ) = ρ := by
  ext φ; rw [mem_pull, mem_pull, Function.comp_assoc, show θ ∘ θ = id from funext h]; rfl
theorem closed_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    (hN : ∀ U ∈ 𝒩, ∃ U' ∈ 𝒩, LocallyCompactSpace U ∧ LocallyCompactSpace U' ∧ ∀ u, u ∈ U ↔ θ u ∈ U')
    {ρ : Submodule ℂ (H → ℂ)} (hρ : ClosedInv Γ 𝒩 μ D ρ) : ClosedInv Γ 𝒩 μ D (pull θ ρ) := by
  have e : ∀ φ : H → ℂ, (φ ∘ θ) ∘ θ = φ := fun φ => funext fun x => by simp [h]
  refine ⟨fun φ hφ => e φ ▸ C2_θ hD h hΓ hN (hρ.1 hφ), fun g φ hφ => ?_, fun φ hφ ha => ?_⟩
  · have := hρ.2.1 (θ g) _ hφ
    rw [mem_pull]; convert this using 1; funext x; simp [rt, h]
  refine hρ.2.2 _ (C2_θ hD h hΓ hN hφ) fun ε hε => ?_
  obtain ⟨φ', h1, h2⟩ := ha ε hε
  refine ⟨_, h1, ?_⟩
  have h3 := e φ' ▸ C2_θ hD h hΓ hN (hρ.1 h1)
  rw [← eLp_θ hD h hΓ fun γ hγ g => by rw [Pi.sub_apply, hφ.2.1 γ hγ, h3.2.1 γ hγ]; rfl] at h2
  exact h2
theorem cusp_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    (hN : ∀ U ∈ 𝒩, ∃ U' ∈ 𝒩, LocallyCompactSpace U ∧ LocallyCompactSpace U' ∧ ∀ u, u ∈ U ↔ θ u ∈ U')
    {ρ : Submodule ℂ (H → ℂ)} (hρ : CuspRep Γ 𝒩 μ D ρ) : CuspRep Γ 𝒩 μ D (pull θ ρ) := by
  have e : pull θ (⊥ : Submodule ℂ (H → ℂ)) = ⊥ := eq_bot_iff.2 fun φ hφ => funext fun x => by
    simpa [h] using congrFun (show φ ∘ θ = 0 from hφ) (θ x)
  refine ⟨closed_θ hD h hΓ hN hρ.1, fun a => hρ.2.1 (by rw [← pull_pull h ρ, a, e]), fun σ h1 h2 => ?_⟩
  rcases hρ.2.2 (pull θ σ) (by
    rw [← pull_pull h ρ]; exact Submodule.comap_mono h1) (closed_θ hD h hΓ hN h2) with a | a
  · left; rw [← pull_pull h σ, a, e]
  · right; rw [← a, pull_pull h]
end abs
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def zA (t : ℝ) : AdelicGL F S0 (Fin n) := (dg fun _ => ⟨((fun _ => Real.exp t), 1), ((fun _ => Real.exp (-t)), 1),
  by ext <;> simp [← Real.exp_add], by ext <;> simp [← Real.exp_add]⟩, 1)
theorem splitCentre_val (t : ℝ) : (zA t : AdelicGL F S0 (Fin n)).1.val = diagonal fun _ => ((fun _ => Real.exp t), 1) := rfl
theorem centralScaling_add (s t : ℝ) : (zA (s + t) : AdelicGL F S0 (Fin n)) = zA s * zA t :=
  Prod.ext (Units.ext (by
    rw [Prod.fst_mul, Units.val_mul, splitCentre_val, splitCentre_val, splitCentre_val, diagonal_mul_diagonal]
    congr 1; ext <;> simp [Real.exp_add])) (one_mul _).symm
theorem centralScaling_zero : (zA 0 : AdelicGL F S0 (Fin n)) = 1 := Prod.ext (Units.ext (by
  rw [splitCentre_val, Real.exp_zero]; exact diagonal_one)) rfl
theorem centralScaling_comm (t : ℝ) (a : AdelicGL F S0 (Fin n)) : zA t * a = a * zA t :=
  Prod.ext (Units.ext (by
    ext i j : 1
    simp only [Prod.fst_mul, Units.val_mul, splitCentre_val, diagonal_mul, mul_diagonal, mul_comm])) (by simp [zA])
theorem continuous_centralScaling : Continuous (zA : ℝ → AdelicGL F S0 (Fin n)) := by
  refine Continuous.prodMk (cont_gl (fun i j => ?_) fun i j => ?_) continuous_const
  · simp only [dg, diagonal_apply]; split_ifs <;> fun_prop
  · simp only [dg, Units.inv_mk, diagonal_apply]; split_ifs <;> fun_prop
variable (F n) in
def nd : ℝ := n * Fintype.card (InfinitePlace F)
theorem rank_mul_degree_pos (hn : 1 ≤ n) : 0 < nd F n :=
  mul_pos (by exact_mod_cast hn) (by exact_mod_cast Fintype.card_pos)
theorem absDet_centralScaling (t : ℝ) : abDet (zA t : AdelicGL F S0 (Fin n)) = Real.exp (t * nd F n) := by
  rw [abDet, splitCentre_val, det_diagonal]
  simp [zA, finiteAdelicAbs_one, semilocalAbs, nd, ← Real.exp_nat_mul]
  ring_nf
theorem eq_splitCentre_mul_normOneProjection (hn : 1 ≤ n) (a : AdelicGL F S0 (Fin n)) :
    a = zA (Real.log (abDet a) / nd F n) * (pj a).1 := by
  have h := rank_mul_degree_pos (F := F) hn
  have : (pj a).1.2 = a.2 ∧ ∃ t : ℝ, 0 < t ∧
      a.1.val = (diagonal fun _ => ((fun _ => t), 1)) * (pj a).1.1.val := by
    refine Classical.epsilon_spec (p := fun g : NormOneAdelicGL F S0 n => g.1.2 = a.2 ∧ ∃ t : ℝ, 0 < t ∧
      a.1.val = (diagonal fun _ => ((fun _ => t), 1)) * g.1.1.val) ⟨⟨zA (-(Real.log (abDet a) / nd F n)) * a,
        mem_normOneAdelicGL_iff.2 ?_⟩, one_mul _, _, Real.exp_pos (Real.log (abDet a) / nd F n), ?_⟩
    · rw [abDet_mul, absDet_centralScaling, neg_mul, div_mul_cancel₀ _ h.ne', Real.exp_neg, Real.exp_log (abDet_pos a),
        inv_mul_cancel₀ (abDet_pos a).ne']
    · rw [← splitCentre_val, ← Units.val_mul, ← Prod.fst_mul, ← mul_assoc, ← centralScaling_add, add_neg_cancel, centralScaling_zero, one_mul]
  obtain ⟨h1, t, ht, h2⟩ := this
  have e : a = zA (Real.log t) * (pj a).1 := Prod.ext (Units.ext (by
    rw [Prod.fst_mul, Units.val_mul, splitCentre_val, Real.exp_log ht]; exact h2)) (by simp [zA, h1])
  have e2 := congrArg abDet e
  rw [abDet_mul, absDet_centralScaling, mem_normOneAdelicGL_iff.1 (pj a).2, mul_one] at e2
  rw [e2, Real.log_exp, mul_div_cancel_right₀ _ h.ne']; exact e
theorem normOneProjection_val_eq_log (hn : 1 ≤ n) (a : AdelicGL F S0 (Fin n)) :
    (pj a).1 = zA (-(Real.log (abDet a) / nd F n)) * a := by
  conv_rhs => arg 2; rw [eq_splitCentre_mul_normOneProjection hn a]
  rw [← mul_assoc, ← centralScaling_add, neg_add_cancel, centralScaling_zero, one_mul]
theorem normOneProjection_centralScaling_mul (hn : 1 ≤ n) (t : ℝ) (g : NormOneAdelicGL F S0 n) : pj (zA t * g.1) = g := Subtype.ext (by
  rw [normOneProjection_val_eq_log hn, abDet_mul, absDet_centralScaling, mem_normOneAdelicGL_iff.1 g.2, mul_one, Real.log_exp,
    mul_div_cancel_right₀ _ (rank_mul_degree_pos hn).ne', ← mul_assoc, ← centralScaling_add, neg_add_cancel, centralScaling_zero, one_mul])
theorem normOneProjection_coe_of_one_le (hn : 1 ≤ n) (g : NormOneAdelicGL F S0 n) : pj g.1 = g := by simpa [centralScaling_zero] using normOneProjection_centralScaling_mul hn 0 g
theorem normOneProjection_mul_of_one_le (hn : 1 ≤ n) (a b : AdelicGL F S0 (Fin n)) : pj (a * b) = pj a * pj b := by
  conv_lhs => rw [eq_splitCentre_mul_normOneProjection hn a, eq_splitCentre_mul_normOneProjection hn b, mul_assoc, ← mul_assoc (pj a).1, ← centralScaling_comm, mul_assoc,
    ← mul_assoc, ← centralScaling_add]
  exact normOneProjection_centralScaling_mul hn _ (pj a * pj b)
theorem continuous_normOneProjection_of_one_le (hn : 1 ≤ n) : Continuous (pj : AdelicGL F S0 (Fin n) → _) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, normOneProjection_val_eq_log hn]
  exact (continuous_centralScaling.comp ((abDet_cont.log fun a => (abDet_pos a).ne').div_const _).neg).mul continuous_id
theorem rightTranslate_extend (hn : 1 ≤ n) (φ : NormOneAdelicGL F S0 n → ℂ) (b : AdelicGL F S0 (Fin n)) : rt b (ex φ) = ex (rt (pj b) φ) :=
  funext fun a => by simp only [rt, ex, normOneProjection_mul_of_one_le hn]
variable {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {φ : NormOneAdelicGL F S0 n → ℂ}
theorem ex_rat (hn : 1 ≤ n) (hρ : l.Cusp ρ) (hφ : φ ∈ ρ) (γ : GL (Fin n) F) (a) :
    ex φ (rationalToAdelicGL₃ γ * a) = ex φ a := by
  have := normOneProjection_coe_of_one_le (S0 := S0) hn ⟨rationalToAdelicGL₃ γ, mem_normOneAdelicGL_iff.2 (adelicAbsDet_rationalGL γ)⟩
  rw [ex, normOneProjection_mul_of_one_le hn, this]
  exact (hρ.1.1 hφ).2.1 _ (mem_ΓL.2 ⟨γ, rfl⟩) _
theorem ex_cont (hn : 1 ≤ n) (hρ : l.Cusp ρ) (hφ : φ ∈ ρ) : Continuous (ex φ) :=
  (hρ.1.1 hφ).1.comp (continuous_normOneProjection_of_one_le hn)
theorem ex_coe (hn : 1 ≤ n) (φ : NormOneAdelicGL F S0 n → ℂ) (g : NormOneAdelicGL F S0 n) : ex φ g.1 = φ g := by rw [ex, normOneProjection_coe_of_one_le hn]
theorem ex_injective (hn : 1 ≤ n) : Function.Injective (ex : (NormOneAdelicGL F S0 n → ℂ) → _) := fun φ φ' h =>
  funext fun g => by rw [← ex_coe hn φ, h, ex_coe hn]
theorem extend_centralScaling_mul (hn : 1 ≤ n) (φ : NormOneAdelicGL F S0 n → ℂ) (t a) : ex φ (zA t * a) = ex φ a := by
  have := normOneProjection_centralScaling_mul (F := F) (S0 := S0) hn t 1
  rw [OneMemClass.coe_one, mul_one] at this
  rw [ex, normOneProjection_mul_of_one_le hn, this, one_mul, ex]
def adelicContragredient (a : AdelicGL F S0 (Fin n)) : AdelicGL F S0 (Fin n) := (starGL a.1, starGL a.2)
theorem adelicContragredient_mul (a b : AdelicGL F S0 (Fin n)) : adelicContragredient (a * b) = adelicContragredient a * adelicContragredient b :=
  Prod.ext (starGL_mul _ _) (starGL_mul _ _)
theorem adelicContragredient_involutive (a : AdelicGL F S0 (Fin n)) : adelicContragredient (adelicContragredient a) = a := by simp [adelicContragredient]
theorem continuous_adelicContragredient : Continuous (adelicContragredient : AdelicGL F S0 (Fin n) → _) :=
  (starGL_cont.comp continuous_fst).prodMk (starGL_cont.comp continuous_snd)
theorem absDet_adelicContragredient (a : AdelicGL F S0 (Fin n)) : abDet (adelicContragredient a) = (abDet a)⁻¹ := by
  rw [← abDet_inv, abDet, abDet, adelicContragredient, starGL_det, starGL_det]; rfl
theorem adelicContragredient_rational (γ : GL (Fin n) F) : adelicContragredient (rationalToAdelicGL₃ γ : AdelicGL F S0 (Fin n)) = rationalToAdelicGL₃ (starGL γ) :=
  Prod.ext (map_starGL _ _).symm (map_starGL _ _).symm
theorem adelicContragredient_centralScaling (t : ℝ) : adelicContragredient (zA t : AdelicGL F S0 (Fin n)) = zA (-t) :=
  Prod.ext ((starGL_diagonalGL _).trans (congrArg dg (funext fun _ => Units.ext rfl))) starGL_one
theorem adelicContragredient_mem_normOne (g : NormOneAdelicGL F S0 n) : adelicContragredient g.1 ∈ NormOneAdelicGL F S0 n :=
  mem_normOneAdelicGL_iff.2 (by rw [absDet_adelicContragredient, mem_normOneAdelicGL_iff.1 g.2, inv_one])
def normOneContragredient : NormOneAdelicGL F S0 n ≃ₜ* NormOneAdelicGL F S0 n where
  toFun g := ⟨adelicContragredient g.1, adelicContragredient_mem_normOne g⟩
  invFun g := ⟨adelicContragredient g.1, adelicContragredient_mem_normOne g⟩
  left_inv _ := Subtype.ext (adelicContragredient_involutive _)
  right_inv _ := Subtype.ext (adelicContragredient_involutive _)
  map_mul' _ _ := Subtype.ext (adelicContragredient_mul _ _)
  continuous_toFun := (continuous_adelicContragredient.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_adelicContragredient.comp continuous_subtype_val).subtype_mk _
theorem normOneContragredient_involutive (g : NormOneAdelicGL F S0 n) : normOneContragredient (normOneContragredient g) = g := Subtype.ext (adelicContragredient_involutive _)
def starφ (φ : NormOneAdelicGL F S0 n → ℂ) : NormOneAdelicGL F S0 n → ℂ := φ ∘ normOneContragredient
theorem starφ_starφ (φ : NormOneAdelicGL F S0 n → ℂ) : starφ (starφ φ) = φ := funext fun g => congrArg φ (normOneContragredient_involutive g)
def starρ (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ) := pull normOneContragredient ρ
theorem mem_starρ : φ ∈ starρ ρ ↔ starφ φ ∈ ρ := Iff.rfl
theorem starφ_mem (h : φ ∈ ρ) : starφ φ ∈ starρ ρ := by rw [mem_starρ, starφ_starφ]; exact h
theorem starρ_starρ (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) : starρ (starρ ρ) = ρ := pull_pull normOneContragredient_involutive ρ
theorem normOneProjection_starA (hn : 1 ≤ n) (a : AdelicGL F S0 (Fin n)) : pj (adelicContragredient a) = normOneContragredient (pj a) := by
  conv_lhs => rw [eq_splitCentre_mul_normOneProjection hn a, adelicContragredient_mul, adelicContragredient_centralScaling]
  exact normOneProjection_centralScaling_mul hn _ (normOneContragredient (pj a))
theorem ex_starφ (hn : 1 ≤ n) (φ : NormOneAdelicGL F S0 n → ℂ) (a : AdelicGL F S0 (Fin n)) :
    ex (starφ φ) a = ex φ (starGL a.1, starGL a.2) := (congrArg φ (normOneProjection_starA hn a)).symm
theorem rad_star {A : Type} [CommRing A] {wt wt' : Fin n → ℤ}
    (h : ∀ i j, wt' i ≤ wt' j → wt j.rev ≤ wt i.rev) {u : GL (Fin n) A} (hu : Rad wt u.val) :
    Rad wt' (starGL u).val := fun i j hij => by
  rw [starGL_val, hu.inv (Units.inv_mul u) _ _ (h i j hij)]
  simp [Matrix.one_apply, eq_comm]
theorem star_cusp (hρ : l.Cusp ρ) : l.Cusp (starρ ρ) := by
  have := l.m.haar
  refine cusp_θ l.m.fd normOneContragredient_involutive (fun x hx => ?_) ?_ hρ
  · obtain ⟨γ, e⟩ := mem_ΓL.1 hx
    exact mem_ΓL.2 ⟨starGL γ, by rw [← adelicContragredient_rational, e]; rfl⟩
  rintro _ ⟨c, ⟨b, hb⟩, rfl⟩
  have hb' : (c : ℕ) < b := hb
  have := b.2
  let c' : Fin n := ⟨n - 2 - c, by omega⟩
  have k : ∀ c c' : Fin n, (c : ℕ) + c' + 2 = n → ∀ u : AdelicGL F S0 (Fin n),
      u ∈ adelicUnipotentRadicalGL F S0 _ (fun a => if a ≤ c then 1 else 0) →
      adelicContragredient u ∈ adelicUnipotentRadicalGL F S0 _ (fun a => if a ≤ c' then 1 else 0) := fun c c' e u hu => by
    have h : ∀ i j : Fin n, (if i ≤ c' then 1 else 0 : ℤ) ≤ (if j ≤ c' then 1 else 0) →
        (if j.rev ≤ c then 1 else 0 : ℤ) ≤ (if i.rev ≤ c then 1 else 0) := fun i j => by
      have := i.2; have := j.2
      simp only [Fin.le_def, Fin.val_rev]
      split_ifs <;> omega
    exact mem_adelicRadicalGL_iff.2 ⟨rad_star h (mem_adelicRadicalGL_iff.1 hu).1, rad_star h (mem_adelicRadicalGL_iff.1 hu).2⟩
  refine ⟨_, ⟨c', ⟨⟨n - 1, by omega⟩, by simp only [Fin.lt_def, c']; omega⟩, rfl⟩, inferInstance, inferInstance,
    fun u => ⟨k c c' (by simp only [c']; omega) _, fun h => ?_⟩⟩
  have := k c' c (by simp only [c']; omega) _ h
  exact Subgroup.mem_subgroupOf.2 (adelicContragredient_involutive u.1 ▸ this)
variable {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {f : AdelicMetaplecticGroup C M → ℂ}
theorem sec_star_iff (hn : 1 ≤ n) : Sec C M ρ true f ↔ Sec C M (starρ ρ) false f := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
    ⟨fun ⟨φ, h, e⟩ => ⟨starφ φ, starφ_mem h, fun a => ?_⟩, fun ⟨φ, h, e⟩ => ⟨starφ φ, h, fun a => ?_⟩⟩
  · rw [e, ex_starφ hn]; rfl
  · rw [e, ex_starφ hn]; simp
theorem sec_star (hn : 1 ≤ n) (h : Sec C M ρ true f) : Sec C M (starρ ρ) false f := (sec_star_iff hn).1 h
theorem sec_false (hn : 1 ≤ n) (hρ : l.Cusp ρ) {du : Bool} (h : Sec C M ρ du f) :
    ∃ ρ', l.Cusp ρ' ∧ Sec C M ρ' false f := by
  cases du
  · exact ⟨ρ, hρ, h⟩
  · exact ⟨_, star_cusp hρ, sec_star hn h⟩
end SymplecticTransfer.E6
