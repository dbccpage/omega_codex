import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.IwahoriFactorisation
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem firstDiagonal_mem_integralLevi {x : (Ew E w)ˣ} (hx : Valued.v x.val = 1) : (LocalHeckeLift.dj 1 x : GLw w N) ∈ KMg (w := w) (N := N) :=
  ⟨firstDiagonal_mem_localLevi x, LocalHeckeLift.partialDiagonal_mem_integral 1 hx⟩

theorem isDiagFirstEntryValuation_eq {r : ℕ} {u : GLw w N} (h : IsDiagFirstEntryValuation w N r u) :
    ∃ τ : (Ew E w)ˣ, Valued.v τ.val = WithZero.exp (r : ℤ) ∧ u = LocalHeckeLift.dj 1 τ := by
  have h0 : u.val 0 0 ≠ 0 := entry_zero_zero_ne_zero_of_mem_localLevi h.1
  refine ⟨Units.mk0 _ h0, h.2.1, Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [firstDiagonal_val]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; simp
  · subst hi; rw [(mem_localLevi_iff.1 h.1 j hj).2]; simp [Ne.symm hj]
  · subst hj; rw [(mem_localLevi_iff.1 h.1 i hi).1]; simp [hi]
  · rw [h.2.2 i j hi hj]; simp [hi]

theorem isDiagFirstEntryValuation_t0 {r : ℕ} {u : GLw w N} (h : IsDiagFirstEntryValuation w N r u) :
    ∃ d ∈ KMg (w := w) (N := N), u = t0 w N ^ r * d := by
  obtain ⟨τ, hτ, rfl⟩ := isDiagFirstEntryValuation_eq h
  refine ⟨LocalHeckeLift.dj 1 ((pu w) ^ r * τ), firstDiagonal_mem_integralLevi ?_, ?_⟩
  · rw [Units.val_mul, map_mul, hτ, Units.val_pow_eq_pow_val, map_pow]
    have : Valued.v (pu w).val = WithZero.exp (-1 : ℤ) := valuation_uniformizer₂
    rw [this, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    simp
  · rw [t0, firstDiagonal_pow, ← LocalHeckeLift.dj_map_mul, inv_pow, inv_mul_cancel_left]

theorem weakSlope_of_mem_KMg {k : GLw w N} (hk : k ∈ KMg (w := w) (N := N)) : HasWeakSlope k :=
  ⟨hk.1, fun i j _ _ => by rw [valuation_entry_zero_zero_of_mem_integralLevi hk]; exact integralMatrix_of_mem_integralLevi hk i j⟩

theorem levi_inter_parahoric_doubleCoset {g m a b : GLw w N} (hg : HasWeakSlope g) (hm : m ∈ Mw w N) (ha : a ∈ KPw w N) (hb : b ∈ KPw w N)
    (e : m = a * g * b) : ∃ l ∈ KMg (w := w) (N := N), ∃ k ∈ KMg (w := w) (N := N), m = l * g * k := by
  obtain ⟨q, hq, l, hl, n, hn, rfl⟩ := iwahori_factorisation₂ ha
  have hb' : g⁻¹ * n * g * b ∈ KPw w N := (KPw w N).mul_mem (integralUpperUnipotent_le (conj_mem_integralUpperUnipotent_of_hasWeakSlope hg hn)) hb
  have h : (q * (l * g))⁻¹ * (1 * m) ∈ KPw w N := by
    rw [e, one_mul, show (q * (l * g))⁻¹ * (q * l * n * g * b) = g⁻¹ * n * g * b by group]; exact hb'
  obtain ⟨hk, -⟩ := coset_eq hm (mul_mem hl.1 hg.1) (one_mem _) hq h
  exact ⟨l, hl, _, hk, by group⟩

theorem open_lt_one : IsOpen {x : Ew E w | Valued.v x < 1} := by
  have : {x : Ew E w | Valued.v x < 1} = Metric.ball 0 1 := by
    ext x; simp [Valued.toNormedField.norm_lt_one_iff]
  rw [this]; exact Metric.isOpen_ball

theorem parahoric_open : IsOpen (KPw w N : Set (GLw w N)) := by
  have : (KPw w N : Set (GLw w N)) = (KOs w N : Set (GLw w N)) ∩
      ⋂ i : Fin N, ⋂ _ : i ≠ 0, (fun g : GLw w N => g.val i 0) ⁻¹' {x | Valued.v x < 1} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
    rw [mem_localParahoric_iff, LocalHeckeLift.mem_kos]; rfl
  rw [this, LocalHeckeLift.kos_eq]
  exact SymplecticTransfer.integralGLSubgroup_open.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    open_lt_one.preimage (SymplecticTransfer.gl_entry_cont i 0))

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem Uf_ne_zero_iff {g : GLw w N} : ParahoricDoubleCosetIndicator w N g ≠ 0 ↔ ∃ a ∈ KPw w N, ∃ b ∈ KPw w N, ∃ t, IsDiagFirstEntryValuation w N 1 t ∧ g = a * t * b := by
  unfold ParahoricDoubleCosetIndicator; rw [Set.indicator_apply_ne_zero]; simp

theorem Uf_eq_one_of_exists {g : GLw w N} (h : ∃ a ∈ KPw w N, ∃ b ∈ KPw w N, ∃ t, IsDiagFirstEntryValuation w N 1 t ∧ g = a * t * b) :
    ParahoricDoubleCosetIndicator w N g = 1 := by
  unfold ParahoricDoubleCosetIndicator; rw [Set.indicator_of_mem (by exact h)]; rfl

theorem Uf_eq_zero_of_not_exists {g : GLw w N} (h : ¬ ∃ a ∈ KPw w N, ∃ b ∈ KPw w N, ∃ t, IsDiagFirstEntryValuation w N 1 t ∧ g = a * t * b) :
    ParahoricDoubleCosetIndicator w N g = 0 := by
  unfold ParahoricDoubleCosetIndicator; rw [Set.indicator_of_notMem (by exact h)]

theorem Uf_mul_left_of_mem_KPw {k g : GLw w N} (hk : k ∈ KPw w N) : ParahoricDoubleCosetIndicator w N (k * g) = ParahoricDoubleCosetIndicator w N g := by
  by_cases h : ∃ a ∈ KPw w N, ∃ b ∈ KPw w N, ∃ t, IsDiagFirstEntryValuation w N 1 t ∧ g = a * t * b
  · obtain ⟨a, ha, b, hb, t, ht, e⟩ := h
    rw [Uf_eq_one_of_exists ⟨k * a, (KPw w N).mul_mem hk ha, b, hb, t, ht, by rw [e]; group⟩, Uf_eq_one_of_exists ⟨a, ha, b, hb, t, ht, e⟩]
  · rw [Uf_eq_zero_of_not_exists h, Uf_eq_zero_of_not_exists fun ⟨a, ha, b, hb, t, ht, e⟩ => h ⟨k⁻¹ * a, (KPw w N).mul_mem ((KPw w N).inv_mem hk) ha,
      b, hb, t, ht, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; group⟩]

theorem Uf_mul_right_of_mem_KPw {k g : GLw w N} (hk : k ∈ KPw w N) : ParahoricDoubleCosetIndicator w N (g * k) = ParahoricDoubleCosetIndicator w N g := by
  by_cases h : ∃ a ∈ KPw w N, ∃ b ∈ KPw w N, ∃ t, IsDiagFirstEntryValuation w N 1 t ∧ g = a * t * b
  · obtain ⟨a, ha, b, hb, t, ht, e⟩ := h
    rw [Uf_eq_one_of_exists ⟨a, ha, b * k, (KPw w N).mul_mem hb hk, t, ht, by rw [e]; group⟩, Uf_eq_one_of_exists ⟨a, ha, b, hb, t, ht, e⟩]
  · rw [Uf_eq_zero_of_not_exists h, Uf_eq_zero_of_not_exists fun ⟨a, ha, b, hb, t, ht, e⟩ => h ⟨a, ha, b * k⁻¹, (KPw w N).mul_mem hb ((KPw w N).inv_mem hk),
      t, ht, by rw [← mul_assoc, ← e]; group⟩]

theorem finite_support_Uf : {δ : GLw w N ⧸ KPw w N | ParahoricDoubleCosetIndicator w N δ.out ≠ 0}.Finite := by
  let L : Subgroup (GLw w N) := HS.cj (t0 w N) (KPw w N)
  haveI := HS.fin_idx (K := KPw w N) isCompact_localParahoric (L := L) (HS.isOpen_conjSubgroup₄ _ parahoric_open)
  refine (Set.finite_range fun κ : KPw w N ⧸ L.subgroupOf (KPw w N) =>
    ((κ.out.1 * t0 w N : GLw w N) : GLw w N ⧸ KPw w N)).subset fun δ hδ => ?_
  obtain ⟨a, ha, b, hb, t, ht, e⟩ := Uf_ne_zero_iff.1 hδ
  obtain ⟨d, hd, rfl⟩ := isDiagFirstEntryValuation_t0 ht
  rw [pow_one] at e
  let κ : KPw w N ⧸ L.subgroupOf (KPw w N) := ((⟨a, ha⟩ : KPw w N) : _)
  refine ⟨κ, ?_⟩
  have hj : (⟨a, ha⟩ : KPw w N)⁻¹ * κ.out ∈ L.subgroupOf (KPw w N) :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' κ).symm
  have hj' := HS.conj_mem_of_mem_conjSubgroup (Subgroup.mem_subgroupOf.1 hj)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hj'
  simp only
  rw [← QuotientGroup.out_eq' δ, QuotientGroup.eq, e]
  have : (κ.out.1 * t0 w N)⁻¹ * (a * (t0 w N * d) * b) =
      ((t0 w N)⁻¹ * (a⁻¹ * κ.out.1) * t0 w N)⁻¹ * (d * b) := by group
  rw [this]
  exact (KPw w N).mul_mem ((KPw w N).inv_mem hj') ((KPw w N).mul_mem (integralLevi_le hd) hb)

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem weakSlope_t0 : HasWeakSlope (t0 w N) := weakSlope_of_slopeW t0_slope uniformizerDiagonal_mem_localLevi

theorem isDiagFirstEntryValuation_slope {t : GLw w N} (ht : IsDiagFirstEntryValuation w N 1 t) : SlopeW w N t := by
  obtain ⟨d, hd, rfl⟩ := isDiagFirstEntryValuation_t0 ht
  rw [pow_one]; exact slope_rmul hd t0_slope uniformizerDiagonal_mem_localLevi

theorem exists_mem_KMg_of_Uf_ne_zero {m : GLw w N} (hm : m ∈ Mw w N) (h : ParahoricDoubleCosetIndicator w N m ≠ 0) : ∃ k ∈ KMg (w := w) (N := N), m = t0 w N * k := by
  obtain ⟨a, ha, b, hb, t, ht, e⟩ := Uf_ne_zero_iff.1 h
  obtain ⟨l, hl, k, hk, e'⟩ := levi_inter_parahoric_doubleCoset (weakSlope_of_slopeW (isDiagFirstEntryValuation_slope ht) ht.1) hm ha hb e
  obtain ⟨d, hd, rfl⟩ := isDiagFirstEntryValuation_t0 ht
  rw [pow_one] at e'
  refine ⟨l * d * k, mul_mem (mul_mem hl hd) hk, ?_⟩
  rw [e', ← mul_assoc, ← t0_comm hl.1]; group

variable (w N) in
def t0M : Mw w N := ⟨t0 w N, uniformizerDiagonal_mem_localLevi⟩

variable (w N) in
def fU (m : Mw w N) : ℤ := ParahoricDoubleCosetIndicator w N m.1

theorem eq_t0M_of_fU_ne_zero {μ : Mw w N ⧸ KMs} (h : fU w N μ.out ≠ 0) : μ = ((t0M w N : Mw w N) : Mw w N ⧸ KMs) := by
  obtain ⟨k, hk, e⟩ := exists_mem_KMg_of_Uf_ne_zero μ.out.2 h
  rw [← QuotientGroup.out_eq' μ, QuotientGroup.eq]
  exact mem_integralLeviSubgroup_iff.2 (by
    have : ((μ.out⁻¹ * t0M w N : Mw w N) : GLw w N) = k⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, t0M, e]; group
    rw [this]; exact inv_mem hk)

theorem extends_parahoricDoubleCosetIndicator : IsParahoricExtensionOfLeviFunction w N (fU w N) (ParahoricDoubleCosetIndicator w N) where
  hf := ⟨fun a ha g => ⟨Uf_mul_left_of_mem_KPw (integralLevi_le (mem_integralLeviSubgroup_iff.1 ha)), Uf_mul_right_of_mem_KPw (integralLevi_le (mem_integralLeviSubgroup_iff.1 ha))⟩,
    (Set.finite_singleton ((t0M w N : Mw w N) : Mw w N ⧸ KMs)).subset fun μ h => eq_t0M_of_fU_ne_zero h⟩
  sl := fun m h => by
    obtain ⟨k, hk, e⟩ := exists_mem_KMg_of_Uf_ne_zero m.2 h
    rw [e]; exact slope_rmul hk t0_slope uniformizerDiagonal_mem_localLevi
  hF := ⟨fun a ha g => ⟨Uf_mul_left_of_mem_KPw ha, Uf_mul_right_of_mem_KPw ha⟩, finite_support_Uf⟩
  res := fun m _ => rfl
  supp := fun g h => by
    obtain ⟨a, ha, b, hb, t, ht, e⟩ := Uf_ne_zero_iff.1 h
    exact ⟨a, ha, b, hb, ⟨t, ht.1⟩, isDiagFirstEntryValuation_slope ht, e⟩

theorem integralLevi_nQ {k q : GLw w N} (hk : k ∈ KMg (w := w) (N := N)) (hq : q ∈ LowerUnipotentParahoric (w := w) (N := N)) :
    k * q * k⁻¹ ∈ LowerUnipotentParahoric (w := w) (N := N) := conj_mem_lowerUnipotentParahoric_of_hasWeakSlope (weakSlope_of_mem_KMg hk) hq

theorem conjLowerUnipotent_mul_integralLevi {g k : GLw w N} (hk : k ∈ KMg (w := w) (N := N)) : ConjLowerUnipotent (g * k) = ConjLowerUnipotent g := by
  ext x
  rw [mem_conjLowerUnipotent_iff, mem_conjLowerUnipotent_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨k * q * k⁻¹, integralLevi_nQ hk hq, by group⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨k⁻¹ * q * k, by simpa using integralLevi_nQ (inv_mem hk) hq, by group⟩

theorem cc_mul {g k : GLw w N} (hk : k ∈ KMg (w := w) (N := N)) : cc (g * k) = cc g := by
  unfold cc; rw [conjLowerUnipotent_mul_integralLevi hk]

theorem K1' (hs : IsSmoothRepresentation₂ w N ρ) {f : Mw w N → ℤ} {F : GLw w N → ℤ} (hE : IsParahoricExtensionOfLeviFunction w N f F) {y : V}
    (hy : y ∈ subgroupFixedVectors (KPw w N) ρ) :
    hk (KPw w N) ρ F y = ∑ μ ∈ hE.hf.2.toFinset, ((f μ.out : ℂ) * (cc μ.out.1 : ℂ)) • eb hs (ρ μ.out.1 y) := by
  rw [K1 hs hE hy, finsum_eq_sum_of_support_subset _ (s := hE.hf.2.toFinset) (fun μ h => by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]; intro e; exact h (by simp [e])),
    map_sum]
  exact Finset.sum_congr rfl fun μ _ => map_smul _ _ _

theorem U_eq (hs : IsSmoothRepresentation₂ w N ρ) {y : V} (hy : y ∈ subgroupFixedVectors (KPw w N) ρ) :
    hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) y = (cc (t0 w N) : ℂ) • eb hs (ρ (t0 w N) y) := by
  rw [K1' hs extends_parahoricDoubleCosetIndicator hy]
  set μ₀ : Mw w N ⧸ KMs := ((t0M w N : Mw w N) : Mw w N ⧸ KMs)
  have hk0 : (t0M w N)⁻¹ * μ₀.out ∈ KMs (w := w) (N := N) := QuotientGroup.eq.mp (QuotientGroup.out_eq' μ₀).symm
  set k : GLw w N := ((t0M w N)⁻¹ * μ₀.out : Mw w N).1
  have hk1 : k ∈ KMg (w := w) (N := N) := mem_integralLeviSubgroup_iff.1 hk0
  have e0 : μ₀.out.1 = t0 w N * k := by
    simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, t0M]; group
  have hf0 : fU w N μ₀.out = 1 := Uf_eq_one_of_exists ⟨1, one_mem _, k, integralLevi_le hk1, t0 w N, t0_isDiagFirstEntryValuation, by rw [e0, one_mul]⟩
  rw [Finset.sum_eq_single μ₀]
  · rw [hf0, e0, cc_mul hk1, Int.cast_one, one_mul, Hk.fix_mul hy _ (integralLevi_le hk1)]
  · intro μ hμ hne
    exact absurd (eq_t0M_of_fU_ne_zero ((Set.Finite.mem_toFinset _).1 hμ)) hne
  · intro h
    exact absurd ((Set.Finite.mem_toFinset _).2 (by
      show fU w N μ₀.out ≠ 0
      rw [hf0]; exact one_ne_zero)) h

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem lt_step {a b : WithZero (Multiplicative ℤ)} (h : a < b) : a ≤ b * WithZero.exp (-1 : ℤ) := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  by_cases ha : a = 0
  · simp [ha]
  · rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at h ⊢
    rw [← WithZero.exp_add, WithZero.exp_le_exp]
    rw [WithZero.exp_lt_exp] at h
    omega

theorem t0_inv : (t0 w N)⁻¹ = LocalHeckeLift.dj 1 (pu w) := by rw [t0, LocalHeckeLift.inv_dj, inv_inv]

theorem weakSlope_mul_t0_inv {m : GLw w N} (hm : SlopeW w N m) (hM : m ∈ Mw w N) : HasWeakSlope (m * (t0 w N)⁻¹) := by
  refine ⟨mul_mem hM (inv_mem uniformizerDiagonal_mem_localLevi), fun i j hi hj => ?_⟩
  have e : ∀ a b : Fin N, (m * (t0 w N)⁻¹).val a b = m.val a b * (if b = 0 then pw w else 1) := fun a b => by
    rw [t0_inv, Units.val_mul, LocalHeckeLift.partialDiagonal_val, mul_diagonal]
    simp only [lt1]
    rfl
  rw [e, e, if_neg hj, if_pos rfl, mul_one, map_mul, valuation_uniformizer₂]
  exact lt_step (hm.2 i j hi hj)

theorem lowerUnipotentAverage_comp_mul_of_hasWeakSlope (hs : IsSmoothRepresentation₂ w N ρ) {a : GLw w N} (ha : HasWeakSlope a) (b : GLw w N) :
    (eb hs ∘ₗ ρ a) * (eb hs ∘ₗ ρ b) = eb hs ∘ₗ ρ (a * b) := by
  ext z
  simp only [Module.End.mul_apply, LinearMap.comp_apply]
  rw [lowerUnipotentAverage_act_average hs (fun q hq => conj_mem_lowerUnipotentParahoric_of_hasWeakSlope ha hq), ← pi_mul]

theorem cc_t0_ne : cc (t0 w N) ≠ 0 := by
  set μ₀ : Mw w N ⧸ KMs := ((t0M w N : Mw w N) : Mw w N ⧸ KMs)
  have hk0 : (t0M w N)⁻¹ * μ₀.out ∈ KMs (w := w) (N := N) := QuotientGroup.eq.mp (QuotientGroup.out_eq' μ₀).symm
  set k : GLw w N := ((t0M w N)⁻¹ * μ₀.out : Mw w N).1
  have hk1 : k ∈ KMg (w := w) (N := N) := mem_integralLeviSubgroup_iff.1 hk0
  have e0 : μ₀.out.1 = t0 w N * k := by
    simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, t0M]; group
  have hf0 : fU w N μ₀.out ≠ 0 := by
    rw [fU, Uf_eq_one_of_exists ⟨1, one_mem _, k, integralLevi_le hk1, t0 w N, t0_isDiagFirstEntryValuation, by rw [e0, one_mul]⟩]; exact one_ne_zero
  haveI := fin_fib extends_parahoricDoubleCosetIndicator μ₀ hf0
  rw [← cc_mul hk1, ← e0, cc]
  exact Nat.card_pos.ne'

section
variable (hs : IsSmoothRepresentation₂ w N ρ) {f : Mw w N → ℤ} {F : GLw w N → ℤ} (hE : IsParahoricExtensionOfLeviFunction w N f F)

def NormalisedUOperator : Module.End ℂ V := (cc (t0 w N) : ℂ) • (eb hs ∘ₗ ρ (t0 w N))
def NormalisedLeviOperator : Module.End ℂ V := ∑ μ ∈ hE.hf.2.toFinset, ((f μ.out : ℂ) * (cc μ.out.1 : ℂ)) • (eb hs ∘ₗ ρ μ.out.1)
def Fh' : Module.End ℂ V := (cc (t0 w N) : ℂ)⁻¹ •
  ∑ μ ∈ hE.hf.2.toFinset, ((f μ.out : ℂ) * (cc μ.out.1 : ℂ)) • (eb hs ∘ₗ ρ (μ.out.1 * (t0 w N)⁻¹))

theorem heckeAction_eq_normalisedLeviOperator {y : V} (hy : y ∈ subgroupFixedVectors (KPw w N) ρ) : hk (KPw w N) ρ F y = NormalisedLeviOperator hs hE y := by
  rw [K1' hs hE hy, NormalisedLeviOperator, LinearMap.sum_apply]; rfl

theorem hkU_eq {y : V} (hy : y ∈ subgroupFixedVectors (KPw w N) ρ) : hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) y = NormalisedUOperator hs y := U_eq hs hy

theorem slopeW_out_of_mem_toFinset {μ : Mw w N ⧸ KMs} (h : μ ∈ hE.hf.2.toFinset) : SlopeW w N μ.out.1 :=
  hE.sl _ ((Set.Finite.mem_toFinset _).1 h)

theorem mul_normalisedUOperator_eq_normalisedLeviOperator : Fh' hs hE * NormalisedUOperator hs = NormalisedLeviOperator hs hE := by
  have c0 : (cc (t0 w N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 cc_t0_ne
  rw [Fh', NormalisedUOperator, smul_mul_smul_comm, inv_mul_cancel₀ c0, one_smul, Finset.sum_mul, NormalisedLeviOperator]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [smul_mul_assoc, lowerUnipotentAverage_comp_mul_of_hasWeakSlope hs (weakSlope_mul_t0_inv (slopeW_out_of_mem_toFinset hE hμ) μ.out.2), inv_mul_cancel_right]

theorem Uh_mul_eq_Fh : NormalisedUOperator hs * Fh' hs hE = NormalisedLeviOperator hs hE := by
  have c0 : (cc (t0 w N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 cc_t0_ne
  rw [Fh', NormalisedUOperator, smul_mul_smul_comm, mul_inv_cancel₀ c0, one_smul, Finset.mul_sum, NormalisedLeviOperator]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [mul_smul_comm, lowerUnipotentAverage_comp_mul_of_hasWeakSlope hs weakSlope_t0, ← mul_assoc, t0_comm μ.out.2, mul_inv_cancel_right]

theorem commute_factor_normalisedUOperator : Commute (Fh' hs hE) (NormalisedUOperator hs) := (mul_normalisedUOperator_eq_normalisedLeviOperator hs hE).trans (Uh_mul_eq_Fh hs hE).symm

theorem Fh_pow_eq_mul_Uh_pow (k : ℕ) : NormalisedLeviOperator hs hE ^ k = Fh' hs hE ^ k * NormalisedUOperator hs ^ k := by
  rw [← mul_normalisedUOperator_eq_normalisedLeviOperator hs hE, (commute_factor_normalisedUOperator hs hE).mul_pow]

theorem commute_normalisedLevi_normalisedUOperator : Commute (NormalisedLeviOperator hs hE) (NormalisedUOperator hs) := by
  rw [← mul_normalisedUOperator_eq_normalisedLeviOperator hs hE]; exact (commute_factor_normalisedUOperator hs hE).mul_left (Commute.refl _)

end

theorem pow_on {A B : Module.End ℂ V} {W : Submodule ℂ V} (h : ∀ x ∈ W, A x = B x) (hW : ∀ x ∈ W, A x ∈ W)
    (k : ℕ) : ∀ x ∈ W, (A ^ k) x = (B ^ k) x ∧ (A ^ k) x ∈ W := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    obtain ⟨e1, e2⟩ := ih x hx
    refine ⟨by rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h _ e2, e1], ?_⟩
    rw [pow_succ', Module.End.mul_apply]; exact hW _ e2

theorem L1_12 (hs : IsSmoothRepresentation₂ w N ρ) {f : Mw w N → ℤ} {F : GLw w N → ℤ} (hE : IsParahoricExtensionOfLeviFunction w N f F) :
    (∀ x ∈ subgroupFixedVectors (KPw w N) ρ, hk (KPw w N) ρ F (hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) x) =
      hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) (hk (KPw w N) ρ F x)) ∧
    ∀ x ∈ subgroupFixedVectors (KPw w N) ρ, ∀ k : ℕ, (hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) ^ k) x = 0 → (hk (KPw w N) ρ F ^ k) x = 0 := by
  have hU := extends_parahoricDoubleCosetIndicator (w := w) (N := N).hF
  refine ⟨fun x hx => ?_, fun x hx k h => ?_⟩
  · rw [heckeAction_eq_normalisedLeviOperator hs hE (Hk.heckeOperator_mem_fixedVectors₃ hU hx), hkU_eq hs hx, hkU_eq hs (Hk.heckeOperator_mem_fixedVectors₃ hE.hF hx), heckeAction_eq_normalisedLeviOperator hs hE hx,
      ← Module.End.mul_apply, ← Module.End.mul_apply, (commute_normalisedLevi_normalisedUOperator hs hE).eq]
  · obtain ⟨e1, -⟩ := pow_on (fun x hx => hkU_eq hs hx) (fun x hx => Hk.heckeOperator_mem_fixedVectors₃ hU hx) k x hx
    obtain ⟨e2, -⟩ := pow_on (fun x hx => heckeAction_eq_normalisedLeviOperator hs hE hx) (fun x hx => Hk.heckeOperator_mem_fixedVectors₃ hE.hF hx) k x hx
    rw [e2, Fh_pow_eq_mul_Uh_pow, Module.End.mul_apply, ← e1, h, map_zero]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem exists_small (a : WithZero (Multiplicative ℤ)) : ∃ s₀ : ℕ, ∀ s ≥ s₀, a * WithZero.exp (-(s : ℤ)) < 1 := by
  by_cases ha : a = 0
  · exact ⟨0, fun s _ => by simp [ha]⟩
  · refine ⟨(WithZero.log a + 1).toNat, fun s hs => ?_⟩
    rw [← WithZero.exp_log ha, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    have := Int.self_le_toNat (WithZero.log a + 1)
    have : ((WithZero.log a + 1).toNat : ℤ) ≤ s := by exact_mod_cast hs
    omega

theorem t0_pow_mem (s : ℕ) : t0 w N ^ s ∈ Mw w N := pow_mem uniformizerDiagonal_mem_localLevi s

theorem t0_pow_val (s : ℕ) : t0 w N ^ s = LocalHeckeLift.dj 1 (((pu w)⁻¹) ^ s) := by rw [t0, firstDiagonal_pow]

theorem t0_conj (s : ℕ) (y : Fin N → Ew E w) :
    t0 w N ^ s * nbar y * (t0 w N ^ s)⁻¹ = nbar (fun i => y i * (pw w) ^ s) := by
  rw [conj_nbar (t0_pow_mem s)]
  refine Units.ext ?_
  rw [nbar_val, nbar_val]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [lowerColumnMatrix, of_apply]
  split_ifs with h
  · obtain ⟨rfl, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [t0_pow_val, firstDiagonal_val, if_pos rfl, if_neg hi, one_mul, if_neg hi, LocalHeckeLift.inv_dj, firstDiagonal_val,
        if_pos rfl, if_pos rfl]
      simp [pu]
    · intro k _ hk
      rw [t0_pow_val, firstDiagonal_val, if_neg (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rfl

theorem contract (m : GLw w N) (hm : m ∈ Mw w N) (y : Fin N → Ew E w) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, (t0 w N ^ s * m) * nbar y * (t0 w N ^ s * m)⁻¹ ∈ LowerUnipotentParahoric (w := w) (N := N) := by
  obtain ⟨y', hy'⟩ : ∃ y', m * nbar y * m⁻¹ = nbar y' := ⟨_, conj_nbar hm y⟩
  choose s₁ hs₁ using fun i => exists_small (Valued.v (y' i))
  refine ⟨Finset.univ.sup s₁, fun s hs => ?_⟩
  have e : (t0 w N ^ s * m) * nbar y * (t0 w N ^ s * m)⁻¹ = t0 w N ^ s * nbar y' * (t0 w N ^ s)⁻¹ := by
    rw [← hy']; group
  rw [e, t0_conj]
  refine mem_lowerUnipotentParahoric_iff.2 ⟨_, fun i _ => ?_, rfl⟩
  have := hs₁ i s (le_trans (Finset.le_sup (Finset.mem_univ i)) hs)
  rw [map_mul, map_pow, valuation_uniformizer₂, ← WithZero.exp_nsmul]
  have e2 : s • (-1 : ℤ) = -(s : ℤ) := by simp
  rwa [e2]

theorem nbar_of_rad {g : GLw w N} (h : g ∈ SymplecticTransfer.unipotentRadicalGL (-nu N) (Ew E w)) : g ∈ Nbg := by
  refine mem_Nbg.2 fun i j hij => ?_
  have := SymplecticTransfer.mem_unipotentRadicalGL.1 h i j (by
    rw [Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff]
    by_contra hc
    exact hij ⟨(nu_lt.1 (not_le.1 hc)).2, (nu_lt.1 (not_le.1 hc)).1⟩)
  rw [this, one_apply]

theorem iwasawa (g : GLw w N) : ∃ y : Fin N → Ew E w, ∃ m ∈ Mw w N, ∃ k ∈ KOs w N, g = nbar y * m * k := by
  obtain ⟨p, k, hp, hk, rfl⟩ := LocalHarmonicAnalysis.Jac.iwasawa_parabolicGL (v := w) (-nu N) g
  obtain ⟨l, hl, -, -, hr⟩ := LocalHarmonicAnalysis.Jac.exists_lev hp
  rw [LocalHarmonicAnalysis.Jac.weightLeviGL_neg, ← localLevi_eq_levGL] at hl
  obtain ⟨y, hy⟩ := nbar_of_rad hr
  refine ⟨y, l, hl, k, by rw [← LocalHeckeLift.kos_eq] at *; exact hk, ?_⟩
  rw [hy]; group

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem transpose_mem_localLevi {m : GLw w N} (hm : m ∈ Mw w N) : LocalHeckeLift.tr m ∈ Mw w N :=
  mem_localLevi_iff.2 fun i hi => ⟨by rw [LocalHeckeLift.tr_val]; exact (mem_localLevi_iff.1 hm i hi).2, by rw [LocalHeckeLift.tr_val]; exact (mem_localLevi_iff.1 hm i hi).1⟩

theorem transpose_mem_integralLevi {k : GLw w N} (hk : k ∈ KMg (w := w) (N := N)) : LocalHeckeLift.tr k ∈ KMg (w := w) (N := N) :=
  ⟨transpose_mem_localLevi hk.1, LocalHeckeLift.tr_mem hk.2⟩

theorem transpose_torusElement (μ : Fin N → ℤ) : LocalHeckeLift.tr (LocalHarmonicAnalysis.Jac.tG w μ) = LocalHarmonicAnalysis.Jac.tG w μ :=
  Units.ext (by rw [LocalHeckeLift.tr_val, LocalHarmonicAnalysis.Jac.uniformizerTorus_val, diagonal_transpose])

theorem cartan_M {m : GLw w N} (hm : m ∈ Mw w N) : ∃ k ∈ KMg (w := w) (N := N), ∃ k' ∈ KMg (w := w) (N := N),
    LocalHeckeLift.tr m = k * m * k' := by
  let D := LocalHarmonicAnalysis.Jac.glD (v := w) (ι := Fin N)
  have hL : ∀ {g : GLw w N}, g ∈ D.L (nu N) ↔ g ∈ Mw w N := fun {g} => by
    rw [localLevi_eq_levGL]; rfl
  have hK : ∀ g : D.L (nu N), g ∈ (D.levi (nu N) trivial).K ↔ g.1 ∈ KMg (w := w) (N := N) := fun g => by
    constructor
    · intro h; exact ⟨hL.1 g.2, by rw [LocalHeckeLift.kos_eq]; exact h⟩
    · intro h; have := h.2; rw [LocalHeckeLift.kos_eq] at this; exact this
  obtain ⟨k, hk, μ, hμ, k', hk', e⟩ := (D.levi (nu N) trivial).cartan ⟨m, hL.2 hm⟩
  have ht : (((D.levi (nu N) trivial).t μ : D.L (nu N)) : GLw w N) = LocalHarmonicAnalysis.Jac.tG w μ :=
    (D.levi (nu N) trivial).φ_t hμ
  have em : m = k.1 * LocalHarmonicAnalysis.Jac.tG w μ * k'.1 := by
    have := congrArg Subtype.val e
    simpa [ht] using this
  have hk1 := (hK k).1 hk
  have hk2 := (hK k').1 hk'
  refine ⟨LocalHeckeLift.tr k'.1 * k.1⁻¹, mul_mem (transpose_mem_integralLevi hk2) (inv_mem hk1), k'.1⁻¹ * LocalHeckeLift.tr k.1,
    mul_mem (inv_mem hk2) (transpose_mem_integralLevi hk1), ?_⟩
  conv_lhs => rw [em]
  rw [LocalHeckeLift.tr_mul, LocalHeckeLift.tr_mul, transpose_torusElement]
  conv_rhs => rw [em]
  group

def trM (m : Mw w N) : Mw w N := ⟨LocalHeckeLift.tr m.1, transpose_mem_localLevi m.2⟩

theorem hecke_comm_M {φ ψ : Mw w N → ℤ} (hφ : HFn (KMs (w := w) (N := N)) φ) (hψ : HFn (KMs (w := w) (N := N)) ψ) :
    conv (KMs (w := w) (N := N)) φ ψ = conv (KMs (w := w) (N := N)) ψ φ := by
  refine LocalHeckeLift.gelfand trM (fun x y => Subtype.ext (LocalHeckeLift.tr_mul _ _)) (fun x => Subtype.ext (LocalHeckeLift.tr_tr _))
    (fun k hk => mem_integralLeviSubgroup_iff.2 (transpose_mem_integralLevi (mem_integralLeviSubgroup_iff.1 hk))) (fun g => ?_) hφ hψ
  obtain ⟨k, hk, k', hk', e⟩ := cartan_M g.2
  exact ⟨⟨k, hk.1⟩, mem_integralLeviSubgroup_iff.2 hk, ⟨k', hk'.1⟩, mem_integralLeviSubgroup_iff.2 hk', Subtype.ext e⟩

def rM (ρ : GLw w N →* Module.End ℂ V) : Mw w N →* Module.End ℂ V := ρ.comp (Mw w N).subtype

theorem hk_comm_levi {φ ψ : Mw w N → ℤ} (hφ : HFn (KMs (w := w) (N := N)) φ) (hψ : HFn (KMs (w := w) (N := N)) ψ)
    {x : V} (hx : x ∈ subgroupFixedVectors (KMs (w := w) (N := N)) (rM ρ)) :
    hk KMs (rM ρ) φ (hk KMs (rM ρ) ψ x) = hk KMs (rM ρ) ψ (hk KMs (rM ρ) φ x) := by
  rw [← Hk.heckeOperator_conv hφ hψ hx, ← Hk.heckeOperator_conv hψ hφ hx, hecke_comm_M hφ hψ]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {A A' : Type} [Group A] [Group A']

theorem out_mul_eq {L : Subgroup A} (g : A) : ∃ l ∈ L, ((g : A ⧸ L)).out = g * l :=
  ⟨g⁻¹ * ((g : A ⧸ L)).out, QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm, by group⟩

theorem sum_tower {L₁ L₂ : Subgroup A} (hle : L₁ ≤ L₂) [Finite (L₂ ⧸ L₁.subgroupOf L₂)] (h : A → ℤ)
    (hinv : ∀ a, ∀ l ∈ L₂, h (a * l) = h a) (hs : {b : A ⧸ L₂ | h b.out ≠ 0}.Finite) :
    ∑ᶠ a : A ⧸ L₁, h a.out = (Nat.card (L₂ ⧸ L₁.subgroupOf L₂) : ℤ) * ∑ᶠ b : A ⧸ L₂, h b.out := by
  let e := Subgroup.quotientEquivProdOfLE hle
  have hfst : ∀ a : A ⧸ L₁, h a.out = h (e a).1.out := fun a => by
    obtain ⟨l, hl, e1⟩ : ∃ l ∈ L₂, (e a).1.out = a.out * l := by
      have : (e a).1 = ((a.out : A) : A ⧸ L₂) := by
        have : a = ((a.out : A) : A ⧸ L₁) := (QuotientGroup.out_eq' a).symm
        conv_lhs => rw [this]
        rfl
      rw [this]; exact out_mul_eq _
    rw [e1, hinv _ _ hl]
  have : ∑ᶠ a : A ⧸ L₁, h a.out = ∑ᶠ p : (A ⧸ L₂) × (L₂ ⧸ L₁.subgroupOf L₂), h p.1.out := by
    rw [← finsum_comp_equiv e]
    exact finsum_congr hfst
  rw [this, finsum_curry _ ?_]
  · have := Fintype.ofFinite (L₂ ⧸ L₁.subgroupOf L₂)
    simp only [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card, mul_finsum]
  · exact (hs.prod Set.finite_univ).subset fun p hp => ⟨hp, trivial⟩

theorem sum_iso (θ : A ≃* A') {L₁ : Subgroup A} {L₂ : Subgroup A'} (hL : L₁.map θ.toMonoidHom = L₂)
    (h : A → ℤ) (h' : A' → ℤ) (hh : ∀ a, h' (θ a) = h a) (hinv : ∀ a, ∀ l ∈ L₁, h (a * l) = h a) :
    ∑ᶠ a : A ⧸ L₁, h a.out = ∑ᶠ b : A' ⧸ L₂, h' b.out := by
  have hmem : ∀ x y : A, x⁻¹ * y ∈ L₁ ↔ (θ x)⁻¹ * θ y ∈ L₂ := fun x y => by
    rw [← hL, ← map_inv, ← map_mul]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨z, hz, e⟩; rw [← θ.injective e]; exact hz
  let e : A ⧸ L₁ ≃ A' ⧸ L₂ := Quotient.congr θ.toEquiv fun x y => by
    show QuotientGroup.leftRel L₁ x y ↔ QuotientGroup.leftRel L₂ (θ x) (θ y)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]; exact hmem x y
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun a => ?_
  have he : e a = ((θ a.out : A') : A' ⧸ L₂) := by
    have : a = ((a.out : A) : A ⧸ L₁) := (QuotientGroup.out_eq' a).symm
    conv_lhs => rw [this]
    rfl
  obtain ⟨l, hl, e1⟩ := out_mul_eq (L := L₂) (θ a.out)
  rw [he, e1]
  rw [← hL] at hl
  obtain ⟨l₁, hl₁, rfl⟩ := hl
  have : θ a.out * θ.toMonoidHom l₁ = θ (a.out * l₁) := by simp
  rw [this, hh, hinv _ _ hl₁]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

def mo (g : GLw w N) : Mw w N :=
  ⟨(iwasawa g).choose_spec.choose, (iwasawa g).choose_spec.choose_spec.1⟩
def yo (g : GLw w N) : Fin N → Ew E w := (iwasawa g).choose
def iwasawaChosenFactor (g : GLw w N) : GLw w N := (iwasawa g).choose_spec.choose_spec.2.choose

theorem ko_mem_KOs (g : GLw w N) : iwasawaChosenFactor g ∈ KOs w N := (iwasawa g).choose_spec.choose_spec.2.choose_spec.1
theorem eq_nbar_mul_mo_mul_ko_via_iwasawa (g : GLw w N) : g = nbar (yo g) * (mo g).1 * iwasawaChosenFactor g :=
  (iwasawa g).choose_spec.choose_spec.2.choose_spec.2

theorem iwasawa_levi_unique {y₁ y₂ : Fin N → Ew E w} {m₁ m₂ k₁ k₂ : GLw w N} (h1 : m₁ ∈ Mw w N) (h2 : m₂ ∈ Mw w N)
    (hk₁ : k₁ ∈ KOs w N) (hk₂ : k₂ ∈ KOs w N) (e : nbar y₁ * m₁ * k₁ = nbar y₂ * m₂ * k₂) :
    m₂⁻¹ * m₁ ∈ KMg (w := w) (N := N) := by
  refine levi_mem_KMg_of_mem_KO h1 h2 (-y₂ + y₁) ?_
  have : m₂⁻¹ * nbar (-y₂ + y₁) * m₁ = k₂ * k₁⁻¹ := by
    rw [nbar_add, nbar_neg]
    have e' : nbar y₁ * m₁ = nbar y₂ * m₂ * k₂ * k₁⁻¹ := by rw [← e]; group
    calc m₂⁻¹ * ((nbar y₂)⁻¹ * nbar y₁) * m₁ = m₂⁻¹ * (nbar y₂)⁻¹ * (nbar y₁ * m₁) := by group
      _ = _ := by rw [e']; group
  rw [this]; exact (LocalHeckeLift.mem_kos _).1 (mul_mem hk₂ (inv_mem hk₁))

def mq (g : GLw w N) : Mw w N ⧸ KMs := ((mo g : Mw w N) : Mw w N ⧸ KMs)

theorem iwasawaLeviClass_eq {y : Fin N → Ew E w} {m k : GLw w N} (hm : m ∈ Mw w N) (hk : k ∈ KOs w N) :
    mq (nbar y * m * k) = ((⟨m, hm⟩ : Mw w N) : Mw w N ⧸ KMs) := by
  rw [mq, QuotientGroup.eq]
  refine mem_integralLeviSubgroup_iff.2 ?_
  have := iwasawa_levi_unique (mo (nbar y * m * k)).2 hm (ko_mem_KOs _) hk (eq_nbar_mul_mo_mul_ko_via_iwasawa _).symm
  have e : ((mo (nbar y * m * k))⁻¹ * ⟨m, hm⟩ : Mw w N).1 = (m⁻¹ * (mo (nbar y * m * k)).1)⁻¹ := by
    simp
  rw [e]; exact inv_mem this

def oppositeConstantTerm (B : GLw w N → ℤ) (m : Mw w N) : ℤ :=
  ∑ᶠ δ : GLw w N ⧸ KOs w N, if mq δ.out = ((m : Mw w N) : Mw w N ⧸ KMs) then B δ.out else 0

def IntegralLowerUnipotent : Subgroup (GLw w N) := Nbg ⊓ KOs w N
def Lam (m : GLw w N) : Subgroup (GLw w N) := (IntegralLowerUnipotent (w := w) (N := N)).map (MulAut.conj m).toMonoidHom
def Lam' (m : GLw w N) : Subgroup (GLw w N) := (NOg (w := w) (N := N)).map (MulAut.conj m).toMonoidHom

theorem mem_map_conj {S : Subgroup (GLw w N)} {m g : GLw w N} :
    g ∈ S.map (MulAut.conj m).toMonoidHom ↔ m⁻¹ * g * m ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hx
  · intro h; exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem levi_conj_mem_lowerUnipotentGroup {m g : GLw w N} (hm : m ∈ Mw w N) (hg : g ∈ Nbg) : m * g * m⁻¹ ∈ Nbg := by
  obtain ⟨y, rfl⟩ := hg
  rw [conj_nbar hm]; exact ⟨_, rfl⟩

theorem levi_conj_mem_upperUnipotentGroup {m g : GLw w N} (hm : m ∈ Mw w N) (hg : g ∈ Nug) : m * g * m⁻¹ ∈ Nug := by
  obtain ⟨y, rfl⟩ := hg
  have := levi_conj_upperUnipotent (inv_mem hm) y
  rw [inv_inv] at this
  rw [this]; exact ⟨_, rfl⟩

variable {T : GLw w N → ℤ}

theorem T_r (hT : ∀ a ∈ KOs w N, ∀ g, T (g * a) = T g) (g : GLw w N) :
    T (g : GLw w N ⧸ KOs w N).out = T g := by
  obtain ⟨l, hl, e⟩ := out_mul_eq (L := KOs w N) g
  rw [e, hT _ hl]

theorem oppositeConstantTerm_eq_finsum (hT : ∀ a ∈ KOs w N, ∀ g, T (g * a) = T g) (m : Mw w N) :
    oppositeConstantTerm T m = ∑ᶠ a : Nbg (w := w) (N := N) ⧸ (Lam m.1).subgroupOf Nbg, T (a.out.1 * m.1) := by
  let ι : Nbg (w := w) (N := N) ⧸ (Lam m.1).subgroupOf Nbg → GLw w N ⧸ KOs w N := fun a => ((a.out.1 * m.1 : GLw w N) : _)
  have hι : Function.Injective ι := fun a b e => by
    have h1 : (a.out.1 * m.1)⁻¹ * (b.out.1 * m.1) ∈ KOs w N := QuotientGroup.eq.mp e
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    refine Subgroup.mem_subgroupOf.2 (mem_map_conj.2 ?_)
    have : m.1⁻¹ * ((a.out⁻¹ * b.out : Nbg (w := w) (N := N)) : GLw w N) * m.1 = (a.out.1 * m.1)⁻¹ * (b.out.1 * m.1) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [this]
    exact ⟨by
      have := levi_conj_mem_lowerUnipotentGroup (inv_mem m.2) (mul_mem (inv_mem a.out.2) b.out.2)
      rw [inv_inv] at this
      have e2 : (a.out.1 * m.1)⁻¹ * (b.out.1 * m.1) = m.1⁻¹ * (a.out.1⁻¹ * b.out.1) * m.1 := by group
      rw [e2]; exact this, h1⟩
  have hR : Set.range ι = {δ | mq δ.out = ((m : Mw w N) : Mw w N ⧸ KMs)} := by
    ext δ
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨y, hy⟩ := a.out.2
      obtain ⟨l, hl, e⟩ := out_mul_eq (L := KOs w N) (a.out.1 * m.1)
      simp only [ι]
      rw [e, ← hy, iwasawaLeviClass_eq m.2 hl]
    · intro h
      obtain ⟨k, hk⟩ : ∃ k : Mw w N, (mo δ.out) = m * k ∧ k ∈ KMs (w := w) (N := N) := ⟨m⁻¹ * mo δ.out, by group,
        QuotientGroup.eq.mp h.symm⟩
      let a : Nbg (w := w) (N := N) ⧸ (Lam m.1).subgroupOf Nbg := ((⟨nbar (yo δ.out), ⟨_, rfl⟩⟩ : Nbg (w := w) (N := N)) : _)
      refine ⟨a, ?_⟩
      obtain ⟨⟨l, hl⟩, hl', e⟩ := out_mul_eq (L := (Lam m.1).subgroupOf Nbg) (⟨nbar (yo δ.out), ⟨_, rfl⟩⟩ : Nbg (w := w) (N := N))
      have hl2 : m.1⁻¹ * l * m.1 ∈ KOs w N := (mem_map_conj.1 (Subgroup.mem_subgroupOf.1 hl')).2
      rw [← QuotientGroup.out_eq' δ, QuotientGroup.eq]
      have eo : a.out.1 = nbar (yo δ.out) * l := by
        have := congrArg Subtype.val e; simpa using this
      have h3 := eq_nbar_mul_mo_mul_ko_via_iwasawa δ.out
      have hk2 : (mo δ.out).1 = m.1 * k.1 := by rw [hk.1]; rfl
      rw [eo]
      have h3' : δ.out = nbar (yo δ.out) * (m.1 * k.1) * iwasawaChosenFactor δ.out := by rw [← hk2]; exact h3
      have hkδ := ko_mem_KOs δ.out
      generalize yo δ.out = yδ at h3' ⊢
      generalize iwasawaChosenFactor δ.out = kδ at h3' hkδ
      have : (nbar yδ * l * m.1)⁻¹ * δ.out = (m.1⁻¹ * l * m.1)⁻¹ * (k.1 * kδ) := by
        rw [h3']; group
      rw [this]
      exact mul_mem (inv_mem hl2) (mul_mem (mem_integralLeviSubgroup_iff.1 hk.2).2 hkδ)
  have key : ∀ a, T (a.out.1 * m.1) = T (ι a).out := fun a => (T_r hT _).symm
  rw [oppositeConstantTerm]
  simp_rw [key]
  rw [← finsum_mem_range hι (f := fun δ => T δ.out), hR]
  rw [finsum_mem_def]
  refine finsum_congr fun δ => ?_
  simp only [Set.indicator_apply, Set.mem_setOf_eq]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem mem_Nug {g : GLw w N} : g ∈ Nug ↔ IsUniW w N g := by
  constructor
  · rintro ⟨x, rfl⟩ i j h
    have h' : ¬ (i = 0 ∧ j ≠ 0) := by tauto
    rw [upperUnipotent_apply, if_neg h', add_zero]
  · intro h
    refine ⟨fun j => g.val 0 j, Units.ext (Matrix.ext fun i j => ?_)⟩
    rw [upperUnipotent_apply]
    by_cases e : i = 0 ∧ j ≠ 0
    · obtain ⟨rfl, hj⟩ := e
      rw [if_neg (Ne.symm hj), if_pos ⟨rfl, hj⟩, zero_add]
    · rw [if_neg e, add_zero, h i j (by tauto)]

theorem lowerUnipotentGroup_mul_comm {a b : GLw w N} (ha : a ∈ Nbg) (hb : b ∈ Nbg) : a * b = b * a := by
  obtain ⟨y, rfl⟩ := ha; obtain ⟨y', rfl⟩ := hb
  rw [← nbar_add, ← nbar_add, add_comm]
theorem upperUnipotentGroup_mul_comm {a b : GLw w N} (ha : a ∈ Nug) (hb : b ∈ Nug) : a * b = b * a := by
  obtain ⟨y, rfl⟩ := ha; obtain ⟨y', rfl⟩ := hb
  rw [← upperUnipotent_add, ← upperUnipotent_add, add_comm]

theorem tr_nbar (y : Fin N → Ew E w) : LocalHeckeLift.tr (nbar y) = upperUnipotentUnit y := Units.ext (by
  rw [LocalHeckeLift.tr_val, nbar_val, upperUnipotent_val, transpose_add, transpose_one]
  congr 1)

theorem transpose_upperUnipotent (x : Fin N → Ew E w) : LocalHeckeLift.tr (upperUnipotentUnit x) = nbar x := by
  rw [← tr_nbar, LocalHeckeLift.tr_tr]

theorem transpose_mem_upperUnipotentGroup {a : GLw w N} (h : a ∈ Nbg) : LocalHeckeLift.tr a ∈ Nug := by
  obtain ⟨y, rfl⟩ := h; rw [tr_nbar]; exact ⟨y, rfl⟩
theorem transpose_mem_lowerUnipotentGroup {a : GLw w N} (h : a ∈ Nug) : LocalHeckeLift.tr a ∈ Nbg := by
  obtain ⟨y, rfl⟩ := h; rw [transpose_upperUnipotent]; exact ⟨y, rfl⟩

variable {T : GLw w N → ℤ}

theorem T_tr (hT : HFn (KOs w N) T) (g : GLw w N) : T (LocalHeckeLift.tr g) = T g := by
  obtain ⟨k, hk, k', hk', e⟩ := LocalHeckeLift.transpose_mem_doubleCoset₂ g
  rw [e, (hT.1 k' hk' _).2, (hT.1 k hk _).1]

theorem cos_inj {A L : Subgroup (GLw w N)} {m : GLw w N}
    (hL : ∀ a ∈ A, ∀ b ∈ A, (a * m)⁻¹ * (b * m) ∈ KOs w N → a⁻¹ * b ∈ L) :
    Function.Injective (fun x : A ⧸ L.subgroupOf A => ((x.out.1 * m : GLw w N) : GLw w N ⧸ KOs w N)) := fun a b e => by
  have h1 : (a.out.1 * m)⁻¹ * (b.out.1 * m) ∈ KOs w N := QuotientGroup.eq.mp e
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
  exact Subgroup.mem_subgroupOf.2 (by simpa using hL _ a.out.2 _ b.out.2 h1)

theorem cos_fin {A L : Subgroup (GLw w N)} {m : GLw w N} (hT : HFn (KOs w N) T)
    (hL : ∀ a ∈ A, ∀ b ∈ A, (a * m)⁻¹ * (b * m) ∈ KOs w N → a⁻¹ * b ∈ L) :
    {x : A ⧸ L.subgroupOf A | T (x.out.1 * m) ≠ 0}.Finite := by
  refine (hT.2.preimage (f := fun x : A ⧸ L.subgroupOf A => ((x.out.1 * m : GLw w N) : GLw w N ⧸ KOs w N))
    ((cos_inj hL).injOn)).subset fun x hx => ?_
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  rw [T_r (fun a ha g => (hT.1 a ha g).2)]
  exact hx

theorem inv_mul_mem_of_lowerUnipotent_mul_levi_integral {m : GLw w N} (hm : m ∈ Mw w N) (a : GLw w N) (ha : a ∈ Nbg) (b : GLw w N) (hb : b ∈ Nbg)
    (h : (a * m)⁻¹ * (b * m) ∈ KOs w N) : a⁻¹ * b ∈ Lam m := by
  refine mem_map_conj.2 ?_
  have e : m⁻¹ * (a⁻¹ * b) * m = (a * m)⁻¹ * (b * m) := by group
  rw [e]
  refine ⟨?_, h⟩
  have := levi_conj_mem_lowerUnipotentGroup (inv_mem hm) (mul_mem (inv_mem ha) hb)
  rw [inv_inv] at this
  rwa [show (a * m)⁻¹ * (b * m) = m⁻¹ * (a⁻¹ * b) * m by group]

theorem nu_inj {m : GLw w N} (hm : m ∈ Mw w N) (a : GLw w N) (ha : a ∈ Nug) (b : GLw w N) (hb : b ∈ Nug)
    (h : (a * m)⁻¹ * (b * m) ∈ KOs w N) : a⁻¹ * b ∈ Lam' m := by
  refine mem_map_conj.2 ?_
  have e : m⁻¹ * (a⁻¹ * b) * m = (a * m)⁻¹ * (b * m) := by group
  rw [e]
  refine ⟨?_, h⟩
  have := levi_conj_mem_upperUnipotentGroup (inv_mem hm) (mul_mem (inv_mem ha) hb)
  rw [inv_inv] at this
  rwa [show (a * m)⁻¹ * (b * m) = m⁻¹ * (a⁻¹ * b) * m by group]

theorem localConstantTerm_eq_finsum (hT : ∀ a ∈ KOs w N, ∀ g, T (g * a) = T g) (m : Mw w N) :
    ctW w N T m.1 = ∑ᶠ b : Nug (w := w) (N := N) ⧸ (Lam' m.1).subgroupOf Nug, T (b.out.1 * m.1) := by
  let ι : Nug (w := w) (N := N) ⧸ (Lam' m.1).subgroupOf Nug → GLw w N ⧸ KOs w N := fun b => ((b.out.1 * m.1 : GLw w N) : _)
  have hι : Function.Injective ι := cos_inj (nu_inj m.2)
  have hR : Set.range ι = {δ | ∃ n, IsUniW w N n ∧ ((n * m.1 : GLw w N) : GLw w N ⧸ KOs w N) = δ} := by
    ext δ
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨b.out.1, mem_Nug.1 b.out.2, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      let b : Nug (w := w) (N := N) ⧸ (Lam' m.1).subgroupOf Nug := ((⟨n, mem_Nug.2 hn⟩ : Nug (w := w) (N := N)) : _)
      refine ⟨b, ?_⟩
      obtain ⟨⟨l, hl⟩, hl', e⟩ := out_mul_eq (L := (Lam' m.1).subgroupOf Nug) (⟨n, mem_Nug.2 hn⟩ : Nug (w := w) (N := N))
      have hl2 : m.1⁻¹ * l * m.1 ∈ KOs w N := (mem_map_conj.1 (Subgroup.mem_subgroupOf.1 hl')).2
      have eo : b.out.1 = n * l := by have := congrArg Subtype.val e; simpa using this
      simp only [ι]
      rw [QuotientGroup.eq, eo]
      have : (n * l * m.1)⁻¹ * (n * m.1) = (m.1⁻¹ * l * m.1)⁻¹ := by group
      rw [this]; exact inv_mem hl2
  have key : ∀ b, T (b.out.1 * m.1) = T (ι b).out := fun b => (T_r hT _).symm
  rw [ctW]
  simp_rw [key]
  rw [← finsum_mem_range hι (f := fun δ => T δ.out), hR, finsum_mem_def]
  refine finsum_congr fun δ => ?_
  simp only [Set.indicator_apply, Set.mem_setOf_eq]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

def thetaE (p : GLw w N) (hp : p ∈ Mw w N) : Nbg (w := w) (N := N) ≃* Nug (w := w) (N := N) where
  toFun a := ⟨p * LocalHeckeLift.tr a.1 * p⁻¹, levi_conj_mem_upperUnipotentGroup hp (transpose_mem_upperUnipotentGroup a.2)⟩
  invFun b := ⟨LocalHeckeLift.tr (p⁻¹ * b.1 * p), transpose_mem_lowerUnipotentGroup (by simpa using levi_conj_mem_upperUnipotentGroup (inv_mem hp) b.2)⟩
  left_inv a := Subtype.ext (by
    show LocalHeckeLift.tr (p⁻¹ * (p * LocalHeckeLift.tr a.1 * p⁻¹) * p) = a.1
    rw [show p⁻¹ * (p * LocalHeckeLift.tr a.1 * p⁻¹) * p = LocalHeckeLift.tr a.1 by group, LocalHeckeLift.tr_tr])
  right_inv b := Subtype.ext (by
    show p * LocalHeckeLift.tr (LocalHeckeLift.tr (p⁻¹ * b.1 * p)) * p⁻¹ = b.1
    rw [LocalHeckeLift.tr_tr]; group)
  map_mul' a b := Subtype.ext (by
    show p * LocalHeckeLift.tr (a.1 * b.1) * p⁻¹ = (p * LocalHeckeLift.tr a.1 * p⁻¹) * (p * LocalHeckeLift.tr b.1 * p⁻¹)
    rw [LocalHeckeLift.tr_mul, upperUnipotentGroup_mul_comm (transpose_mem_upperUnipotentGroup b.2) (transpose_mem_upperUnipotentGroup a.2)]; group)

theorem thetaE_val (p : GLw w N) (hp : p ∈ Mw w N) (a : Nbg (w := w) (N := N)) :
    (thetaE p hp a).1 = p * LocalHeckeLift.tr a.1 * p⁻¹ := rfl

theorem lam_le (m : GLw w N) (hm : m ∈ Mw w N) : Lam m ≤ Nbg := fun g hg => by
  obtain ⟨x, hx, rfl⟩ := hg
  simpa [MulAut.conj_apply] using levi_conj_mem_lowerUnipotentGroup hm hx.1

theorem lam'_le (m : GLw w N) (hm : m ∈ Mw w N) : Lam' m ≤ Nug := fun g hg => by
  obtain ⟨x, hx, rfl⟩ := hg
  simpa [MulAut.conj_apply] using levi_conj_mem_upperUnipotentGroup hm hx.1

variable {T : GLw w N → ℤ}

theorem star_eq (hT : HFn (KOs w N) T) (m : Mw w N) (W : Subgroup (GLw w N)) (hWN : W ≤ Nbg) (hW1 : W ≤ Lam m.1)
    (hW2 : W ≤ IntegralLowerUnipotent) (hX : W.relIndex (Lam m.1) ≠ 0) (hY : W.relIndex IntegralLowerUnipotent ≠ 0) :
    (W.relIndex (Lam m.1) : ℤ) * oppositeConstantTerm T m = (W.relIndex IntegralLowerUnipotent : ℤ) * ctW w N T m.1 := by
  have hTr : ∀ a ∈ KOs w N, ∀ g, T (g * a) = T g := fun a ha g => (hT.1 a ha g).2
  obtain ⟨k₁, hk₁, k₂, hk₂, etr⟩ := cartan_M m.2
  set p : GLw w N := m.1 * k₂ with hp_def
  have hp : p ∈ Mw w N := mul_mem m.2 hk₂.1
  set θ := thetaE p hp
  set Ws := W.subgroupOf Nbg
  set Ls := (Lam m.1).subgroupOf (Nbg (w := w) (N := N))
  set Bs := (IntegralLowerUnipotent (w := w) (N := N)).subgroupOf (Nbg (w := w) (N := N))
  set L's := (Lam' m.1).subgroupOf (Nug (w := w) (N := N))
  set W's := Ws.map θ.toMonoidHom
  have hWL : Ws ≤ Ls := fun a ha => Subgroup.mem_subgroupOf.2 (hW1 (Subgroup.mem_subgroupOf.1 ha))
  have hWB : Ws ≤ Bs := fun a ha => Subgroup.mem_subgroupOf.2 (hW2 (Subgroup.mem_subgroupOf.1 ha))
  have hBL : Bs.map θ.toMonoidHom = L's := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine Subgroup.mem_subgroupOf.2 (mem_map_conj.2 ?_)
      have ha' : a.1 ∈ IntegralLowerUnipotent (w := w) (N := N) := Subgroup.mem_subgroupOf.1 ha
      have e : m.1⁻¹ * (θ a).1 * m.1 = k₂ * LocalHeckeLift.tr a.1 * k₂⁻¹ := by
        rw [thetaE_val, hp_def]; group
      show m.1⁻¹ * (θ a).1 * m.1 ∈ NOg
      rw [e]
      exact ⟨levi_conj_mem_upperUnipotentGroup hk₂.1 (transpose_mem_upperUnipotentGroup a.2), (KOs w N).mul_mem ((KOs w N).mul_mem hk₂.2 (LocalHeckeLift.tr_mem ha'.2)) ((KOs w N).inv_mem hk₂.2)⟩
    · intro hb
      have hb' := mem_map_conj.1 (Subgroup.mem_subgroupOf.1 hb)
      refine ⟨θ.symm b, Subgroup.mem_subgroupOf.2 ⟨(θ.symm b).2, ?_⟩, θ.apply_symm_apply b⟩
      show LocalHeckeLift.tr (p⁻¹ * b.1 * p) ∈ KOs w N
      refine LocalHeckeLift.tr_mem ?_
      have e : p⁻¹ * b.1 * p = k₂⁻¹ * (m.1⁻¹ * b.1 * m.1) * k₂ := by rw [hp_def]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem hk₂.2) hb'.2) hk₂.2
  have hWL' : W's ≤ L's := by rw [← hBL]; exact Subgroup.map_mono hWB
  have eX : Ws.relIndex Ls = W.relIndex (Lam m.1) := Subgroup.relIndex_subgroupOf (lam_le _ m.2)
  have eY : W's.relIndex L's = W.relIndex IntegralLowerUnipotent := by
    rw [← hBL, Subgroup.relIndex_map_map_of_injective _ _ θ.injective]
    exact Subgroup.relIndex_subgroupOf inf_le_left
  haveI : Finite (Ls ⧸ Ws.subgroupOf Ls) := Nat.finite_of_card_ne_zero (by
    have : Nat.card (Ls ⧸ Ws.subgroupOf Ls) = Ws.relIndex Ls := rfl
    rw [this, eX]; exact hX)
  haveI : Finite (L's ⧸ W's.subgroupOf L's) := Nat.finite_of_card_ne_zero (by
    have : Nat.card (L's ⧸ W's.subgroupOf L's) = W's.relIndex L's := rfl
    rw [this, eY]; exact hY)
  let h : Nbg (w := w) (N := N) → ℤ := fun a => T (a.1 * m.1)
  let h' : Nug (w := w) (N := N) → ℤ := fun b => T (b.1 * m.1)
  have s1 := sum_tower hWL h (fun a l hl => by
    show T ((a * l).1 * m.1) = T (a.1 * m.1)
    have hl' : m.1⁻¹ * l.1 * m.1 ∈ IntegralLowerUnipotent (w := w) (N := N) := mem_map_conj.1 (Subgroup.mem_subgroupOf.1 hl)
    rw [show (a * l).1 * m.1 = a.1 * m.1 * (m.1⁻¹ * l.1 * m.1) by simp [mul_assoc], hTr _ hl'.2])
    (cos_fin (A := Nbg) (L := Lam m.1) hT (inv_mul_mem_of_lowerUnipotent_mul_levi_integral m.2))
  have s3 := sum_tower hWL' h' (fun b l hl => by
    show T ((b * l).1 * m.1) = T (b.1 * m.1)
    have hl' : m.1⁻¹ * l.1 * m.1 ∈ NOg (w := w) (N := N) := mem_map_conj.1 (Subgroup.mem_subgroupOf.1 hl)
    rw [show (b * l).1 * m.1 = b.1 * m.1 * (m.1⁻¹ * l.1 * m.1) by simp [mul_assoc], hTr _ hl'.2])
    (cos_fin (A := Nug) (L := Lam' m.1) hT (nu_inj m.2))
  have s2 := sum_iso θ (L₁ := Ws) rfl h h' (fun a => by
    show T ((θ a).1 * m.1) = T (a.1 * m.1)
    rw [thetaE_val]
    have e1 : p * LocalHeckeLift.tr a.1 * p⁻¹ * m.1 = p * LocalHeckeLift.tr a.1 * k₂⁻¹ := by rw [hp_def]; group
    have e2 : T (a.1 * m.1) = T (p * LocalHeckeLift.tr a.1) := by
      rw [← T_tr hT (a.1 * m.1), LocalHeckeLift.tr_mul, etr]
      have e3 : k₁ * m.1 * k₂ * LocalHeckeLift.tr a.1 = k₁ * (p * LocalHeckeLift.tr a.1) := by rw [hp_def]; group
      rw [e3, (hT.1 k₁ hk₁.2 _).1]
    rw [e1, hTr _ (inv_mem hk₂.2), e2]) (fun a l hl => by
    show T ((a * l).1 * m.1) = T (a.1 * m.1)
    have hl' : m.1⁻¹ * l.1 * m.1 ∈ IntegralLowerUnipotent (w := w) (N := N) :=
      mem_map_conj.1 (hW1 (Subgroup.mem_subgroupOf.1 hl))
    rw [show (a * l).1 * m.1 = a.1 * m.1 * (m.1⁻¹ * l.1 * m.1) by simp [mul_assoc], hTr _ hl'.2])
  have c1 : Nat.card (Ls ⧸ Ws.subgroupOf Ls) = W.relIndex (Lam m.1) := eX
  have c3 : Nat.card (L's ⧸ W's.subgroupOf L's) = W.relIndex IntegralLowerUnipotent := eY
  rw [c1] at s1; rw [c3] at s3
  rw [oppositeConstantTerm_eq_finsum hTr, localConstantTerm_eq_finsum hTr]
  exact s1.symm.trans (s2.trans s3)

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem conj_injective_GL (g : GLw w N) : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective

theorem map_conj_mul (S : Subgroup (GLw w N)) (g h : GLw w N) :
    S.map (MulAut.conj (g * h)).toMonoidHom = (S.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem conjLowerUnipotent_mul_eq_map_conj (g h : GLw w N) : ConjLowerUnipotent (g * h) = (ConjLowerUnipotent h).map (MulAut.conj g).toMonoidHom := map_conj_mul _ g h

theorem conjLowerUnipotent_one : ConjLowerUnipotent (1 : GLw w N) = LowerUnipotentParahoric := by
  ext x; rw [mem_conjLowerUnipotent_iff]; constructor
  · rintro ⟨q, hq, rfl⟩; simpa using hq
  · intro h; exact ⟨x, h, by simp⟩

theorem uniformizerDiagonal_pow_conj_mem_lowerUnipotentParahoric (a : ℕ) {q : GLw w N} (hq : q ∈ LowerUnipotentParahoric (w := w) (N := N)) : t0 w N ^ a * q * (t0 w N ^ a)⁻¹ ∈ LowerUnipotentParahoric (w := w) (N := N) := by
  induction a with
  | zero => simpa using hq
  | succ a ih =>
    have := conj_mem_lowerUnipotentParahoric_of_hasWeakSlope weakSlope_t0 ih
    rwa [show t0 w N * (t0 w N ^ a * q * (t0 w N ^ a)⁻¹) * (t0 w N)⁻¹ =
      t0 w N ^ (a + 1) * q * (t0 w N ^ (a + 1))⁻¹ by rw [pow_succ']; group] at this

theorem conjLowerUnipotent_uniformizerDiagonal_pow_le (a : ℕ) : ConjLowerUnipotent (t0 w N ^ a) ≤ LowerUnipotentParahoric := fun x hx => by
  obtain ⟨q, hq, rfl⟩ := mem_conjLowerUnipotent_iff.1 hx; exact uniformizerDiagonal_pow_conj_mem_lowerUnipotentParahoric a hq

def ConjUnipotentIndex (a : ℕ) : ℕ := (ConjLowerUnipotent (t0 w N ^ a)).relIndex (LowerUnipotentParahoric (w := w) (N := N))

theorem conjUnipotentIndex_add (a b : ℕ) : ConjUnipotentIndex (w := w) (N := N) (a + b) = ConjUnipotentIndex (w := w) (N := N) b * ConjUnipotentIndex (w := w) (N := N) a := by
  have e1 : ConjLowerUnipotent (t0 w N ^ (a + b)) = (ConjLowerUnipotent (t0 w N ^ b)).map (MulAut.conj (t0 w N ^ a)).toMonoidHom := by
    rw [pow_add, conjLowerUnipotent_mul_eq_map_conj]
  have h1 : ConjLowerUnipotent (t0 w N ^ (a + b)) ≤ ConjLowerUnipotent (t0 w N ^ a) := by
    rw [e1]; exact Subgroup.map_mono (conjLowerUnipotent_uniformizerDiagonal_pow_le b)
  have h2 := Subgroup.relIndex_mul_relIndex _ _ _ h1 (conjLowerUnipotent_uniformizerDiagonal_pow_le (w := w) (N := N) a)
  have h3 : (ConjLowerUnipotent (t0 w N ^ (a + b))).relIndex (ConjLowerUnipotent (t0 w N ^ a)) = ConjUnipotentIndex (w := w) (N := N) b := by
    rw [e1]
    exact Subgroup.relIndex_map_map_of_injective _ _ (conj_injective_GL _)
  rw [h3] at h2
  exact h2.symm

theorem conjUnipotentIndex_zero : ConjUnipotentIndex (w := w) (N := N) 0 = 1 := by
  unfold ConjUnipotentIndex; rw [pow_zero, conjLowerUnipotent_one]; exact Subgroup.relIndex_self _

theorem conjUnipotentIndex_one : ConjUnipotentIndex (w := w) (N := N) 1 = cc (t0 w N) := by
  unfold ConjUnipotentIndex; rw [pow_one]; rfl

theorem conjUnipotentIndex_pow (a : ℕ) : ConjUnipotentIndex (w := w) (N := N) a = cc (t0 w N) ^ a := by
  induction a with
  | zero => simpa using conjUnipotentIndex_zero
  | succ a ih => rw [conjUnipotentIndex_add, conjUnipotentIndex_one, ih, pow_succ, mul_comm]

theorem nb0_conj : (IntegralLowerUnipotent (w := w) (N := N)).map (MulAut.conj (t0 w N)).toMonoidHom = LowerUnipotentParahoric := by
  have hint : ∀ y : Fin N → Ew E w, (∀ i, i ≠ 0 → Valued.v (y i) ≤ 1) → nbar y ∈ IntegralGLSet w N := fun y hy => by
    have h1 : ∀ z : Fin N → Ew E w, (∀ i, i ≠ 0 → Valued.v (z i) ≤ 1) → IsIntegralLocalMatrix₂ (nbar z).val := fun z hz i j => by
      rw [nbar_apply]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · split_ifs <;> simp
      · split_ifs with h
        · exact hz i h.2
        · simp
    exact ⟨h1 y hy, by rw [← nbar_neg]; exact h1 _ fun i hi => by rw [Pi.neg_apply, Valuation.map_neg]; exact hy i hi⟩
  have hc := fun y => t0_conj (w := w) (N := N) 1 y
  simp only [pow_one] at hc
  ext x
  rw [mem_map_conj]
  constructor
  · rintro ⟨⟨y, hy⟩, hk⟩
    have hx : x = t0 w N * nbar y * (t0 w N)⁻¹ := by rw [hy]; group
    rw [hx, hc]
    refine mem_lowerUnipotentParahoric_iff.2 ⟨_, fun i hi => ?_, rfl⟩
    have hyi : Valued.v (y i) ≤ 1 := by
      have := ((LocalHeckeLift.mem_kos _).1 hk).1 i 0
      rw [← hy, nbar_apply, if_neg hi, if_pos ⟨rfl, hi⟩, zero_add] at this
      exact this
    rw [map_mul, valuation_uniformizer₂]
    calc _ ≤ 1 * WithZero.exp (-1 : ℤ) := mul_le_mul_of_nonneg_right hyi zero_le
      _ < 1 := by rw [one_mul, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_lowerUnipotentParahoric_iff.1 hx
    have e : (t0 w N)⁻¹ * nbar y * t0 w N = nbar (fun i => y i * (pw w)⁻¹) := by
      have := hc (fun i => y i * (pw w)⁻¹)
      have e2 : (fun i => y i * (pw w)⁻¹ * pw w) = y := funext fun i => by
        rw [mul_assoc, inv_mul_cancel₀ uniformizer_ne_zero₁₄, mul_one]
      rw [e2] at this
      rw [← this]; group
    rw [e]
    refine ⟨⟨_, rfl⟩, (LocalHeckeLift.mem_kos _).2 (hint _ fun i hi => ?_)⟩
    rw [map_mul, map_inv₀, valuation_uniformizer₂]
    have := lt_step (hy i hi)
    rw [one_mul] at this
    calc _ ≤ WithZero.exp (-1 : ℤ) * (WithZero.exp (-1 : ℤ))⁻¹ := mul_le_mul_of_nonneg_right this zero_le
      _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero

theorem relIdx_nb0 (j : ℕ) : (ConjLowerUnipotent (t0 w N ^ j)).relIndex (IntegralLowerUnipotent (w := w) (N := N)) = cc (t0 w N) ^ (j + 1) := by
  rw [← conjUnipotentIndex_pow, ConjUnipotentIndex, ← Subgroup.relIndex_map_map_of_injective _ _ (conj_injective_GL (t0 w N)), nb0_conj, ← conjLowerUnipotent_mul_eq_map_conj,
    pow_succ']

theorem idx_eq (m : Mw w N) (r j : ℕ) (hg : HasWeakSlope (t0 w N ^ r * m.1)) (hW : ConjLowerUnipotent (t0 w N ^ j) ≤ Lam m.1) :
    cc (t0 w N ^ r * m.1) * (ConjLowerUnipotent (t0 w N ^ j)).relIndex (Lam m.1) =
      cc (t0 w N) ^ r * (ConjLowerUnipotent (t0 w N ^ j)).relIndex (IntegralLowerUnipotent (w := w) (N := N)) := by
  set g := t0 w N ^ r * m.1
  have comm : t0 w N ^ (r + 1) * m.1 = g * t0 w N := by
    simp only [g]
    rw [pow_succ, mul_assoc, mul_assoc, t0_comm m.2]
  have eL : (Lam m.1).map (MulAut.conj (t0 w N ^ (r + 1))).toMonoidHom = ConjLowerUnipotent g := by
    rw [Lam, ← map_conj_mul, comm, map_conj_mul, nb0_conj]; rfl
  have eW : (ConjLowerUnipotent (t0 w N ^ j)).map (MulAut.conj (t0 w N ^ (r + 1))).toMonoidHom = ConjLowerUnipotent (t0 w N ^ (r + 1 + j)) := by
    rw [← conjLowerUnipotent_mul_eq_map_conj, ← pow_add]
  have hgQ : ConjLowerUnipotent g ≤ LowerUnipotentParahoric := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_conjLowerUnipotent_iff.1 hx; exact conj_mem_lowerUnipotentParahoric_of_hasWeakSlope hg hq
  have hle : ConjLowerUnipotent (t0 w N ^ (r + 1 + j)) ≤ ConjLowerUnipotent g := by
    rw [← eW, ← eL]; exact Subgroup.map_mono hW
  have t1 := Subgroup.relIndex_mul_relIndex _ _ _ hle hgQ
  have t2 : (ConjLowerUnipotent (t0 w N ^ (r + 1 + j))).relIndex (ConjLowerUnipotent g) = (ConjLowerUnipotent (t0 w N ^ j)).relIndex (Lam m.1) := by
    rw [← eW, ← eL]; exact Subgroup.relIndex_map_map_of_injective _ _ (conj_injective_GL _)
  have t3 : (ConjLowerUnipotent (t0 w N ^ (r + 1 + j))).relIndex (LowerUnipotentParahoric (w := w) (N := N)) = cc (t0 w N) ^ (r + 1 + j) := conjUnipotentIndex_pow _
  rw [t2, t3] at t1
  have t4 : (ConjLowerUnipotent g).relIndex (LowerUnipotentParahoric (w := w) (N := N)) = cc g := rfl
  rw [t4] at t1
  rw [relIdx_nb0, mul_comm, t1, ← pow_add]
  congr 1; omega

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem lowerUnipotent_mem_integralGLSet {y : Fin N → Ew E w} (hy : ∀ i, i ≠ 0 → Valued.v (y i) ≤ 1) : nbar y ∈ IntegralGLSet w N := by
  have h1 : ∀ z : Fin N → Ew E w, (∀ i, i ≠ 0 → Valued.v (z i) ≤ 1) → IsIntegralLocalMatrix₂ (nbar z).val := fun z hz i j => by
    rw [nbar_apply]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs with h
      · exact hz i h.2
      · simp
  exact ⟨h1 y hy, by rw [← nbar_neg]; exact h1 _ fun i hi => by rw [Pi.neg_apply, Valuation.map_neg]; exact hy i hi⟩

theorem uniformizerDiagonal_pow_comm_localLevi {m : GLw w N} (hm : m ∈ Mw w N) (s : ℕ) : t0 w N ^ s * m = m * t0 w N ^ s := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, mul_assoc, t0_comm hm, ← mul_assoc, ih, mul_assoc]

theorem uniformizerDiagonal_pow_zero_zero (s : ℕ) : (t0 w N ^ s).val 0 0 = ((pw w)⁻¹) ^ s := by
  rw [t0_pow_val, firstDiagonal_val]; simp [pu]

theorem uniformizerDiagonal_pow_apply_of_ne_zero (s : ℕ) {i : Fin N} (hi : i ≠ 0) (k : Fin N) :
    (t0 w N ^ s).val i k = if i = k then 1 else 0 := by
  rw [t0_pow_val, firstDiagonal_val]; simp [hi]

theorem exists_hasWeakSlope_uniformizerDiagonal_pow_mul {m : GLw w N} (hm : m ∈ Mw w N) : ∃ s₀ : ℕ, ∀ s ≥ s₀, HasWeakSlope (t0 w N ^ s * m) := by
  have hv : Valued.v (m.val 0 0) ≠ 0 := by simpa using entry_zero_zero_ne_zero_of_mem_localLevi hm
  choose s₁ hs₁ using fun p : Fin N × Fin N => exists_small (Valued.v (m.val p.1 p.2) * (Valued.v (m.val 0 0))⁻¹)
  refine ⟨Finset.univ.sup s₁, fun s hs => ⟨mul_mem (t0_pow_mem s) hm, fun i j hi hj => ?_⟩⟩
  have h := hs₁ (i, j) s (le_trans (Finset.le_sup (Finset.mem_univ (i, j))) hs)
  simp only at h
  have e1 : (t0 w N ^ s * m).val i j = m.val i j := by
    rw [localLevi_mul_apply_of_ne_zero (t0_pow_mem s) hi, Finset.sum_eq_single i]
    · rw [if_neg hi, uniformizerDiagonal_pow_apply_of_ne_zero s hi, if_pos rfl, one_mul]
    · intro k _ hk
      split_ifs with h0
      · rfl
      · rw [uniformizerDiagonal_pow_apply_of_ne_zero s hi, if_neg (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e1, blk_mul_00 (t0_pow_mem s), uniformizerDiagonal_pow_zero_zero, map_mul, map_pow, map_inv₀, valuation_uniformizer₂]
  have hE : (WithZero.exp (-1 : ℤ))⁻¹ ^ s = WithZero.exp (s : ℤ) := by
    rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul]; simp
  rw [hE]
  have h2 : Valued.v (m.val i j) * (Valued.v (m.val 0 0))⁻¹ ≤ WithZero.exp (s : ℤ) := by
    have h3 := mul_lt_mul_of_pos_right h (zero_lt_iff.2 (WithZero.exp_ne_zero (a := (s : ℤ))))
    rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one, one_mul] at h3
    exact h3.le
  calc Valued.v (m.val i j) = Valued.v (m.val i j) * (Valued.v (m.val 0 0))⁻¹ * Valued.v (m.val 0 0) := by
        rw [mul_assoc, inv_mul_cancel₀ hv, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 zero_le

theorem exists_j (m : Mw w N) : ∃ j : ℕ, ConjLowerUnipotent (t0 w N ^ j) ≤ Lam m.1 := by
  have hv : Valued.v (m.1.val 0 0) ≠ 0 := by simpa using entry_zero_zero_ne_zero_of_mem_localLevi m.2
  choose s₁ hs₁ using fun p : Fin N × Fin N => exists_small (Valued.v ((m.1⁻¹).val p.1 p.2) * Valued.v (m.1.val 0 0))
  refine ⟨Finset.univ.sup s₁, fun x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := mem_conjLowerUnipotent_iff.1 hx
  obtain ⟨y, hy, rfl⟩ := mem_lowerUnipotentParahoric_iff.1 hq
  set j := Finset.univ.sup s₁
  refine mem_map_conj.2 ?_
  have e1 : m.1⁻¹ * (t0 w N ^ j * nbar y * (t0 w N ^ j)⁻¹) * m.1 =
      t0 w N ^ j * (m.1⁻¹ * nbar y * m.1) * (t0 w N ^ j)⁻¹ := by
    have c1 := uniformizerDiagonal_pow_comm_localLevi (inv_mem m.2) j
    have c2 := uniformizerDiagonal_pow_comm_localLevi m.2 j
    have c3 : (t0 w N ^ j)⁻¹ * m.1 = m.1 * (t0 w N ^ j)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, c2, mul_inv_cancel_right]
    calc _ = (m.1⁻¹ * t0 w N ^ j) * nbar y * ((t0 w N ^ j)⁻¹ * m.1) := by group
      _ = (t0 w N ^ j * m.1⁻¹) * nbar y * (m.1 * (t0 w N ^ j)⁻¹) := by rw [c3, ← c1]
      _ = _ := by group
  have e2 := conj_nbar (inv_mem m.2) y
  rw [inv_inv] at e2
  rw [e1, e2, t0_conj]
  refine ⟨⟨_, rfl⟩, (LocalHeckeLift.mem_kos _).2 (lowerUnipotent_mem_integralGLSet fun i hi => ?_)⟩
  set D : WithZero (Multiplicative ℤ) := Valued.v (m.1.val 0 0) * WithZero.exp (-(j : ℤ)) with hD
  have hD0 : D ≠ 0 := mul_ne_zero hv WithZero.exp_ne_zero
  have hs : Valued.v (∑ k, (m.1⁻¹).val i k * (if k = 0 then 0 else y k)) < D⁻¹ := by
    refine Valuation.map_sum_lt _ (inv_ne_zero hD0) fun k _ => ?_
    by_cases hk : k = 0
    · simp only [hk, if_true, mul_zero, map_zero]; exact zero_lt_iff.2 (inv_ne_zero hD0)
    · rw [if_neg hk, map_mul]
      have h := hs₁ (i, k) j (Finset.le_sup (Finset.mem_univ (i, k)))
      simp only at h
      have h4 : Valued.v ((m.1⁻¹).val i k) * Valued.v (y k) * D < 1 := by
        calc _ ≤ Valued.v ((m.1⁻¹).val i k) * 1 * D := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy k hk).le zero_le) zero_le
          _ < 1 := by rw [mul_one, hD, ← mul_assoc]; exact h
      have h6 := mul_lt_mul_of_pos_right h4 (zero_lt_iff.2 (inv_ne_zero hD0))
      rwa [mul_assoc, mul_inv_cancel₀ hD0, mul_one, one_mul] at h6
  rw [map_mul, map_mul, map_pow, valuation_uniformizer₂, ← WithZero.exp_nsmul, show j • (-1 : ℤ) = -(j : ℤ) by simp, mul_assoc]
  exact (by
    have h5 := mul_lt_mul_of_pos_right hs (zero_lt_iff.2 hD0)
    rw [inv_mul_cancel₀ hD0] at h5
    exact h5.le)

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

variable {T : GLw w N → ℤ}

theorem ctW_ctb_relation (hT : HFn (KOs w N) T) (m : Mw w N) :
    (ctW w N T m.1 = 0 → oppositeConstantTerm T m = 0) ∧ ∀ r, HasWeakSlope (t0 w N ^ r * m.1) →
      (cc (t0 w N ^ r * m.1) : ℤ) * ctW w N T m.1 = (cc (t0 w N) : ℤ) ^ r * oppositeConstantTerm T m := by
  obtain ⟨j, hj⟩ := exists_j m
  set W := ConjLowerUnipotent (t0 w N ^ j) with hW
  have hWQ : W ≤ LowerUnipotentParahoric := conjLowerUnipotent_uniformizerDiagonal_pow_le j
  have hWN : W ≤ Nbg := hWQ.trans inf_le_left
  have hW2 : W ≤ IntegralLowerUnipotent := fun x hx => ⟨(hWQ hx).1, localParahoric_le_integral (hWQ hx).2⟩
  have hY : W.relIndex IntegralLowerUnipotent ≠ 0 := by rw [relIdx_nb0]; exact pow_ne_zero _ cc_t0_ne
  obtain ⟨s₀, hs₀⟩ := exists_hasWeakSlope_uniformizerDiagonal_pow_mul m.2
  have hX : W.relIndex (Lam m.1) ≠ 0 := fun e => by
    have := idx_eq m s₀ j (hs₀ s₀ le_rfl) hj
    rw [← hW, e, mul_zero] at this
    exact mul_ne_zero (pow_ne_zero _ cc_t0_ne) hY this.symm
  have hst := star_eq hT m W hWN hj hW2 hX hY
  have hX' : ((W.relIndex (Lam m.1) : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hX
  refine ⟨fun h => ?_, fun r hr => ?_⟩
  · rw [h, mul_zero] at hst
    exact (mul_eq_zero.1 hst).resolve_left hX'
  · have e := idx_eq m r j hr hj
    rw [← hW] at e
    have e' : (cc (t0 w N ^ r * m.1) : ℤ) * (W.relIndex (Lam m.1) : ℤ) =
        (cc (t0 w N) : ℤ) ^ r * (W.relIndex IntegralLowerUnipotent : ℤ) := by exact_mod_cast e
    refine mul_left_cancel₀ hX' ?_
    calc (W.relIndex (Lam m.1) : ℤ) * ((cc (t0 w N ^ r * m.1) : ℤ) * ctW w N T m.1)
        = ((cc (t0 w N ^ r * m.1) : ℤ) * (W.relIndex (Lam m.1) : ℤ)) * ctW w N T m.1 := by ring
      _ = (cc (t0 w N) : ℤ) ^ r * ((W.relIndex IntegralLowerUnipotent : ℤ) * ctW w N T m.1) := by rw [e']; ring
      _ = (cc (t0 w N) : ℤ) ^ r * ((W.relIndex (Lam m.1) : ℤ) * oppositeConstantTerm T m) := by rw [hst]
      _ = _ := by ring

theorem constantTerm_mul_right₂ (B : GLw w N → ℤ) {k m : Mw w N} (hk : k ∈ KMs (w := w) (N := N)) : oppositeConstantTerm B (m * k) = oppositeConstantTerm B m := by
  unfold oppositeConstantTerm
  rw [QuotientGroup.mk_mul_of_mem _ hk]

theorem leviCoset_of_mem_levi_aux {g k : GLw w N} (hk : k ∈ KMg (w := w) (N := N)) (κ : GLw w N) (hκ : κ ∈ KOs w N) :
    mq (k * g * κ) = (⟨k, hk.1⟩ : Mw w N) • mq g := by
  have e : k * g * κ = nbar (fun i => (∑ j, k.val i j * (if j = 0 then 0 else yo g j)) * (k⁻¹).val 0 0) *
      (k * (mo g).1) * (iwasawaChosenFactor g * κ) := by
    rw [← conj_nbar hk.1]
    conv_lhs => rw [eq_nbar_mul_mo_mul_ko_via_iwasawa g]
    group
  rw [e, iwasawaLeviClass_eq (mul_mem hk.1 (mo g).2) (mul_mem (ko_mem_KOs g) hκ)]
  rfl

theorem constantTerm_mul_left {B : GLw w N → ℤ} (hBl : ∀ k ∈ KMg (w := w) (N := N), ∀ g, B (k * g) = B g)
    (hBr : ∀ a ∈ KOs w N, ∀ g, B (g * a) = B g) {k m : Mw w N} (hk : k ∈ KMs (w := w) (N := N)) :
    oppositeConstantTerm B (k * m) = oppositeConstantTerm B m := by
  unfold oppositeConstantTerm
  rw [← finsum_comp_equiv (MulAction.toPerm (k.1 : GLw w N))]
  refine finsum_congr fun δ => ?_
  simp only [MulAction.toPerm_apply]
  obtain ⟨κ, hκ, e⟩ : ∃ κ ∈ KOs w N, (k.1 • δ).out = k.1 * δ.out * κ := by
    have : k.1 • δ = ((k.1 * δ.out : GLw w N) : GLw w N ⧸ KOs w N) := by
      conv_lhs => rw [← QuotientGroup.out_eq' δ]
      rfl
    rw [this]
    obtain ⟨κ, hκ, e⟩ := out_mul_eq (L := KOs w N) (k.1 * δ.out)
    exact ⟨κ, hκ, e⟩
  have hk' := mem_integralLeviSubgroup_iff.1 hk
  rw [e, leviCoset_of_mem_levi_aux hk' _ hκ, hBr _ hκ, hBl _ hk']
  have : (⟨k.1, hk'.1⟩ : Mw w N) • mq δ.out = ((k * m : Mw w N) : Mw w N ⧸ KMs) ↔
      mq δ.out = ((m : Mw w N) : Mw w N ⧸ KMs) := by
    have e2 : ((k * m : Mw w N) : Mw w N ⧸ KMs) = (⟨k.1, hk'.1⟩ : Mw w N) • ((m : Mw w N) : Mw w N ⧸ KMs) := rfl
    rw [e2]
    exact smul_left_cancel_iff _
  simp only [this]

theorem oppositeConstantTerm_finite_support {B : GLw w N → ℤ} (hB : {δ : GLw w N ⧸ KOs w N | B δ.out ≠ 0}.Finite) :
    {μ : Mw w N ⧸ KMs | oppositeConstantTerm B μ.out ≠ 0}.Finite := by
  refine (hB.image fun δ => mq δ.out).subset fun μ hμ => ?_
  by_contra hc
  apply hμ
  unfold oppositeConstantTerm
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro δ
  split_ifs with h
  · by_contra h2
    exact hc ⟨δ, h2, by show mq δ.out = μ; rw [h]; exact QuotientGroup.out_eq' μ⟩
  · rfl

theorem constantTerm_heckeFunction {B : GLw w N → ℤ} (hBl : ∀ k ∈ KMg (w := w) (N := N), ∀ g, B (k * g) = B g)
    (hBr : ∀ a ∈ KOs w N, ∀ g, B (g * a) = B g) (hB : {δ : GLw w N ⧸ KOs w N | B δ.out ≠ 0}.Finite) :
    HFn (KMs (w := w) (N := N)) (oppositeConstantTerm B) :=
  ⟨fun a ha g => ⟨constantTerm_mul_left hBl hBr ha, constantTerm_mul_right₂ B ha⟩, oppositeConstantTerm_finite_support hB⟩

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem oppositeConstantTerm_out_eq_sum {B : GLw w N → ℤ} (S : Finset (GLw w N ⧸ KOs w N)) (hS : ∀ δ ∉ S, B δ.out = 0)
    (μ : Mw w N ⧸ KMs) : oppositeConstantTerm B μ.out = ∑ δ ∈ S, if mq δ.out = μ then B δ.out else 0 := by
  unfold oppositeConstantTerm
  rw [QuotientGroup.out_eq', finsum_eq_sum_of_support_subset]
  intro δ h
  by_contra h'
  apply Function.mem_support.1 h
  split_ifs
  · exact hS δ h'
  · rfl

theorem restrictLevi_apply (μ : Mw w N) (x : V) : rM ρ μ x = ρ μ.1 x := rfl

theorem mem_fixedVectors_restrictLevi {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) : x ∈ subgroupFixedVectors (KMs (w := w) (N := N)) (rM ρ) :=
  Hk.mem_subgroupFixedVectors₂.2 fun a ha => Hk.mem_subgroupFixedVectors₂.1 hx a.1 ha

theorem heckeAction_oppositeConstantTerm_eq_sum {B : GLw w N → ℤ} (S : Finset (GLw w N ⧸ KOs w N)) (hS : ∀ δ ∉ S, B δ.out = 0) {x : V}
    (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) : hk KMs (rM ρ) (oppositeConstantTerm B) x = ∑ δ ∈ S, B δ.out • ρ (mo δ.out).1 x := by
  have hT' : ∀ μ ∉ S.image (fun δ => mq δ.out), oppositeConstantTerm B μ.out = 0 := fun μ hμ => by
    rw [oppositeConstantTerm_out_eq_sum S hS]
    refine Finset.sum_eq_zero fun δ hδ => ?_
    rw [if_neg fun e => hμ (Finset.mem_image.2 ⟨δ, hδ, e⟩)]
  rw [Hk.hk_apply_eq_sum_of_support_subset _ _ hT']
  simp_rw [oppositeConstantTerm_out_eq_sum S hS, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq _ (mq δ.out), if_pos (Finset.mem_image.2 ⟨δ, hδ, rfl⟩)]
  obtain ⟨l, hl, e⟩ := out_mul_eq (L := KMs (w := w) (N := N)) (mo δ.out)
  have : (mq δ.out).out = mo δ.out * l := e
  rw [this, restrictLevi_apply]
  congr 1
  show ρ ((mo δ.out).1 * l.1) x = _
  rw [pi_mul, Hk.mem_subgroupFixedVectors₂.1 hx l.1 hl]

theorem A_eq (hs : IsSmoothRepresentation₂ w N ρ) {B : GLw w N → ℤ} (hB : {δ : GLw w N ⧸ KOs w N | B δ.out ≠ 0}.Finite)
    {m : GLw w N} (hm : m ∈ Mw w N) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ,
      eb hs (ρ (t0 w N ^ s * m) (hk (KOs w N) ρ B x)) = eb hs (ρ (t0 w N ^ s * m) (hk KMs (rM ρ) (oppositeConstantTerm B) x)) := by
  set S := hB.toFinset
  have hS : ∀ δ ∉ S, B δ.out = 0 := fun δ h => by
    by_contra h'; exact h ((Set.Finite.mem_toFinset _).2 h')
  choose sd hsd using fun δ : GLw w N ⧸ KOs w N => contract m hm (yo δ.out)
  refine ⟨S.sup sd, fun s hs' x hx => ?_⟩
  rw [Hk.hk_apply_eq_sum_of_support_subset B S hS x, heckeAction_oppositeConstantTerm_eq_sum S hS hx, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  congr 1
  have hc := hsd δ s (le_trans (Finset.le_sup hδ) hs')
  have e1 : ρ δ.out x = ρ (nbar (yo δ.out)) (ρ (mo δ.out).1 x) := by
    conv_lhs => rw [eq_nbar_mul_mo_mul_ko_via_iwasawa δ.out]
    rw [pi_mul, pi_mul, Hk.mem_subgroupFixedVectors₂.1 hx _ (ko_mem_KOs _)]
  rw [e1, ← pi_mul, show t0 w N ^ s * m * nbar (yo δ.out) =
    (t0 w N ^ s * m * nbar (yo δ.out) * (t0 w N ^ s * m)⁻¹) * (t0 w N ^ s * m) by group, pi_mul, eb_apply_rep_of_mem_Qg hs hc]

theorem LR_fix {B : GLw w N → ℤ} (hB : LR w N B) {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) :
    hk (KOs w N) ρ B x ∈ subgroupFixedVectors (KPw w N) ρ := by
  obtain ⟨hl, hr, hf⟩ := hB
  set S := hf.toFinset
  have hS : ∀ δ ∉ S, B δ.out = 0 := fun δ h => by
    by_contra h'; exact h ((Set.Finite.mem_toFinset _).2 h')
  refine Hk.mem_subgroupFixedVectors₂.2 fun a ha => ?_
  have key : ∀ δ : GLw w N ⧸ KOs w N, ∃ κ ∈ KOs w N, (a • δ).out = a * δ.out * κ := fun δ => by
    have : a • δ = ((a * δ.out : GLw w N) : GLw w N ⧸ KOs w N) := by
      conv_lhs => rw [← QuotientGroup.out_eq' δ]
      rfl
    rw [this]
    exact out_mul_eq _
  have hB : ∀ δ : GLw w N ⧸ KOs w N, B (a • δ).out = B δ.out := fun δ => by
    obtain ⟨κ, hκ, e⟩ := key δ
    rw [e, hr _ hκ, hl _ ha]
  rw [Hk.hk_apply_eq_sum_of_support_subset B S hS x, map_sum]
  refine Finset.sum_equiv (MulAction.toPerm a) (fun δ => ?_) fun δ _ => ?_
  · simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq, MulAction.toPerm_apply]
    rw [hB]
  · show ρ a (B δ.out • ρ δ.out x) = B (a • δ).out • ρ (a • δ).out x
    obtain ⟨κ, hκ, e⟩ := key δ
    rw [hB, map_zsmul, e, pi_mul, pi_mul, Hk.mem_subgroupFixedVectors₂.1 hx _ hκ]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem localConstantTerm_mul_right {T : GLw w N → ℤ} {m k : GLw w N} (hk : k ∈ KOs w N) : ctW w N T (m * k) = ctW w N T m := by
  unfold ctW
  refine finsum_congr fun δ => ?_
  have : ∀ n : GLw w N, ((n * (m * k) : GLw w N) : GLw w N ⧸ KOs w N) = ((n * m : GLw w N) : GLw w N ⧸ KOs w N) :=
    fun n => by rw [← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ hk
  simp only [this]

theorem Uh_pow_succ (hs : IsSmoothRepresentation₂ w N ρ) (s : ℕ) :
    NormalisedUOperator hs ^ (s + 1) = ((cc (t0 w N) : ℂ) ^ (s + 1)) • (eb hs ∘ₗ ρ (t0 w N ^ (s + 1))) := by
  induction s with
  | zero => simp [NormalisedUOperator]
  | succ s ih =>
    rw [pow_succ', ih, NormalisedUOperator, smul_mul_smul_comm, lowerUnipotentAverage_comp_mul_of_hasWeakSlope hs weakSlope_t0, ← pow_succ', ← pow_succ']

section
variable {T F : GLw w N → ℤ} {r : ℕ} {u : GLw w N}

theorem key_oppositeConstantTerm_identity (hT : HFn (KOs w N) T) (hu : IsDiagFirstEntryValuation w N r u)
    (hE : IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N T (m.1 * u⁻¹)) F) (ν : Mw w N ⧸ KMs) :
    (ctW w N T (((⟨t0 w N ^ r, t0_pow_mem r⟩ : Mw w N) • ν).out.1 * u⁻¹) : ℂ) *
      (cc ((⟨t0 w N ^ r, t0_pow_mem r⟩ : Mw w N) • ν).out.1 : ℂ) =
      (cc (t0 w N) : ℂ) ^ r * (oppositeConstantTerm T ν.out : ℂ) := by
  set a : Mw w N := ⟨t0 w N ^ r, t0_pow_mem r⟩
  obtain ⟨d, hd, eu⟩ := isDiagFirstEntryValuation_t0 hu
  set g₀ : Mw w N := a * ν.out
  have hμ : a • ν = ((g₀ : Mw w N) : Mw w N ⧸ KMs) := by
    conv_lhs => rw [← QuotientGroup.out_eq' ν]
    rfl
  obtain ⟨κ, hκ, eκ⟩ := out_mul_eq (L := KMs (w := w) (N := N)) g₀
  have hκ' := mem_integralLeviSubgroup_iff.1 hκ
  have eout : (a • ν).out = g₀ * κ := by rw [hμ]; exact eκ
  have ef : ctW w N T ((a • ν).out.1 * u⁻¹) = ctW w N T (g₀.1 * u⁻¹) := by
    have := (hE.hf.1 κ hκ g₀).2
    simpa [eout] using this
  have ec : cc (a • ν).out.1 = cc g₀.1 := by rw [eout]; exact cc_mul hκ'
  have eg : g₀.1 * u⁻¹ = ν.out.1 * d⁻¹ := by
    show t0 w N ^ r * ν.out.1 * u⁻¹ = _
    rw [eu, uniformizerDiagonal_pow_comm_localLevi hd.1 r, uniformizerDiagonal_pow_comm_localLevi ν.out.2]; group
  have e2 : ctW w N T (g₀.1 * u⁻¹) = ctW w N T ν.out.1 := by rw [eg]; exact localConstantTerm_mul_right (inv_mem hd).2
  rw [ef, ec, e2]
  by_cases hws : HasWeakSlope g₀.1
  · have := (ctW_ctb_relation hT ν.out).2 r hws
    have e3 : ((cc g₀.1 : ℤ) : ℂ) * (ctW w N T ν.out.1 : ℂ) = ((cc (t0 w N) : ℤ) : ℂ) ^ r * (oppositeConstantTerm T ν.out : ℂ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
    rw [mul_comm]
    simpa using e3
  · have h0 : ctW w N T ν.out.1 = 0 := by
      by_contra h1
      have h2 : ctW w N T (g₀.1 * u⁻¹) ≠ 0 := by rwa [e2]
      exact hws (weakSlope_of_slopeW (hE.sl g₀ h2) g₀.2)
    rw [h0, (ctW_ctb_relation hT ν.out).1 h0]; simp

theorem R' (hT : HFn (KOs w N) T) (hu : IsDiagFirstEntryValuation w N r u) (hE : IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N T (m.1 * u⁻¹)) F) {W : V}
    (hW : W ∈ subgroupFixedVectors (KMs (w := w) (N := N)) (rM ρ)) :
    ∑ μ ∈ hE.hf.2.toFinset, ((ctW w N T (μ.out.1 * u⁻¹) : ℂ) * (cc μ.out.1 : ℂ)) • ρ μ.out.1 W =
      (cc (t0 w N) : ℂ) ^ r • ρ (t0 w N ^ r) (hk KMs (rM ρ) (oppositeConstantTerm T) W) := by
  set a : Mw w N := ⟨t0 w N ^ r, t0_pow_mem r⟩
  have hτs := oppositeConstantTerm_finite_support (B := T) hT.2
  set Tτ := hτs.toFinset
  have hTτ : ∀ ν ∉ Tτ, oppositeConstantTerm T ν.out = 0 := fun ν h => by
    by_contra h'; exact h ((Set.Finite.mem_toFinset _).2 h')
  have hρ : ∀ ν : Mw w N ⧸ KMs, ρ (a • ν).out.1 W = ρ (t0 w N ^ r) (ρ ν.out.1 W) := fun ν => by
    have hμ : a • ν = (((a * ν.out : Mw w N)) : Mw w N ⧸ KMs) := by
      conv_lhs => rw [← QuotientGroup.out_eq' ν]
      rfl
    obtain ⟨κ, hκ, eκ⟩ := out_mul_eq (L := KMs (w := w) (N := N)) (a * ν.out)
    rw [hμ, eκ]
    have : ((a * ν.out * κ : Mw w N) : GLw w N) = t0 w N ^ r * ν.out.1 * κ.1 := rfl
    rw [this, pi_mul, pi_mul]
    have := Hk.mem_subgroupFixedVectors₂.1 hW κ hκ
    rw [restrictLevi_apply] at this
    rw [this]
  have hL : ∑ μ ∈ hE.hf.2.toFinset, ((ctW w N T (μ.out.1 * u⁻¹) : ℂ) * (cc μ.out.1 : ℂ)) • ρ μ.out.1 W =
      ∑ᶠ μ : Mw w N ⧸ KMs, ((ctW w N T (μ.out.1 * u⁻¹) : ℂ) * (cc μ.out.1 : ℂ)) • ρ μ.out.1 W := by
    refine (finsum_eq_sum_of_support_subset _ fun μ h => ?_).symm
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro e
    exact h (by simp [show ctW w N T (μ.out.1 * u⁻¹) = 0 from e])
  rw [hL, ← finsum_comp_equiv (MulAction.toPerm a)]
  simp only [MulAction.toPerm_apply]
  have key' : ∀ ν : Mw w N ⧸ KMs, (ctW w N T ((a • ν).out.1 * u⁻¹) : ℂ) * (cc (a • ν).out.1 : ℂ) =
      (cc (t0 w N) : ℂ) ^ r * (oppositeConstantTerm T ν.out : ℂ) := key_oppositeConstantTerm_identity hT hu hE
  simp_rw [key', hρ]
  rw [Hk.hk_apply_eq_sum_of_support_subset _ Tτ hTτ, map_sum, Finset.smul_sum, finsum_eq_sum_of_support_subset (s := Tτ) _ fun ν h => by
    rw [Finset.mem_coe]
    by_contra h'
    exact h (by simp [hTτ ν h'])]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [restrictLevi_apply, map_zsmul, mul_smul, ← Int.cast_smul_eq_zsmul ℂ]

end

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

section
variable {T F : GLw w N → ℤ} {r : ℕ} {u : GLw w N}

theorem lhs_eq (hs : IsSmoothRepresentation₂ w N ρ) (hT : HFn (KOs w N) T) (hu : IsDiagFirstEntryValuation w N r u)
    (hE : IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N T (m.1 * u⁻¹)) F) {z W : V} (hz : z ∈ subgroupFixedVectors (KPw w N) ρ)
    (hW : W ∈ subgroupFixedVectors (KMs (w := w) (N := N)) (rM ρ)) (s : ℕ)
    (hA : eb hs (ρ (t0 w N ^ (s + 1)) z) = eb hs (ρ (t0 w N ^ (s + 1)) W)) :
    (hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) ^ (s + 1)) (hk (KPw w N) ρ F z) =
      ((cc (t0 w N) : ℂ) ^ (s + 1 + r)) • eb hs (ρ (t0 w N ^ (s + 1 + r)) (hk KMs (rM ρ) (oppositeConstantTerm T) W)) := by
  have hU := extends_parahoricDoubleCosetIndicator (w := w) (N := N).hF
  have hFz : hk (KPw w N) ρ F z ∈ subgroupFixedVectors (KPw w N) ρ := Hk.heckeOperator_mem_fixedVectors₃ hE.hF hz
  rw [(pow_on (fun x hx => hkU_eq hs hx) (fun x hx => Hk.heckeOperator_mem_fixedVectors₃ hU hx) (s + 1) _ hFz).1, heckeAction_eq_normalisedLeviOperator hs hE hz,
    ← Module.End.mul_apply, ← ((commute_normalisedLevi_normalisedUOperator hs hE).pow_right (s + 1)).eq, Module.End.mul_apply, Uh_pow_succ]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  rw [map_smul]
  have e1 : NormalisedLeviOperator hs hE (eb hs (ρ (t0 w N ^ (s + 1)) z)) =
      eb hs (ρ (t0 w N ^ (s + 1)) (∑ μ ∈ hE.hf.2.toFinset,
        ((ctW w N T (μ.out.1 * u⁻¹) : ℂ) * (cc μ.out.1 : ℂ)) • ρ μ.out.1 W)) := by
    rw [hA, NormalisedLeviOperator, LinearMap.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.comp_apply,
      lowerUnipotentAverage_act_average hs (fun q hq => conj_mem_lowerUnipotentParahoric_of_hasWeakSlope (weakSlope_of_slopeW (slopeW_out_of_mem_toFinset hE hμ) μ.out.2) hq), ← pi_mul, ← pi_mul,
      uniformizerDiagonal_pow_comm_localLevi μ.out.2]
  rw [e1, R' hT hu hE hW, map_smul, map_smul, smul_smul, ← pow_add, ← pi_mul, ← pow_add]

end

theorem l1 : L1 := by
  intro E _ _ w N _ V _ _ ρ T F r u hs hT hr hu hE
  obtain ⟨h1, h2⟩ := L1_12 hs hE
  refine ⟨h1, h2, fun B hB x hx => ?_⟩
  have hBl : ∀ k ∈ KMg (w := w) (N := N), ∀ g, B (k * g) = B g := fun k hk g => hB.1 k (integralLevi_le hk) g
  have hβ := constantTerm_heckeFunction hBl hB.2.1 hB.2.2
  have hτ := constantTerm_heckeFunction (B := T) (fun k hk g => (hT.1 k hk.2 g).1) (fun a ha g => (hT.1 a ha g).2) hT.2
  obtain ⟨s₀, hs₀⟩ := A_eq hs hB.2.2 (m := 1) (one_mem _)
  choose sν hsν using fun ν : Mw w N ⧸ KMs => A_eq hs hT.2 ν.out.2
  set Tβ := hβ.2.toFinset
  have hTβ : ∀ ν ∉ Tβ, oppositeConstantTerm B ν.out = 0 := fun ν h => by
    by_contra h'; exact h ((Set.Finite.mem_toFinset _).2 h')
  set s := max s₀ (Tβ.sup sν)
  have hxM := mem_fixedVectors_restrictLevi hx
  have hTx := Hk.heckeOperator_mem_fixedVectors₃ hT hx
  have hWβ : hk KMs (rM ρ) (oppositeConstantTerm B) x ∈ subgroupFixedVectors (KMs (w := w) (N := N)) (rM ρ) := Hk.heckeOperator_mem_fixedVectors₃ hβ hxM
  refine ⟨s + 1, ?_⟩
  have hA1 := hs₀ (s + 1) (by omega) x hx
  simp only [mul_one] at hA1
  rw [lhs_eq hs hT hu hE (LR_fix hB hx) hWβ s hA1]
  have hU := extends_parahoricDoubleCosetIndicator (w := w) (N := N).hF
  rw [(pow_on (fun x hx => hkU_eq hs hx) (fun x hx => Hk.heckeOperator_mem_fixedVectors₃ hU hx) (s + 1 + r) _ (LR_fix hB hTx)).1]
  rw [show s + 1 + r = (s + r) + 1 by omega, Uh_pow_succ]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  congr 1
  have hA2 := hs₀ (s + r + 1) (by omega) _ hTx
  simp only [mul_one] at hA2
  rw [hA2, hk_comm_levi hτ hβ hxM, Hk.hk_apply_eq_sum_of_support_subset _ Tβ hTβ (hk (KOs w N) ρ T x), Hk.hk_apply_eq_sum_of_support_subset _ Tβ hTβ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  congr 1
  have := hsν ν (s + r + 1) (by
    have : sν ν ≤ Tβ.sup sν := Finset.le_sup hν
    omega) x hx
  rw [restrictLevi_apply, restrictLevi_apply, ← pi_mul, ← pi_mul, this]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
