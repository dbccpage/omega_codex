import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.EulerFactorPowerSums
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (sa sa_spec)
theorem zero_of_bd (f : ℂ → ℂ) (s₀ C : ℝ) (hc : ContinuousAt f (s₀ : ℂ))
    (h : ∀ s : ℝ, s₀ < s → s < s₀ + 1 → ‖f (s : ℂ)‖ ≤ C * (s - s₀)) : f (s₀ : ℂ) = 0 := by
  have c1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] s₀) (𝓝 (s₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto s₀).mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun s : ℝ => ‖f (s : ℂ)‖) (𝓝[>] s₀) (𝓝 ‖f (s₀ : ℂ)‖) := (hc.tendsto.comp c1).norm
  have t2 : Tendsto (fun s : ℝ => C * (s - s₀)) (𝓝[>] s₀) (𝓝 0) := by
    have : Continuous fun s : ℝ => C * (s - s₀) := by fun_prop
    simpa using (this.tendsto s₀).mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ s : ℝ in 𝓝[>] s₀, s₀ < s ∧ s < s₀ + 1 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (show s₀ < s₀ + 1 by linarith)) fun s hs => hs
  have := le_of_tendsto_of_tendsto t1 t2 (ev.mono fun s hs => h s hs.1 hs.2)
  exact norm_le_zero_iff.1 this
theorem not_summable_q (I : In) (k : Fld) [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) :
    ¬ Summable fun v : {v // v ∉ S} => (SymplecticTransfer.qv v.1 : ℝ)⁻¹ := by
  intro hs
  obtain ⟨f₁, L₁, df₁, -, hL₁, nz₁, hf₁⟩ := (I.part k 1 1 (Hecke.one k).cusp (Hecke.one k).cusp S (fun _ _ => 1) (fun _ _ => 1)
    one_pos one_pos one_unit one_unit (fun v _ => one_hecke I.glob v) (fun v _ => one_hecke I.glob v)).2 0
    ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero, Hecke.one_dual]⟩
  set T := ∑' v : {v // v ∉ S}, (SymplecticTransfer.qv v.1 : ℝ)⁻¹ with hT
  have q0 : ∀ v : {v // v ∉ S}, 0 ≤ (SymplecticTransfer.qv v.1 : ℝ)⁻¹ := fun v => by
    have := one_lt_q v.1; positivity
  have bd : ∀ s : ℝ, 1 < s → ‖L₁ s‖ ≤ Real.exp (2 * T) := fun s hs' => by
    have hp := hL₁ s (by simpa)
    refine le_of_tendsto ((continuous_norm.tendsto _).comp hp) (Eventually.of_forall fun F => ?_)
    simp only [Function.comp, norm_prod]
    have e1 : ∀ v ∈ F, ‖(RankinSelbergTheory.eul (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖ ≤
        Real.exp (2 * (SymplecticTransfer.qv v.1 : ℝ)⁻¹) := fun v _ => by
      obtain ⟨x, hx, x0, xq⟩ := qx v.1 hs'
      have q1 := one_lt_q v.1
      have q2 : (2 : ℝ) ≤ SymplecticTransfer.qv v.1 := SymplecticTransfer.two_le_residueCard₃ v.1
      have hx1 : x ≤ (SymplecticTransfer.qv v.1 : ℝ)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact xq.le
      have x2 : x ≤ 1 / 2 := by nlinarith
      have e : RankinSelbergTheory.eul (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) (x : ℂ) = ((1 - x : ℝ) : ℂ) := by simp [RankinSelbergTheory.eul]
      rw [show ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))) = (x : ℂ) from hx, e, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact (inv_le_exp x0.le x2).trans (Real.exp_le_exp.2 (by linarith))
    calc _ ≤ ∏ v ∈ F, Real.exp (2 * (SymplecticTransfer.qv v.1 : ℝ)⁻¹) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) e1
      _ = Real.exp (2 * ∑ v ∈ F, (SymplecticTransfer.qv v.1 : ℝ)⁻¹) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith [hs.sum_le_tsum F fun v _ => q0 v])
  have z := zero_of_bd f₁ 1 (Real.exp (2 * T)) (by simpa using df₁.continuous.continuousAt) fun s h1 h2 => by
    have e := hf₁ s (by simpa)
    have e0 : (((0 : ℝ) : ℂ)) = 0 := Complex.ofReal_zero
    rw [e0, zero_mul, sub_zero] at e
    rw [e, norm_mul, mul_comm]
    have : ‖(s : ℂ) - 1‖ = s - 1 := by
      rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [this]
    exact mul_le_mul_of_nonneg_right (bd s h1) (by linarith)
  exact nz₁ 1 (by simp) (by simpa using z)
end CMBaseChange
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (sa sa_spec)
theorem tr_lb (t : Multiset ℂ) (hc : t.map (starRingEnd ℂ) = t.map (·⁻¹)) (h3 : t.card ≤ 3) {x : ℝ} (x1 : 1 < x) {α : ℂ}
    (ha : α ∈ t) (hn : ‖α‖ = x) : x / 2 ≤ ‖t.sum‖ := by
  have x0 : 0 < x := by linarith
  have a0 : α ≠ 0 := by
    intro e; rw [e, norm_zero] at hn; linarith
  have m1 : (starRingEnd ℂ) α ∈ t.map (·⁻¹) := hc ▸ Multiset.mem_map_of_mem _ ha
  obtain ⟨β, hb, eb⟩ := Multiset.mem_map.1 m1
  have eβ : β = ((starRingEnd ℂ) α)⁻¹ := by rw [← eb, inv_inv]
  have nb : ‖β‖ = x⁻¹ := by rw [eβ, norm_inv, Complex.norm_conj, hn]
  have y1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ x1
  have y0 : 0 < x⁻¹ := inv_pos.2 x0
  have ne : β ≠ α := fun e => by
    rw [e, hn] at nb; linarith
  obtain ⟨t1, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hb' : β ∈ t1 := (Multiset.mem_cons.1 hb).resolve_left ne
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hb'
  have hxy : x * x⁻¹ = 1 := mul_inv_cancel₀ x0.ne'
  have nab : ‖α + β‖ = x + x⁻¹ := by
    have : α + β = α * ((1 + (x ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [eβ, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, Complex.normSq_eq_norm_sq, hn]
      push_cast; ring
    rw [this, norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have key : x / 2 + x⁻¹ - 1 = x⁻¹ * ((x - 1) ^ 2 + 1) / 2 := by
    linear_combination (-(x / 2 - 1)) * hxy
  have key0 : 0 ≤ x / 2 + x⁻¹ - 1 := by rw [key]; positivity
  have hr : r.card = 0 ∨ r.card = 1 := by
    simp only [Multiset.card_cons] at h3; omega
  have ec : (starRingEnd ℂ) β = α⁻¹ := by rw [eβ, map_inv₀, Complex.conj_conj]
  have ei : β⁻¹ = (starRingEnd ℂ) α := by rw [eβ, inv_inv]
  simp only [Multiset.map_cons, ec, ei] at hc
  rw [Multiset.cons_swap, Multiset.cons_inj_right, Multiset.cons_inj_right] at hc
  rcases hr with h0 | h1
  · rw [Multiset.card_eq_zero] at h0
    subst h0
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
    rw [nab]; linarith
  · obtain ⟨γ, rfl⟩ := Multiset.card_eq_one.1 h1
    have e : (starRingEnd ℂ) γ = γ⁻¹ := by simpa using hc
    have g1 : ‖γ‖ ≤ 1 := by
      by_contra c
      push Not at c
      have h5 := congrArg (fun z : ℂ => ‖z‖) e
      simp only [Complex.norm_conj, norm_inv] at h5
      have := inv_lt_one_of_one_lt₀ c
      linarith
    simp only [Multiset.sum_cons, Multiset.sum_singleton]
    have : ‖α + β‖ - ‖γ‖ ≤ ‖α + (β + γ)‖ := by
      have := norm_sub_norm_le (α + (β + γ)) γ
      have h2 := norm_sub_norm_le (α + β) (-γ)
      rw [← add_assoc]
      simpa [sub_neg_eq_add] using h2
    rw [nab] at this
    linarith
theorem sum_multiset_of_tuple {n : ℕ} (α : Fin n → ℂ) : (ms α).sum = ∑ i, α i := by
  simp [ms, Finset.sum]
theorem temperedAlmostEverywhereRankThree_of_uniformExponent (I : In) (h : DelC) : TemperedAlmostEverywhereRankThree := by
  intro k _ _ hb π u r3
  have F := AutomorphicTensorProduct.fl
  have cc : ∀ v : AutomorphicTensorProduct.Pl k, cv (cv v) = v := fun v => ((F.split k k k (le_refl k) (le_refl k)).2.2.2.2.1 v).1
  have hG := I.glob
  obtain ⟨δ, d0, hδ⟩ := h k hb {π} (by simpa [AutomorphicTensorProduct.Unit] using u) (by simp)
  have f1 : {v : AutomorphicTensorProduct.Pl k | ¬ (π.f.loc v).Sph}.Finite := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π.f
  let B := f1.toFinset
  let S : Finset (AutomorphicTensorProduct.Pl k) := B ∪ B.image cv
  have a1 : ∀ v ∉ S, (π.f.loc v).Sph ∧ (π.f.loc (cv v)).Sph := fun v hv => by
    simp only [S, Finset.mem_union, not_or] at hv
    obtain ⟨h3, h4⟩ := hv
    refine ⟨?_, ?_⟩
    · by_contra c; exact h3 (f1.mem_toFinset.2 c)
    · by_contra c; exact h4 (Finset.mem_image.2 ⟨cv v, f1.mem_toFinset.2 c, cc v⟩)
  have top : ∀ v ∉ S, (∀ α ∈ sat (π.f.loc v), ‖α‖ ≤ SymplecticTransfer.qv v ^ δ) ∧ ∃ α ∈ sat (π.f.loc v), ‖α‖ = SymplecticTransfer.qv v ^ δ := fun v hv => by
    have := hδ v ⟨fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).1,
      fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).2⟩
    simpa [Top, satI] using this
  have st : ∀ v ∉ S, (sat (π.f.loc v)).map (starRingEnd ℂ) = (sat (π.f.loc v)).map (·⁻¹) := fun v hv =>
    ((I.exp k _ π.f v π.2 u).1 (a1 v hv).1).2
  have sp : ∀ v ∉ S, HeckeM (π.f.loc v) (sa hG π v) ∧ sat (π.f.loc v) = ms (sa hG π v) := fun v hv =>
    sa_spec hG π v (a1 v hv).1
  rcases d0.eq_or_lt with rfl | dpos
  · have fin : ∀ v ∉ S, Tp {π} v := fun v hv => by
      refine ⟨fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).1, fun α hα => ?_⟩
      have hα' : α ∈ sat (π.f.loc v) := by simpa [satI] using hα
      have b : ∀ a ∈ sat (π.f.loc v), ‖a‖ ≤ 1 := fun a ha => by simpa using (top v hv).1 a ha
      have nz : ∀ a ∈ sat (π.f.loc v), a ≠ 0 := fun a ha => by
        rw [(sp v hv).2] at ha
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
        exact RankinSelbergTheory.hecke_ne (sp v hv).1 i
      have m1 : (starRingEnd ℂ) α ∈ (sat (π.f.loc v)).map (·⁻¹) := st v hv ▸ Multiset.mem_map_of_mem _ hα'
      obtain ⟨β, hβ, eb⟩ := Multiset.mem_map.1 m1
      have e : ‖β‖⁻¹ = ‖α‖ := by
        have h5 := congrArg (fun z : ℂ => ‖z‖) eb
        simpa only [Complex.norm_conj, norm_inv] using h5
      have h1 := b α hα'
      have h2 := b β hβ
      have p : 0 < ‖β‖ := norm_pos_iff.2 (nz β hβ)
      have h3 : 1 ≤ ‖β‖⁻¹ := (one_le_inv₀ p).2 h2
      linarith
    refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => ?_)
    by_contra c
    exact hv (fin v c)
  · exfalso
    apply not_summable_q I k S
    have sS : RankinSelbergTheory.Sat π.f S (sa hG π) := fun v hv => (sp v hv).1
    have J := (I.js k π.rk π.f S _ π.2 u sS).2 (1 + 2 * δ) (by linarith)
    have J1 := J.comp_injective (i := fun v : {v // v ∉ S} => ((v, 0) : {v // v ∉ S} × ℕ)) (fun a b e => (Prod.mk.inj e).1)
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) (J1.mul_left 4)
    · have := one_lt_q v.1; positivity
    · have q1 := one_lt_q v.1
      have q0 : (0 : ℝ) < SymplecticTransfer.qv v.1 := by linarith
      obtain ⟨α, ha, hn⟩ := (top v.1 v.2).2
      have hc : (sat (π.f.loc v.1)).card ≤ 3 := by rw [(sp v.1 v.2).2]; simpa [ms] using r3
      have l := tr_lb _ (st v.1 v.2) hc (Real.one_lt_rpow q1 dpos) ha hn
      rw [(sp v.1 v.2).2, sum_multiset_of_tuple] at l
      simp only [Function.comp, zero_add, pow_one, Nat.cast_zero, one_mul, div_one]
      have e : (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * SymplecticTransfer.qv v.1 ^ (-(1 + 2 * δ)) = (SymplecticTransfer.qv v.1 : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0, ← Real.rpow_neg_one]
        congr 1; push_cast; ring
      have p0 : 0 < SymplecticTransfer.qv v.1 ^ δ := Real.rpow_pos_of_pos q0 _
      have p1 : 0 < SymplecticTransfer.qv v.1 ^ (-(1 + 2 * δ)) := Real.rpow_pos_of_pos q0 _
      have l2 : (SymplecticTransfer.qv v.1 ^ δ) ^ 2 ≤ 4 * ‖∑ i, sa hG π v.1 i‖ ^ 2 := by nlinarith
      rw [← e]
      calc _ ≤ 4 * ‖∑ i, sa hG π v.1 i‖ ^ 2 * SymplecticTransfer.qv v.1 ^ (-(1 + 2 * δ)) := mul_le_mul_of_nonneg_right l2 p1.le
        _ = _ := by ring
end CMBaseChange
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
theorem nprod (s : Multiset ℂ) (h : s.map (starRingEnd ℂ) = s.map (·⁻¹)) (h0 : ∀ a ∈ s, a ≠ 0) : ‖s.prod‖ = 1 := by
  have e := congrArg Multiset.prod h
  rw [← map_multiset_prod, Multiset.prod_map_inv'] at e
  have p : s.prod ≠ 0 := Multiset.prod_ne_zero fun c => h0 0 c rfl
  have e1 := congrArg (fun z : ℂ => ‖z‖) e
  simp only [Complex.norm_conj, norm_inv] at e1
  have p0 : 0 < ‖s.prod‖ := norm_pos_iff.2 p
  have e2 : ‖s.prod‖ * ‖s.prod‖ = 1 := by
    nth_rw 1 [e1]; exact inv_mul_cancel₀ p0.ne'
  nlinarith
theorem norm_tens (s t : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ = 1) (ht : ‖t.prod‖ = 1) : ‖(tens s t).prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [tens]
  | cons a s ih =>
    have e : tens (a ::ₘ s) t = t.map (a * ·) + tens s t := by simp [tens]
    rw [e, Multiset.prod_add, norm_mul, ih fun b hb => hs b (Multiset.mem_cons_of_mem hb), Multiset.prod_map_mul, norm_mul]
    simp [Multiset.map_const', ht, hs a (Multiset.mem_cons_self _ _)]
theorem norm_powerSum_le_card₃ (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ = 1) (m : ℕ) : ‖pw s m‖ ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [pw]
  | cons a s ih =>
    rw [powerSum_cons₂, Multiset.card_cons]
    push_cast
    have := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have e : ‖a ^ m‖ = 1 := by rw [norm_pow, hs a (Multiset.mem_cons_self _ _), one_pow]
    linarith [norm_add_le (a ^ m) (pw s m)]
theorem pw_ms_eq_sum_pow {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : pw (ms α) m = ∑ i, α i ^ m := by
  simp [pw, ms, Finset.sum]; rfl
theorem powerSum_bind₂ {ι : Type} (A : Multiset ι) (f : ι → Multiset ℂ) (m : ℕ) : pw (A.bind f) m = (A.map fun a => pw (f a) m).sum := by
  simp [pw, Multiset.map_bind, Multiset.sum_bind]
theorem enum_sum' {α : Type} (X : Multiset α) (f : α → ℂ) : ∑ x : X.toEnumFinset, f x.1.1 = (X.map f).sum := by
  rw [Finset.sum_coe_sort X.toEnumFinset (fun x => f x.1), Finset.sum_eq_multiset_sum]
  conv_rhs => rw [← Multiset.map_toEnumFinset_fst X]
  rw [Multiset.map_map]; rfl
theorem sq_norm_sum {ι : Type} [Fintype ι] (a : ι → ℂ) : ‖∑ i, a i‖ ^ 2 ≤ Fintype.card ι * ∑ i, ‖a i‖ ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖a i‖)
  rw [Finset.card_univ] at this
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans this
variable {k : Fld} [NumberField k]
theorem bound_v (hG : Glob) (Z : Isob k) (T : Multiset ℂ) (hT : ∀ t ∈ T, ‖t‖ = 1) (v : AutomorphicTensorProduct.Pl k) (hZ : SphI Z v) (m : ℕ) :
    ‖pw (tens T (satI Z v)) m‖ ^ 2 ≤ (T.card : ℝ) ^ 2 *
      ((Fintype.card Z.toEnumFinset : ℝ) * ∑ i : Z.toEnumFinset, ‖∑ j, sa hG i.1.1 v j ^ m‖ ^ 2) := by
  have e : pw (satI Z v) m = ∑ i : Z.toEnumFinset, ∑ j, sa hG i.1.1 v j ^ m := by
    rw [satI, powerSum_bind₂, ← enum_sum']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(sa_spec hG i.1.1 v (hZ _ (Multiset.mem_of_mem_toEnumFinset i.2))).2, pw_ms_eq_sum_pow]
  rw [powerSum_tensor₂, norm_mul, mul_pow, e]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_powerSum_le_card₃ T hT m) 2) (sq_norm_sum _) (by positivity) (by positivity)
theorem satake_map_conj_eq_map_inv (I : In) {Z : Isob k} (uZ : AutomorphicTensorProduct.Unit Z) {v : AutomorphicTensorProduct.Pl k} (hs : SphI Z v) :
    (satI Z v).map (starRingEnd ℂ) = (satI Z v).map (·⁻¹) := by
  simp only [satI, Multiset.map_bind]
  exact Multiset.bind_congr fun π m => ((I.exp k _ π.f v π.2 (uZ π m)).1 (hs π m)).2
theorem satake_ne_zero₂ (I : In) {Z : Isob k} {v : AutomorphicTensorProduct.Pl k} (hs : SphI Z v) : ∀ a ∈ satI Z v, a ≠ 0 := fun a ha => by
  obtain ⟨π, m, h⟩ := Multiset.mem_bind.1 ha
  have sp := sa_spec I.glob π v (hs π m)
  rw [sp.2] at h
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
  exact RankinSelbergTheory.hecke_ne sp.1 i
theorem satake_normSq_lt (I : In) {Z : Isob k} (uZ : AutomorphicTensorProduct.Unit Z) {v : AutomorphicTensorProduct.Pl k} (hs : SphI Z v) : ∀ a ∈ satI Z v, ‖a‖ ^ 2 < SymplecticTransfer.qv v := fun a ha => by
  obtain ⟨π, m, h⟩ := Multiset.mem_bind.1 ha
  exact (((I.exp k _ π.f v π.2 (uZ π m)).1 (hs π m)).1 a h).1
end CMBaseChange
end
end
