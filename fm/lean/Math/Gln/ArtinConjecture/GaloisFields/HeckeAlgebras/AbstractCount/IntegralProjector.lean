import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AbstractCount.FormsFreeModule
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical Matrix Topology
open AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.UnitaryFormCount Filter
noncomputable section
namespace ArtinGaloisProofs.B3abs
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {Γ₁ Γ' κ I : Type} [Group Γ₁] [Group Γ'] [Fintype κ] [DecidableEq κ]
  {Δ : Subgroup (Γ₁ × Γ')} {K K₁ : Subgroup Γ₁} {U' : Subgroup Γ'}
  {τ₁ : Γ₁ → Matrix κ κ (OE E)} {τ' : Γ' → Matrix κ κ (OE E)}
  {J : I → Finset Γ'} {cf : I → Γ' → Matrix κ κ (OE E)} {c₀ : I → OE E}

theorem T_act (C : Cx Δ K K₁ U' τ₁ τ') {J : Finset Γ'} {cf : Γ' → Matrix κ κ (OE E)}
    (hc : ∀ a ∈ K₁, ∀ j, Commute (τ₁ a) (cf j)) {a : Γ₁} (ha : a ∈ K₁) (f : Fn p Γ₁ Γ' κ) :
    T J cf (act τ₁ a f) = act τ₁ a (T J cf f) := by
  funext x
  show (∑ j ∈ J, up (cf j) *ᵥ up (τ₁ a) *ᵥ f (x * (1, j) * (a, 1))) =
    up (τ₁ a) *ᵥ ∑ j ∈ J, up (cf j) *ᵥ f (x * (a, 1) * (1, j))
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [up_mv, up_mv, (hc a ha j).eq, mul_assoc, mul_assoc,
    show ((1 : Γ₁), j) * (a, (1 : Γ')) = (a, 1) * (1, j) by simp]

theorem act_int {a : Γ₁} {f : Fn p Γ₁ Γ' κ} (h : IsInt E f) : IsInt E (act τ₁ a f) := fun x i => mv_int _ (h _) i

theorem pow_eig {Y : Module.End (Ql p) (Fn p Γ₁ Γ' κ)} {f : Fn p Γ₁ Γ' κ} {a : Ql p} (h : Y f = a • f) :
    ∀ n : ℕ, (Y ^ n) f = a ^ n • f
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Module.End.mul_apply, h, map_smul, pow_eig h n, smul_smul, pow_succ']

variable (Δ K K₁ U' τ₁ τ' J cf c₀)
structure Adj (Y : Module.End (Ql p) (Fn p Γ₁ Γ' κ)) : Prop where
  mem : ∀ f ∈ M Δ K U' τ₁ τ', Y f ∈ M Δ K U' τ₁ τ'
  int : ∀ f, IsInt E f → IsInt E (Y f)
  comm : ∀ a ∈ K₁, ∀ f, Y (act τ₁ a f) = act τ₁ a (Y f)
def LinkedEigenforms : Set (Fn p Γ₁ Γ' κ) :=
  {f | f ∈ M Δ K U' τ₁ τ' ∧ ∀ b, ∃ c : Ql p, ‖c - c₀ b‖ < 1 ∧ T (J b) (cf b) f = c • f}
def IntegralEigenforms : Set (Fn p Γ₁ Γ' κ) :=
  {f | f ∈ M Δ K U' τ₁ τ' ∧ ∀ b, ∃ c : Ql p, ‖c‖ ≤ 1 ∧ T (J b) (cf b) f = c • f}
variable {Δ K K₁ U' τ₁ τ' J cf c₀}

theorem mem_Es_of_mem_Gs {f : Fn p Γ₁ Γ' κ} (h : f ∈ LinkedEigenforms Δ K U' τ₁ τ' J cf c₀) : f ∈ IntegralEigenforms Δ K U' τ₁ τ' J cf :=
  ⟨h.1, fun b => let ⟨c, hc, e⟩ := h.2 b; ⟨c, by
    simpa using (IsUltrametricDist.norm_add_le_max (c - c₀ b) (c₀ b : Ql p)).trans (max_le hc.le (nle _)), e⟩⟩

namespace Adj
variable {Y Z : Module.End (Ql p) (Fn p Γ₁ Γ' κ)}
theorem one : Adj Δ K K₁ U' τ₁ τ' 1 := ⟨fun f h => h, fun f h => h, fun a _ f => rfl⟩
theorem mul (hY : Adj Δ K K₁ U' τ₁ τ' Y) (hZ : Adj Δ K K₁ U' τ₁ τ' Z) : Adj Δ K K₁ U' τ₁ τ' (Y * Z) :=
  ⟨fun f h => hY.mem _ (hZ.mem f h), fun f h => hY.int _ (hZ.int f h), fun a ha f => by
    simp [hZ.comm a ha, hY.comm a ha]⟩
theorem sub (hY : Adj Δ K K₁ U' τ₁ τ' Y) (hZ : Adj Δ K K₁ U' τ₁ τ' Z) : Adj Δ K K₁ U' τ₁ τ' (Y - Z) :=
  ⟨fun f h => sub_mem (hY.mem f h) (hZ.mem f h), fun f h x i => sub_mem (hY.int f h x i) (hZ.int f h x i),
    fun a ha f => by simp [hY.comm a ha, hZ.comm a ha, map_sub]⟩
theorem smul (o : OE E) : Adj Δ K K₁ U' τ₁ τ' ((o : Ql p) • (1 : Module.End (Ql p) (Fn p Γ₁ Γ' κ))) :=
  ⟨fun f h => Submodule.smul_mem _ _ h, fun f h x i => mul_mem o.2 (h x i), fun a _ f => by simp⟩
theorem pow (hY : Adj Δ K K₁ U' τ₁ τ' Y) : ∀ n : ℕ, Adj Δ K K₁ U' τ₁ τ' (Y ^ n)
  | 0 => by rw [pow_zero]; exact one
  | n + 1 => by rw [pow_succ]; exact (pow hY n).mul hY
end Adj

variable [Finite (LevelDoubleCosetQuotient Δ K₁ U')] [Finite (↥K₁ ⧸ K.subgroupOf K₁)]

theorem M_fin (C : Cx Δ K K₁ U' τ₁ τ') : FiniteDimensional (Ql p) (M Δ K U' τ₁ τ') :=
  Submodule.finiteDimensional_of_le
    (show M Δ K U' τ₁ τ' ≤ LinearMap.range (ext Δ K K₁ U' τ₁ τ') from fun f hf => ⟨_, C.ext_co hf⟩)

theorem eig_le (C : Cx Δ K K₁ U' τ₁ τ') (hc : ∀ a ∈ K₁, ∀ b j, Commute (τ₁ a) (cf b j)) {f : Fn p Γ₁ Γ' κ}
    (hf : f ∈ M Δ K U' τ₁ τ') (h0 : f ≠ 0) {b : I} {c : Ql p} (h : T (J b) (cf b) f = c • f) : ‖c‖ ≤ 1 := by
  have := Fintype.ofFinite (LevelDoubleCosetQuotient Δ K₁ U')
  have := Fintype.ofFinite (↥K₁ ⧸ K.subgroupOf K₁)
  set a := co Δ K K₁ U' τ₁ f with ha
  have hB : ∀ q g i, ‖a q g i‖ ≤ ‖a‖ := fun q g i =>
    ((norm_le_pi_norm (a q g) i).trans (norm_le_pi_norm (a q) g)).trans (norm_le_pi_norm a q)
  have hne : a ≠ 0 := fun e => h0 (by rw [← C.ext_co hf, ← ha, e, map_zero])
  have hb : Bd ‖a‖ f := by
    rw [← C.ext_co hf]
    exact fun x i => mv_bd _ (norm_nonneg _) (fun j => hB _ _ j) i
  have hle : ‖c • a‖ ≤ ‖a‖ := by
    rw [ha, ← map_smul, ← h, ← ha]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun q => ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun g => ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun i => ?_
    exact mv_bd _ (norm_nonneg _) (T_bd _ _ (norm_nonneg _) hb _) i
  rw [norm_smul] at hle
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hne)

theorem sel (C : Cx Δ K K₁ U' τ₁ τ') (hc : ∀ a ∈ K₁, ∀ b j, Commute (τ₁ a) (cf b j))
    (hT : ∀ f ∈ M Δ K U' τ₁ τ', ∀ b, T (J b) (cf b) f ∈ M Δ K U' τ₁ τ') (S : Finset (Fn p Γ₁ Γ' κ))
    (hS : ∀ f ∈ S, f ∈ IntegralEigenforms Δ K U' τ₁ τ' J cf ∧ f ∉ LinkedEigenforms Δ K U' τ₁ τ' J cf c₀) :
    ∃ Y, Adj Δ K K₁ U' τ₁ τ' Y ∧ (∀ f ∈ IntegralEigenforms Δ K U' τ₁ τ' J cf, ∃ a : Ql p, ‖a‖ ≤ 1 ∧ Y f = a • f) ∧
      (∀ f ∈ LinkedEigenforms Δ K U' τ₁ τ' J cf c₀, ∃ a : Ql p, ‖a - 1‖ < 1 ∧ Y f = a • f) ∧
      ∀ f ∈ S, ∃ a : Ql p, ‖a‖ < 1 ∧ Y f = a • f := by
  induction S using Finset.induction with
  | empty => exact ⟨1, .one, fun f _ => ⟨1, by simp, by simp⟩, fun f _ => ⟨1, by simp, by simp⟩, by simp⟩
  | insert f₁ S hn ih =>
    obtain ⟨Y, hY, hE, hG, hB⟩ := ih fun f hf => hS f (Finset.mem_insert_of_mem hf)
    obtain ⟨h1, h2⟩ := hS f₁ (Finset.mem_insert_self _ _)
    obtain ⟨b, hb⟩ : ∃ b, ∀ c : Ql p, ‖c - c₀ b‖ < 1 → T (J b) (cf b) f₁ ≠ c • f₁ := by
      by_contra h'
      push Not at h'
      exact h2 ⟨h1.1, h'⟩
    obtain ⟨c₁, hc₁, e₁⟩ := h1.2 b
    have hu : ‖c₁ - c₀ b‖ = 1 := le_antisymm
      (by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc₁ (by rw [norm_neg]; exact nle _))) (not_lt.1 fun hl => hb _ hl e₁)
    obtain ⟨N, hN, hN1⟩ := unit_pow hu
    let y : Module.End (Ql p) (Fn p Γ₁ Γ' κ) := 1 - (T (J b) (cf b) - (c₀ b : Ql p) • 1) ^ N
    have hy : Adj Δ K K₁ U' τ₁ τ' y := Adj.one.sub (((⟨fun f hf => hT f hf b, fun f hf => T_int _ _ hf,
      fun a ha f => T_act C (fun a ha j => hc a ha b j) ha f⟩ : Adj Δ K K₁ U' τ₁ τ' (T (J b) (cf b))).sub
        (Adj.smul _)).pow N)
    have hval : ∀ f (c : Ql p), T (J b) (cf b) f = c • f → y f = (1 - (c - c₀ b) ^ N) • f := fun f c e => by
      have : (T (J b) (cf b) - (c₀ b : Ql p) • 1 : Module.End (Ql p) (Fn p Γ₁ Γ' κ)) f = (c - c₀ b) • f := by
        simp [e, sub_smul]
      simp [y, pow_eig this N, sub_smul]
    have hsub : ∀ c : Ql p, ‖c‖ ≤ 1 → ‖1 - (c - c₀ b) ^ N‖ ≤ 1 := fun c h => by
      have hd : ‖c - (c₀ b : Ql p)‖ ≤ 1 := by
        simpa [sub_eq_add_neg] using (IsUltrametricDist.norm_add_le_max c (-(c₀ b : Ql p))).trans
          (max_le h (by rw [norm_neg]; exact nle _))
      refine one_le_max ?_
      simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hd
    refine ⟨Y * y, hY.mul hy, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨a, ha, ea⟩ := hE f hf
      obtain ⟨c, hcn, ec⟩ := hf.2 b
      exact ⟨(1 - (c - c₀ b) ^ N) * a, by rw [norm_mul]; exact mul_le_one₀ (hsub c hcn) (norm_nonneg _) ha,
        by rw [Module.End.mul_apply, hval f c ec, map_smul, ea, smul_smul]⟩
    · obtain ⟨a, ha, ea⟩ := hG f hf
      obtain ⟨c, hcn, ec⟩ := hf.2 b
      refine ⟨(1 - (c - c₀ b) ^ N) * a, ?_, by rw [Module.End.mul_apply, hval f c ec, map_smul, ea, smul_smul]⟩
      have e : (1 - (c - c₀ b) ^ N) * a - 1 = (a - 1) + -((c - c₀ b) ^ N * a) := by ring
      rw [e]
      refine norm_add_lt_of_lt_of_lt₂ ha ?_
      rw [norm_neg, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (one_le_max ha.le)).trans_lt
        (pow_lt_one₀ (norm_nonneg _) hcn hN.ne')
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · obtain ⟨a, ha, ea⟩ := hE f h1
        exact ⟨(1 - (c₁ - c₀ b) ^ N) * a, by
          rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt hN1,
          by rw [Module.End.mul_apply, hval f c₁ e₁, map_smul, ea, smul_smul]⟩
      · obtain ⟨a, ha, ea⟩ := hB f hf
        obtain ⟨c, hcn, ec⟩ := (hS f (Finset.mem_insert_of_mem hf)).1.2 b
        exact ⟨(1 - (c - c₀ b) ^ N) * a, by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hsub c hcn)).trans_lt ha,
          by rw [Module.End.mul_apply, hval f c ec, map_smul, ea, smul_smul]⟩

def Lim (Y : Module.End (Ql p) (Fn p Γ₁ Γ' κ)) (f g : Fn p Γ₁ Γ' κ) : Prop :=
  Tendsto (fun n : ℕ => (Y ^ p ^ n) f) atTop (𝓝 g)

theorem Lim.zero {Y : Module.End (Ql p) (Fn p Γ₁ Γ' κ)} : Lim Y 0 0 := by simp [Lim]
theorem Lim.add {Y : Module.End (Ql p) (Fn p Γ₁ Γ' κ)} {f g f' g' : Fn p Γ₁ Γ' κ} (h : Lim Y f g)
    (h' : Lim Y f' g') : Lim Y (f + f') (g + g') := by simpa [Lim] using Filter.Tendsto.add h h'
theorem Lim.smul {Y : Module.End (Ql p) (Fn p Γ₁ Γ' κ)} {f g : Fn p Γ₁ Γ' κ} (h : Lim Y f g) (c : Ql p) :
    Lim Y (c • f) (c • g) := by simpa [Lim] using Filter.Tendsto.const_smul h c

theorem Lim.act {Y : Module.End (Ql p) (Fn p Γ₁ Γ' κ)} {f g : Fn p Γ₁ Γ' κ} (h : Lim Y f g)
    (hY : Adj Δ K K₁ U' τ₁ τ' Y) {a : Γ₁} (ha : a ∈ K₁) : Lim Y (act τ₁ a f) (act τ₁ a g) := by
  have hcont : Continuous (fun f : Fn p Γ₁ Γ' κ => ArtinGaloisProofs.B3abs.act τ₁ a f) :=
    continuous_pi fun x => Continuous.matrix_mulVec continuous_const (continuous_apply _)
  simpa only [Lim, Function.comp_def, (hY.pow _).comm a ha] using (hcont.tendsto g).comp h

theorem Lim.int {Y : Module.End (Ql p) (Fn p Γ₁ Γ' κ)} {f g : Fn p Γ₁ Γ' κ} (h : Lim Y f g)
    (fd : FiniteDimensional ℚ_[p] E) (hY : Adj Δ K K₁ U' τ₁ τ' Y) (hf : IsInt E f) : IsInt E g := fun x i =>
  (isClosed_OE E fd).mem_of_tendsto ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h x)) i)
    (Eventually.of_forall fun n => (hY.pow _).int f hf x i)

theorem exists_Y (C : Cx Δ K K₁ U' τ₁ τ') (hc : ∀ a ∈ K₁, ∀ b j, Commute (τ₁ a) (cf b j))
    (hT : ∀ f ∈ M Δ K U' τ₁ τ', ∀ b, T (J b) (cf b) f ∈ M Δ K U' τ₁ τ')
    (hsp : M Δ K U' τ₁ τ' ≤ Submodule.span (Ql p)
      {f | f ∈ M Δ K U' τ₁ τ' ∧ ∀ b, ∃ c : Ql p, T (J b) (cf b) f = c • f}) :
    ∃ Y, Adj Δ K K₁ U' τ₁ τ' Y ∧
      (∀ f ∈ Submodule.span (Ql p) (LinkedEigenforms Δ K U' τ₁ τ' J cf c₀), Lim Y f f) ∧
      ∀ f ∈ M Δ K U' τ₁ τ', ∃ g ∈ Submodule.span (Ql p) (LinkedEigenforms Δ K U' τ₁ τ' J cf c₀), Lim Y f g := by
  have hEs : {f | f ∈ M Δ K U' τ₁ τ' ∧ ∀ b, ∃ c : Ql p, T (J b) (cf b) f = c • f} ⊆ IntegralEigenforms Δ K U' τ₁ τ' J cf := by
    rintro f ⟨hf, h⟩
    refine ⟨hf, fun b => ?_⟩
    by_cases h0 : f = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨c, e⟩ := h b
      exact ⟨c, eig_le C hc hf h0 e, e⟩
  have hM : M Δ K U' τ₁ τ' = Submodule.span (Ql p) (IntegralEigenforms Δ K U' τ₁ τ' J cf) :=
    le_antisymm (hsp.trans (Submodule.span_mono hEs)) (Submodule.span_le.2 fun f hf => hf.1)
  have hfg : (M Δ K U' τ₁ τ').FG := Module.Finite.iff_fg.1 (M_fin C)
  rw [hM] at hfg
  obtain ⟨S, hS, hSe⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨Y, hY, -, hG, hB⟩ := sel (c₀ := c₀) C hc hT (S.filter (· ∉ LinkedEigenforms Δ K U' τ₁ τ' J cf c₀))
    fun f hf => ⟨hS (Finset.mem_filter.1 hf).1, (Finset.mem_filter.1 hf).2⟩
  have hfix : ∀ f ∈ Submodule.span (Ql p) (LinkedEigenforms Δ K U' τ₁ τ' J cf c₀), Lim Y f f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, ha, ea⟩ := hG f hf
      simpa only [Lim, pow_eig ea, one_smul] using (tend_one ha).smul_const f
    | zero => exact Lim.zero
    | add f g _ _ hf hg => exact hf.add hg
    | smul c f _ hf => exact hf.smul c
  refine ⟨Y, hY, hfix, fun f hf => ?_⟩
  rw [hM, hSe] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    by_cases hg : f ∈ LinkedEigenforms Δ K U' τ₁ τ' J cf c₀
    · exact ⟨f, Submodule.subset_span hg, hfix f (Submodule.subset_span hg)⟩
    · obtain ⟨a, ha, ea⟩ := hB f (Finset.mem_filter.2 ⟨hf, hg⟩)
      exact ⟨0, zero_mem _, by simpa only [Lim, pow_eig ea, zero_smul] using (tend_zero ha).smul_const f⟩
  | zero => exact ⟨0, zero_mem _, Lim.zero⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', h1, h2⟩ := hf
    obtain ⟨g', h3, h4⟩ := hg
    exact ⟨f' + g', add_mem h1 h3, h2.add h4⟩
  | smul c f _ hf =>
    obtain ⟨f', h1, h2⟩ := hf
    exact ⟨c • f', Submodule.smul_mem _ _ h1, h2.smul c⟩

end ArtinGaloisProofs.B3abs
