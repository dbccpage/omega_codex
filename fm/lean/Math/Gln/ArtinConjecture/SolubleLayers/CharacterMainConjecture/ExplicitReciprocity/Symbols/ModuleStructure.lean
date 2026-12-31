import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.BanachSpace
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.Symb
open Disc
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X Y : Type} {R : Subring ℂ_[p]} [Fintype ι] [Fintype κ]
  {D : Disc p ι X} {f g : X → ℂ_[p]} {ε : ℝ}

theorem norm_p : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem le_one (hg : g ∈ D.int) (x) : ‖g x‖ ≤ 1 := (mem_int.1 hg).2 x
theorem coeff_le (hg : g ∈ D.int) (b) : ‖D.coeff g b‖ ≤ 1 := coeff_mem (R := padicComplexIntegers₄ p) IsRingOfIntegersOfClosed.closed hg b
theorem mul_le {x y : ℂ_[p]} (h : ‖x‖ ≤ 1) (k : ‖y‖ ≤ ε) : ‖x * y‖ ≤ ε := (norm_mul_le_of_le h k).trans (one_mul _).le

theorem null_shift (hg : g ∈ D.int) (α : M p ι) : Tendsto (fun b => D.coeff g b • shift b α) cofinite (𝓝 0) := by
  refine null_iff.2 fun ε hε => ?_
  obtain ⟨d, hd⟩ := ((null_iff.1 (null α) _ (half_pos hε)).image fun a => deg a.e).bddAbove
  have h := ((isSeries_coeff (mem_hol hg)).conv (1 / 2) (by norm_num) (by norm_num)).mul_const ‖α‖
  rw [zero_mul] at h
  refine (null_iff.1 h (ε / 2 * (1 / 2) ^ d) (by positivity)).subset fun b hb => ?_
  obtain ⟨a, ha⟩ : ∃ a : Pole p ι, ε / 2 < ‖D.coeff g b * α (a.add b)‖ := by
    simpa [norm_le] using ((half_lt_self hε).trans_le hb).not_ge
  have h1 : deg b ≤ d := le_trans (Finset.sum_le_sum fun i _ => Rat.cast_le.2 (le_add_of_nonneg_left (a.pos i).le))
    (hd ⟨a.add b, ha.le.trans (mul_le (coeff_le hg b) le_rfl), rfl⟩)
  refine le_trans ?_ (Real.le_norm_self _)
  rw [mul_right_comm]
  exact mul_le_mul (ha.le.trans (norm_mul_le_of_le le_rfl (apply_le _ _)))
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1) (by positivity) (by positivity)

theorem hasSum_shift (hg : g ∈ D.int) (α : M p ι) : HasSum (fun b => D.coeff g b • shift b α) (D.mul g α) := by
  obtain ⟨β, h⟩ := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (null_shift hg α)
  rwa [show D.mul g α = β from ofFun_eq fun a => by simpa using (h.mapL (ev a)).tsum_eq]

theorem hasSum_mul (hg : g ∈ D.int) (α : M p ι) (a : Pole p ι) :
    HasSum (fun b => D.coeff g b * α (a.add b)) (D.mul g α a) := by simpa using (hasSum_shift hg α).mapL (ev a)

theorem mul_mon (b) (α : M p ι) : D.mul (D.mon b) α = shift b α := ofFun_eq fun a => by simp [coeff_mon]
theorem mul_const (c : ℂ_[p]) (α : M p ι) : D.mul (fun _ => c) α = c • α := by
  have : (fun _ => c) = c • D.mon 0 := by ext; simp [mon]
  refine ofFun_eq fun a => ?_
  have h : a.add 0 = a := Pole.ext (add_zero _)
  rw [this, coeff_smul _ (mon_mem _)]
  simp [coeff_mon, h]

theorem norm_mul_le' (hg : g ∈ D.hol) (h : ∀ x, ‖g x‖ ≤ ε) (α : M p ι) : ‖D.mul g α‖ ≤ ε * ‖α‖ := by
  have h0 : 0 ≤ ε * ‖α‖ := mul_nonneg ((norm_nonneg _).trans (h D.nonempty.some)) (norm_nonneg _)
  unfold Disc.mul M.ofFun
  split_ifs
  · exact norm_le.2 fun a => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg h0 fun b =>
      norm_mul_le_of_le ((Disc.norm_le_iff hg).1 h b) (apply_le _ _)
  · simpa
theorem norm_mul_int (hg : g ∈ D.int) (α : M p ι) : ‖D.mul g α‖ ≤ ‖α‖ := by
  simpa using norm_mul_le' (mem_hol hg) (le_one hg) α

theorem mul_mul (hf : f ∈ D.int) (hg : g ∈ D.int) (α : M p ι) : D.mul (f * g) α = D.mul f (D.mul g α) := by
  ext a
  obtain ⟨s, hs⟩ : Summable fun b : _ × _ => D.coeff f b.1 * (D.coeff g b.2 * α (a.add (b.1 + b.2))) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (null_iff.2 fun ε hε => ?_)
    refine ((null_iff.1 (null_shift hf α) ε hε).prod (null_iff.1 (null_shift hg α) ε hε)).subset fun b hb =>
      ⟨le_trans (α := ℝ) hb ?_, le_trans (α := ℝ) hb ?_⟩
    · rw [mul_left_comm, add_comm]
      exact mul_le (coeff_le hg _) (le_trans (by simp [add_add]) (apply_le _ (a.add b.2)))
    · exact mul_le (coeff_le hf _) (le_trans (by simp [add_add]) (apply_le _ (a.add b.1)))
  trans s
  · refine (hasSum_mul (mul_mem hf hg) α a).unique ((hs.tsum_fiberwise fun b => b.1 + b.2).congr_fun fun c => ?_)
    rw [← ((coeff_mul (mem_hol hf) (mem_hol hg) c).mul_right _).tsum_eq]
    refine Eq.trans (tsum_congr fun b => ?_)
      (tsum_subtype _ fun b : _ × _ => D.coeff f b.1 * (D.coeff g b.2 * α (a.add (b.1 + b.2)))).symm
    by_cases h : b.1 + b.2 = c <;> simp [h, mul_assoc]
  · refine (hs.prod_fiberwise fun b => ?_).unique (hasSum_mul hf _ a)
    simpa only [add_add] using (hasSum_mul hg α (a.add b)).mul_left (D.coeff f b)

theorem add_mul' (hf : f ∈ D.int) (hg : g ∈ D.int) (α : M p ι) : D.mul (f + g) α = D.mul f α + D.mul g α :=
  (hasSum_shift (add_mem hf hg) α).unique (by
    simpa [coeff_add (mem_hol hf) (mem_hol hg), add_smul] using (hasSum_shift hf α).add (hasSum_shift hg α))

def mulL (hg : g ∈ D.int) : M p ι →L[ℂ_[p]] M p ι :=
  LinearMap.mkContinuous ⟨⟨D.mul g, fun α β => ofFun_eq fun a => by
    simpa [mul_add] using ((hasSum_mul hg α a).add (hasSum_mul hg β a)).tsum_eq⟩, fun c α => ofFun_eq fun a => by
    simpa [mul_left_comm] using ((hasSum_mul hg α a).mul_left c).tsum_eq⟩ 1
    fun α => norm_mul_le' (mem_hol hg) (le_one hg) α

theorem norm_mul_sub (hg : g ∈ D.int) {α β : M p ι} (h : ‖α - β‖ ≤ ε) : ‖D.mul g α - D.mul g β‖ ≤ ε := by
  rw [show D.mul g α - D.mul g β = D.mul g (α - β) from ((mulL hg).map_sub α β).symm]
  exact (norm_mul_int hg _).trans h

variable (D) in
def act : D.int →+* M p ι →L[ℂ_[p]] M p ι where
  toFun g := mulL g.2
  map_one' := ContinuousLinearMap.ext fun α => (mul_const 1 α).trans (one_smul _ _)
  map_zero' := ContinuousLinearMap.ext fun α => (mul_const 0 α).trans (zero_smul _ _)
  map_mul' f g := ContinuousLinearMap.ext (mul_mul f.2 g.2)
  map_add' f g := ContinuousLinearMap.ext (add_mul' f.2 g.2)

theorem sub_mul' (hf : f ∈ D.int) (hg : g ∈ D.int) (α : M p ι) : D.mul (f - g) α = D.mul f α - D.mul g α := by
  rw [eq_sub_iff_add_eq, ← add_mul' (sub_mem hf hg) hg, sub_add_cancel]

theorem mul_mem' [hR : IsRingOfIntegersOfClosed R] (hg : g ∈ D.holIn R) {α : M p ι} (h : ∀ a, α a ∈ R) (a) : D.mul g α a ∈ R :=
  hR.closed.mem_of_tendsto (hasSum_mul (holIn_mono hR.le hg) α a) (.of_forall fun _ =>
    R.sum_mem fun b _ => mul_mem (coeff_mem hR.closed hg b) (h _))

theorem pows_mem (a : ι → PInvertedNaturals p) (i) : D.pows a i ∈ D.holIn R := T_mem i (a i)
theorem pows_eq [DecidableEq ι] (a : ι → PInvertedNaturals p) (i) : D.pows a i = D.mon (Pi.single i (a i)) := by
  ext x; rw [mon, Fintype.prod_eq_single i fun j h => by simp [h]]; simp [pows]
theorem prod_pows (a : ι → PInvertedNaturals p) : ∏ i, D.pows a i = D.mon a := by ext; simp [mon, pows]
theorem mul_pows (a : Pole p ι) (i) : D.mul (D.pows a.e i) (.single a) = 0 := by
  classical
  rw [pows_eq, mul_mon, shift_single_zero (i := i) (by simp)]

variable (D) in
def ann (α : M p ι) (hε : 0 ≤ ε) : Ideal D.int where
  carrier := {g | ‖D.mul g.1 α‖ ≤ ε}
  zero_mem' := by show ‖D.mul (fun _ => 0) α‖ ≤ ε; simpa [mul_const]
  add_mem' {f g} h k := by show ‖D.mul (f.1 + g.1) α‖ ≤ ε; rw [add_mul' f.2 g.2]; exact ultra h k
  smul_mem' f g h := by
    show ‖D.mul (f.1 * g.1) α‖ ≤ ε; rw [mul_mul f.2 g.2]; exact (norm_mul_int f.2 _).trans h

theorem mem_ann {α : M p ι} {hε : 0 ≤ ε} {g : D.int} : g ∈ ann D α hε ↔ ‖D.mul g.1 α‖ ≤ ε := Iff.rfl
theorem var_mem_ann (a : Pole p ι) (hε : 0 ≤ ε) (i) : D.var _ i (a.e i) ∈ ann D (.single a) hε := by
  show ‖D.mul (D.pows a.e i) _‖ ≤ ε; simpa [mul_pows]
theorem small_mem_ann (a : Pole p ι) (hε : 0 ≤ ε) {g : D.int} (h : ∀ x, ‖g.1 x‖ ≤ ε) : g ∈ ann D (.single a) hε :=
  (norm_mul_le' (mem_hol g.2) h _).trans (mul_le_of_le_one_right hε (norm_single a))
theorem p_mem_ann (α : M p ι) (hε : 0 < ε) : (p : D.int) ∈ (ann D α hε.le).radical := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p (p := p))).smul_const α).norm
  obtain ⟨n, hn⟩ := (this.eventually (ge_mem_nhds (by simpa : _ < ε))).exists
  rw [← mul_const (D := D)] at hn
  exact ⟨n, hn⟩

theorem var_add (i a b) : D.var R i (a + b) = D.var R i a * D.var R i b :=
  Subtype.ext (funext fun x => (D.T x i).map_add_eq_mul a b)
theorem var_nsmul (i) (n : ℕ) (a) : D.var R i (n • a) = D.var R i a ^ n :=
  Subtype.ext (funext fun x => (D.T x i).map_nsmul_eq_pow n a)
theorem exists_nat (a : PInvertedNaturals p) : ∃ (n : ℕ) (c : PInvertedNaturals p), n • 1 = c + a := by
  obtain ⟨n, hn⟩ := exists_nat_ge a.1
  exact ⟨n, exists_exponent_eq_add_of_le (by rw [nsmul_one]; exact hn)⟩

theorem defIdeal_le {I : Ideal (D.holIn R)} (h : (p : D.holIn R) ∈ I.radical) {a : ι → PInvertedNaturals p}
    (k : ∀ i, D.var R i (a i) ∈ I.radical) : D.defIdeal R ≤ I.radical := by
  refine Ideal.span_le.2 (Set.insert_subset h (Set.range_subset_iff.2 fun i => ?_))
  obtain ⟨n, c, e⟩ := exists_nat (a i)
  refine Ideal.mem_radical_of_pow_mem (m := n) ?_
  rw [← var_nsmul, e, var_add]; exact Ideal.mul_mem_left _ _ (k i)

theorem semilinear {E : Disc p κ Y} {φ : Y → X} (hφ : E.IsMor D (padicComplexIntegers₄ p) φ) (L : M p ι →L[ℂ_[p]] M p κ)
    (H : ∀ b a, L (shift b (.single a)) = E.mul (D.mon b ∘ φ) (L (.single a))) (hg : g ∈ D.int) (α) :
    L (D.mul g α) = E.mul (g ∘ φ) (L α) := by
  classical
  have ext {g} (hg : g ∈ D.int) (h : ∀ a, L (D.mul g (.single a)) = E.mul (g ∘ φ) (L (.single a))) :
      ∀ α, L (D.mul g α) = E.mul (g ∘ φ) (L α) := clm_ext (L ∘L mulL hg) (mulL (hφ.comp_mem hg) ∘L L) h
  have hc (c α) : L (D.mul (fun _ => c) α) = E.mul (fun _ => c) (L α) := by simp [mul_const]
  have hpoly (f) (hf : f ∈ D.poly (padicComplexIntegers₄ p)) : ∀ α, L (D.mul f α) = E.mul (f ∘ φ) (L α) := by
    induction hf using Subring.closure_induction with
    | mem f hf =>
      obtain ⟨c, -, rfl⟩ | ⟨b, rfl⟩ := hf
      · exact hc c
      · exact ext (mon_mem b) fun a => by rw [mul_mon, H]
    | zero => exact hc 0
    | one => exact hc 1
    | add f g hf hg a b =>
      intro α
      rw [add_mul' (poly_le hf) (poly_le hg), map_add, a, b]
      exact (add_mul' (hφ.comp_mem (poly_le hf)) (hφ.comp_mem (poly_le hg)) _).symm
    | neg f hf a =>
      intro α
      rw [← zero_sub, sub_mul' (zero_mem _) (poly_le hf), map_sub, a, show L (D.mul 0 α) = _ from hc 0 α]
      exact (sub_mul' (zero_mem _) (hφ.comp_mem (poly_le hf)) _).symm
    | mul f g hf hg a b =>
      intro α
      rw [mul_mul (poly_le hf) (poly_le hg), a, b]
      exact (mul_mul (hφ.comp_mem (poly_le hf)) (hφ.comp_mem (poly_le hg)) _).symm
  refine ext hg (fun a => eq_of_close fun ε hε => ?_) α
  obtain ⟨δ, hδ, hL⟩ := exists_pos_mul_lt hε ‖L‖
  have : D.defIdeal _ ≤ (ann D (.single a) hδ.le ⊓ (ann E (L (.single a)) hε.le).comap hφ.hom).radical := by
    rw [Ideal.radical_inf]
    refine le_inf (defIdeal_le (p_mem_ann _ hδ) fun i => Ideal.le_radical (var_mem_ann a _ i))
      (defIdeal_le (a := a.e) ?_ fun i => Ideal.le_radical ?_)
    · rw [← Ideal.comap_radical, Ideal.mem_comap, map_natCast]; exact p_mem_ann _ hε
    · show ‖E.mul (D.pows a.e i ∘ φ) _‖ ≤ ε
      rw [pows_eq, ← H, shift_single_zero (i := i) (by simp)]; simpa using hε.le
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg this (Submodule.fg_span (Set.toFinite _))
  obtain ⟨f, hf, e⟩ := exists_poly ⟨g, hg⟩ n
  have h1 : ‖D.mul (g - f.1) (.single a)‖ ≤ δ := (hn e).1
  have h2 : ‖E.mul (g ∘ φ - f.1 ∘ φ) (L (.single a))‖ ≤ ε := (hn e).2
  rw [sub_mul' hg f.2] at h1
  rw [sub_mul' (hφ.comp_mem hg) (hφ.comp_mem f.2), ← hpoly _ hf] at h2
  simpa using ultra_sub ((L.le_opNorm_of_le h1).trans hL.le) h2

end ArtinSoluble.C.Rec.Symb
