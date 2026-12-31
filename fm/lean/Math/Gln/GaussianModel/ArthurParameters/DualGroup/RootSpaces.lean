import Gln.GaussianModel.ArthurParameters.DualGroup.PolarForm

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.DualLieAlgebra
open Matrix Module
variable {ι L : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H} (A : b.A = C.Aᵀ) {q : ℕ} {g : ι → ℂˣ} {S T U : (ι → ℤ) → Prop} {x y : L}

def weight (μ : ι → ℤ) : Submodule ℂ L := ⨅ (g) (q), End.eigenspace (turn A g).toLinearMap (value g μ) ⊓
  End.eigenspace (LieAlgebra.ad ℂ L (neutral C b q g)) (height q g μ)

theorem mem_weight {μ} : x ∈ weight A μ ↔ ∀ g q, turn A g x = value g μ • x ∧ ⁅neutral C b q g, x⁆ = (height q g μ : ℂ) • x := by simp [weight]

def part (S : (ι → ℤ) → Prop) : Submodule ℂ L := ⨆ (μ) (_ : S μ), weight A μ

theorem mem_part {μ} (h : x ∈ weight A μ) (s : S μ) : x ∈ part A S := Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem s h)

theorem part_mono (h : ∀ μ, S μ → T μ) : part A S ≤ part A T := biSup_mono h

theorem e_mem (i) : b.e i ∈ weight A (Pi.single i 1) := by simp [mem_weight, neutral_lie A]

theorem f_mem (i) : b.f i ∈ weight A (-Pi.single i 1) := by simp [mem_weight, neutral_lie A, value_neg]

theorem lie_mem_part (p : x ∈ part A S) (r : y ∈ part A T) (h : ∀ μ ν, S μ → T ν → U (μ + ν)) : ⁅x, y⁆ ∈ part A U := by
  suffices part A S ≤ (part A U).comap (LieAlgebra.ad ℂ L y) by simpa using neg_mem (Submodule.mem_comap.1 (this p))
  refine iSup₂_le fun μ s x p => ?_
  suffices part A T ≤ (part A U).comap (LieAlgebra.ad ℂ L x) by simpa using neg_mem (Submodule.mem_comap.1 (this r))
  refine iSup₂_le fun ν t y r => mem_part A ((mem_weight A).2 fun g q => ?_) (h μ ν s t)
  simp [-Complex.coe_smul, leibniz_lie _ x y, (mem_weight A).1 p g q, (mem_weight A).1 r g q, smul_smul, value_add, mul_comm, add_smul]

theorem mem_signed (x) : x ∈ part A fun μ => 0 ≤ μ ∨ μ ≤ 0 := by
  have span {S : (ι → ℤ) → Prop} (add : ∀ μ ν, S μ → S ν → S (μ + ν)) {e : ι → L} (h : ∀ i, e i ∈ part A S) {x}
      (m : x ∈ LieSubalgebra.lieSpan ℂ L (Set.range e)) : x ∈ part A S :=
    (LieSubalgebra.lieSpan_le (K := ⟨part A S, fun p q => lie_mem_part A p q add⟩)).2 (Set.range_subset_iff.2 h) m
  refine LieSubmodule.iSup_induction _ (motive := (· ∈ part A _)) (b.iSup_cartan_borelLower_borelUpper_eq_top.ge (LieSubmodule.mem_top x))
    (fun i x m => ?_) (zero_mem _) fun _ _ => add_mem
  fin_cases i
  · obtain ⟨c, rfl⟩ := (mem_cartan b).1 m
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ((b.sl2 i).lie_e_f ▸ ?_)
    exact lie_mem_part A (mem_part A (S := (· = _)) (e_mem A i) rfl) (mem_part A (S := (· = _)) (f_mem A i) rfl) (by rintro _ _ rfl rfl; simp)
  · exact part_mono A (fun _ => .inr) (span (S := (· ≤ 0)) (fun _ _ => add_nonpos) (fun i => mem_part A (f_mem A i) (by simp)) m)
  · exact part_mono A (fun _ => .inl) (span (S := (0 ≤ ·)) (fun _ _ => add_nonneg) (fun i => mem_part A (e_mem A i) (by simp)) m)

theorem mem_part_and (m : x ∈ part A S) (D : End ℂ L) (a : (ι → ℤ) → ℂ) (h : ∀ μ, ∀ x ∈ weight A μ, D x = a μ • x) {c : ℂ} (e : D x = c • x) :
    x ∈ part A fun μ => S μ ∧ a μ = c := by
  replace h (μ x m) := End.mem_eigenspace_iff.2 (h μ x m)
  have : part A S ≤ (part A fun μ => S μ ∧ a μ = c) ⊔ ⨆ d ≠ c, D.eigenspace d := iSup₂_le fun μ s x m => by
    by_cases e : a μ = c
    exacts [Submodule.mem_sup_left (mem_part A m ⟨s, e⟩), Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem e (h μ x m)))]
  obtain ⟨y, p, z, r, rfl⟩ := Submodule.mem_sup.1 (this m)
  have le : (part A fun μ => S μ ∧ a μ = c) ≤ D.eigenspace c := iSup₂_le fun μ s => s.2 ▸ h μ
  rwa [Submodule.disjoint_def.1 (D.eigenspaces_iSupIndep c) z (by simpa using (D.eigenspace c).sub_mem (End.mem_eigenspace_iff.2 e) (le p)) r, add_zero]

theorem mem_part_height (m : x ∈ part A S) {r : ℝ} (e : ⁅neutral C b q g, x⁆ = (r : ℂ) • x) : x ∈ part A fun μ => S μ ∧ height q g μ = r := by
  simpa using mem_part_and A m (LieAlgebra.ad ℂ L _) _ (fun _ _ m => ((mem_weight A).1 m g q).2) e

theorem mem_part_value (m : x ∈ part A S) {c : ℂ} (e : turn A g x = c • x) : x ∈ part A fun μ => S μ ∧ value g μ = c :=
  mem_part_and A m (turn A g).toLinearMap _ (fun _ _ m => ((mem_weight A).1 m g 0).1) e

theorem eq_zero_of_part (m : x ∈ part A S) (no : ∀ μ, ¬S μ) : x = 0 := by simpa [part, no] using m

theorem height_eq (μ) : height q g μ = ∑ i, μ i * height q g (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' μ]
  simp only [map_sum, map_zsmul]
  simp

variable (big : 1 < q)
include big

theorem _root_.ArthurParameters.HasArthurForm.triple (h : HasArthurForm b q g) : (∀ i, ∃ d : ℤ, height q g (Pi.single i 1) = d) ∧
    ∃ e f, turn A g e = (q : ℂ) • e ∧ turn A g f = (q : ℂ)⁻¹ • f ∧ ⁅e, f⁆ = neutral C b q g := by
  obtain ⟨s, u, d, h, e, f, hs, ⟨mem, hh⟩, ⟨he, hf, ef⟩, ⟨se, sf⟩, hg⟩ := h
  have pos := zero_lt_one.trans (one_lt_sqrt big)
  have norm (i) : ‖(g i : ℂ)‖ = √q ^ d i := by simp [hg, hs, abs_of_pos pos]
  have ht (i) : height q g (Pi.single i 1) = d i := by
    rw [height_apply, value_single, norm, ← Real.rpow_intCast, Real.logb_rpow pos (one_lt_sqrt big).ne']
  have ph (i) : phase g i = u i := by
    rw [phase, Units.val_mk0, div_eq_iff (by simp), norm, hg, Complex.ofReal_zpow]
  have same (x) : s x = turn A (phase g) x := by induction x using gen_induction b <;> simp [hs, ph, LieEquiv.map_lie, *]
  obtain rfl : h = neutral C b q g := by
    obtain ⟨c, hc⟩ := (mem_cartan b).1 (sub_mem mem (neutral_mem (C := C) (b := b) q g))
    obtain rfl : c = 0 := vecMul_injective_of_isUnit (C.finite.isUnit_map ℂ) <| funext fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero (by
      simpa [-Complex.coe_smul, sum_lie, b.lie_h_e, hh, neutral_lie A, ht, vecMul, dotProduct, Finset.sum_smul, mul_smul, Int.cast_smul_eq_zsmul, A]
        using congr(⁅$hc, b.e i⁆))
    simpa [sub_eq_zero] using hc.symm
  have key {x} {r : ℝ} (p : ⁅neutral C b q g, x⁆ = (r : ℂ) • x) (fix : s x = x) : turn A g x = ((√q ^ r : ℝ) : ℂ) • x := by
    refine (End.mem_eigenspace_iff (f := (turn A g).toLinearMap)).1 ((iSup₂_le fun μ h x m => ?_ : part A _ ≤ _)
      (mem_part_value A (mem_part_height A (mem_signed A x) p) (g := phase g) (c := 1) (by simp [← same, fix])))
    rw [End.mem_eigenspace_iff, ← h.1.2, ← norm_value big, ← eq_of_div_eq_one ((value_phase g μ).symm.trans h.2)]
    exact ((mem_weight A).1 m g q).1
  exact ⟨fun i => ⟨_, ht i⟩, e, f, by simpa [-Complex.coe_smul] using key (r := 2) (by simp [he, two_smul]) se,
    by simpa [-Complex.coe_smul, zpow_ofNat] using key (r := -2) (by simp [hf, two_smul]) sf, ef⟩

include A in
theorem _root_.ArthurParameters.HasArthurForm.dynkin (h : HasArthurForm b q g) (dom : ∀ i, 1 ≤ ‖(g i : ℂ)‖) (i) : ∃ d ≤ 2, ‖(g i : ℂ)‖ = √q ^ d := by
  obtain ⟨int, e, f, he, hf, ef⟩ := h.triple A big
  replace dom (i) : 0 ≤ height q g (Pi.single i 1) := Real.logb_nonneg (one_lt_sqrt big) (by simpa using dom i)
  obtain ⟨d, hd⟩ := int i
  lift d to ℕ using by exact_mod_cast hd ▸ dom i
  refine ⟨d, not_lt.1 fun lt => ?_, by simpa [hd] using norm_value (g := g) big (Pi.single i 1)⟩
  have eig := (neutral_lie A q g i).1
  replace he := (polar A q g he).1
  replace hf := (polar A q g hf).1
  simp only [norm_inv, Complex.norm_natCast, Real.logb_inv, logb_sqrt big, hd] at he hf eig
  have mono {μ : ι → ℤ} (p : 0 ≤ μ) : 0 ≤ height q g μ := height_eq (q := q) (g := g) μ ▸
    Finset.sum_nonneg fun i _ => mul_nonneg (Int.cast_nonneg (p i)) (dom i)
  have low : ⁅f, b.e i⁆ ∈ part A (∑ j, · j ≤ 0) :=
    lie_mem_part A (mem_part_height A (mem_signed A f) hf) (mem_part A (S := (· = _)) (e_mem A i) rfl) (by
      rintro μ _ ⟨s, h⟩ rfl
      have no : ¬0 ≤ μ := fun p => by linarith [mono p]
      have := Fintype.sum_neg (lt_of_le_not_ge (s.resolve_left no) no)
      simp [Finset.sum_add_distrib]; omega)
  have up : ⁅f, b.e i⁆ ∈ part A (0 < ∑ j, · j) := part_mono A (fun μ ⟨s, h⟩ => by
      have no : ¬μ ≤ 0 := fun p => by have := mono (neg_nonneg.2 p); simp [h] at this; omega
      exact Fintype.sum_pos (lt_of_le_not_ge (s.resolve_right no) no))
    (mem_part_height A (mem_signed A _) (q := q) (g := g) (r := d - 2) (by
      rw [leibniz_lie, hf, eig, smul_lie, lie_smul, ← add_smul]; simp [neg_add_eq_sub]))
  have le (P : ℤ → Prop) : part A (fun μ => P (∑ j, μ j)) ≤
      ⨆ k ∈ {k | P k}, End.eigenspace (LieAlgebra.ad ℂ L (neutral C b q fun _ => .mk0 (q : ℂ) (by simp; omega))) (k * 2 : ℂ) :=
    iSup₂_le fun μ p => le_iSup₂_of_le _ p fun x m => End.mem_eigenspace_iff.2 <| ((mem_weight A).1 m _ q).2.trans (by
      rw [height_eq]; simp [-Complex.coe_smul, height_apply, logb_sqrt big, Finset.sum_mul])
  have zero := Submodule.disjoint_def.1 (((End.eigenspaces_iSupIndep _).comp (f := fun k : ℤ => (k * 2 : ℂ)) fun _ _ => by simp).disjoint_biSup_biSup
    (Set.Iic_disjoint_Ioi le_rfl)) _ (le (· ≤ 0) low) (le (0 < ·) up)
  have t : IsSl2Triple (neutral C b q g) e f := ⟨fun z => by simp [-Complex.coe_smul, z, eq_comm (a := (0 : L)), (b.sl2 i).e_ne_zero] at eig; omega,
    ef, by simpa [two_smul] using he, by simpa [two_smul] using hf⟩
  obtain ⟨k, hk⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t.symm) (μ := -(d : ℂ)) ⟨(b.sl2 i).e_ne_zero, by simp [eig], zero⟩
  have : -(d : ℤ) = k := by exact_mod_cast hk
  omega

end ArthurParameters.DualLieAlgebra
