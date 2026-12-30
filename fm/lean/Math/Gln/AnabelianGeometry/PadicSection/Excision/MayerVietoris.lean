import Gln.AnabelianGeometry.PadicSection.Excision.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open Filter Topology Set

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M]

theorem cut_induction [CompactSpace Y] [T2Space Y] {P : Set Y → Prop} (empty : P ∅)
    (small : ∀ x, ∃ U ∈ 𝓝 x, ∀ K ⊆ U, P K)
    (cut : ∀ x y : Y, x ≠ y → ∃ A B, IsClosed A ∧ IsClosed B ∧ y ∉ A ∧ x ∉ B ∧
      ∀ K, P (K ∩ A) → P (K ∩ B) → P K) (K : Set Y) : P K := by
  let Avoided (D : Set (Y × Y)) := ∀ K, ¬ P K → ∃ L ⊆ K, ¬ P L ∧ ∀ x ∈ L, ∀ y ∈ L, (x, y) ∉ D
  have compact {D : Set (Y × Y)} (hD : IsClosed D) (h : ∀ z ∈ D, ∃ E ∈ 𝓝 z, Avoided E) :
      Avoided D := by
    refine hD.isCompact.induction_on (p := Avoided) (fun K hK => ⟨K, le_rfl, hK, by simp⟩)
      (fun D E hDE hE K hK => ?_) (fun D E hD hE K hK => ?_)
      fun z hz => (h z hz).imp fun E hE => ⟨mem_nhdsWithin_of_mem_nhds hE.1, hE.2⟩
    · obtain ⟨L, h₁, h₂, h₃⟩ := hE K hK
      exact ⟨L, h₁, h₂, fun x hx y hy h => h₃ x hx y hy (hDE h)⟩
    · obtain ⟨L, h₁, h₂, h₃⟩ := hD K hK
      obtain ⟨N, k₁, k₂, k₃⟩ := hE L h₂
      exact ⟨N, k₁.trans h₁, k₂, fun x hx y hy h => h.elim (h₃ x (k₁ hx) y (k₁ hy)) (k₃ x hx y hy)⟩
  have offDiagonal (z : Y × Y) (hz : z.1 ≠ z.2) : ∃ E ∈ 𝓝 z, Avoided E := by
    obtain ⟨A, B, hA, hB, hy, hx, h⟩ := cut _ _ hz
    refine ⟨Bᶜ ×ˢ Aᶜ, prod_mem_nhds (hB.compl_mem_nhds hx) (hA.compl_mem_nhds hy), fun K hK => ?_⟩
    by_cases hP : P (K ∩ A)
    · exact ⟨K ∩ B, inter_subset_left, mt (h K hP) hK, fun x hx y _ h => h.1 hx.2⟩
    · exact ⟨K ∩ A, inter_subset_left, hP, fun x _ y hy h => h.2 hy.2⟩
  have all : Avoided univ := compact isClosed_univ fun z _ => by
    obtain ⟨U, hU, hP⟩ := small z.1
    obtain ⟨C, hC, closed, hCU⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hU)
    refine ⟨C ×ˢ univ, prod_mem_nhds hC univ_mem, fun K hK => ?_⟩
    obtain ⟨L, h₁, h₂, h₃⟩ := compact (closed.prod (isOpen_interior (s := U)).isClosed_compl)
      (fun w hw => offDiagonal w fun h => hw.2 (h ▸ hCU hw.1)) K hK
    exact ⟨L, h₁, h₂, fun x hx _ _ h => h₂ (hP L fun y hy =>
      interior_subset (not_not.1 fun h' => h₃ x hx y hy ⟨h.1, h'⟩))⟩
  by_contra hK
  obtain ⟨L, -, hL, h⟩ := all K hK
  exact hL (by rwa [eq_empty_of_forall_notMem fun x hx => h x hx x hx trivial])

theorem eventually_eq_of_continuousOn [DiscreteTopology M] {f : Y → M} {K : Set Y} (hK : IsClosed K)
    (hf : ContinuousOn f K) (x : Y) : ∀ᶠ y in 𝓝 x, y ∈ K → f y = f x := by
  by_cases hx : x ∈ K
  · exact eventually_nhdsWithin_iff.1 (hf x hx (mem_nhds_discrete.2 (mem_singleton _)))
  · exact mem_of_superset (hK.compl_mem_nhds hx) fun y h h' => (h h').elim

private theorem exists_glue {K A B : Set Y} {f g : Y → M} (hK : IsClosed K) (hA : IsClosed A)
    (hB : IsClosed B) (cover : A ∪ B = univ) (hf : ContinuousOn f (K ∩ A))
    (hg : ContinuousOn g (K ∩ B)) (h : ∀ x ∈ K, x ∈ A → x ∈ B → f x = g x) :
    ∃ φ, ContinuousOn φ K ∧ EqOn φ f (K ∩ A) ∧ EqOn φ g (K ∩ B) := by
  classical
  have h₁ : EqOn (A.piecewise f g) f (K ∩ A) := fun x hx => by simp [hx.2]
  have h₂ : EqOn (A.piecewise f g) g (K ∩ B) := fun x hx => by
    by_cases hA : x ∈ A
    exacts [by simp [hA, h x hx.1 hA hx.2], by simp [hA]]
  refine ⟨_, ?_, h₁, h₂⟩
  simpa [← inter_union_distrib_left, cover] using
    (hf.congr h₁).union_of_isClosed (hg.congr h₂) (hK.inter hA) (hK.inter hB)

theorem hasPatching_of_cuts [CompactSpace Y] [T2Space Y] [AddCommGroup M] [DiscreteTopology M]
    (cut : ∀ x y : Y, x ≠ y → ∃ A B, IsClosed A ∧ IsClosed B ∧ y ∉ A ∧ x ∉ B ∧ A ∪ B = univ ∧
      ∀ K ⊆ A ∩ B, IsClosed K → ∀ φ : Y → M, ContinuousOn φ K →
        ∃ α β, ContinuousOn α A ∧ ContinuousOn β B ∧ ∀ z ∈ K, α z = φ z + β z) :
    HasPatching Y M := by
  intro S T f hS hT cover hf
  suffices ∀ K, IsClosed K → ∃ g h : Y → M, ContinuousOn g (K ∩ S) ∧ ContinuousOn h (K ∩ T) ∧
      ∀ y ∈ K, y ∈ S ∩ T → f y = g y + h y by simpa using this univ isClosed_univ
  refine cut_induction (fun _ => by simp) (fun x => ?_) fun x y hxy => ?_
  · exact ⟨_, eventually_eq_of_continuousOn (hS.inter hT) hf x, fun K hK _ => ⟨fun _ => f x,
      fun _ => 0, continuousOn_const, continuousOn_const, fun y hy h => by simp [hK hy h]⟩⟩
  obtain ⟨A, B, hA, hB, hy, hx, hAB, patch⟩ := cut x y hxy
  refine ⟨A, B, hA, hB, hy, hx, fun K onA onB hK => ?_⟩
  obtain ⟨g₁, h₁, hg₁, hh₁, e₁⟩ := onA (hK.inter hA)
  obtain ⟨g₂, h₂, hg₂, hh₂, e₂⟩ := onB (hK.inter hB)
  have closed := hK.inter (hA.inter hB)
  obtain ⟨φ, hφ, φS, φT⟩ := exists_glue (f := fun z => g₂ z - g₁ z) (g := fun z => h₁ z - h₂ z)
    closed hS hT cover ((hg₂.mono (by grind)).sub (hg₁.mono (by grind)))
    ((hh₁.mono (by grind)).sub (hh₂.mono (by grind))) fun z hz hS hT => by
      rw [sub_eq_sub_iff_add_eq_add, ← e₂ z ⟨hz.1, hz.2.2⟩ ⟨hS, hT⟩, e₁ z ⟨hz.1, hz.2.1⟩ ⟨hS, hT⟩,
        add_comm]
  obtain ⟨α, β, hα, hβ, e⟩ := patch _ inter_subset_right closed φ hφ
  obtain ⟨g, hg, gA, gB⟩ := exists_glue (f := fun z => g₁ z + α z) (g := fun z => g₂ z + β z)
    (hK.inter hS) hA hB hAB ((hg₁.mono (inter_right_comm ..).le).add (hα.mono inter_subset_right))
    ((hg₂.mono (inter_right_comm ..).le).add (hβ.mono inter_subset_right)) fun z hz hA hB => by
      simp only [e z ⟨hz.1, hA, hB⟩, φS ⟨⟨hz.1, hA, hB⟩, hz.2⟩]
      abel
  obtain ⟨h, hh, hA', hB'⟩ := exists_glue (f := fun z => h₁ z - α z) (g := fun z => h₂ z - β z)
    (hK.inter hT) hA hB hAB ((hh₁.mono (inter_right_comm ..).le).sub (hα.mono inter_subset_right))
    ((hh₂.mono (inter_right_comm ..).le).sub (hβ.mono inter_subset_right)) fun z hz hA hB => by
      simp only [e z ⟨hz.1, hA, hB⟩, φT ⟨⟨hz.1, hA, hB⟩, hz.2⟩]
      abel
  refine ⟨g, h, hg, hh, fun z hz hST => ?_⟩
  obtain side | side := eq_univ_iff_forall.1 hAB z
  · simp [gA ⟨⟨hz, hST.1⟩, side⟩, hA' ⟨⟨hz, hST.2⟩, side⟩, e₁ z ⟨hz, side⟩ hST]
  · simp [gB ⟨⟨hz, hST.1⟩, side⟩, hB' ⟨⟨hz, hST.2⟩, side⟩, e₂ z ⟨hz, side⟩ hST]

variable {l : ℕ} [Fact l.Prime]

private theorem HasPatching.approx (patch : HasPatching Y (ZMod l)) {S T : Set Y} (hS : IsClosed S)
    (hT : IsClosed T) (cover : S ∪ T = univ) {f : Y → ℚ_[l]} (hf : ContinuousOn f (S ∩ T))
    (bound : ∀ y ∈ S ∩ T, ‖f y‖ ≤ 1) :
    ∃ g h : Y → ℚ_[l], ContinuousOn g S ∧ ContinuousOn h T ∧ (∀ y, ‖g y‖ ≤ 1) ∧ (∀ y, ‖h y‖ ≤ 1) ∧
      ∀ y ∈ S ∩ T, ‖(f y - (g y + h y)) / l‖ ≤ 1 := by
  have residue (a b : ℤ_[l]) : a.toZMod = b.toZMod ↔ ‖a - b‖ < 1 := by
    rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZMod]
    exact PadicInt.mem_nonunits
  have integral (y : Y) : ∃ a : ℤ_[l], y ∈ S ∩ T → a = f y := by
    by_cases hy : y ∈ S ∩ T
    exacts [⟨⟨f y, bound y hy⟩, fun _ => rfl⟩, ⟨0, fun h => (hy h).elim⟩]
  choose F hF using integral
  obtain ⟨g, h, hg, hh, e⟩ := patch S T (fun y => (F y).toZMod) hS hT cover fun x hx => by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Metric.tendsto_nhds.1 (hf x hx) 1 one_pos, self_mem_nhdsWithin] with y h hy
    rwa [residue, PadicInt.norm_def, PadicInt.coe_sub, hF x hx, hF y hy, ← dist_eq_norm]
  have lift : Continuous fun i : ZMod l => (i.val : ℚ_[l]) := continuous_of_discreteTopology
  refine ⟨fun y => (g y).val, fun y => (h y).val, lift.comp_continuousOn hg,
    lift.comp_continuousOn hh, fun _ => IsUltrametricDist.norm_natCast_le_one _ _,
    fun _ => IsUltrametricDist.norm_natCast_le_one _ _, fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 <|
    (residue (F y) ((g y).val + (h y).val)).1 (by
      simpa only [map_add, map_natCast, ZMod.natCast_zmod_val] using e y hy)
  replace ha := congrArg ((↑) : ℤ_[l] → ℚ_[l]) ha
  push_cast [hF y hy] at ha
  rw [ha, mul_div_cancel_left₀ _ (NeZero.ne _)]
  exact a.2

theorem HasPatching.padic [CompactSpace Y] (patch : HasPatching Y (ZMod l)) :
    HasPatching Y ℚ_[l] := by
  intro S T f hS hT cover hf
  obtain ⟨C, hC⟩ := (hS.inter hT).isCompact.exists_bound_of_continuousOn hf
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[l] (max C 0)
  have c0 : c ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hc)
  let Ball := {f : Y → ℚ_[l] // ContinuousOn f (S ∩ T) ∧ ∀ y ∈ S ∩ T, ‖f y‖ ≤ 1}
  choose g h hg hh g1 h1 small using fun f : Ball => patch.approx hS hT cover f.2.1 f.2.2
  obtain ⟨F, zero, succ⟩ : ∃ F : ℕ → Ball, (∀ y, (F 0).1 y = f y / c) ∧
      ∀ k y, (F (k + 1)).1 y = ((F k).1 y - (g (F k) y + h (F k) y)) / l :=
    ⟨fun k => k.rec ⟨fun y => f y / c, hf.div_const c, fun y hy => by
        rw [norm_div]
        exact div_le_one_of_le₀ ((hC y hy).trans ((le_max_left _ _).trans hc.le)) (norm_nonneg _)⟩
      fun _ f => ⟨fun y => (f.1 y - (g f y + h f y)) / l, (f.2.1.sub (((hg f).mono
        inter_subset_left).add ((hh f).mono inter_subset_right))).div_const _, small f⟩,
      fun _ => rfl, fun _ _ => rfl⟩
  have geometric := summable_geometric_of_lt_one (norm_nonneg (l : ℚ_[l])) Padic.norm_p_lt_one
  have le (k : ℕ) {a : ℚ_[l]} (ha : ‖a‖ ≤ 1) : ‖(l : ℚ_[l]) ^ k * a‖ ≤ ‖(l : ℚ_[l])‖ ^ k := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) ha
  have summable {a : ℕ → ℚ_[l]} (ha : ∀ k, ‖a k‖ ≤ 1) : Summable fun k => (l : ℚ_[l]) ^ k * a k :=
    geometric.of_norm_bounded fun k => le k (ha k)
  refine ⟨fun y => (∑' k, (l : ℚ_[l]) ^ k * g (F k) y) * c,
    fun y => (∑' k, (l : ℚ_[l]) ^ k * h (F k) y) * c,
    (continuousOn_tsum (fun k => (hg _).const_mul _) geometric fun k y _ => le k (g1 _ y)).mul_const c,
    (continuousOn_tsum (fun k => (hh _).const_mul _) geometric fun k y _ => le k (h1 _ y)).mul_const c,
    fun y hy => ?_⟩
  have hF := summable fun k => (F k).2.2 y hy
  have shift (k : ℕ) : (l : ℚ_[l]) ^ (k + 1) * (F (k + 1)).1 y =
      l ^ k * (F k).1 y - (l ^ k * g (F k) y + l ^ k * h (F k) y) := by
    rw [succ, pow_succ, mul_assoc, mul_div_cancel₀ _ (NeZero.ne _)]
    ring
  have telescope := hF.tsum_eq_zero_add
  rw [tsum_congr shift, (hF.hasSum.sub ((summable fun k => g1 (F k) y).hasSum.add
    (summable fun k => h1 (F k) y).hasSum)).tsum_eq, zero] at telescope
  rw [← add_mul, ← div_eq_iff c0]
  linear_combination -telescope

end MainClauses.AnabelianReciprocity.PadicSection.Excision
