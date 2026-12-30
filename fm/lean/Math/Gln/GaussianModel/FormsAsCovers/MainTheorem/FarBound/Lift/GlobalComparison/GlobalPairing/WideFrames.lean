import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.Skoda
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.PolarisationPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.TorusMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.MonomialVolume

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Torus
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Diagonal.Seeds Model.Over
open _root_.FormsAsCovers.Summit.Far.Cone (skoda_steps exists_parts exists_terms_sum)
open _root_.FormsAsCovers.Summit.Far.Line (sectionsOfDegree centred Ray)
open scoped Pointwise

variable {P ι E : Type} [Divisors P] [Fintype ι] [Nonempty ι] [AddCommGroup E] [Module ℚ E] {d n : ℕ} {X : Summit.Model P d} {D A B : P → ℝ} (μ : Torus E X) {Ω : Submodule ℚ E}

theorem exists_add_pos [NeZero d] (a : IsConvex A) (b : IsConvex B) (big : 0 < X.vol B) : ∃ p, 0 < A p + B p := by
  by_contra! h
  exact big.not_ge ((Regular.vol_le_add (X := X) b a).trans ((Free.vol_mono (X := X) (Divisors.add_mem a b) .zero h).trans_eq (by simpa [NeZero.ne d] using! X.vol_smul a le_rfl)))

theorem embed_mem (φ) : X.self.embed (μ.x φ) ∈ Diagonal.secs X (-μ.ord φ) := let ⟨_, v, a, b⟩ := μ.chart φ; a ▸ b ▸ Cone.monomial_mem v

theorem embed_central (φ) : X.self.embed (μ.x φ) ∈ Submonoid.center _ := Submonoid.mem_center_iff.2 fun y =>
  ((Lies.of_fixed (S := ∅) fun g => by rw [← map_smul, μ.fixed]).apart (Nominal.lies y) (Set.empty_disjoint _)).commute.symm

variable (Ω) in
def monomials (A : P → ℝ) : Set E := {ψ ∈ Ω | -μ.ord ψ ≤ A}

theorem mem_closure (φ : ι → Ω) {c : ℝ} (pos : 0 < c) {s} : letI A := Finset.univ.sup' Finset.univ_nonempty fun i p => -μ.ord (φ i) p
    IsConvex (D - c • A) → s ∈ Diagonal.secs X (D + A) → s ∈ AddSubgroup.closure (.image2 (fun a ψ => a * X.self.embed (μ.x ψ)) (Diagonal.secs X D) (μ.monomials Ω A)) := by
  set A := Finset.univ.sup' Finset.univ_nonempty fun i p => -μ.ord (φ i) p
  intro room m
  have unit (φ) : IsConvex (-μ.ord φ ·) := Divisors.unit_mem (neg_mem (μ.unit φ))
  obtain ⟨N, z, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Fintype.card ι * (1 + d) / c))).exists
  have z' : (0 : ℝ) < N := mod_cast z
  let V (i p) := -μ.ord ((N : ℚ)⁻¹ • (φ i).1) p
  have eq : Finset.univ.sup' Finset.univ_nonempty V = (N : ℝ)⁻¹ • A := by ext p; simp [V, A, map_rat_smul, Rat.smul_def, Finset.mul₀_sup' (inv_pos.2 z').le]
  have steps := skoda_steps (X := X) (D := D) (V := V) (fun _ => unit _) N
  simp only [eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ z'.ne'] at steps
  have more := Divisors.add_mem room (Divisors.smul_mem (sub_nonneg.2 ((div_le_comm₀ pos z').1 large)) (Finset.sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun i _ => unit _ : IsConvex A))
  obtain ⟨t, sum⟩ := exists_parts (steps (by convert more using 0; exact iff_of_eq (congrArg IsConvex (by push_cast; module))) m)
  let ψ (f : Fin N → ι) := ∑ k, (N : ℚ)⁻¹ • (φ (f k)).1
  obtain ⟨a, mem, e⟩ := exists_terms_sum (D := D) (s := s) (x := fun f => μ.x (ψ f)) (t := fun f => t f * termwise X (X.self.embed (μ.x (-ψ f))))
    (by simpa only [A, sub_add_cancel] using! Divisors.add_mem ‹IsConvex (D - c • A)› (Divisors.smul_mem pos.le (Finset.sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun i _ => unit _ : IsConvex A)))
    (fun f => Fibres.Finer.sec_congr (F := X.self.wide) (D' := D) (X.self.wide.mul (t f).2 (μ.embed_mem (-ψ f))) (by ext; simp [V, ψ]))
    (by simpa only [mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, map_one, mul_one] using! sum)
  refine e ▸ sum_mem fun f _ => AddSubgroup.subset_closure ⟨_, mem f, _, ⟨sum_mem fun _ _ => Ω.smul_mem _ (φ _).2, ?_⟩, rfl⟩
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact (Finset.sum_le_card_nsmul _ _ _ fun k _ => (Finset.le_sup' V (Finset.mem_univ (f k))).trans_eq eq).trans_eq
    (by rw [Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ z'.ne'])

variable (Ω A) in
def IsPolytope : Prop := ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (φ : ι → Ω), Finset.univ.sup' Finset.univ_nonempty (fun i p => -μ.ord (φ i) p) = A

variable {μ}

theorem IsPolytope.nsmul (k : ℕ) : μ.IsPolytope A Ω → μ.IsPolytope (k • A) Ω
  | ⟨ι, _, _, φ, e⟩ => ⟨ι, ‹_›, ‹_›, k • φ, by ext; simp [← e, Finset.mul₀_sup' (k.cast_nonneg (α := ℝ))]⟩

variable {H : (Summit.convex P).Convex} {g : Deg H}

theorem IsPolytope.convex : μ.IsPolytope A Ω → IsConvex A
  | ⟨_, _, _, _, e⟩ => e ▸ Finset.sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun _ _ => Divisors.unit_mem (neg_mem (μ.unit _))

theorem IsPolytope.sectionsOfDegree_add_le_closure {A : Deg H} (h : μ.IsPolytope A Ω) (ample : Transport.IsAmple (X.self.all.rich H) g) :
    sectionsOfDegree X H (g + A) ≤ .closure (.image2 (fun a ψ => a * X.self.embed (μ.x ψ)) (sectionsOfDegree X H g) (μ.monomials Ω A)) := by
  obtain ⟨⟨_, _, _, φ, e⟩, c, dom, pos⟩ := And.intro h ((ample.eventually A).and (eventually_gt_atTop 0)).exists
  have room := (X.self.all.rich H).nef.smul_mem (inv_pos.2 pos).le dom.2
  rw [smul_sub, inv_smul_smul₀ pos.ne'] at room
  have key (s) := μ.mem_closure (D := g) (s := s) φ (inv_pos.2 pos)
  rw [e] at key; exact (key · room)

variable {K Φ : Type} [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} (χ : AddChar E (Submonoid.center Φ))

variable (μ Ω) in
def widths (pos : 0 ≤ A) : Wide.Widths Φ where
  of k := (χ · |>.1) '' μ.monomials Ω (k • A)
  one k := ⟨0, ⟨zero_mem _, by rw [map_zero, neg_zero]; exact nsmul_nonneg pos k⟩, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨φ, a, rfl⟩ ⟨ψ, b, rfl⟩
    exact ⟨φ + ψ, ⟨add_mem a.1 b.1, by rw [map_add, neg_add, add_nsmul]; exact add_le_add a.2 b.2⟩, congrArg Subtype.val (χ.map_add_eq_mul ..)⟩
  central := fun ⟨φ, _, e⟩ => e ▸ (χ φ).2

def _root_.FormsAsCovers.Summit.Far.Wide.Widths.times (U W : Wide.Widths Φ) : Wide.Widths Φ where
  of k := U.of k * W.of k
  one k := ⟨1, U.one k, 1, W.one k, one_mul _⟩
  mul := by rintro _ _ _ _ ⟨_, a, _, b, rfl⟩ ⟨x, c, _, d, rfl⟩; exact ⟨_, U.mul a c, _, W.mul b d, (W.comm b x).mul_mul_mul_comm ..⟩
  central := fun ⟨_, a, _, b, e⟩ => e ▸ mul_mem (U.central a) (W.central b)

set_option maxHeartbeats 600000 in
theorem widens [NeZero d] {A B C : Deg H} {F : Λ.Frame fun v w => sectionsOfDegree X H (centred n g w - centred n g v)} (ρ : Ray n (centred n g) g F) (row : ∀ j : ℤ, |j| ≤ n → (ρ.row j).1 = j + n)
    (ample : Transport.IsAmple (X.self.all.rich H) g) (big : 0 < X.vol g)
    (linear : ∀ φ ∈ Ω, ∀ v w t, F.act v w (t * X.self.embed (μ.x φ)) = F.act v w t * χ φ) (a : μ.IsPolytope A Ω) (b : μ.IsPolytope B Ω) (a0 : 0 ≤ A.1) (b0 : 0 ≤ B.1)
    (mem : C.1 ∈ Set.Icc 0 (A + B).1) (bounded : ((μ.widths Ω χ a0).times (μ.widths Ω χ b0)).Bounded Λ) : Wide.Widens C ((μ.widths Ω χ a0).times (μ.widths Ω χ b0)) ρ := by
  suffices spans : _ from ⟨row, mem.1, bounded, spans, fun {v w _} m u => ⟨F.act w v u.unit⁻¹.1,
    ((Wide.frame (Wide.lies_one ρ) bounded spans).mul v _ m).trans (congrArg (F.act v v) u.val_inv_mul)⟩⟩
  intro v w s m
  have eq (g : Deg H) : centred n g w - centred n g v = (w.1 - v.1 : ℝ) • g := by unfold centred; module
  rw [eq] at m
  obtain lt | le := lt_or_ge w.1 v.1
  · obtain z | ⟨U, c, l, -⟩ := Diagonal.mem_sections_iff_termwise.1 m
    · rw [show s = 0 from norm_eq_zero.1 (by rw [← (Diagonal.termwise X).rank_map, z, norm_zero])]; exact zero_mem _
    have pos : (0 : ℝ) < v.1 - w.1 := sub_pos.2 (Nat.cast_lt.2 lt)
    obtain ⟨p, k⟩ := exists_add_pos (X := X) (B := g.1) (Divisors.smul_mem (inv_pos.2 pos).le c) (show IsConvex g.1 from ample.nef) big
    replace k := mul_pos pos k
    rw [mul_add, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ pos.ne'] at k
    linarith only [k, show U p ≤ (w.1 - v.1) * (g.1 p + C.1 p) from l p, mul_nonneg pos.le (mem.1 p)]
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le le
  simp only [e, Nat.cast_add, add_sub_cancel_left, Nat.cast_smul_eq_nsmul] at eq m
  obtain rfl | pos := k.eq_zero_or_pos
  · exact AddSubgroup.subset_closure ⟨s, by simpa only [eq, zero_smul] using m, 1, one_mem _, mul_one _, 0, le, 1, Wide.Widths.one .., by simp⟩
  replace ample := Nat.cast_smul_eq_nsmul ℝ k g ▸ ample.smul (Nat.cast_pos.2 pos)
  refine (AddSubgroup.closure_le _).2 (Set.image2_subset_iff.2 fun t m ψ y => ?_) (IsPolytope.sectionsOfDegree_add_le_closure (A := k • B) (b.nsmul k)
    (ample.add (show k • A ∈ _ from (a.nsmul k).convex)) (Diagonal.sections_mono₂ ?_ m))
  swap; · rw [← smul_add, ← smul_add, add_assoc]; exact nsmul_le_nsmul_right (add_le_add (le_refl g.1) mem.2) k
  refine (AddSubgroup.closure_le (.comap (.mulRight (X.self.embed (μ.x ψ))) (.closure (Wide.products F Fin.val ((μ.widths Ω χ a0).times (μ.widths Ω χ b0)) v w)))).2
    (Set.image2_subset_iff.2 fun t m φ x => ?_) (IsPolytope.sectionsOfDegree_add_le_closure (A := k • A) (a.nsmul k) ample m)
  exact AddSubgroup.mem_comap.2 <| AddSubgroup.subset_closure ⟨t, by simpa only [eq] using! m, _, mul_mem (μ.embed_central φ) (μ.embed_central ψ), (mul_assoc ..).symm, k, e.ge, _,
    Set.mul_mem_mul ⟨φ, x, rfl⟩ ⟨ψ, y, rfl⟩, fun _ _ _ => by rw [← mul_assoc, linear _ y.1, linear _ x.1, mul_assoc]⟩

end FormsAsCovers.Summit.Far.Torus
