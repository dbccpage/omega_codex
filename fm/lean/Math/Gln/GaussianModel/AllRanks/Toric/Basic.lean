import Gln.GaussianModel.AllRanks.Toric.Defs

noncomputable section

namespace Grand

open Finset

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {ι : Type*} {D D' P Q H H' : Val E → ℝ}

attribute [fun_prop] IsPolytope IsToric

theorem Val.map_rat [Module ℚ E] (G : Val E) (q : ℚ) (φ : E) : G (q • φ) = q * G φ := by rw [map_rat_smul, Rat.smul_def]

theorem isPolytope_iff : IsPolytope P ↔ ∃ s : Finset E, (∀ φ ∈ s, ∀ G : Val E, G φ ≤ P G) ∧ ∀ G : Val E, ∃ φ ∈ s, G φ = P G := by
  constructor
  · rintro ⟨s, h, rfl⟩
    exact ⟨s, fun φ m G => le_sup' G m, fun G => (exists_mem_eq_sup' h G).imp fun _ h => ⟨h.1, h.2.symm⟩⟩
  · rintro ⟨s, a, b⟩
    refine ⟨s, (b 0).imp fun _ h => h.1, funext fun G => le_antisymm ?_ (sup'_le _ _ fun φ m => a φ m G)⟩
    obtain ⟨φ, m, e⟩ := b G
    exact e ▸ le_sup' G m

theorem isPolytope_of_finite [Finite ι] (f : ι → E) (a : ∀ i (G : Val E), G (f i) ≤ P G) (b : ∀ G : Val E, ∃ i, G (f i) = P G) : IsPolytope P :=
  isPolytope_iff.2 ⟨(Set.finite_range f).toFinset, by simpa using a, by simpa using b⟩

@[fun_prop] theorem isPolytope_unit (φ : E) : IsPolytope fun G : Val E => G φ := ⟨{φ}, by simp, by simp⟩

namespace IsPolytope

@[fun_prop] theorem fun_zero : IsPolytope fun _ : Val E => 0 := by simpa using isPolytope_unit (0 : E)

@[simp, fun_prop] theorem zero : IsPolytope (0 : Val E → ℝ) := fun_zero

@[fun_prop] theorem add (p : IsPolytope P) (q : IsPolytope Q) : IsPolytope (P + Q) := by
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  obtain ⟨t, c, d⟩ := isPolytope_iff.1 q
  refine isPolytope_of_finite (fun x : s × t => x.1 + x.2) (fun x G => by simpa using add_le_add (a _ x.1.2 G) (c _ x.2.2 G)) fun G => ?_
  obtain ⟨φ, m, e⟩ := b G
  obtain ⟨ψ, n, f⟩ := d G
  exact ⟨(⟨φ, m⟩, ⟨ψ, n⟩), by simp [e, f]⟩

@[fun_prop] theorem fun_add (p : IsPolytope P) (q : IsPolytope Q) : IsPolytope fun G => P G + Q G := p.add q

@[fun_prop] theorem sup (p : IsPolytope P) (q : IsPolytope Q) : IsPolytope (P ⊔ Q) := by
  classical
  obtain ⟨s, a, rfl⟩ := p
  obtain ⟨t, b, rfl⟩ := q
  exact ⟨s ∪ t, a.inl, funext fun G => (sup'_union a b G).symm⟩

@[fun_prop] theorem max (p : IsPolytope P) (q : IsPolytope Q) : IsPolytope fun G => max (P G) (Q G) := p.sup q

@[fun_prop] theorem sub_unit (p : IsPolytope P) (φ : E) : IsPolytope fun G : Val E => P G - G φ := by
  simpa [sub_eq_add_neg] using p.fun_add (isPolytope_unit (-φ))

@[fun_prop] theorem sum {s : Finset ι} {P : ι → Val E → ℝ} (p : ∀ i ∈ s, IsPolytope (P i)) : IsPolytope (∑ i ∈ s, P i) :=
  sum_induction _ _ (fun _ _ => add) zero p

@[fun_prop] theorem fun_sum {s : Finset ι} {P : ι → Val E → ℝ} (p : ∀ i ∈ s, IsPolytope (P i)) : IsPolytope fun G => ∑ i ∈ s, P i G := by
  simpa only [← Finset.sum_apply] using sum p

theorem finsetSup' {s : Finset ι} (h : s.Nonempty) {P : ι → Val E → ℝ} (p : ∀ i ∈ s, IsPolytope (P i)) : IsPolytope (s.sup' h P) :=
  sup'_induction _ _ (fun _ a _ => a.sup) p

@[fun_prop] theorem fun_finsetSup' {s : Finset ι} (h : s.Nonempty) {P : ι → Val E → ℝ} (p : ∀ i ∈ s, IsPolytope (P i)) :
    IsPolytope fun G => s.sup' h fun i => P i G := by simpa only [← Finset.sup'_apply] using finsetSup' h p

@[fun_prop] theorem nsmul (p : IsPolytope P) (n : ℕ) : IsPolytope (n • P) := by
  simpa only [sum_const, card_range] using sum (s := range n) fun _ _ => p

@[fun_prop] theorem natCast_mul (p : IsPolytope P) (n : ℕ) : IsPolytope fun G => n * P G := by
  convert p.nsmul n using 1; ext; simp

@[fun_prop] theorem natCast_smul (p : IsPolytope P) (n : ℕ) : IsPolytope ((n : ℝ) • P) := p.natCast_mul n

@[fun_prop] theorem ofNat_mul (p : IsPolytope P) (n : ℕ) [n.AtLeastTwo] : IsPolytope fun G => ofNat(n) * P G := p.natCast_mul n

@[fun_prop] theorem ratCast_mul [Module ℚ E] (p : IsPolytope P) {q : ℚ} (h : 0 ≤ q) : IsPolytope fun G => q * P G := by
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  refine isPolytope_of_finite (fun x : s => q • x.1) (fun x G => ?_) fun G => ?_
  · rw [Val.map_rat]; exact mul_le_mul_of_nonneg_left (a _ x.2 G) (mod_cast h)
  · obtain ⟨φ, m, e⟩ := b G
    exact ⟨⟨φ, m⟩, by rw [Val.map_rat, e]⟩

@[fun_prop] theorem ratCast_smul [Module ℚ E] (p : IsPolytope P) {q : ℚ} (h : 0 ≤ q) : IsPolytope ((q : ℝ) • P) := p.ratCast_mul h

@[fun_prop] theorem smul [Module ℚ E] (p : IsPolytope P) {q : ℚ} (h : 0 ≤ q) : IsPolytope (q • P) := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]; exact p.ratCast_smul h

@[fun_prop] theorem div_natCast [Module ℚ E] (p : IsPolytope P) (n : ℕ) : IsPolytope fun G => P G / n := by
  simpa [div_eq_inv_mul] using p.ratCast_mul (q := (n : ℚ)⁻¹) (by positivity)

theorem comp (p : IsPolytope P) (f : E →+ E') : IsPolytope fun G : Val E' => P (G.comp f) := by
  obtain ⟨s, h, rfl⟩ := p
  exact fun_finsetSup' h (P := fun φ (G : Val E') => G (f φ)) fun _ _ => isPolytope_unit _

theorem exists_vertex (p : IsPolytope P) (G : Val E) : ∃ φ, G φ = P G ∧ ∀ G' : Val E, G' φ ≤ P G' := by
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  exact (b G).imp fun φ h => ⟨h.2, a φ h.1⟩

theorem add_le (p : IsPolytope P) (G G' : Val E) : P (G + G') ≤ P G + P G' := by
  obtain ⟨φ, e, h⟩ := p.exists_vertex (G + G')
  exact e ▸ add_le_add (h G) (h G')

theorem map_smul (p : IsPolytope P) {t : ℝ} (h : 0 ≤ t) (G : Val E) : P (t • G) = t * P G := by
  obtain ⟨φ, e, a⟩ := p.exists_vertex (t • G)
  obtain ⟨ψ, f, b⟩ := p.exists_vertex G
  exact le_antisymm (e ▸ mul_le_mul_of_nonneg_left (a G) h) (f ▸ b (t • G))

end IsPolytope

@[fun_prop] theorem isPolytope_neg_unit (φ : E) : IsPolytope fun G : Val E => -G φ := by simpa using isPolytope_unit (-φ)

@[fun_prop] theorem isPolytope_abs (φ : E) : IsPolytope fun G : Val E => |G φ| := (isPolytope_unit φ).max (isPolytope_neg_unit φ)

theorem IsPolytope.toric (p : IsPolytope P) : IsToric P := ⟨P, 0, p, .zero, by simp⟩

attribute [fun_prop] IsPolytope.toric

@[fun_prop] theorem isToric_unit (φ : E) : IsToric fun G : Val E => G φ := (isPolytope_unit φ).toric

theorem isToric_iff : IsToric D ↔ ∃ Q, IsPolytope Q ∧ IsPolytope (D + Q) :=
  ⟨fun ⟨P, Q, p, q, e⟩ => ⟨Q, q, by simpa [e]⟩, fun ⟨Q, q, p⟩ => ⟨_, _, p, q, by simp⟩⟩

namespace IsToric

@[simp, fun_prop] theorem zero : IsToric (0 : Val E → ℝ) := IsPolytope.zero.toric

@[fun_prop] theorem fun_zero : IsToric fun _ : Val E => 0 := zero

@[fun_prop] theorem add (a : IsToric D) (b : IsToric D') : IsToric (D + D') := by
  obtain ⟨P, Q, p, q, rfl⟩ := a
  obtain ⟨P', Q', p', q', rfl⟩ := b
  exact ⟨_, _, p.add p', q.add q', by ring⟩

@[fun_prop] theorem fun_add (a : IsToric D) (b : IsToric D') : IsToric fun G => D G + D' G := a.add b

@[fun_prop] theorem neg (a : IsToric D) : IsToric (-D) := by
  obtain ⟨P, Q, p, q, rfl⟩ := a
  exact ⟨_, _, q, p, by ring⟩

@[fun_prop] theorem fun_neg (a : IsToric D) : IsToric fun G => -D G := a.neg

@[fun_prop] theorem sub (a : IsToric D) (b : IsToric D') : IsToric (D - D') := sub_eq_add_neg D D' ▸ a.add b.neg

@[fun_prop] theorem fun_sub (a : IsToric D) (b : IsToric D') : IsToric fun G => D G - D' G := a.sub b

@[fun_prop] theorem sup (a : IsToric D) (b : IsToric D') : IsToric (D ⊔ D') := by
  obtain ⟨P, Q, p, q, rfl⟩ := a
  obtain ⟨P', Q', p', q', rfl⟩ := b
  refine ⟨_, _, (p.add q').sup (p'.add q), q.add q', ?_⟩
  rw [sup_sub]; congr 1 <;> ring

@[fun_prop] theorem max (a : IsToric D) (b : IsToric D') : IsToric fun G => max (D G) (D' G) := a.sup b

@[fun_prop] theorem inf (a : IsToric D) (b : IsToric D') : IsToric (D ⊓ D') := by simpa [neg_sup] using (a.neg.sup b.neg).neg

@[fun_prop] theorem min (a : IsToric D) (b : IsToric D') : IsToric fun G => min (D G) (D' G) := a.inf b

@[fun_prop] theorem abs (a : IsToric D) : IsToric |D| := a.sup a.neg

@[fun_prop] theorem fun_abs (a : IsToric D) : IsToric fun G => |D G| := a.abs

@[fun_prop] theorem posPart (a : IsToric D) : IsToric D⁺ := a.sup zero

@[fun_prop] theorem fun_posPart (a : IsToric D) : IsToric fun G => (D G)⁺ := a.sup zero

@[fun_prop] theorem negPart (a : IsToric D) : IsToric D⁻ := a.neg.sup zero

@[fun_prop] theorem fun_negPart (a : IsToric D) : IsToric fun G => (D G)⁻ := a.neg.sup zero

@[fun_prop] theorem sum {s : Finset ι} {D : ι → Val E → ℝ} (a : ∀ i ∈ s, IsToric (D i)) : IsToric (∑ i ∈ s, D i) :=
  sum_induction _ _ (fun _ _ => add) zero a

@[fun_prop] theorem fun_sum {s : Finset ι} {D : ι → Val E → ℝ} (a : ∀ i ∈ s, IsToric (D i)) : IsToric fun G => ∑ i ∈ s, D i G := by
  simpa only [← Finset.sum_apply] using sum a

theorem finsetSup' {s : Finset ι} (h : s.Nonempty) {D : ι → Val E → ℝ} (a : ∀ i ∈ s, IsToric (D i)) : IsToric (s.sup' h D) :=
  sup'_induction _ _ (fun _ a _ => a.sup) a

theorem finsetInf' {s : Finset ι} (h : s.Nonempty) {D : ι → Val E → ℝ} (a : ∀ i ∈ s, IsToric (D i)) : IsToric (s.inf' h D) :=
  inf'_induction _ _ (fun _ a _ => a.inf) a

@[fun_prop] theorem fun_finsetSup' {s : Finset ι} (h : s.Nonempty) {D : ι → Val E → ℝ} (a : ∀ i ∈ s, IsToric (D i)) :
    IsToric fun G => s.sup' h fun i => D i G := by simpa only [← Finset.sup'_apply] using finsetSup' h a

@[fun_prop] theorem fun_finsetInf' {s : Finset ι} (h : s.Nonempty) {D : ι → Val E → ℝ} (a : ∀ i ∈ s, IsToric (D i)) :
    IsToric fun G => s.inf' h fun i => D i G := by simpa only [← Finset.inf'_apply] using finsetInf' h a

@[fun_prop] theorem nsmul (a : IsToric D) (n : ℕ) : IsToric (n • D) := by
  simpa only [sum_const, card_range] using sum (s := range n) fun _ _ => a

@[fun_prop] theorem zsmul (a : IsToric D) (n : ℤ) : IsToric (n • D) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul]; exact a.nsmul n
  · rw [neg_smul, natCast_zsmul]; exact (a.nsmul n).neg

@[fun_prop] theorem intCast_mul (a : IsToric D) (n : ℤ) : IsToric fun G => n * D G := by convert a.zsmul n using 1; ext; simp

@[fun_prop] theorem natCast_mul (a : IsToric D) (n : ℕ) : IsToric fun G => n * D G := by simpa using a.intCast_mul n

@[fun_prop] theorem natCast_smul (a : IsToric D) (n : ℕ) : IsToric ((n : ℝ) • D) := a.natCast_mul n

@[fun_prop] theorem ofNat_mul (a : IsToric D) (n : ℕ) [n.AtLeastTwo] : IsToric fun G => ofNat(n) * D G := a.natCast_mul n

@[fun_prop] theorem ratCast_smul [Module ℚ E] (a : IsToric D) (q : ℚ) : IsToric ((q : ℝ) • D) := by
  obtain ⟨P, Q, a, b, rfl⟩ := a
  rcases le_total 0 q with h | h
  · exact ⟨_, _, a.ratCast_smul h, b.ratCast_smul h, smul_sub ..⟩
  · exact ⟨_, _, b.ratCast_smul (neg_nonneg.2 h), a.ratCast_smul (neg_nonneg.2 h), by push_cast; module⟩

@[fun_prop] theorem ratCast_mul [Module ℚ E] (a : IsToric D) (q : ℚ) : IsToric fun G => q * D G := a.ratCast_smul q

@[fun_prop] theorem smul [Module ℚ E] (a : IsToric D) (q : ℚ) : IsToric (q • D) := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]; exact a.ratCast_smul q

@[fun_prop] theorem div_natCast [Module ℚ E] (a : IsToric D) (n : ℕ) : IsToric fun G => D G / n := by
  simpa [div_eq_inv_mul] using a.ratCast_mul (n : ℚ)⁻¹

@[fun_prop] theorem div_ofNat [Module ℚ E] (a : IsToric D) (n : ℕ) [n.AtLeastTwo] : IsToric fun G => D G / ofNat(n) := a.div_natCast n

theorem comp (a : IsToric D) (f : E →+ E') : IsToric fun G : Val E' => D (G.comp f) := by
  obtain ⟨P, Q, p, q, rfl⟩ := a
  exact ⟨_, _, p.comp f, q.comp f, rfl⟩

theorem map_smul (a : IsToric D) {t : ℝ} (h : 0 ≤ t) (G : Val E) : D (t • G) = t * D G := by
  obtain ⟨P, Q, p, q, rfl⟩ := a
  simp [p.map_smul h, q.map_smul h, mul_sub]

theorem map_zero (a : IsToric D) : D 0 = 0 := by simpa using a.map_smul le_rfl 0

@[elab_as_elim] theorem induction {p : (Val E → ℝ) → Prop} (a : IsToric D) (unit : ∀ φ, p fun G => G φ)
    (sub : ∀ D D', IsToric D → IsToric D' → p D → p D' → p (D - D')) (sup : ∀ D D', IsPolytope D → IsPolytope D' → p D → p D' → p (D ⊔ D')) : p D := by
  have h {P} (a : IsPolytope P) : p P := by
    obtain ⟨s, h, rfl⟩ := a
    have := sup'_induction h (fun φ (G : Val E) => G φ) (p := fun D => IsPolytope D ∧ p D)
      (fun _ a _ b => ⟨a.1.sup b.1, sup _ _ a.1 b.1 a.2 b.2⟩) fun φ _ => ⟨isPolytope_unit φ, unit φ⟩
    convert this.2 using 1
    ext; simp
  obtain ⟨P, Q, a, b, rfl⟩ := a
  exact sub _ _ a.toric b.toric (h a) (h b)

end IsToric

@[simp] theorem isToric_neg : IsToric (-D) ↔ IsToric D := ⟨fun h => by simpa using h.neg, .neg⟩

variable (E) in
def Toric.divisors : AddSubgroup (Val E → ℝ) where
  carrier := {D | IsToric D}
  zero_mem' := .zero
  add_mem' := .add
  neg_mem' := .neg

@[simp] theorem Toric.mem_divisors : D ∈ Toric.divisors E ↔ IsToric D := .rfl

theorem IsPolytope.abs_sub_le (p : IsPolytope P) (G G' : Val E) : |P G - P G'| ≤ Max.max (P (G - G')) (P (G' - G)) := by
  have a := p.add_le (G - G') G'
  have b := p.add_le (G' - G) G
  simp only [sub_add_cancel] at a b
  exact abs_sub_le_iff.2 ⟨le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)⟩

theorem IsToric.exists_lipschitz (a : IsToric D) : ∃ s : Finset E, ∀ G G' : Val E, |D G - D G'| ≤ 2 * ∑ φ ∈ s, |G φ - G' φ| := by
  classical
  have key (s t : Finset E) (h : s.Nonempty) (l : s ⊆ t) (G G' : Val E) : s.sup' h G ≤ s.sup' h G' + ∑ φ ∈ t, |G φ - G' φ| :=
    sup'_le _ _ fun φ m => by
      linarith [le_sup' G' m, le_abs_self (G φ - G' φ), single_le_sum (f := fun φ => |G φ - G' φ|) (fun _ _ => abs_nonneg _) (l m)]
  obtain ⟨_, _, ⟨s, a, rfl⟩, ⟨t, b, rfl⟩, rfl⟩ := a
  refine ⟨s ∪ t, fun G G' => ?_⟩
  have p := key s (s ∪ t) a subset_union_left
  have q := key t (s ∪ t) b subset_union_right
  have e : ∑ φ ∈ s ∪ t, |G' φ - G φ| = ∑ φ ∈ s ∪ t, |G φ - G' φ| := by simp only [abs_sub_comm]
  simp only [Pi.sub_apply, abs_le]
  constructor <;> linarith [p G G', p G' G, q G G', q G' G]

theorem IsToric.exists_abs_le (a : IsToric D) : ∃ s : Finset E, ∀ G : Val E, |D G| ≤ 2 * ∑ φ ∈ s, |G φ| :=
  a.exists_lipschitz.imp fun s h G => by simpa [a.map_zero] using h G 0

theorem IsToric.exists_finset (a : IsToric D) : ∃ s : Finset E, ∀ G G' : Val E, (∀ φ ∈ s, G φ = G' φ) → D G = D G' :=
  a.exists_lipschitz.imp fun s h G G' e => by simpa +contextual [e, sub_eq_zero] using h G G'

open Filter Topology in
theorem IsToric.tendsto (a : IsToric D) {l : Filter ι} {G : ι → Val E} {G' : Val E} (h : ∀ φ, Tendsto (G · φ) l (𝓝 (G' φ))) :
    Tendsto (fun i => D (G i)) l (𝓝 (D G')) := a.induction h (fun _ _ _ _ => .sub) fun _ _ _ _ => .max

theorem IsToric.continuous [TopologicalSpace ι] (a : IsToric D) {G : ι → Val E} (h : ∀ φ, Continuous (G · φ)) : Continuous fun i => D (G i) :=
  a.induction h (fun _ _ _ _ => .sub) fun _ _ _ _ => .max

theorem IsToric.measurable [MeasurableSpace ι] (a : IsToric D) {G : ι → Val E} (h : ∀ φ, Measurable (G · φ)) : Measurable fun i => D (G i) :=
  a.induction h (fun _ _ _ _ => .sub) fun _ _ _ _ => .max

open MeasureTheory in
theorem IsToric.aemeasurable [MeasurableSpace ι] {μ : Measure ι} (a : IsToric D) {G : ι → Val E} (h : ∀ φ, AEMeasurable (G · φ) μ) :
    AEMeasurable (fun i => D (G i)) μ := a.induction h (fun _ _ _ _ => .sub) fun _ _ _ _ => .max

open MeasureTheory in
theorem IsToric.integrable [MeasurableSpace ι] {μ : Measure ι} (a : IsToric D) {G : ι → Val E} (h : ∀ φ, Integrable (G · φ) μ) :
    Integrable (fun i => D (G i)) μ := a.induction h (fun _ _ _ _ => .sub) fun _ _ _ _ => .sup

namespace Toric.Dominates

theorem zero (h : IsPolytope H) : Dominates H 0 := by simpa [Dominates]

theorem self (h : IsPolytope H) : Dominates H H := ⟨h.add h, by simp⟩

theorem unit (h : IsPolytope H) (φ : E) : Dominates H fun G => G φ := ⟨h.add (isPolytope_unit φ), h.sub_unit φ⟩

theorem neg (a : Dominates H D) : Dominates H (-D) := ⟨sub_eq_add_neg H D ▸ a.2, by simpa using a.1⟩

theorem add (a : Dominates H D) (b : Dominates H' D') : Dominates (H + H') (D + D') :=
  ⟨by convert a.1.add b.1 using 1; ring, by convert a.2.add b.2 using 1; ring⟩

theorem sub (a : Dominates H D) (b : Dominates H' D') : Dominates (H + H') (D - D') := sub_eq_add_neg D D' ▸ a.add b.neg

theorem add_right (a : Dominates H D) (p : IsPolytope P) : Dominates (H + P) D := by simpa using a.add (zero p)

theorem mono (a : Dominates H D) (p : IsPolytope (H' - H)) : Dominates H' D := by simpa using a.add_right p

theorem sum {s : Finset ι} {H D : ι → Val E → ℝ} (a : ∀ i ∈ s, Dominates (H i) (D i)) : Dominates (∑ i ∈ s, H i) (∑ i ∈ s, D i) :=
  ⟨sum_add_distrib (f := H) ▸ .sum fun i m => (a i m).1, sum_sub_distrib H D ▸ .sum fun i m => (a i m).2⟩

theorem nsmul (a : Dominates H D) (n : ℕ) : Dominates (n • H) (n • D) := ⟨smul_add n H D ▸ a.1.nsmul n, smul_sub n H D ▸ a.2.nsmul n⟩

theorem sup (h : IsPolytope H) (h' : IsPolytope H') (a : Dominates H D) (b : Dominates H' D') : IsPolytope (H + H' + D ⊔ D') := by
  convert (a.1.add h').sup (b.1.add h) using 1
  rw [add_sup]; congr 1 <;> ring

variable [Module ℚ E]

theorem isPolytope (a : Dominates H D) : IsPolytope H := by
  convert (a.1.add a.2).div_natCast 2 using 1; ext; simp

theorem toric (a : Dominates H D) : IsToric D := ⟨_, _, a.1, a.isPolytope, by simp⟩

theorem smul (a : Dominates H D) {q : ℚ} (h : 0 ≤ q) : Dominates ((q : ℝ) • H) ((q : ℝ) • D) :=
  ⟨smul_add (q : ℝ) H D ▸ a.1.ratCast_smul h, smul_sub (q : ℝ) H D ▸ a.2.ratCast_smul h⟩

theorem smul_right (a : Dominates H D) {q : ℚ} (h : |q| ≤ 1) : Dominates H ((q : ℝ) • D) := by
  have p : 0 ≤ (1 + q) / 2 := by linarith [neg_abs_le q]
  have n : 0 ≤ (1 - q) / 2 := by linarith [le_abs_self q]
  constructor
  · convert (a.1.ratCast_smul p).add (a.2.ratCast_smul n) using 1; push_cast; module
  · convert (a.1.ratCast_smul n).add (a.2.ratCast_smul p) using 1; push_cast; module

end Toric.Dominates

theorem IsToric.exists_dominates (a : IsToric D) : ∃ H, IsPolytope H ∧ Toric.Dominates H D := by
  obtain ⟨P, Q, p, q, rfl⟩ := a
  exact ⟨_, p.add q, (Toric.Dominates.self p).sub (.self q)⟩

theorem Toric.exists_dominates [Finite ι] {D : ι → Val E → ℝ} (a : ∀ i, IsToric (D i)) : ∃ H, IsPolytope H ∧ ∀ i, Dominates H (D i) := by
  classical
  have := Fintype.ofFinite ι
  choose H p d using fun i => (a i).exists_dominates
  exact ⟨∑ i, H i, .sum fun i _ => p i, fun i => add_sum_erase _ H (mem_univ i) ▸ (d i).add_right (.sum fun i _ => p i)⟩

example (φ ψ : E) (a : IsToric D) (p : IsPolytope P) : IsToric fun G : Val E => min (|G φ| - 2 * G ψ) (max (D G) 0) - P G := by fun_prop

example (φ ψ : E) (p : IsPolytope P) : IsPolytope fun G : Val E => max (|G φ| - G ψ) 0 + P G := by fun_prop

example (a : IsToric D) (p : IsPolytope P) : IsToric (D ⊓ P - (D + P)) := by fun_prop

end Grand
