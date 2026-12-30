import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Gauss
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
open Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X K : IntermediateField Qbar F} {t : Set F} {s f g : F}
  {z : Point F} {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem mem_regular {x : Fin d → F} : f ∈ regular x ↔ ∀ z : Point F, (∀ i, x i ∈ z.ring) → f ∈ z.ring :=
  (Point.isIntegral_iff (Set.finite_range x)).trans (forall_congr' fun _ => imp_congr_left Set.range_subset_iff)

theorem smul_mem_integers {x : Fin d → F} {c : Qbar} (hc : v c ≤ 1) (hf : f ∈ integers v x) :
    c • f ∈ integers v x := by
  rw [Algebra.smul_def]
  exact mul_mem (isIntegral_algebraMap (R := polynomials v x) (A := F)
    (x := ⟨_, Subring.subset_closure (.inl ⟨c, hc, rfl⟩)⟩)) hf

theorem eventually_pow_lt (hv : IsAbove v ℓ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, v ℓ ^ k < ε :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _)
    (hv.apply_eq ▸ inv_lt_one_of_one_lt₀ (mod_cast hv.prime.one_lt))).eventually_lt_const hε

theorem eventually_smul_mem (hv : IsAbove v ℓ) {x : Fin d → F} (hf : f ∈ regular x) :
    ∀ᶠ k : ℕ in atTop, (ℓ : Qbar) ^ k • f ∈ integers v x := by
  obtain ⟨c, hc, h⟩ := exists_smul_mem_integers hv hf
  filter_upwards [eventually_pow_lt hv (v.pos hc)] with k hk
  rw [← div_mul_cancel₀ (_ ^ k) hc, mul_smul]
  exact smul_mem_integers (by rw [map_div₀, map_pow, div_le_one (v.pos hc)]; exact hk.le) h

theorem mem_integers_iff_points (C : Coordinates F d) (hv : IsAbove v ℓ) :
    f ∈ integers v C.x ↔ f ∈ regular C.x ∧ ∀ z : Point F, InPolydisc v C.x 1 z → v (z f) ≤ 1 :=
  (mem_integers_iff C hv).trans (and_congr_right fun h => gaussLE_iff C hv h)

theorem exists_elimination {n : ℕ} {y : Fin (n + 1) → F} (h : ¬ AlgebraicIndependent Qbar y) :
    ∃ c : Fin n → Qbar, y 0 ∈ sections ⊤ (insert 1 (Set.range fun i => y i.succ - c i • y 0)) := by
  classical
  obtain ⟨P, hP, hP₀⟩ : ∃ P : MvPolynomial _ Qbar, MvPolynomial.aeval y P = 0 ∧ P ≠ 0 := by
    simpa [algebraicIndependent_iff] using h
  obtain ⟨α, hα, hmax⟩ := P.support.exists_max_image Finsupp.degree (MvPolynomial.support_nonempty.2 hP₀)
  have hH : MvPolynomial.homogeneousComponent α.degree P ≠ 0 :=
    MvPolynomial.ne_zero_iff.2 ⟨α, by simpa [MvPolynomial.coeff_homogeneousComponent] using hα⟩
  obtain ⟨c, hc⟩ := not_forall.1 (mt MvPolynomial.funext (mul_ne_zero hH (MvPolynomial.X_ne_zero 0)))
  rw [map_mul, map_zero, MvPolynomial.eval_X, mul_eq_zero, not_or] at hc
  refine ⟨fun i => c i.succ / c 0, (mem_sections (Set.insert_nonempty _ _)).2 ⟨trivial, fun z => ?_⟩⟩
  by_contra! hz
  have hy : y 0 ≠ 0 := by simpa using hz 1 (Set.mem_insert _ _) 0 (zero_mem _)
  have hvan : ∀ g ∈ insert 1 (Set.range fun i : Fin n => y i.succ - (c i.succ / c 0) • y 0),
      g / y 0 ∈ z.ring ∧ z (g / y 0) = 0 := fun g hg => by
    by_cases h₀ : g = 0
    · simp [h₀]
    have : (g / y 0)⁻¹ ∉ z.ring := fun h => hz g hg _ h (by field_simp)
    exact ⟨(z.ring.mem_or_inv_mem _).resolve_right this, by_contra fun h => this (z.inv_mem h)⟩
  set w := c 0 • (1 / y 0) with hw
  have hw₁ : w ∈ z.ring := z.smul_mem _ (hvan 1 (Set.mem_insert _ _)).1
  have hw₂ : z w = 0 := by rw [hw, z.value_smul, (hvan 1 (Set.mem_insert _ _)).2, mul_zero]
  have hwy : ∀ i, w * y i ∈ z.ring ∧ z (w * y i) = c i := by
    refine Fin.cases ?_ fun i => ?_
    · rw [hw, smul_mul_assoc, one_div_mul_cancel hy]; exact ⟨z.smul_mem _ (one_mem _), by simp⟩
    obtain ⟨h₁, h₂⟩ := hvan _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have e : w * y i.succ = c 0 • ((y i.succ - (c i.succ / c 0) • y 0) / y 0) + algebraMap Qbar F (c i.succ) := by
      have := (map_ne_zero (algebraMap Qbar F)).2 hc.2
      simp only [hw, Algebra.smul_def, map_div₀]
      field_simp
      ring
    rw [e, z.value_add (z.smul_mem _ h₁) (z.algebraMap_mem _), z.value_smul, h₂]
    exact ⟨add_mem (z.smul_mem _ h₁) (z.algebraMap_mem _), by simp⟩
  have e : ∑ β ∈ P.support, P.coeff β • ((⟨w, hw₁⟩ : z.subalgebra) ^ (α.degree - β.degree) *
      ∏ i, (⟨_, (hwy i).1⟩ : z.subalgebra) ^ β i) = 0 := by
    apply Subtype.ext
    push_cast
    rw [← mul_zero (w ^ α.degree), ← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
    rw [← mul_assoc, pow_sub_mul_pow _ (hmax β hβ), Algebra.smul_def, mul_left_comm]
  have e' := congrArg (z.eval _ le_rfl) e
  simp only [map_sum, map_smul, map_mul, map_pow, map_prod, map_zero] at e'
  refine hc.1 (Eq.trans ?_ e')
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun β hβ => ?_
  simp only [Point.eval_apply, hw₂, fun i => (hwy i).2]
  split_ifs with hd
  · simp [hd, MvPolynomial.eval_monomial]
  · simp [Nat.sub_ne_zero_of_lt ((hmax β hβ).lt_of_ne hd)]

theorem exists_independent (V : Submodule Qbar F) {n : ℕ} (y : Fin n → F) (hy : ∀ i, y i ∈ V) :
    ∃ (m : ℕ) (x : Fin m → F), AlgebraicIndependent Qbar x ∧ (∀ i, x i ∈ V) ∧
      ∀ i, y i ∈ sections ⊤ (insert 1 (Set.range x)) := by
  induction n with
  | zero => exact ⟨0, y, algebraicIndependent_empty_type, hy, finZeroElim⟩
  | succ n ih =>
    by_cases h : AlgebraicIndependent Qbar y
    · exact ⟨_, y, h, hy, fun i => mem_sections_of_mem (by simp) trivial⟩
    obtain ⟨c, hc⟩ := exists_elimination h
    obtain ⟨m, x, hx, hV, hle⟩ := ih (fun i => y i.succ - c i • y 0) fun i => sub_mem (hy _) (V.smul_mem _ (hy 0))
    have h₀ := sections_le_of_subset (Set.insert_subset
      (mem_sections_of_mem (K := ⊤) (Set.mem_insert 1 _) trivial) (Set.range_subset_iff.2 hle)) hc
    exact ⟨m, x, hx, hV, Fin.cases h₀ fun i => by simpa using add_mem (hle i) (Submodule.smul_mem _ (c i) h₀)⟩

structure IsProjection (t : Set F) (s : F) (x : Fin d → F) : Prop where
  mem : s ∈ t
  ne_zero : s ≠ 0
  finite : t.Finite
  mul_mem : ∀ i, x i * s ∈ sections ⊤ t
  div_mem : ∀ s' ∈ t, s' / s ∈ sections ⊤ (insert 1 (Set.range x))

theorem mul_pow_mem_sections {u : Set F} (h : ∀ f ∈ u, f * g ∈ sections ⊤ t) {k : ℕ}
    (hf : f ∈ sections ⊤ (u ^ k)) : f * g ^ k ∈ sections ⊤ (t ^ k) := by
  have hk : ∀ k, ∀ f ∈ u ^ k, f * g ^ k ∈ sections ⊤ (t ^ k) := fun k => by
    induction k with
    | zero => exact fun f hf => mem_sections_of_mem (by simpa using hf) trivial
    | succ k ih =>
      simp only [pow_succ]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [mul_mul_mul_comm]
      exact mul_mem_sections (ih a ha) (h b hb)
  refine sections_le_of_subset (K' := ⊤) ?_
    (mul_mem_sections hf (mem_sections_of_mem (Set.mem_singleton (g ^ k)) trivial))
  rintro _ ⟨a, ha, _, rfl, rfl⟩
  exact hk k a ha

namespace IsProjection
variable {x : Fin d → F} (h : IsProjection t s x)
include h

theorem mem_degreeLE {k : ℕ} : f ∈ degreeLE x k ↔ f * s ^ k ∈ sections ⊤ (t ^ k) := by
  refine ⟨mul_pow_mem_sections ?_, fun hf => ?_⟩
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [mem_sections_of_mem (by simpa using h.mem) trivial, h.mul_mem i]
  · simpa [degreeLE, h.ne_zero] using
      mul_pow_mem_sections (g := s⁻¹) (fun s' hs' => div_eq_mul_inv s' s ▸ h.div_mem s' hs') hf

theorem inChart_iff : z.InChart t s ↔ ∀ i, x i ∈ z.ring := by
  refine ⟨fun hz i => by simpa [h.ne_zero] using hz.div_mem (h.mul_mem i), fun hz => ⟨h.mem, fun s' hs' => ?_⟩⟩
  have h₁ : z.InChart (insert 1 (Set.range x)) 1 := ⟨Set.mem_insert _ _, by simpa using hz⟩
  simpa using h₁.div_mem (h.div_mem s' hs')

theorem mem_chart : f ∈ chart K t s ↔ f ∈ K ∧ f ∈ regular x := by
  simp only [mem_chart_iff h.finite h.mem, mem_regular, h.inChart_iff]

theorem chart_le : chart K t s ≤ regular x := fun _ hf => (h.mem_chart.1 hf).2

end IsProjection

theorem exists_projection (C₀ : Coordinates F d) (hX : IsSmoothLevel X t) (hs : z.InChart t s) :
    ∃ C : Coordinates F d, IsProjection t s C.x ∧ ∀ i, C.x i ∈ X ∧ z (C.x i) = 0 := by
  have ht := hX.isLinearSystem
  have hs₀ := ht.ne_zero hs.1
  obtain ⟨n, y, hy⟩ := ht.finite.fin_embedding
  have hyt : ∀ i, y i ∈ t := fun i => hy ▸ ⟨i, rfl⟩
  obtain ⟨m, x, hx, hV, hle⟩ := exists_independent ((sections ⊤ t).comap (LinearMap.mulRight Qbar s) ⊓
    (LinearMap.ker (z.eval (chart X t s) hs.chart_le).toLinearMap).map (chart X t s).val.toLinearMap)
    (fun i => y i / s - z (y i / s) • 1) fun i => ⟨by
      simpa [sub_mul, hs₀] using sub_mem (mem_sections_of_mem (K := ⊤) (hyt i) trivial)
        (Submodule.smul_mem _ (z (y i / s)) (mem_sections_of_mem hs.1 trivial)),
      ⟨_, div_mem_chart ht hs.1 (hyt i)⟩ - z (y i / s) • 1, by
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]; simp, rfl⟩
  have hπ : IsProjection t s x := ⟨hs.1, hs₀, ht.finite, fun i => (hV i).1, fun s' hs' => by
    obtain ⟨i, rfl⟩ := hy.ge hs'
    simpa using add_mem (hle i)
      (Submodule.smul_mem _ (z (y i / s)) (mem_sections_of_mem (Set.mem_insert 1 _) trivial))⟩
  have hb : IsTranscendenceBasis Qbar x := by
    refine hx.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f => ?_⟩
    obtain ⟨b, hb, hb₀, hbf⟩ := exists_mul_mem_chart ((hX.isAlgebraic s hs.1).1 f)
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hb₀)
      (IsIntegral.isAlgebraic (hπ.chart_le (K := ⊤) ⟨trivial,
        isIntegral_algebraMap (R := Algebra.adjoin Qbar ((· / s) '' t)) (x := ⟨b, hb⟩)⟩))
      (IsIntegral.isAlgebraic (hπ.chart_le (K := ⊤) ⟨trivial, hbf⟩))
  obtain rfl : m = d := by simpa using hb.cardinalMk_eq C₀.isTranscendenceBasis
  obtain ⟨C, rfl⟩ := Transfer.exists_coordinates hb
  refine ⟨C, hπ, fun i => ?_⟩
  obtain ⟨b, hb, e⟩ := (hV i).2
  exact e ▸ ⟨b.2.1, hb⟩

theorem exists_bounded_cover (hv : IsNonarchimedean v) {ι : Type} [Finite ι] {u : ι → Set F}
    (hu : ∀ i, (u i).Finite) (h : ∀ z : Point F, ∃ i, u i ⊆ z.ring) :
    ∃ c, ∀ z : Point F, ∃ i, ∀ f ∈ u i, f ∈ z.ring ∧ v (z f) ≤ c := by
  have := fun i => (hu i).to_subtype
  have := (h (Classical.arbitrary _)).nonempty
  have key : ∀ φ : ∀ i, u i, ∀ᶠ c in atTop, ∀ z : Point F, ∃ i, (φ i).1 ∈ z.ring ∧ v (z (φ i)) ≤ c := fun φ => by
    by_cases! h₀ : ∃ i, (φ i).1 = 0
    · exact (eventually_ge_atTop 0).mono fun c hc z => h₀.imp fun i hi => by simpa [hi]
    obtain ⟨n, -, hn⟩ := exists_dominated (K := ⊤) (f := 1) (Set.finite_range fun i => (φ i).1⁻¹)
      (Set.range_nonempty _) ((mem_sections (Set.range_nonempty _)).2 ⟨trivial, fun z =>
        (h z).elim fun i hi => ⟨_, ⟨i, rfl⟩, _, hi (φ i).2, (mul_inv_cancel₀ (h₀ i)).symm⟩⟩)
    filter_upwards [eventually_ge_atTop (v n)⁻¹] with c hc z
    obtain ⟨_, ⟨i, rfl⟩, g, hg, e, hle⟩ := (hn v).1 hv z
    obtain rfl := (mul_inv_eq_one₀ (h₀ i)).1 e.symm
    exact ⟨i, hg, hle.trans hc⟩
  refine (eventually_all.2 key).exists.imp fun c hc z => ?_
  by_contra! hz
  choose φ hφ hz using hz
  obtain ⟨i, hi, hle⟩ := hc (fun i => ⟨φ i, hφ i⟩) z
  exact (hz i hi).not_ge hle

def HasSimplePole (X : IntermediateField Qbar F) (x : Fin d → F) (δ : F) : Prop :=
  ∀ m, ∀ b ∈ X, b ∈ degreeLE x m → b * δ ∈ regular x → b * δ ∈ degreeLE x (m + 1)

theorem exists_dominated_of_gaussLE (C : Coordinates F d) (ht : IsLinearSystem X t) (hx : IsProjection t s C.x)
    {M : Submodule Qbar F} (hM : M.FG) {γ₀ : F} (h₀ : γ₀ ≠ 0) (hγ₀ : ∀ s' ∈ t, γ₀ * (s' / s) ∈ M)
    (hgen : ∀ z : Point F, ∃ γ ∈ M, γ ≠ 0 ∧ ∀ f ∈ M, f / γ ∈ z.stalk X t) :
    ∃ u : Set F, u.Finite ∧ u ⊆ M ∧ ∀ v, IsAbove v ℓ → ∃ c, ∀ δ,
      (∀ z : Point F, z.InChart t s → ∃ γ ∈ M, ∃ h ∈ z.ring, γ₀ * δ = h * γ) → HasSimplePole X C.x δ →
        GaussLE v C.x 1 δ → Dominated v u c (γ₀ * δ) := by
  have hs₀ := hx.ne_zero
  have key : ∀ z : Point F, ∃ (k : ℕ) (ν γ : F), γ ∈ M ∧ ν * γ ≠ 0 ∧
      (fun m => γ₀ * m / (ν * γ)) '' (insert 1 (Set.range C.x) ^ (k + 1)) ⊆ z.ring ∧ ∀ δ,
      (∀ z : Point F, z.InChart t s → ∃ γ ∈ M, ∃ h ∈ z.ring, γ₀ * δ = h * γ) → HasSimplePole X C.x δ →
        ν * δ ∈ degreeLE C.x (k + 1) := fun z => by
    obtain ⟨γ, hγ, hγ', hst⟩ := hgen z
    obtain ⟨s', hs'⟩ := ht.exists_inChart z
    obtain ⟨S, hS⟩ := hM
    obtain ⟨b, hb, hzb, hbS⟩ := hs'.exists_denominator ht (S.finite_toSet.image (· / γ))
      (Set.image_subset_iff.2 fun f hf => hst f (hS ▸ Submodule.subset_span hf))
    obtain ⟨k, hk⟩ := (S.eventually_all.2 fun f hf =>
      eventually_mul_pow_mem_sections ht hs'.1 (hbS _ ⟨f, hf, rfl⟩)).exists
    have hle : ∀ f ∈ M, f * (b * s' ^ k / γ) ∈ sections X (t ^ k) :=
      show M ≤ (sections X (t ^ k)).comap (LinearMap.mulRight Qbar _) from
        hS ▸ Submodule.span_le.2 fun f hf => show f * _ ∈ sections X _ by convert hk f hf using 1; ring
    have hb₀ := z.ne_zero_of_value_ne_zero hzb
    have hs₁ := ht.ne_zero hs'.1
    have hν := hle _ (hγ₀ s' hs'.1)
    refine ⟨k, γ₀ * (s' / s) * (b * s' ^ k / γ) / s ^ k, γ, hγ, by simp [h₀, hs₀, hs₁, hb₀, hγ'], ?_,
      fun δ hδ hp => hp k _ (div_mem (mem_of_mem_sections hν) (pow_mem (ht.subset hx.mem) k)) ?_ ?_⟩
    · rintro _ ⟨m, hm, rfl⟩
      rw [SetLike.mem_coe]
      convert z.div_mem ((hs'.pow _).div_mem (hx.mem_degreeLE.1 (mem_sections_of_mem hm trivial))) hzb using 1
      simp only [pow_succ]
      field_simp
    · rw [hx.mem_degreeLE, div_mul_cancel₀ _ (pow_ne_zero _ hs₀)]
      exact mem_sections_of_le hν trivial
    · refine mem_regular.2 fun z₁ hz₁ => ?_
      rw [← hx.inChart_iff] at hz₁
      obtain ⟨γ₁, hγ₁, h, hh, e⟩ := hδ z₁ hz₁
      convert mul_mem (mul_mem hh (hz₁.2 s' hs'.1)) ((hz₁.pow k).div_mem (hle γ₁ hγ₁)) using 1
      linear_combination (s' / s * (b * s' ^ k / γ) / s ^ k) * e
  choose k ν γ hγ hne hz hdeg using key
  have hfin : ∀ j, (insert 1 (Set.range C.x) ^ j).Finite := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; exact ih.mul ((Set.finite_range _).insert 1)
  have hfin' := fun z => (hfin (k z + 1)).image fun m => γ₀ * m / (ν z * γ z)
  obtain ⟨I, hI⟩ := Point.exists_finite_cover Set.finite_empty hfin' fun z _ => ⟨z, hz z⟩
  refine ⟨γ '' I, I.finite_toSet.image _, Set.image_subset_iff.2 fun z _ => hγ z, fun v hv => ?_⟩
  obtain ⟨c, hc⟩ := exists_bounded_cover hv.isNonarchimedean (fun i : I => hfin' i) fun z =>
    (hI z.ring z.algebraMap_mem (Set.empty_subset _)).elim fun i hi => ⟨⟨i, hi.1⟩, hi.2⟩
  choose a ha using fun i : I => exists_gaussLE C hv (ν i)
  obtain ⟨c', hc'⟩ := Finite.exists_le a
  refine ⟨c' * c, fun δ hδ hp h₁ z => ?_⟩
  obtain ⟨i, hi⟩ := hc z
  obtain ⟨m, hm, h, hh, e, hle⟩ := (Nonarch.dominated_iff C hv (c := c')).2 ⟨hdeg i δ hδ hp, fun w hw => by
    rw [map_mul]; exact (mul_le_of_le_one_right (w.nonneg _) (h₁ w hw)).trans ((ha i w hw).trans (hc' i))⟩ z
  obtain ⟨h₂, h₃⟩ := hi _ ⟨m, hm, rfl⟩
  obtain ⟨hν, hγ'⟩ := mul_ne_zero_iff.1 (hne i)
  refine ⟨γ i, ⟨i, i.2, rfl⟩, _, mul_mem hh h₂, by field_simp; linear_combination e, ?_⟩
  rw [z.value_mul hh h₂, map_mul]
  exact mul_le_mul hle h₃ (v.nonneg _) ((v.nonneg _).trans hle)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
