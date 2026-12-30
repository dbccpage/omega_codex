import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.Matrices
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.Projection
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.LargeJacobians

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
open Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X K : IntermediateField Qbar F} {t : Set F} {s f g : F}
  {z : Point F} {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem exists_denominator_deriv (ht : IsLinearSystem X t) (hX : X.FG) (hs : z.InChart t s)
    {C : Coordinates F d} (hC : C.IsEtaleAt X t z) {u : Set F} (hu : u.Finite) (hz : u ⊆ z.stalk X t) :
    ∃ β ∈ chart X t s, z β ≠ 0 ∧ (∀ f ∈ u, β * f ∈ chart X t s) ∧
      ∀ i, ∀ f ∈ chart X t s, β * C.D i f ∈ chart X t s := by
  obtain ⟨S, hS⟩ := chart_fg ht hs.1 hX
  obtain ⟨β, hβ, hzβ, h⟩ := hs.exists_denominator ht
    (hu.union (Set.finite_range fun q : Fin d × S => C.D q.1 q.2)) (Set.union_subset hz
      (Set.range_subset_iff.2 fun q => hC.D_mem _ _ (hs.mem_stalk (hS.le (Algebra.subset_adjoin q.2.2)))))
  refine ⟨β, hβ, hzβ, fun f hf => h f (.inl hf), fun i f hf => ?_⟩
  rw [← hS] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact h _ (.inr ⟨(i, ⟨f, hf⟩), rfl⟩)
  | algebraMap c => simp
  | add _ _ _ _ h h' => rw [map_add, mul_add]; exact add_mem h h'
  | mul f g hf hg h h' =>
    convert add_mem (mul_mem (hS.le hf) h') (mul_mem (hS.le hg) h) using 1
    simp only [Derivation.leibniz, smul_eq_mul]
    ring

theorem deriv_mem_ring (ht : IsLinearSystem X t) (hs : z.InChart t s) {C : Coordinates F d}
    (hX : C.IsEtaleAt X t z) (hK : C.IsEtaleAt K t z) {E : Derivation Qbar F F}
    (hE : ∀ f ∈ chart X t s, E f ∈ chart X t s) (hf : f ∈ z.stalk K t) : E f ∈ z.ring := by
  rw [C.derivation_apply]
  refine sum_mem fun i _ => mul_mem ?_ (Point.mem_ring_of_mem_stalk (hK.D_mem i f hf))
  obtain ⟨b, hb, hzb, hbx⟩ := (hs.mem_stalk_iff ht).1 (hX.x_mem i)
  have h : ∀ f ∈ chart X t s, E f ∈ z.ring := fun f hf => hs.chart_le (hE f hf)
  convert z.div_mem (sub_mem (h _ hbx) (mul_mem (Point.mem_ring_of_mem_stalk (hX.x_mem i)) (h _ hb))) hzb using 1
  simp [z.ne_zero_of_value_ne_zero hzb]

theorem isEtaleAt_congr {t' : Set F} {C : Coordinates F d} (h : z.stalk K t = z.stalk K t')
    (hC : C.IsEtaleAt K t z) : C.IsEtaleAt K t' z := ⟨h ▸ hC.1, h ▸ hC.2⟩

theorem mem_integers_of_dominated (C : Coordinates F d) (hv : IsAbove v ℓ) {u : Set F}
    (hu : u ⊆ integers v C.x) (h : Dominated v u 1 f) : f ∈ integers v C.x := by
  have hr : ∀ z : Point F, (∀ i, C.x i ∈ z.ring) → u ⊆ z.ring := fun z hz g hg =>
    mem_regular.1 (mem_regular_of_mem_integers (hu hg)) z hz
  refine (mem_integers_iff_points C hv).2 ⟨mem_regular.2 fun z hz => h.mem_ring (hr z hz), fun z hz => ?_⟩
  obtain ⟨g, hg, hle⟩ := h.exists_value_le (hr z fun i => (hz i).1)
  exact hle.trans (by simpa using ((mem_integers_iff_points C hv).1 (hu hg)).2 z hz)

variable {p : ℕ} [Fact p.Prime] (A : PeriodMap p F) (hU : Siegel.Uniqueness p (Fin A.genus))
  (hst : ∀ K, A.X ≤ K → ∀ z : Point F, z.stalk K A.t = z.stalk K t)
include hU hst

theorem isEtaleAt_tower {C : Coordinates F d} (h : C.IsEtaleAt A.X t z) : C.IsEtaleAt A.tower t z :=
  isEtaleAt_congr (hst _ A.le_tower z) ((A.isUnramified_tower hU z).isEtaleAt A.isLinearSystem A.le_tower
    (isEtaleAt_congr (hst _ le_rfl z).symm h))

theorem exists_large_derivatives (hL : A.LargeDerivatives) (ht : IsLinearSystem A.X t) (C : Coordinates F d)
    (hx : IsProjection t s C.x) (hv : IsAbove v p) (hs : z.InChart t s) :
    ∃ (C' : Coordinates F d) (β : F), β ∈ A.X ∧ β ∈ integers v C.x ∧ z β ≠ 0 ∧
      (∀ i, ∀ f ∈ chart A.X t s, β * C'.D i f ∈ chart A.X t s) ∧
      (∀ z' : Point F, z'.InChart t s → z' β ≠ 0 → C'.IsEtaleAt A.X t z') ∧
      ∃ (ι : Type) (_ : Fintype ι) (κ : ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ, ∃ y : ι → F,
        (∀ i, y i ∈ A.level n ∧ y i ∈ integers v C.x) ∧ ∀ z' : Point F, InPolydisc v C.x 1 z' → z' β ≠ 0 →
          ∃ (I : Fin d → ι) (M : Matrix (Fin d) (Fin d) Qbar),
            M * Matrix.of (fun l j => z' (C'.D j (y (I l)))) = 1 ∧
            ∀ k l, v (M k l) ≤ (c * p ^ n * v (z' β) ^ κ)⁻¹ := by
  have hp : (0 : ℝ) < p := mod_cast hv.prime.pos
  obtain ⟨s₁, hs₁⟩ := A.isLinearSystem.exists_inChart z
  have hs₀ := A.isLinearSystem.ne_zero hs₁.1
  obtain ⟨C', hC', hxt⟩ := A.exists_isEtaleAt C hs₁
  replace hC' := isEtaleAt_congr (hst _ le_rfl z) hC'
  obtain ⟨u, hu, huz, hopen⟩ := hC'.exists_finite ht A.fg
  have hfin := hu.union (A.isLinearSystem.finite.image (· / s₁))
  obtain ⟨β, hβ, hzβ, hβu, hD⟩ : ∃ β ∈ chart A.X t s, z β ≠ 0 ∧
      (∀ f ∈ u ∪ (· / s₁) '' A.t, β * f ∈ chart A.X t s ∧ β * f ∈ integers v C.x) ∧
      ∀ i, ∀ f ∈ chart A.X t s, β * C'.D i f ∈ chart A.X t s := by
    obtain ⟨β, hβ, hzβ, hβu, hD⟩ := exists_denominator_deriv ht A.fg hs hC' hfin (Set.union_subset huz
      (Set.image_subset_iff.2 fun s' hs' =>
        hst _ le_rfl z ▸ hs₁.mem_stalk (div_mem_chart A.isLinearSystem hs₁.1 hs')))
    obtain ⟨k, hk⟩ := (hfin.eventually_all.2 fun f hf => eventually_smul_mem hv (hx.chart_le (hβu f hf))).exists
    refine ⟨(p : Qbar) ^ k • β, Subalgebra.smul_mem _ hβ _, by simp [hzβ, hv.prime.ne_zero], ?_⟩
    simp only [smul_mul_assoc]
    exact ⟨fun f hf => ⟨Subalgebra.smul_mem _ (hβu f hf) _, hk f hf⟩,
      fun i f hf => Subalgebra.smul_mem _ (hD i f hf) _⟩
  have hβ₀ := z.ne_zero_of_value_ne_zero hzβ
  have hβt : ∀ s' ∈ A.t, β * (s' / s₁) ∈ chart A.X t s ∧ β * (s' / s₁) ∈ integers v C.x :=
    fun s' hs' => hβu _ (.inr ⟨s', hs', rfl⟩)
  have hβ₁ : β ∈ integers v C.x := by simpa [hs₀] using (hβt s₁ hs₁.1).2
  have het : ∀ z' : Point F, z'.InChart t s → z' β ≠ 0 → C'.IsEtaleAt A.X t z' := fun z' hz' h =>
    hopen z' fun f hf => ⟨s, hz', β, hβ, h, (hβu f (.inl hf)).1⟩
  obtain ⟨a, N, c, hc, h⟩ := Level.exists_stretching (fun z _ => A.isUnramified_tower hU z) hL
  obtain ⟨π, hπ, hπc⟩ := hv.exists_btwn le_rfl (show 0 < c⁻¹ by positivity)
  have := A.isLinearSystem.finite.fintype
  refine ⟨C', β, hβ.1, hβ₁, hzβ, hD, het, Fin N ⊕ A.t, inferInstance, (2 * a + 2) * 2, v π / c ^ 2, by positivity,
    fun n => ?_⟩
  obtain ⟨f, hf, hdom, h⟩ := h n v hv
  let y : Fin N ⊕ A.t → F := Sum.elim (fun i => π • f i * (β / s₁) ^ a) fun s' => β * (s' / s₁)
  have hy : ∀ i, y i ∈ A.level n ∧ y i ∈ integers v C.x := by
    rintro (i | s')
    · refine ⟨?_, mem_integers_of_dominated C hv (u := (A.t * {β / s₁}) ^ a) ?_ ?_⟩
      · convert mul_mem ((A.level n).smul_mem (x := π) (hf i s₁ hs₁.1).1) (pow_mem (A.le_level n hβ.1) a) using 1
        simp only [y, Sum.elim_inl, Algebra.smul_def, div_pow]
        ring
      · intro m hm
        obtain ⟨g, rfl⟩ := Set.mem_pow.1 hm
        rw [List.prod_ofFn]
        refine prod_mem fun j _ => ?_
        obtain ⟨s', hs', _, rfl, e⟩ := (g j).2
        convert (hβt s' hs').2 using 1
        rw [← e]
        ring
      · rw [mul_pow]
        refine (((hdom i).smul π).mul ((Dominated.of_mem (Set.mem_singleton _)).pow a)).mono ?_
        rw [one_pow, mul_one, ← le_div_iff₀ (by positivity), one_div]
        exact hπc.le
    · exact ⟨A.le_level n (hβt _ s'.2).1.1, (hβt _ s'.2).2⟩
  refine ⟨y, hy, fun z' hz' hne => ?_⟩
  have hpos := v.pos hne
  have hs' := hx.inChart_iff.2 fun i => (hz' i).1
  have hone : ∀ {g}, g ∈ integers v C.x → v (z' g) ≤ 1 := fun hg => ((mem_integers_iff_points C hv).1 hg).2 z' hz'
  refine exists_small_inverse (fun i j => z' (C'.D j (y i))) (by positivity) fun τ M hM hτ k => ?_
  obtain ⟨D, hDe⟩ : ∃ D : Derivation Qbar F F, ∀ g, D g = ∑ j, τ j • C'.D j g :=
    ⟨∑ j, τ j • C'.D j, fun g =>
      map_sum (AddMonoidHom.mk' (fun E : Derivation Qbar F F => E g) fun _ _ => rfl) (fun j => τ j • C'.D j) _⟩
  have hJ : ∀ i, Level.JetLE v z' D M 1 (y i) := fun i => by
    have h₁ : y i ∈ z'.stalk A.tower t :=
      hs'.mem_stalk (hx.mem_chart.2 ⟨A.level_le_tower n (hy i).1, mem_regular_of_mem_integers (hy i).2⟩)
    have h₂ : ∀ j ∈ Finset.univ, τ j • C'.D j (y i) ∈ z'.ring := fun j _ => z'.smul_mem _
      (Point.mem_ring_of_mem_stalk ((isEtaleAt_tower A hU hst (het z' hs' hne)).D_mem j _ h₁))
    refine ⟨Point.mem_ring_of_mem_stalk h₁, hDe _ ▸ sum_mem h₂, hone (hy i).2, ?_⟩
    simpa [hDe, z'.value_sum _ h₂, dotProduct, mul_comm] using hτ i
  obtain ⟨R, hR⟩ : ∃ R, R = (v (z' β))⁻¹ := ⟨_, rfl⟩
  have hR₁ : 1 ≤ R := hR ▸ (one_le_inv₀ hpos).2 (hone hβ₁)
  have hinv := (show Level.JetLE v z' D M 1 β by simpa [y, hs₀] using hJ (.inr ⟨s₁, hs₁.1⟩)).inv (β := R)
    (z'.inv_mem hne) (by simp [hR])
  have hJt : ∀ s' ∈ A.t, Level.JetLE v z' D M (R ^ 2) (s' / s₁) := fun s' hs' => by
    simpa [y, hβ₀] using hinv.mul hv.isNonarchimedean (hJ (.inr ⟨s', hs'⟩))
  have key := (h z' s₁ R ⟨hs₁.1, fun s' hs' => (hJt s' hs').mem⟩ fun s' h' => by
    have := hone (hβt s' h').2
    rwa [z'.value_mul (hs'.chart_le hβ) (hJt s' h').mem, map_mul, ← le_div_iff₀' hpos, one_div, ← hR] at this).2 D
    (by
      rw [hst _ le_rfl]
      exact fun g hg => hDe g ▸ (z'.localRing ht).sum_mem fun j _ =>
        (z'.localRing ht).smul_mem ((het z' hs' hne).D_mem j g hg) _)
    (R ^ (2 * a + 2) * M / v π) (fun i => by
      have h₁ := ((hJ (.inl i)).mul_pow hv.isNonarchimedean hinv a).deriv_le
      rw [show y (.inl i) * β⁻¹ ^ a = π • (f i / s₁ ^ a) by
        simp only [y, Sum.elim_inl, Algebra.smul_def, div_pow, inv_pow]; field_simp,
        D.map_smul, z'.value_smul, map_mul, one_mul, mul_one, ← pow_mul] at h₁
      exact (le_div_iff₀' hπ).2 (h₁.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR₁ (by omega)) hM)))
    (fun s' h' => ((hJt s' h').deriv_le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR₁ (show 2 ≤ 2 * a + 2 by omega)) hM)).trans
      (le_div_self (by positivity) hπ (hπc.le.trans (inv_le_one_of_one_le₀ hc)))) _ (hxt k)
  rw [mul_div_cancel_right₀ _ hs₀, show z' (D (C'.x k)) = τ k by simp [hDe, C'.D_x]] at key
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq ?_
  rw [hR, inv_pow, pow_mul]
  field_simp

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
