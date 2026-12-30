import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.LocalBoundedExtension
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.Ramification
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Generation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
open Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X K : IntermediateField Qbar F} {t : Set F} {s f g : F}
  {z : Point F} {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

open Division

theorem exists_mul_pow_mem_topForms {C : Coordinates F d} (ht : IsLinearSystem ⊤ t) (hs : s ∈ t)
    (hf : f ∈ affineForms C ⊤ t s) : ∃ k, f * s ^ k ∈ C.topForms (t ^ k) := by
  suffices f ∈ chartForms C ⊤ t 1 s by simpa only [mem_chartForms ht hs, forms_top, one_mul] using this
  refine Submodule.span_le.2 ?_ hf
  rintro _ ⟨b, hb, y, hy, rfl⟩
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_mul_pow_mem_sections ht hs (hy i)).exists
  refine mul_mem_chartForms ht hs hb ((mem_chartForms ht hs).2 ⟨k * (d + 1), ?_, trivial⟩)
  rw [one_mul, pow_mul, pow_mul, mul_comm]
  simpa [ht.ne_zero hs] using C.wronskian_mem_topForms (pow_mem_sections (subset_sections_top t hs) k) hk

variable {p : ℕ} [Fact p.Prime] {e : Set F} {a : Point F}

theorem mul_mem_fibreKernel (B : PeriodMap p F) (C₀ C : Coordinates F d) (hs : s ∈ B.t) (hg : g ∈ e)
    (hf : f ∈ Submodule.span Qbar (equations B a s) * affineForms C ⊤ B.t s) :
    g * C₀.jacobian C.x * f ∈ B.fibreKernel C₀ e a s := by
  rw [← Submodule.span_eq (affineForms _ _ _ _), Submodule.span_mul_span] at hf
  refine (Submodule.span_le (p := (B.fibreKernel C₀ e a s).comap (LinearMap.mulLeft Qbar _))).2 ?_ hf
  rintro _ ⟨m, hm, ω, hω, rfl⟩
  obtain ⟨k, hk⟩ := exists_mul_pow_mem_topForms (B.isLinearSystem.mono le_top) hs hω
  refine Submodule.subset_span ⟨m, hm.1, hm.2, g * C₀.jacobian C.x * ω, k, ?_, mul_left_comm _ _ _⟩
  rw [mul_comm e]
  convert C₀.mul_mem_topForms ((C₀.mul_jacobian_mem_topForms C).2 hk)
    (mem_sections_of_mem (K := ⊤) hg trivial) using 1
  ring

theorem exists_dominated_forms (hS : Skoda F) (C₀ C : Coordinates F d) (hX : IsSmoothLevel X t) (hK : X ≤ K)
    (het : ∀ z (C' : Coordinates F d), C'.IsEtaleAt X t z → C'.IsEtaleAt K t z) (hx₀ : ∀ i, C₀.x i ∈ X)
    (hx : ∀ i, C.x i ∈ X) (hπ : IsProjection t s C.x) (he : IsFree X t e) (hg : g ∈ e) {j : ℕ} (hj : d + 2 ≤ j) :
    ∃ u : Set F, u.Finite ∧ u ⊆ C₀.topForms (e * t ^ j) ∧ ∀ v, IsAbove v ℓ → ∃ c, ∀ δ ∈ affineForms C K t s,
      HasSimplePole X C.x δ → GaussLE v C.x 1 δ → Dominated v u c (g * s ^ j * C₀.jacobian C.x * δ) := by
  have ht := hX.isLinearSystem
  have hs₀ := hπ.ne_zero
  have hej := he.mul ht (ht.isFree.pow ht j)
  have hgen : ∀ z : Point F, ∃ (C' : Coordinates F d) (ε γ : F), C'.IsEtaleAt X t z ∧ z.InChart (e * t ^ j) ε ∧
      γ ∈ forms C₀ X (e * t ^ j) ∧ z (γ / (ε * C₀.jacobian C'.x)) ≠ 0 := fun z => by
    obtain ⟨C', hC'⟩ := hX.exists_isEtaleAt C z
    obtain ⟨s', hs'⟩ := ht.exists_inChart z
    obtain ⟨ε, hε⟩ := he.1.exists_inChart z
    obtain ⟨γ, hγ⟩ := (skodaOn_level hS hX hx₀).exists_value_ne_zero he hC' hs' hε hj
    exact ⟨C', _, γ, hC', hε.mul (hs'.pow j), hγ⟩
  obtain ⟨u, hu, huM, h⟩ := exists_dominated_of_gaussLE (ℓ := ℓ) C ht hπ (M := forms C₀ X (e * t ^ j))
    (Module.Finite.iff_fg.1 (hX.finiteDimensional_topForms C₀ hx₀ hej)) (γ₀ := g * s ^ j * C₀.jacobian C.x)
    (by simp [he.1.ne_zero hg, hs₀, C₀.jacobian_ne_zero]) (fun s' hs' => by
      have hsX : s ∈ X := ht.subset hπ.mem
      refine ⟨?_, X.mul_mem (X.mul_mem (X.mul_mem (he.1.subset hg) (pow_mem hsX j)) (C₀.jacobian_mem hx₀ hx))
        (X.div_mem (ht.subset hs') hsX)⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h := C₀.mul_mem_topForms (C₀.wronskian_mem_topForms (subset_sections_top t hπ.mem) hπ.mul_mem)
        (mem_sections_of_mem (K := ⊤) (Set.mul_mem_mul hg (Set.mul_mem_mul hs' (Set.pow_mem_pow (n := k) hπ.mem)))
          trivial)
      rw [mul_left_comm _ e, ← mul_assoc _ t, ← pow_succ, ← pow_add] at h
      simp only [mul_div_cancel_right₀ _ hs₀] at h
      rw [SetLike.mem_coe]
      convert h using 1
      field_simp
      ring) fun z => by
      obtain ⟨C', ε, γ, hC', hε, hγ, hne⟩ := hgen z
      have hst : ∀ f ∈ forms C₀ X (e * t ^ j), f / (ε * C₀.jacobian C'.x) ∈ z.stalk X t := fun f hf =>
        hC'.div_mem_stalk ht hx₀ (hej.1.subset hε.1) (fun _ h => hej.div_mem_stalk ht hε h) hf.1 hf.2
      obtain ⟨h₁, h₂⟩ := div_ne_zero_iff.1 (z.ne_zero_of_value_ne_zero hne)
      refine ⟨γ, hγ, h₁, fun f hf => ?_⟩
      rw [← div_div_div_cancel_right₀ h₂, div_eq_mul_inv (f / _)]
      exact (z.localRing ht).mul_mem (hst f hf) (Point.inv_mem_stalk (hst γ hγ) hne)
  refine ⟨u, hu, fun f hf => (huM hf).1, fun v hv => (h v hv).imp fun c hc δ hδ => hc δ fun z hz => ?_⟩
  obtain ⟨C', ε, γ, hC', hε, hγ, hne⟩ := hgen z
  have h₁ : C'.jacobian C.x * δ ∈ z.ring := mul_mem_of_mem_affineForms hz.chart_le (fun y hy => by
    rw [← C'.jacobian_eq_mul]
    exact Point.mem_ring_of_mem_stalk ((het z C' hC').jacobian_mem (ht.mono hK) fun i => hz.mem_stalk (hy i))) hδ
  refine ⟨γ, hγ, _, z.div_mem (mul_mem (hε.2 _ (Set.mul_mem_mul hg (Set.pow_mem_pow hπ.mem))) h₁) hne, ?_⟩
  have h₂ := (div_ne_zero_iff.1 (z.ne_zero_of_value_ne_zero hne)).1
  have h₃ := hej.1.ne_zero hε.1
  rw [C₀.jacobian_eq_mul C' C.x]
  field_simp

theorem mem_of_locally (ht : IsLinearSystem X t) (hs : s ∈ t) {N : AddSubmonoid F}
    (h : ∀ z : Point F, z.InChart t s → ∃ b ∈ chart X t s, z b ≠ 0 ∧ ∀ r ∈ chart X t s, r * b * f ∈ N) : f ∈ N := by
  let I : Ideal (chart X t s) :=
    { carrier := {b | ∀ r ∈ chart X t s, r * b * f ∈ N}
      zero_mem' := by simp
      add_mem' := fun h h' r hr => by simpa [mul_add, add_mul] using add_mem (h r hr) (h' r hr)
      smul_mem' := fun c b h r hr => by simpa [mul_assoc] using h _ (mul_mem hr c.2) }
  have hI : I = ⊤ := by_contra fun hI => by
    obtain ⟨z, hz, h₀⟩ := exists_point_of_ne_top ht hs hI
    obtain ⟨b, hb, hzb, h⟩ := h z hz
    exact hzb (h₀ ⟨b, hb⟩ h)
  simpa using I.eq_top_iff_one.1 hI 1 (one_mem _)

end Nonarch.Boundary

open Filter Nonarch Nonarch.Boundary
open scoped Pointwise

theorem Tower.boundaryApproximation {p d : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] (T : Tower p F)
    (hS : Skoda F) (hU : ∀ n, Siegel.Uniqueness p (Fin n)) (hL : ∀ A : PeriodMap p F, A.LargeDerivatives)
    (C₀ : Coordinates F d) (hx₀ : ∀ i, C₀.x i ∈ T.X) : T.BoundaryApproximation C₀ := by
  refine (eventually_ge_atTop (d + 2)).mono fun j hj e he f hf a ha s hs => ?_
  have hT := T.isLinearSystem
  obtain ⟨C, hπ, hx⟩ := Boundary.exists_projection C₀ T.isSmoothLevel hs
  have hxX : ∀ i, C.x i ∈ chart T.X T.t s := fun i =>
    hπ.mem_chart.2 ⟨(hx i).1, Boundary.mem_regular.2 fun _ h => h i⟩
  have hxa : ∀ i, C.x i ∈ equations T.toPeriodMap a s := fun i => ⟨chart_mono T.le_tower (hxX i), (hx i).2⟩
  obtain ⟨g, hg⟩ := he.1.exists_inChart a
  have hej := he.mul hT (hT.isFree.pow hT j)
  have hgs := hg.mul (hs.pow j)
  obtain ⟨A, hX, hA, hst, hvan⟩ := exists_vanishing T ha C₀ hx₀ hej hgs hf
  have ht := hA.isLinearSystem
  obtain ⟨u, hu, huf, hdom⟩ := exists_dominated_forms (ℓ := p) hS C₀ C hA (le_sup_of_le_right A.le_tower)
    (fun _ _ => isEtaleAt_sup T.toPeriodMap A hU hX hA hst) (fun i => hX (hx₀ i)) (fun i => hX (hx i).1) hπ
    (he.mono hX) hg.1 hj
  refine ⟨insert 0 u, hu.insert 0, Set.insert_subset (zero_mem _) huf, fun v hv₁ hv₂ ε hε => ?_⟩
  have hv : IsAbove v p := ⟨Fact.out, hv₁, hv₂⟩
  obtain ⟨c, hc⟩ := hdom v hv
  obtain ⟨π, hπ₀, hπε⟩ := hv.exists_btwn le_rfl (show 0 < ε / max c 1 by positivity)
  have h₀ : Dominated v (insert 0 u) ε 0 := .zero (Set.insert_nonempty _ _) hε.le
  let N : AddSubmonoid F :=
    { carrier := {f | ∃ f', Dominated v (insert 0 u) ε f' ∧ f - f' ∈ T.fibreKernel C₀ (e * T.t ^ j) a s}
      zero_mem' := ⟨0, h₀, by simp⟩
      add_mem' := fun ⟨_, h₁, h₂⟩ ⟨_, h₃, h₄⟩ =>
        ⟨_, h₁.add_of_isNonarchimedean hv₁ h₃, by rw [add_sub_add_comm]; exact add_mem h₂ h₄⟩ }
  refine mem_of_locally (N := N) ht hs.1 fun z hz => ?_
  by_cases! hne : ∃ b ∈ chart T.X T.t s, a b ≠ z b
  · obtain ⟨b, hb, hne⟩ := hne
    have hb' := sub_mem hb (algebraMap_mem _ (a b))
    refine ⟨_, chart_mono hX hb', ?_, fun r hr => ⟨0, h₀, ?_⟩⟩
    · simpa [z.value_sub (hz.chart_le hb) (z.algebraMap_mem _), sub_eq_zero] using hne.symm
    obtain ⟨k, hk⟩ := (eventually_mul_pow_mem_sections ht hs.1 hr).exists
    exact Submodule.subset_span ⟨_, chart_mono T.le_tower hb',
      by simp [a.value_sub (hs.chart_le hb) (a.algebraMap_mem _)], f * r, k,
      by rw [mul_assoc f]; exact C₀.mul_mem_topForms hf hk, by ring⟩
  obtain ⟨C', hC', b₀, hb₀, hzb₀, hext⟩ := exists_local_extension T.toPeriodMap A hU hX hA hst (hL A) C hv hπ
    (fun i => (hx i).1) hz (fun i => (hne _ (hxX i)).symm.trans (hx i).2) hxa
  obtain ⟨h₁, h₂⟩ := hvan z ⟨s, hs, hz, hne⟩ C' hC'
  have h₃ := (z.localRing ht).mul_mem h₁ (Point.inv_mem_stalk hb₀ hzb₀)
  obtain ⟨b₁, hb₁, hzb₁, h₄⟩ := (hz.mem_stalk_iff ht).1 h₃
  obtain ⟨b₂, hb₂, hzb₂, h, n, hh, hnil⟩ := exists_mul_nilpotent hπ hz h₄ (by
    rw [z.value_mul (hz.chart_le hb₁) (Point.mem_ring_of_mem_stalk h₃),
      z.value_mul (Point.mem_ring_of_mem_stalk h₁) (z.inv_mem hzb₀), h₂, zero_mul, mul_zero])
  refine ⟨_, mul_mem hb₂ hb₁, by
    rw [z.value_mul (hz.chart_le hb₂) (hz.chart_le hb₁)]; exact mul_ne_zero hzb₂ hzb₁, fun r hr => ?_⟩
  have hr' := Subalgebra.smul_mem _ hr π⁻¹
  obtain ⟨δ, hδ, hpole, hG, hmem⟩ := hext (π⁻¹ • r * h) (mul_mem hr' (hh ▸ mul_mem hb₂ h₄))
    (isBoundedModulo_of_nilpotent T.toPeriodMap (hU _) (hL _) C hπ hv hs hxa (h := ⟨_, hπ.chart_le hr'⟩ * h) (e := n)
      (by rw [mul_pow]; exact Ideal.mul_mem_left _ _ hnil))
  refine ⟨_, ((((hc δ hδ hpole hG).mono (le_max_left c 1)).smul π).mono
    ((le_div_iff₀ (by positivity)).1 hπε.le)).mono_set (Set.subset_insert _ _), ?_⟩
  convert Submodule.smul_mem _ π (mul_mem_fibreKernel T.toPeriodMap C₀ C hs.1 hgs.1 hmem) using 1
  have := (map_ne_zero (algebraMap Qbar F)).2 (v.pos_iff.1 hπ₀)
  have := z.ne_zero_of_value_ne_zero hzb₀
  have := he.1.ne_zero hg.1
  have := hπ.ne_zero
  have := C₀.jacobian_ne_zero C
  have := C.jacobian_ne_zero C'
  simp only [hh, C₀.jacobian_eq_mul C C'.x, Algebra.smul_def, map_inv₀]
  field_simp

end MainClauses.AnabelianReciprocity.Forms.Transfer
