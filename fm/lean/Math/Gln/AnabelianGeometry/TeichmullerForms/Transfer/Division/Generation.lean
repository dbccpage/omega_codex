import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Skoda

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Division
open Submodule Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {K : IntermediateField Qbar F} {t e u : Set F}
  {s s' f g : F} {d j : ℕ} {C : Coordinates F d} {M N : Submodule Qbar F} {z : Point F}

def vanishing (z : Point F) : Submodule Qbar F where
  carrier := {f | f ∈ z.ring ∧ z f = 0}
  zero_mem' := ⟨zero_mem _, z.value_zero⟩
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, by rw [z.value_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩
  smul_mem' c _ hf := ⟨z.smul_mem c hf.1, by rw [z.value_smul, hf.2, mul_zero]⟩

theorem mul_mem_vanishing (hg : g ∈ z.ring) (hf : f ∈ vanishing z) : g * f ∈ vanishing z :=
  ⟨mul_mem hg hf.1, by rw [z.value_mul hg hf.1, hf.2, mul_zero]⟩

def divBy (s : F) (M : Submodule Qbar F) : Submodule Qbar F := M.comap (LinearMap.mulRight Qbar s)

@[simp] theorem mem_divBy : f ∈ divBy s M ↔ f * s ∈ M := Iff.rfl

theorem div_mem_divBy (hs : s ≠ 0) : f / s ∈ divBy s M ↔ f ∈ M := by rw [mem_divBy, div_mul_cancel₀ _ hs]

@[simp] theorem divBy_one : divBy 1 M = M := by ext; simp

theorem divBy_mono (h : M ≤ N) : divBy s M ≤ divBy s N := comap_mono h

theorem divBy_eq (hs : s ≠ 0) : divBy s M = span Qbar {s⁻¹} * M := by
  ext f
  simp [mem_span_singleton_mul, inv_mul_eq_iff_eq_mul₀ hs, mul_comm f]

theorem divBy_mul (hs : s ≠ 0) (hs' : s' ≠ 0) : divBy s M * divBy s' N = divBy (s * s') (M * N) := by
  rw [divBy_eq hs, divBy_eq hs', divBy_eq (mul_ne_zero hs hs'), mul_mul_mul_comm, span_mul_span,
    Set.singleton_mul_singleton, mul_inv]

theorem divBy_pow (hs : s ≠ 0) (n : ℕ) : divBy s M ^ n = divBy (s ^ n) (M ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, ih, divBy_mul (pow_ne_zero n hs) hs]

theorem divBy_span (hs : s ≠ 0) : divBy s (span Qbar u) = span Qbar ((· / s) '' u) := by
  simp only [divBy_eq hs, span_mul_span, Set.singleton_mul, inv_mul_eq_div]

theorem mem_chart_of_mul_pow_mem (ht : IsLinearSystem K t) (hs : s ∈ t)
    (h : f * s ^ j ∈ sections K (t ^ j)) : f ∈ chart K t s := by
  simpa [ht.ne_zero hs] using (mem_sections_pow ht).1 h s hs

def poleForms (C : Coordinates F d) (K : IntermediateField Qbar F) (t e : Set F) (s : F) (j : ℕ) :
    Submodule Qbar F := divBy (s ^ j) (forms C K (e * t ^ j))

def chartForms (C : Coordinates F d) (K : IntermediateField Qbar F) (t e : Set F) (s : F) :
    Submodule Qbar F := ⨆ j, poleForms C K t e s j

theorem mem_poleForms : f ∈ poleForms C K t e s j ↔ f * s ^ j ∈ forms C K (e * t ^ j) := Iff.rfl

theorem poleForms_le (j : ℕ) : poleForms C K t e s j ≤ chartForms C K t e s := le_iSup _ j

theorem mul_mem_poleForms {a : ℕ} (hg : g * s ^ a ∈ sections K (t ^ a)) (hf : f ∈ poleForms C K t e s j) :
    g * f ∈ poleForms C K t e s (j + a) := by
  rw [mem_poleForms, show g * f * s ^ (j + a) = g * s ^ a * (f * s ^ j) by ring]
  exact sections_mul_forms_le a j (mul_mem_mul hg hf)

def linearEquations (t : Set F) (s : F) (z : Point F) : Set F := (fun s' => s' - z (s' / s) • s) '' t

def fibreEquations (t : Set F) (s : F) (z : Point F) : Submodule Qbar F :=
  divBy s (span Qbar (linearEquations t s z))

section
variable (ht : IsLinearSystem K t) (hs : s ∈ t)
include ht hs

theorem poleForms_mono : Monotone (poleForms C K t e s) := monotone_nat_of_le_succ fun j f hf => by
  simpa using mul_mem_poleForms (g := 1) (a := 1) (by simpa using subset_sections ht.subset hs) hf

theorem mem_chartForms : f ∈ chartForms C K t e s ↔ ∃ j, f * s ^ j ∈ forms C K (e * t ^ j) :=
  mem_iSup_of_directed _ (poleForms_mono ht hs).directed_le

theorem div_mem_chartForms (hf : f ∈ forms C K (e * t ^ j)) : f / s ^ j ∈ chartForms C K t e s :=
  poleForms_le j ((div_mem_divBy (pow_ne_zero j (ht.ne_zero hs))).2 hf)

theorem mul_mem_chartForms (hg : g ∈ chart K t s) (hf : f ∈ chartForms C K t e s) :
    g * f ∈ chartForms C K t e s := by
  obtain ⟨j, hj⟩ := (mem_chartForms ht hs).1 hf
  obtain ⟨a, ha⟩ := (eventually_mul_pow_mem_sections ht hs hg).exists
  exact poleForms_le _ (mul_mem_poleForms ha hj)

theorem linearEquations_subset : linearEquations t s z ⊆ sections K t := by
  rintro _ ⟨s', hs', rfl⟩
  exact sub_mem (subset_sections ht.subset hs') (smul_mem _ _ (subset_sections ht.subset hs))

theorem sub_mem_fibreEquations (hs' : s' ∈ t) :
    s' / s - algebraMap Qbar F (z (s' / s)) ∈ fibreEquations t s z := by
  rw [fibreEquations, mem_divBy, sub_mul, div_mul_cancel₀ _ (ht.ne_zero hs), ← Algebra.smul_def]
  exact subset_span ⟨s', hs', rfl⟩

theorem fibreEquations_mul_le :
    fibreEquations t s z * poleForms C K t e s j ≤ poleForms C K t e s (j + 1) :=
  mul_le.2 fun _ hg _ hf => mul_mem_poleForms (by simpa using span_le.2 (linearEquations_subset ht hs) hg) hf

end

namespace SkodaOn
variable (h : SkodaOn C K t) (he : IsFree K t e)
include h he

theorem poleForms_add (hs : s ∈ t) (hj : d + 2 ≤ j) (k : ℕ) :
    poleForms C K t e s (j + k) = span Qbar ((· / s) '' t) ^ k * poleForms C K t e s j := by
  have hs₀ := h.isLinearSystem.ne_zero hs
  rw [poleForms, poleForms, h.forms_add he hj, ← divBy_span hs₀, divBy_pow hs₀,
    divBy_mul (pow_ne_zero _ hs₀) (pow_ne_zero _ hs₀), span_pow, ← pow_add, add_comm]

theorem chartForms_le_of_mul_mem (hs : s ∈ t) (hj : d + 2 ≤ j) (hM : poleForms C K t e s j ≤ M)
    (hmul : ∀ s' ∈ t, ∀ f ∈ M, f ∈ chartForms C K t e s → s' / s * f ∈ M) : chartForms C K t e s ≤ M := by
  refine iSup_le fun k => (poleForms_mono h.isLinearSystem hs (k.le_add_left j)).trans ?_
  induction k with
  | zero => exact hM
  | succ k ih =>
    rw [← add_assoc, h.poleForms_add he hs (by omega) 1, pow_one, ← span_eq (poleForms ..), span_mul_span,
      span_le]
    rintro _ ⟨_, ⟨s', hs', rfl⟩, f, hf, rfl⟩
    exact hmul s' hs' f (ih hf) (poleForms_le _ hf)

theorem chartForms_le_sup (hs : s ∈ t) (z : Point F) (hj : d + 2 ≤ j) :
    chartForms C K t e s ≤ poleForms C K t e s j ⊔ fibreEquations t s z * chartForms C K t e s := by
  refine h.chartForms_le_of_mul_mem he hs hj le_sup_left fun s' hs' f hf hf' => ?_
  rw [← sub_mem_iff_left _ (smul_mem _ (z (s' / s)) hf), Algebra.smul_def, ← sub_mul]
  exact mem_sup_right (mul_mem_mul (sub_mem_fibreEquations h.isLinearSystem hs hs') hf')

theorem chartForms_le_sup_pow (hs : s ∈ t) (z : Point F) {m : ℕ} (hj : d + 2 + m ≤ j) :
    chartForms C K t e s ≤
      poleForms C K t e s j ⊔ fibreEquations t s z ^ (m + 1) * chartForms C K t e s := by
  induction m generalizing j with
  | zero => simpa using h.chartForms_le_sup he hs z hj
  | succ m ih =>
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine (h.chartForms_le_sup he hs z (j := j + 1) (by omega)).trans (sup_le le_sup_left ?_)
    refine (mul_le_mul' le_rfl (ih (j := j) (by omega))).trans ?_
    rw [Submodule.mul_sup, ← mul_assoc, ← pow_succ']
    exact sup_le_sup_right (fibreEquations_mul_le h.isLinearSystem hs) _

theorem exists_value_ne_zero {C' : Coordinates F d} (hC' : C'.IsEtaleAt K t z) (hs : z.InChart t s)
    {ε : F} (hε : z.InChart e ε) (hj : d + 2 ≤ j) :
    ∃ γ ∈ forms C K (e * t ^ j), z (γ / (ε * s ^ j * C.jacobian C'.x)) ≠ 0 := by
  have ht := h.isLinearSystem
  have hs₀ := ht.ne_zero hs.1
  have hε₀ := he.1.ne_zero hε.1
  have hJ := C.jacobian_ne_zero C'
  by_contra! hz
  have hle : chartForms C K t e s ≤ divBy (ε * C.jacobian C'.x)⁻¹ (vanishing z) := by
    refine h.chartForms_le_of_mul_mem he hs.1 hj (fun f hf => ?_) fun s' hs' f hf _ => ?_
    · have hej := he.mul ht (ht.isFree.pow ht j)
      have hεs := hε.mul (hs.pow j)
      rw [mem_divBy, show f * (ε * C.jacobian C'.x)⁻¹ = f * s ^ j / (ε * s ^ j * C.jacobian C'.x) by
        field_simp]
      exact ⟨Point.mem_ring_of_mem_stalk (hC'.div_mem_stalk ht h.x_mem (hej.1.subset hεs.1)
        (fun _ => hej.div_mem_stalk ht hεs) hf.1 hf.2), hz _ hf⟩
    · rw [mem_divBy, mul_assoc]
      exact mul_mem_vanishing (hs.2 s' hs') hf
  obtain ⟨b, hb, hzb, hbx⟩ := hs.exists_denominator ht (Set.finite_range C'.x)
    (Set.range_subset_iff.2 hC'.x_mem)
  have hb₀ := z.ne_zero_of_value_ne_zero hzb
  obtain ⟨n, hn, hnx⟩ := ((eventually_mul_pow_mem_sections ht hs.1 hb).and (eventually_all.2 fun i =>
    eventually_mul_pow_mem_sections ht hs.1 (hbx _ ⟨i, rfl⟩))).exists
  have hw := C.wronskian_mem_topForms hn hnx
  rw [show (fun i => b * C'.x i * s ^ n / (b * s ^ n)) = C'.x by ext; field_simp, ← pow_mul] at hw
  have hw' := mul_mem_forms (subset_sections he.1.subset hε.1) ⟨hw, K.mul_mem
    (pow_mem (mem_of_mem_sections hn) _) (C.jacobian_mem h.x_mem fun i => Point.mem_of_mem_stalk (hC'.x_mem i))⟩
  rw [mul_comm _ e] at hw'
  refine pow_ne_zero (d + 1) hzb (Eq.trans ?_ (mem_divBy.1 (hle (div_mem_chartForms ht hs.1 hw'))).2)
  rw [← z.value_pow, mul_pow, pow_mul]
  congr 1
  field_simp

end SkodaOn
end MainClauses.AnabelianReciprocity.Forms.Transfer.Division
