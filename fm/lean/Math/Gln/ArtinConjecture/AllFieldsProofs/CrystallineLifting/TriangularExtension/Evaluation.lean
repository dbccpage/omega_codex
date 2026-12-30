import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularRepresentationFilling
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open Topology Filter

section Cont
variable {A B T T' : Type} [CommRing A] [CommRing B] [TopologicalSpace T] [TopologicalSpace T']

theorem cont_iff {h : T → A} :
    IsCont A h ↔ ∀ (n : ℕ) (t : T), ∀ᶠ t' in 𝓝 t, h t' - h t ∈ Ring.jacobson A ^ n := by
  constructor
  · rintro ⟨N, -, -, c⟩ n t
    filter_upwards [c n t] with s hs
    have h1 : Ring.jacobson A ^ n • N ≤ Ring.jacobson A ^ n • (⊤ : Submodule A A) :=
      Submodule.smul_mono le_rfl le_top
    simpa using h1 hs
  · intro c
    refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n t => ?_⟩
    filter_upwards [c n t] with s hs
    simpa using hs

theorem cont_mul {a b : T → A} (ha : IsCont A a) (hb : IsCont A b) : IsCont A fun t => a t * b t := by
  rw [cont_iff] at *
  intro n t
  filter_upwards [ha n t, hb n t] with s x y
  have : a s * b s - a t * b t = a s * (b s - b t) + b t * (a s - a t) := by ring
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ y) (Ideal.mul_mem_left _ _ x)

theorem cont_neg {a : T → A} (ha : IsCont A a) : IsCont A fun t => - a t := by
  simpa using ha.map (-LinearMap.id : A →ₗ[A] A)

theorem isCont_const_mul₂ {a : T → A} (ha : IsCont A a) (x : A) : IsCont A fun t => x * a t :=
  cont_mul (.const x) ha

theorem cont_sum {X ι : Type} [AddCommGroup X] [Module A X] (s : Finset ι) {f : ι → T → X}
    (hf : ∀ i ∈ s, IsCont A (f i)) : IsCont A fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsCont.const (A := A) (T := T) (0 : X)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem cont_mat {m : ℕ} {h : T → Matrix (Fin m) (Fin m) A} (hh : ∀ i j, IsCont A fun t => h t i j) :
    IsCont A h := by
  have e : h = fun t => ∑ i : Fin m, ∑ j : Fin m,
      LinearMap.toSpanSingleton A (Matrix (Fin m) (Fin m) A) (Matrix.single i j 1) (h t i j) := by
    funext t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (h t)]
    simp [Matrix.smul_single]
  rw [e]
  exact cont_sum _ fun i _ => cont_sum _ fun j _ => (hh i j).map _

theorem cont_entry {m : ℕ} {h : T → Matrix (Fin m) (Fin m) A} (hh : IsCont A h) (i j : Fin m) :
    IsCont A fun t => h t i j :=
  hh.map ({ toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
    Matrix (Fin m) (Fin m) A →ₗ[A] A)

theorem cont_hom (f : A →+* B) (hf : Function.Surjective f) {h : T → A} (hh : IsCont A h) :
    IsCont B fun t => f (h t) := by
  rw [cont_iff] at *
  have hJ : (Ring.jacobson A).map f ≤ Ring.jacobson B := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
    intro y
    obtain ⟨z, rfl⟩ := hf y
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at hx
    simpa using (hx z).map f
  intro n t
  filter_upwards [hh n t] with s hs
  rw [← map_sub]
  refine Ideal.pow_right_mono hJ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem f hs

theorem cont_char_inv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (f : G →* Aˣ)
    (hf : IsCont A fun g => (f g : A)) : IsCont A fun g => (((f g)⁻¹ : Aˣ) : A) := by
  simpa using hf.comp (f := fun g : G => g⁻¹) continuous_inv

end Cont

section Value
variable {p : ℕ} [Fact p.Prime] {E : PField p}

theorem norm_ints_le_one (a : IntegerSubring₂ E) : ‖(a : PadicAlgCl p)‖ ≤ 1 := a.2.2

theorem exists_powerSeries_value [FiniteDimensional ℚ_[p] E] (t : IntegerSubring₂ E) (ht : ‖(t : PadicAlgCl p)‖ < 1) (f : IntegralPowerSeries₄ E) :
    ∃ v, AtX t f v := by
  let term : ℕ → ℕ → IntegerSubring₂ E := fun m i => PowerSeries.coeff (m + i) f * t ^ i
  let ps : ℕ → ℕ → IntegerSubring₂ E := fun m N => ∑ i ∈ Finset.range N, term m i
  have hterm : ∀ m i, ‖(term m i : PadicAlgCl p)‖ ≤ ‖(t : PadicAlgCl p)‖ ^ i := by
    intro m i
    simp only [term, Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) i) (norm_ints_le_one _)
  have hE : IsComplete (E.toSubalgebra.toSubmodule : Set (PadicAlgCl p)) := by
    have : FiniteDimensional ℚ_[p] E.toSubalgebra.toSubmodule := ‹FiniteDimensional ℚ_[p] E›
    exact Submodule.complete_of_finiteDimensional _
  have hlim : ∀ m, ∃ v : IntegerSubring₂ E, Tendsto (fun N => (ps m N : PadicAlgCl p)) atTop (𝓝 (v : PadicAlgCl p)) := by
    intro m
    have hc : CauchySeq (fun N => (ps m N : PadicAlgCl p)) := by
      refine cauchySeq_of_le_geometric ‖(t : PadicAlgCl p)‖ 1 ht fun N => ?_
      simp only [ps, Finset.sum_range_succ, Subring.coe_add, dist_self_add_right, one_mul]
      exact hterm m N
    obtain ⟨v, hv, hl⟩ := cauchySeq_tendsto_of_isComplete hE (fun N => (ps m N).2.1) hc
    exact ⟨⟨v, hv, le_of_tendsto' hl.norm fun N => norm_ints_le_one (ps m N)⟩, hl⟩
  choose v hv using hlim
  have hrec : ∀ m, v m = PowerSeries.coeff m f + t * v (m + 1) := by
    intro m
    apply Subtype.ext
    refine tendsto_nhds_unique ((hv m).comp (tendsto_add_atTop_nat 1)) ?_
    have e : ∀ N, ps m (N + 1) = PowerSeries.coeff m f + t * ps (m + 1) N := by
      intro N
      simp only [ps, term, Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ, show m + 1 + i = m + (i + 1) by omega]
      ring
    simp only [Function.comp_def, e, Subring.coe_add, Subring.coe_mul]
    exact ((hv (m + 1)).const_mul _).const_add _
  refine ⟨v 0, Ideal.mem_span_singleton.mpr ⟨PowerSeries.mk fun m => v (m + 1), ?_⟩⟩
  ext m : 1
  simp only [cX, xX, sub_mul]
  cases m with
  | zero =>
    simp only [map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, if_true,
      PowerSeries.coeff_mk]
    linear_combination -(hrec 0)
  | succ m =>
    simp only [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
      PowerSeries.coeff_mk, Nat.succ_ne_zero, if_false]
    linear_combination -(hrec (m + 1))

theorem powerSeries_value_unique {t : IntegerSubring₂ E} (ht : ‖(t : PadicAlgCl p)‖ < 1) {f : IntegralPowerSeries₄ E} {v w : IntegerSubring₂ E}
    (hv : AtX t f v) (hw : AtX t f w) : v = w := by
  have h : cX (w - v) ∈ Ideal.span {xX - cX t} := by
    have := sub_mem hv hw
    simpa [cX, map_sub] using this
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h
  have hc : ∀ m, PowerSeries.coeff m (cX (w - v)) = PowerSeries.coeff m ((xX - cX t) * q) := fun m => by rw [hq]
  have h0 := hc 0
  simp only [cX, xX, sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C, if_true] at h0
  have hs : ∀ m, PowerSeries.coeff m q = t * PowerSeries.coeff (m + 1) q := by
    intro m
    have := hc (m + 1)
    simp only [cX, xX, sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, sub_self] at this
    linear_combination -this
  have hb : ∀ m, PowerSeries.coeff 0 q = t ^ m * PowerSeries.coeff m q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ih, hs m, pow_succ, mul_assoc]
  have hz : PowerSeries.coeff 0 q = 0 := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← norm_le_zero_iff]
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht) fun m => ?_
    rw [hb m, Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) m) (norm_ints_le_one _)
  rw [hz, mul_zero] at h0
  linear_combination -h0

theorem exists_value [FiniteDimensional ℚ_[p] E] (t : IntegerSubring₂ E) (ht : ‖(t : PadicAlgCl p)‖ < 1) :
    ∃ ev : IntegralPowerSeries₄ E →+* IntegerSubring₂ E, (∀ f, AtX t f (ev f)) ∧ (∀ f v, AtX t f v → ev f = v) ∧ (∀ a, ev (cX a) = a) := by
  choose e he using exists_powerSeries_value t ht
  have hu : ∀ f v, AtX t f v → e f = v := fun f v h => powerSeries_value_unique ht (he f) h
  have hC : ∀ a, e (cX a) = a := fun a => hu _ _ (by simp [AtX])
  refine ⟨
    { toFun := e
      map_one' := hu 1 1 (by simp [AtX, cX])
      map_zero' := hu 0 0 (by simp [AtX, cX])
      map_add' := fun f g => hu _ _ ?_
      map_mul' := fun f g => hu _ _ ?_ }, he, hu, hC⟩
  · have : f * g - cX (e f * e g) = f * (g - cX (e g)) + cX (e g) * (f - cX (e f)) := by
      simp only [cX, map_mul]; ring
    rw [AtX, this]
    exact add_mem (Ideal.mul_mem_left _ _ (he g)) (Ideal.mul_mem_left _ _ (he f))
  · have : f + g - cX (e f + e g) = (f - cX (e f)) + (g - cX (e g)) := by
      simp only [cX, map_add]; ring
    rw [AtX, this]
    exact add_mem (he f) (he g)

theorem dvd_pow_of_norm_lt {ϖ c : IntegerSubring₂ E} (hϖ : ‖(ϖ : PadicAlgCl p)‖ < 1) (hc : c ≠ 0) :
    ∃ n, c ∣ ϖ ^ n := by
  have hc' : (c : PadicAlgCl p) ≠ 0 := fun h => hc (Subtype.ext h)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hc') hϖ
  refine ⟨n, ⟨⟨(ϖ : PadicAlgCl p) ^ n / c, E.div_mem (pow_mem ϖ.2.1 n) c.2.1, ?_⟩, ?_⟩⟩
  · rw [norm_div, norm_pow, div_le_one (norm_pos_iff.mpr hc')]
    exact hn.le
  · apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
    field_simp

end Value
end ArtinAllFieldsProofs.TriangularRepresentationFilling
