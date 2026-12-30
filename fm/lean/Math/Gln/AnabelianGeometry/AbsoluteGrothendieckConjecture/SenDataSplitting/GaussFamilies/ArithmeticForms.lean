import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.DenseArithmeticForms

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped IntermediateField

variable {p : ℕ} [Fact p.Prime]

def gh_H0 {g : ℕ} (G : GaussField₂ p g) (U : Subgroup (padicInertiaSubgroup p)) : Subfield G.CC :=
  (Subfield.closure (G.io '' GaussFieldAbelConverse.fixSet U ∪ Set.range G.θ)).topologicalClosure

theorem inertiaSubgroupField_le_FF {g : ℕ} (G : GaussField₂ p g) (U : Subgroup (padicInertiaSubgroup p)) : gh_H0 G U ≤ G.FF := by
  have h : Subfield.closure (G.io '' GaussFieldAbelConverse.fixSet U ∪ Set.range G.θ) ≤ G.FF := by
    rw [Subfield.closure_le]
    rintro c (⟨a, -, rfl⟩ | ⟨k, rfl⟩)
    · exact mem_FF_of_mem_constants₃ G _ ((G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩)
    · exact theta_mem_FF₂ G k
  intro x hx
  exact closure_minimal h (isClosed_FF₃ G) hx

theorem gh_θ_H0 {g : ℕ} (G : GaussField₂ p g) (U : Subgroup (padicInertiaSubgroup p)) (k : Fin g) : G.θ k ∈ gh_H0 G U :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))

theorem gh_H0_dense {g : ℕ} (G : GaussField₂ p g) (U : Subgroup (padicInertiaSubgroup p)) :
    closure {s : G.CC | isAlgebraicOverSubfield (gh_H0 G U) s} = Set.univ := by
  refine gh_dense (gh_H0 G U) G.FF G.norm_p G.dense ?_
  intro x hx
  change x ∈ (G.FF : Set G.CC) at hx
  rw [G.FF_eq] at hx
  refine closure_minimal ?_ (gh_Ab_closed _) hx
  rw [SetLike.coe_subset_coe, Subfield.closure_le]
  rintro c (hc | ⟨k, rfl⟩)
  · obtain ⟨a, rfl⟩ := (G.memIffMemRangeEmbedding c).1 hc
    exact isometry_apply_mem_closure_algebraicClosure _ G.norm_p G.io G.io_norm a
  · exact gh_le_Ab _ (gh_θ_H0 G U k)

theorem exists_dense_arithmetic_forms : ArithmeticFormsExistDense p := by
  classical
  intro g G U hU S ε hε
  set H0 := gh_H0 G U
  have hdn := gh_H0_dense G U
  have hex : ∀ s : G.CC, ∃ b ∈ {s : G.CC | isAlgebraicOverSubfield H0 s}, dist s b < ε := fun s =>
    Metric.mem_closure_iff.1 (hdn ▸ Set.mem_univ s) ε hε
  choose y hy hd using hex
  set T : Set G.CC := ((S.image y : Finset G.CC) : Set G.CC)
  have hTi : ∀ t ∈ T, IsIntegral H0 t := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    exact GaussFieldAbelConverse.ArithmeticForms₂.ho_isIntegral H0 _ (hy s)
  set E := IntermediateField.adjoin H0 T
  haveI : FiniteDimensional H0 E := IntermediateField.finiteDimensional_adjoin hTi
  haveI : Algebra.IsSeparable H0 E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα⟩ := Field.exists_primitive_element H0 E
  have hE : IntermediateField.adjoin H0 {(α : G.CC)} = E := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((p : ℝ)⁻¹) ^ N < 1 / (‖(α : G.CC)‖ + 1) :=
    exists_pow_lt_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  set x0 : G.CC := (p : G.CC) ^ N * (α : G.CC)
  have hx0n : ‖x0‖ ≤ 1 := by
    have ha0 : 0 ≤ ‖(α : G.CC)‖ := norm_nonneg _
    rw [norm_mul, norm_pow, G.norm_p]
    rw [lt_div_iff₀ (by positivity)] at hN
    nlinarith [pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p : (0 : ℝ) ≤ p)) N]
  have hx0E : x0 ∈ E := mul_mem (pow_mem (natCast_mem E p) N) α.2
  have hx0alg : isAlgebraicOverSubfield H0 x0 := by
    have hi : IsIntegral H0 (algebraMap E G.CC ⟨x0, hx0E⟩) := (IsIntegral.of_finite H0 _).algebraMap
    exact gh_alg_of H0 x0 hi.isAlgebraic
  have hx0algFF : isAlgebraicOverSubfield G.FF x0 := GaussFieldAbelConverse.ArithmeticForms₂.ho_Alg_mono (inertiaSubgroupField_le_FF G U) hx0alg
  let S0 := G.ext (genOver_FF_self_zero_X G)
  let S1 := GaussFieldAbelConverse.ArithmeticForms₂.settingWithGenerator S0 (zero_mem G.FF) x0 hx0algFF hx0n
  have hL : GaussFieldAbelConverse.GenOver G.FF (Subfield.closure ((G.FF : Set G.CC) ∪ {x0})) x0 (GaussFieldAbelConverse.ArithmeticForms₂.ho_F S0 x0) :=
    GaussFieldAbelConverse.KummerKrasner.genOver_FF0_FF S1
  let A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL) :=
    { io := G.io
      io_norm := G.io_norm
      memIffMemRangeEmbedding := G.memIffMemRangeEmbedding
      U := U
      U_open := hU
      H0 := H0
      H0_eq := rfl
      x_alg := hx0alg
      H := Subfield.closure ((H0 : Set G.CC) ∪ {x0})
      H_eq := rfl
      H_le := Subfield.closure_mono (Set.union_subset_union_left _ fun z hz => inertiaSubgroupField_le_FF G U hz) }
  refine ⟨_, x0, _, hL, A, rfl, rfl, fun s hs => ⟨y s, ?_, by rw [← dist_eq_norm]; exact hd s⟩⟩
  have hyE : y s ∈ E := IntermediateField.subset_adjoin H0 T (Finset.mem_image_of_mem y hs)
  rw [← hE] at hyE
  have hyE' : y s ∈ (IntermediateField.adjoin H0 {(α : G.CC)}).toSubfield := hyE
  rw [GaussFieldAbelConverse.KummerKrasner.adjoin_simple_toSubfield_eq_closure] at hyE'
  refine Subfield.closure_le.2 ?_ hyE'
  rintro z (hz | hz)
  · exact Subfield.subset_closure (Or.inl hz)
  · rw [Set.mem_singleton_iff.1 hz]
    have hpN : ((p : G.CC) ^ N)⁻¹ ∈ Subfield.closure ((H0 : Set G.CC) ∪ {x0}) :=
      inv_mem (pow_mem (natCast_mem _ p) N)
    have hx : x0 ∈ Subfield.closure ((H0 : Set G.CC) ∪ {x0}) := Subfield.subset_closure (Or.inr rfl)
    have hne : (p : G.CC) ^ N ≠ 0 := pow_ne_zero _ (by
      intro h0; have := G.norm_p; rw [h0, norm_zero] at this
      exact (inv_pos.2 (by positivity : (0 : ℝ) < p)).ne this)
    have : (α : G.CC) = ((p : G.CC) ^ N)⁻¹ * x0 := by
      simp only [x0]; field_simp
    rw [this]; exact mul_mem hpN hx

end AbsoluteGrothendieck.W71.GaussFamilies
