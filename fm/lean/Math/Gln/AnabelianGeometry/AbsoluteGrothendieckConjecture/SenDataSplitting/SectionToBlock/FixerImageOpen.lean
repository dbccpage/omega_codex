import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.RestrictionOpen

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial AbsoluteGrothendieck.W71.GaussFamilies
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_integral_primitive_element_of_finset {g : ℕ} (G : GaussField₂ p g) (K : Subfield G.CC) (T : Finset G.CC) (hT : finsetAlgebraicOver K T) :
    ∃ x : G.CC, isAlgebraicOverSubfield K x ∧ ‖x‖ ≤ 1 ∧ ∀ t ∈ T, t ∈ Subfield.closure ((K : Set G.CC) ∪ {x}) := by
  have hTi : ∀ t ∈ (T : Set G.CC), IsIntegral K t := fun t ht => GaussFieldAbelConverse.ArithmeticForms₂.ho_isIntegral K _ (hT t ht)
  set E := IntermediateField.adjoin K (T : Set G.CC)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin hTi
  have : Algebra.IsSeparable K E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  have hE : IntermediateField.adjoin K {(α : G.CC)} = E := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((p : ℝ)⁻¹) ^ N < 1 / (‖(α : G.CC)‖ + 1) :=
    exists_pow_lt_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hxE : (p : G.CC) ^ N * (α : G.CC) ∈ E := mul_mem (pow_mem (natCast_mem E p) N) α.2
  refine ⟨(p : G.CC) ^ N * (α : G.CC), ?_, ?_, fun t ht => ?_⟩
  · have hi : IsIntegral K (algebraMap E G.CC ⟨_, hxE⟩) := (IsIntegral.of_finite K _).algebraMap
    exact gh_alg_of K _ hi.isAlgebraic
  · have ha0 : 0 ≤ ‖(α : G.CC)‖ := norm_nonneg _
    rw [norm_mul, norm_pow, G.norm_p]
    rw [lt_div_iff₀ (by positivity)] at hN
    nlinarith [pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p : (0 : ℝ) ≤ p)) N]
  · have h1 : t ∈ E := IntermediateField.subset_adjoin K _ ht
    rw [← hE] at h1
    have h2 : t ∈ (IntermediateField.adjoin K {(α : G.CC)}).toSubfield := h1
    rw [adjoin_singleton_toSubfield_eq_closure] at h2
    refine Subfield.closure_le.2 ?_ h2
    rintro z (hz | hz)
    · exact Subfield.subset_closure (Or.inl hz)
    · have hne : (p : G.CC) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      have hm : ((p : G.CC) ^ N)⁻¹ * ((p : G.CC) ^ N * (α : G.CC)) ∈
          Subfield.closure ((K : Set G.CC) ∪ {(p : G.CC) ^ N * (α : G.CC)}) :=
        mul_mem (inv_mem (pow_mem (natCast_mem _ p) N)) (Subfield.subset_closure (Or.inr rfl))
      rw [inv_mul_cancel_left₀ hne] at hm
      rw [Set.mem_singleton_iff.1 hz]
      exact hm

theorem exists_open_nhds_subset_image_fixer {g : ℕ} (G : GaussField₂ p g) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (hres : GaussFieldAbelConverse.IsRes A res)
    (T : Finset G.CC) (hT : finsetAlgebraicOver A.H T) :
    ∃ O : Set (padicInertiaSubgroup p), IsOpen O ∧ (1 : padicInertiaSubgroup p) ∈ O ∧
      ∀ v ∈ O, ∃ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) = v ∧ ∀ t ∈ T, σ.1 t = t := by
  classical
  have hx0 : isAlgebraicOverSubfield A.H0 x0 := A.x_alg
  have hH : A.H = Subfield.closure ((A.H0 : Set G.CC) ∪ {x0}) := A.H_eq
  have h0F : A.H0 ≤ G.FF := by
    intro a ha
    change a ∈ (A.H0 : Set G.CC) at ha
    rw [A.H0_eq] at ha
    refine closure_minimal ?_ (isClosed_FF₃ G) ha
    rw [SetLike.coe_subset_coe, Subfield.closure_le]
    rintro c (⟨a, -, rfl⟩ | ⟨k, rfl⟩)
    · exact mem_FF_of_mem_constants₃ G _ ((A.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩)
    · exact theta_mem_FF₂ G k
  obtain ⟨x, hxa, hxn, hxT⟩ := exists_integral_primitive_element_of_finset G A.H0 (insert x0 T) fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hx0
    · exact alg_down2 (GaussFieldAbelConverse.ArithmeticForms₂.ho_isIntegral _ _ hx0) hH (hT s hs)
  have hL' : GaussFieldAbelConverse.GenOver G.FF (Subfield.closure ((G.FF : Set G.CC) ∪ {x})) x
      (GaussFieldAbelConverse.ArithmeticForms₂.ho_F (G.ext (genOver_FF_self_zero_X G)) x) :=
    GaussFieldAbelConverse.KummerKrasner.genOver_FF0_FF (GaussFieldAbelConverse.ArithmeticForms₂.settingWithGenerator (G.ext (genOver_FF_self_zero_X G)) (zero_mem G.FF) x (GaussFieldAbelConverse.ArithmeticForms₂.ho_Alg_mono h0F hxa) hxn)
  let A' : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL') :=
    { io := A.io, io_norm := A.io_norm, memIffMemRangeEmbedding := A.memIffMemRangeEmbedding, U := A.U, U_open := A.U_open
      H0 := A.H0, H0_eq := A.H0_eq, x_alg := hxa
      H := Subfield.closure ((A.H0 : Set G.CC) ∪ {x}), H_eq := rfl
      H_le := Subfield.closure_mono (Set.union_subset_union_left _ fun z hz => h0F hz) }
  have hHH : A.H ≤ A'.H := by
    rw [hH, Subfield.closure_le]
    rintro z (hz | hz)
    · exact Subfield.subset_closure (Or.inl hz)
    · rw [Set.mem_singleton_iff.1 hz]; exact hxT x0 (Finset.mem_insert_self _ _)
  obtain ⟨⟨res', hres'⟩, -, -, -, hall⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p G.CC (G.ext hL') A'
  refine ⟨_, (hall res' hres').2.2.1, ⟨1, by simp⟩, ?_⟩
  rintro _ ⟨σ, rfl⟩
  refine ⟨⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hHH ha)⟩, inertia_eq_of_smul_eq _ _ fun z => A.io.injective ?_,
    fun t ht => σ.2.2 t (hxT t (Finset.mem_insert_of_mem ht))⟩
  exact (hres _ z).symm.trans (hres' σ z)

end
end AbsoluteGrothendieck.W71.Pn
