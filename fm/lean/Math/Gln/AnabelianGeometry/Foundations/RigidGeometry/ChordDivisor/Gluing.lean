import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem filtration_zero_eq_bot {K : Type} [NormedCommRing K] (C : Ce K) : C.G 0 = ⊥ := by
  unfold Ce.G
  rw [AddSubgroup.closure_eq_bot_iff]
  rintro g ⟨u, ⟨-, hu⟩, rfl⟩
  have h1 : u = 1 := sub_eq_zero.1 (norm_le_zero_iff.1 hu)
  subst h1
  unfold Ce.cl
  rw [dif_pos isUnit_one]
  have : (isUnit_one : IsUnit (1 : K)).unit = 1 := Units.ext rfl
  rw [this]; rfl

theorem map_mk_sum_eq_sum_attach {Q H ι : Type} [AddCommGroup Q] [AddCommGroup H] {G : AddSubgroup Q} (m : G →+ H) (t : Finset ι)
    (g : ι → Q) (hg : ∀ q ∈ t, g q ∈ G) (h : ∑ q ∈ t, g q ∈ G) :
    m ⟨∑ q ∈ t, g q, h⟩ = ∑ q ∈ t.attach, m ⟨g q.1, hg q.1 q.2⟩ := by
  have e : (⟨∑ q ∈ t, g q, h⟩ : G) = ∑ q ∈ t.attach, (⟨g q.1, hg q.1 q.2⟩ : G) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (Finset.sum_attach t g).symm
  rw [e, map_sum]

theorem norm_coeff_X_sub_C_le_one {S : Type} [NormedField S] [IsUltrametricDist S] {c : S} (hc : ‖c‖ ≤ 1) :
    ∀ n, ‖(Polynomial.X - Polynomial.C c).coeff n‖ ≤ 1 := by
  intro n
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases h1 : 1 = n
  · subst h1; simp
  · by_cases h0 : n = 0
    · subst h0; simp [hc]
    · simp [h1, h0]

theorem exists_base_point_avoiding {S : Type} [NormedField S] [IsUltrametricDist S] [IsAlgClosed S] {la : S} (h2 : ‖(2 : S)‖ = 1)
    (hla : ‖la‖ = 1) (J : Finset S) (hJ : ∀ c ∈ J, ‖c‖ ≤ 1) :
    ∃ (p₀ : Pt la) (x₀ y₀ : S), HasAffineCoordinates₂ p₀ x₀ y₀ ∧ ‖x₀‖ ≤ 1 ∧ ‖y₀‖ = 1 ∧ ∀ c ∈ J, ‖x₀ - c‖ = 1 := by
  set cub : Polynomial S := (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C la)
  have hcub : ∀ n, ‖cub.coeff n‖ ≤ 1 :=
    norm_coeff_mul_le_one₅ _ _ (norm_coeff_mul_le_one₅ _ _ (norm_coeff_X_sub_C_le_one (by simp)) (norm_coeff_X_sub_C_le_one (by simp))) (norm_coeff_X_sub_C_le_one hla.le)
  have hcubm : cub.Monic := ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)
  obtain ⟨a0, ha0, hev⟩ := exists_forall_norm_eval_eq_one (insert (Polynomial.X - Polynomial.C 0) (insert cub (J.image fun c => Polynomial.X - Polynomial.C c))) id
    (by
      intro P hP
      simp only [Finset.mem_insert, Finset.mem_image] at hP
      rcases hP with rfl | rfl | ⟨c, -, rfl⟩
      · simp
      · simp [hcubm.leadingCoeff]
      · simp [(Polynomial.monic_X_sub_C c).leadingCoeff])
    (by
      intro P hP
      simp only [Finset.mem_insert, Finset.mem_image] at hP
      rcases hP with rfl | rfl | ⟨c, hc, rfl⟩
      · exact norm_coeff_X_sub_C_le_one (by simp)
      · exact hcub
      · exact norm_coeff_X_sub_C_le_one (hJ c hc))
    ⟨Polynomial.X - Polynomial.C 0, Finset.mem_insert_self _ _, by simp⟩
  have hc1 : ‖a0 * (a0 - 1) * (a0 - la)‖ = 1 := by
    have := hev cub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    simpa [cub] using this
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (a0 * (a0 - 1) * (a0 - la)) two_pos
  have hy1 : ‖y0‖ = 1 := by
    have h := congrArg norm hy0
    rw [norm_pow, hc1] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have h2y : (2 : S) * y0 ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [norm_mul, h2, hy1, norm_zero] at this; norm_num at this
  obtain ⟨p0, hp0⟩ := exists_point_of_two_mul_ne_zero hy0 h2y
  refine ⟨p0, a0, y0, hp0, ha0, hy1, fun c hc => ?_⟩
  have := hev (Polynomial.X - Polynomial.C c) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc)))
  simpa using this

theorem point_eq_of_coords_eq {S : Type} [Field S] {la : S} {p p' : Pt la} {x y : S} (h : HasAffineCoordinates₂ p x y) (h' : HasAffineCoordinates₂ p' x y) : p = p' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  rfl

theorem x_ne_of_near_of_ne {S : Type} [NormedField S] [IsUltrametricDist S] (h2 : ‖(2 : S)‖ = 1) {la : S} {p₀ p₁ : Pt la}
    {x₀ y₀ x₁ y₁ : S} (h0 : HasAffineCoordinates₂ p₀ x₀ y₀) (h1 : HasAffineCoordinates₂ p₁ x₁ y₁) (hy0 : ‖y₀‖ = 1) (hys : ‖y₁ - y₀‖ < 1) (hne : p₁ ≠ p₀) :
    x₁ ≠ x₀ := by
  intro hxe
  subst hxe
  have e0 := legendre_equation_of_coords h0
  have e1 := legendre_equation_of_coords h1
  have hs : ‖y₁ + y₀‖ = 1 := by
    have e : y₁ + y₀ = 2 * y₀ + (y₁ - y₀) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_mul, h2, hy0, one_mul]; exact hys.ne')]
    rw [norm_mul, h2, hy0, one_mul]; exact max_eq_left hys.le
  have hm : (y₁ - y₀) * (y₁ + y₀) = 0 := by linear_combination e1 - e0
  have hy : y₁ = y₀ := by
    rcases mul_eq_zero.1 hm with h | h
    · exact sub_eq_zero.1 h
    · rw [h, norm_zero] at hs; norm_num at hs
  subst hy
  exact hne (point_eq_of_coords_eq h1 h0)

theorem chord_pullback_comparison_of_both_sides (hMx : TiltSeriesChordHypotheses₂) (hKf : ChordClassEqSumOfZeros) (hLc : ChordZerosGivePullback) : ChordMapIsPullback := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hph z n hG
  obtain ⟨hAlg, h2, hla1, hla2, hxA, hyA, hxn, hyn, heq, ht2, ht3, hlead⟩ :=
    hMx l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
  have H : ChordMapHypotheses U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e 0 :=
    ⟨hAlg, le_rfl, zero_lt_one, h2, hla1, hla2, hxA, hyA, hxn, hyn, heq, ht2, ht3, hlead⟩
  have hum : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hG0 := filtration_zero_eq_bot U.C.toCe
  have hp : Y.β z n ∈ NearOriginSubgroup (algebraMap κ B a) 1 := ((Y.be.2.1 (Y.β z)).1 ⟨z, rfl⟩).2 n
  by_cases hp0 : Y.β z n = 0
  · have hφ0 : φ 0 = 0 := by
      have h0 := (hph.1 0 (zero_mem _)).2.2 0 (zero_mem _)
      rw [hG0, AddSubgroup.mem_bot, add_zero, sub_self, zero_sub, neg_eq_zero] at h0
      exact h0
    have he : (⟨φ (Y.β z n), hG⟩ : U.C.toCe.G 1) = 0 := Subtype.ext (by change φ (Y.β z n) = (0 : U.C.toCe.Q); rw [hp0, hφ0])
    rw [he, map_zero, hp0, map_zero, Pi.single_zero]
  · obtain ⟨p₀, x₀, y₀, hC0, hx0, hy0, hJ⟩ := exists_base_point_avoiding h2 hla1
      (Finset.univ.image fun j => U.C.co (TiltSeries U.C S.C x') j 0) (by
        intro c hc
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
        exact (U.C.nr _ 1 zero_le_one).1 hxn j 0)
    have hbp : IsChordBasePoint U.C (TiltSeries U.C S.C x') e x₀ y₀ :=
      ⟨hx0, fun j _ => hJ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hy0⟩
    obtain ⟨x₁, y₁, hC1, hxs, hys⟩ := smallTranslationBound_holds B (algebraMap κ B a) hum h2 hla1 hla2 p₀ x₀ y₀ hC0 hx0 hy0 _ hp
    have hne : p₀ + Y.β z n ≠ p₀ := fun h => hp0 (by simpa using congrArg (· - p₀) h)
    have hx10 := x_ne_of_near_of_ne h2 hC0 hC1 hy0 hys hne
    obtain ⟨s, hRt, hcl⟩ := hKf r (IntegerSubring₃ k) B U.K S.D U.C (algebraMap κ B a) _ _ e H x₀ y₀ x₁ y₁ hbp hxs hys hx10
    have hch := hph.2 p₀ (p₀ + Y.β z n) x₀ y₀ x₁ y₁ hC0 hC1 hx0 hbp.2.1 hy0 hxs hys
    rw [hG0, AddSubgroup.mem_bot, add_sub_cancel_left] at hch
    have hφ : φ (Y.β z n) = -(s.sum fun q m => (m : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2)) := by
      rw [← hcl]; exact eq_neg_of_add_eq_zero_left hch
    have hLc' := hLc l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
      p₀ (p₀ + Y.β z n) x₀ y₀ x₁ y₁ hC0 hC1 hbp hxs hys hne s hRt
    have hpt : ∀ q ∈ s.support, U.C.toCe.cl (U.C.pt q.1 q.2) ∈ U.C.toCe.G 1 := fun q hq =>
      class_mem_filtration_of_norm_sub_one_le U.C (lt_of_le_of_lt (norm_pt_sub_one_le U.C.toLr q.1 q.2) (hRt.1 q hq).1)
        ((norm_pt_sub_one_le U.C.toLr q.1 q.2).trans (hRt.1 q hq).1.le)
    have hmem : ∀ q ∈ s.support, (s q : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2) ∈ U.C.toCe.G 1 := fun q hq =>
      zsmul_mem (hpt q hq) _
    have hS : (s.sum fun q m => (m : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2)) ∈ U.C.toCe.G 1 := by
      have := neg_mem hG; rwa [hφ, neg_neg] at this
    have he : (⟨φ (Y.β z n), hG⟩ : U.C.toCe.G 1) = -⟨_, hS⟩ := Subtype.ext hφ
    rw [he, map_neg]
    have hsum := map_mk_sum_eq_sum_attach U.m s.support (fun q => (s q : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2)) hmem hS
    rw [show (⟨_, hS⟩ : U.C.toCe.G 1) = ⟨∑ q ∈ s.support, (s q : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2), hS⟩ from rfl, hsum]
    have hterm : ∀ q : s.support, U.m ⟨(s q.1 : ℤ) • U.C.toCe.cl (U.C.pt q.1.1 q.1.2), hmem q.1 q.2⟩ =
        (s q.1 : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1.1).1 (df (U.Q q.1.1 q.1.2) (U.Q q.1.1 0)) := by
      intro q
      have e1 : (⟨(s q.1 : ℤ) • U.C.toCe.cl (U.C.pt q.1.1 q.1.2), hmem q.1 q.2⟩ : U.C.toCe.G 1) =
          (s q.1 : ℤ) • ⟨U.C.toCe.cl (U.C.pt q.1.1 q.1.2), hpt q.1 q.2⟩ := Subtype.ext rfl
      rw [e1, map_zsmul, ((U.pt q.1.1 q.1.2 (hRt.1 q.1 q.2).1).1 (hpt q.1 q.2))]
    rw [Finset.sum_congr rfl (fun q _ => hterm q)]
    rw [Finset.sum_attach s.support (fun q => (s q : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1).1 (df (U.Q q.1 q.2) (U.Q q.1 0)))]
    have hL : (∑ q ∈ s.support, (s q : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1).1 (df (U.Q q.1 q.2) (U.Q q.1 0))) =
        Pi.single (M := fun i' => Pic B (U.L i')) i (pl _ (U.up i u) (p₀ - (p₀ + Y.β z n))) := hLc'
    rw [hL, sub_add_cancel_left, map_neg, Pi.single_neg, neg_neg]

end PadicSections.G.LocalCurveModels
