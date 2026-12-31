import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.ScalarReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.ComponentBound

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem shiftedDerivation_add (n : ℕ) (y : Cp) (a b : S.Ainf) :
    shiftedDerivation Y n y (a + b) = shiftedDerivation Y n y a + shiftedDerivation Y n y b := by
  simp only [shiftedDerivation, map_add, mul_add]; abel

theorem shiftedDerivation_zero (n : ℕ) (y : Cp) : shiftedDerivation Y n y 0 = 0 := by simp [shiftedDerivation]

def shiftedDerivationHom (Y : leafFunctionData S L) (n : ℕ) (y : Cp) : S.Ainf →+ S.Ainf :=
  ⟨⟨shiftedDerivation Y n y, shiftedDerivation_zero n y⟩, shiftedDerivation_add n y⟩

theorem polyShiftedDerivation_sum (n : ℕ) (P : Polynomial Cp) (y : Cp) {ι : Type*} (s : Finset ι) (u : ι → S.Ainf) :
    polyShiftedDerivation Y n P y (∑ i ∈ s, u i) = ∑ i ∈ s, polyShiftedDerivation Y n P y (u i) := by
  have h : ∀ j, (shiftedDerivation Y n y)^[j] (∑ i ∈ s, u i) = ∑ i ∈ s, (shiftedDerivation Y n y)^[j] (u i) :=
    fun j => addMonoidHom_iterate_finset_sum (shiftedDerivationHom Y n y) s u j
  unfold polyShiftedDerivation Polynomial.sum
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mono_sub_series (a : padicRationalSpace p S.h) (f g : S.PS) : S.mono a (f - g) = S.mono a f - S.mono a g := by
  rw [eq_sub_iff_add_eq, ← mono_add₂, sub_add_cancel]

theorem mono_neg_series (a : padicRationalSpace p S.h) (g : S.PS) : S.mono a (-g) = -S.mono a g := by
  have h := mono_sub_series (S := S) a 0 g
  rwa [zero_sub, mono_zero₂, zero_sub] at h

theorem be_map_sub (a b : padicRationalSpace p S.h) : S.be (a - b) = S.be a - S.be b := by
  simp [W4Base.be, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem leafClassLattice_sub_mem {l l' : Cp} (hl : l ∈ leafClassLattice S) (hl' : l' ∈ leafClassLattice S) : l - l' ∈ leafClassLattice S := by
  obtain ⟨b, hb, rfl⟩ := hl
  obtain ⟨b', hb', rfl⟩ := hl'
  exact ⟨b - b', sub_mem hb hb', be_map_sub b b'⟩

theorem pow_mul_be_mem_leafClassLattice (n : ℕ) {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) : (p : Cp) ^ n * S.be a ∈ leafClassLattice S := by
  refine ⟨(p ^ n : ℕ) • a, ?_, ?_⟩
  · intro i
    have hai : ‖a i‖ ≤ (p : ℝ) ^ n := ha i
    show ‖((p ^ n : ℕ) • a) i‖ ≤ (p : ℝ) ^ 0
    rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, pow_zero,
      inv_pow]
    have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
    rw [inv_mul_le_iff₀ hp, mul_one]
    exact hai
  · show S.be ((p ^ n : ℕ) • a) = (p : Cp) ^ n * S.be a
    unfold W4Base.be
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul, nsmul_eq_mul]
    push_cast
    ring

theorem mem_lat_of_le {m n : ℕ} (h : m ≤ n) {a : padicRationalSpace p S.h} (ha : a ∈ S.lat m) : a ∈ S.lat n := by
  intro i
  have hai : ‖a i‖ ≤ (p : ℝ) ^ m := ha i
  exact hai.trans (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) h)

theorem scalar_thm : discIndicatorUniformLimit Y := by
  classical
  intro hW XX hdist
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_norm_sub_sub_leafClassLattice XX hdist
  obtain ⟨n2, hn2⟩ := mu_small (S := S) hδ
  obtain ⟨n3, hT3⟩ := hW.T_sub
  refine ⟨max (max n2 n3) L.n0, le_max_right _ _, fun n hn x hx ε hε => ?_⟩
  have hn2' : n2 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn3' : n3 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun t ht => mem_lat_of_le hn3' (hT3 ht)
  have hr0 := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S 0
  have hp0 : (0 : ℝ) < ‖(p : Cp)‖ := by
    rw [S.norm_p]; exact inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hμ : 0 < ‖(p : Cp)‖ ^ n / S.rad 0 := div_pos (pow_pos hp0 n) hr0
  have hμδ : ‖(p : Cp)‖ ^ n / S.rad 0 < δ := hn2 n hn2'
  have hK : IsCompact (leafClassLattice S) := by
    have hK0 : IsCompact (S.lat 0 : Set (padicRationalSpace p S.h)) := by
      rw [coe_lat_eq_closedBall S 0]; exact isCompact_closedBall _ _
    exact hK0.image (AbsoluteGrothendieck.PadicPeriodAnalysis.R.continuous_be S)
  obtain ⟨tc, -, htc⟩ := hK.elim_nhds_subcover (fun l => Metric.ball l (‖(p : Cp)‖ ^ n / S.rad 0))
    fun l _ => Metric.ball_mem_nhds l hμ
  set μ : ℝ := ‖(p : Cp)‖ ^ n / S.rad 0 with hμdef
  set Γ : Finset Cp := (XX ×ˢ tc).image (fun q => q.1 + q.2) with hΓ
  let st : Setoid Γ :=
    { r := fun u v => ‖(u : Cp) - v‖ ≤ μ
      iseqv :=
        { refl := fun u => by simp [hμ.le]
          symm := fun {u v} h => by rwa [norm_sub_rev]
          trans := fun {u v w} h1 h2 => by
            refine le_trans ?_ (max_le h1 h2)
            rw [← sub_add_sub_cancel (u : Cp) (v : Cp) (w : Cp)]
            exact IsUltrametricDist.norm_add_le_max _ _ } }
  let γ : Quotient st → Cp := fun i => ((Quotient.out i : Γ) : Cp)
  have hdisj : ∀ i j : Quotient st, i ≠ j → μ < ‖γ i - γ j‖ := by
    intro i j hij
    by_contra h
    push Not at h
    apply hij
    rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound h
  let P : Quotient st → Polynomial Cp :=
    fun j => if ∃ l ∈ leafClassLattice S, ‖γ j - x - l‖ ≤ μ then 1 else 0
  have hQPositive : (0 : ℝ) < ‖((Nat.card (latticeModSmallSubgroup S n) : ℕ) : Cp)‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (card_Q_pos S n).ne')
  obtain ⟨Q, hQ⟩ := ((AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.rungeDiscUnion_thm.{0, 0, 0} Cp) (Quotient st) γ μ hμ hdisj).2.1 P _
    (mul_pos hε hQPositive)
  refine ⟨Q, fun x' hx' c hc => ?_⟩
  obtain ⟨s, f, hs, hd, rfl⟩ := exists_eq_sum_mono_distinct_mod_T n hc
  have hcomp : ∀ a ∈ s, AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm (x' + (p : Cp) ^ n * S.be a) μ
      ((if x' = x then 1 else 0) - Q) ≤ ε * ‖((Nat.card (latticeModSmallSubgroup S n) : ℕ) : Cp)‖ := by
    intro a ha
    have hl := pow_mul_be_mem_leafClassLattice n (hs a ha).1
    obtain ⟨l, hlt, hlb⟩ : ∃ l ∈ tc, (p : Cp) ^ n * S.be a ∈ Metric.ball l μ := by
      simpa using htc hl
    have hu : x' + l ∈ Γ := Finset.mem_image.2 ⟨(x', l), Finset.mem_product.2 ⟨hx', hlt⟩, rfl⟩
    have hj : ‖γ (Quotient.mk st ⟨x' + l, hu⟩) - (x' + l)‖ ≤ μ := Quotient.mk_out (s := st) ⟨x' + l, hu⟩
    set j : Quotient st := Quotient.mk st ⟨x' + l, hu⟩ with hjdef
    have hca : ‖(x' + (p : Cp) ^ n * S.be a) - γ j‖ ≤ μ := by
      have h1 : ‖(p : Cp) ^ n * S.be a - l‖ < μ := by rwa [Metric.mem_ball, dist_eq_norm] at hlb
      have h3 : (x' + (p : Cp) ^ n * S.be a) - γ j = ((p : Cp) ^ n * S.be a - l) + -(γ j - (x' + l)) := by
        ring
      rw [h3]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le ?_)
      rw [norm_neg]; exact hj
    refine (gauss_norm_le_of_recenter hμ (γ j) _ hca _).trans ?_
    have hQj := hQ j
    by_cases hxx : x' = x
    · have hPj : P j = 1 := by
        refine if_pos ⟨(p : Cp) ^ n * S.be a, hl, ?_⟩
        have h4 : γ j - x - (p : Cp) ^ n * S.be a = -((x' + (p : Cp) ^ n * S.be a) - γ j) := by
          rw [hxx]; ring
        rw [h4, norm_neg]; exact hca
      rw [if_pos hxx, ← AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm_neg₂ hμ, neg_sub]
      rw [hPj] at hQj; exact hQj
    · have hPj : P j = 0 := by
        refine if_neg ?_
        rintro ⟨l', hl', hle⟩
        have hmem := leafClassLattice_sub_mem hl' hl
        have h5 := hsep x' hx' x hx hxx (l' - (p : Cp) ^ n * S.be a) hmem
        have heq : x' - x - (l' - (p : Cp) ^ n * S.be a) =
            (γ j - x - l') + ((x' + (p : Cp) ^ n * S.be a) - γ j) := by ring
        rw [heq] at h5
        have h2 : ‖(γ j - x - l') + ((x' + (p : Cp) ^ n * S.be a) - γ j)‖ ≤ μ :=
          (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hle hca)
        linarith
      rw [if_neg hxx, zero_sub, AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm_neg₂ hμ]
      rw [hPj, sub_zero] at hQj; exact hQj
  have hsplit : (if x' = x then ∑ a ∈ s, S.mono a (f a) else 0) -
      polyShiftedDerivation Y n Q x' (∑ a ∈ s, S.mono a (f a)) =
      ∑ a ∈ s, S.mono a (Polynomial.aeval (componentShiftedDerivation (S := S) n x' a) ((if x' = x then 1 else 0) - Q) (f a)) := by
    rw [polyShiftedDerivation_sum]
    simp only [polyShiftedDerivation_mono]
    by_cases hxx : x' = x
    · simp only [if_pos hxx, map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, mono_sub_series,
        Finset.sum_sub_distrib]
    · simp only [if_neg hxx, zero_sub, map_neg, LinearMap.neg_apply, mono_neg_series, Finset.sum_neg_distrib]
  rw [hsplit]
  have hB0 : 0 ≤ ε * S.snorm (∑ a ∈ s, S.mono a (f a)) := mul_nonneg hε.le (snorm_nonneg₂ S _)
  have hbd : ∀ a ∈ s, _ := fun a ha => shift_bound (scaledPartialDeriv (S := S) n) (x' + (p : Cp) ^ n * S.be a)
    hμ.le (scaledPartialDeriv_bound n) ((if x' = x then 1 else 0) - Q) (f a) (hs a ha).2
  refine (hasRestrictedRepresentative_sum_and_snorm_le (S := S) s _ (fun a ha => ?_) hB0 fun a ha => ?_).2
  · exact hasRep_of_mem S (n := n) (mono_mem_A_of_mem_lat_of_mem_OP (hs a ha).1 (hbd a ha).1)
  · refine (snorm_mono S hW a (hbd a ha).1).le.trans ?_
    have hb := norm_card_mul_gauss_le_snorm S hW n hT s f hs hd a ha
    calc S.gauss _ ≤ AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm (x' + (p : Cp) ^ n * S.be a) μ
          ((if x' = x then 1 else 0) - Q) * S.gauss (f a) := (hbd a ha).2
      _ ≤ (ε * ‖((Nat.card (latticeModSmallSubgroup S n) : ℕ) : Cp)‖) * S.gauss (f a) :=
          mul_le_mul_of_nonneg_right (hcomp a ha) (Snorm.gauss_nonneg₂ (S := S) _)
      _ = ε * (‖((Nat.card (latticeModSmallSubgroup S n) : ℕ) : Cp)‖ * S.gauss (f a)) := by ring
      _ ≤ ε * S.snorm (∑ a ∈ s, S.mono a (f a)) := mul_le_mul_of_nonneg_left hb hε.le

theorem six_thm (N : leafBundle S L Y) : projectorLimitOfTriangular N :=
  six_of N scalar_thm

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
