import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.PadicExponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.CompletionDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.ExponentialSumRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.PartialDerivative

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open Finset AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

def primePowMultiples₂ (p : ℕ) [Fact p.Prime] (h k : ℕ) : AddSubgroup (Fin h → ℤ_[p]) where
  carrier := pA p h k
  add_mem' ha hb l := dvd_add (ha l) (hb l)
  zero_mem' _ := dvd_zero _
  neg_mem' ha l := (dvd_neg).2 (ha l)

lemma primePowMultiples_zero_eq_univ : pA p h 0 = Set.univ := Set.eq_univ_of_forall fun a l => by simp

structure isometricFieldEmbedding (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (ν : PS m CC → ℝ) where
  Rg : Subring (PS m CC)
  mem : ∀ f, f ∈ Rg ↔ f ∈ CharacterSumFunctions β Set.univ r
  hC : ∀ x, (C x : PS m CC) ∈ Rg
  hb : ∀ a, br β a ∈ Rg
  E : Type
  [iN : NormedField E]
  [iU : IsUltrametricDist E]
  j : Rg →+* E
  hj : ∀ f, ‖j f‖ = ν f
  nC : ∀ x, ν (C x) = ‖x‖
  nb : ∀ a, ν (br β a) = 1

attribute [instance] isometricFieldEmbedding.iN isometricFieldEmbedding.iU

variable {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {ν : PS m CC → ℝ}

lemma linearExponent_add (hL : Lin io β) : ∀ i a b, β i (a + b) = β i a + β i b := fun i a b => by
  rw [(hL.2 i).2 (a + b), (hL.2 i).2 a, (hL.2 i).2 b, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by simp [add_mul]

lemma linearExponent_zero (hL : Lin io β) (i : Fin (m + 1)) : β i 0 = 0 := by
  rw [(hL.2 i).2 0]; simp

lemma norm_linearExponent_le (hL : Lin io β) (i : Fin (m + 1)) (a : Fin h → ℤ_[p]) {t : ℝ} (ht : ∀ l, ‖a l‖ ≤ t) :
    ‖β i a‖ ≤ t * ∑ l, ‖β i (Pi.single l 1)‖ := by
  rw [(hL.2 i).2 a, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_mul, hL.1, norm_zc_eq_norm]
  exact mul_le_mul_of_nonneg_right (ht l) (norm_nonneg _)

variable [IsUltrametricDist CC] [CharZero CC]

lemma nonempty_isometricFieldEmbedding [CompleteSpace CC] [IsAlgClosed CC] (hI : IsNormProperties p) (hL : Lin io β) (hG : Gen β r) (hN : IsMultiplicativeSpectralNorm β r ν) :
    Nonempty (isometricFieldEmbedding β r ν) := by
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  obtain ⟨-, -, hb, hz, -⟩ := hI CC io m h β r ν hL hG hN
  have hC : ∀ x, (C x : PS m CC) ∈ CharacterSumFunctions β Set.univ r := C_mem_characterSumFunctions₂ (linearExponent_zero hL) trivial
  have hle : ∀ x, ν (C x) ≤ ‖x‖ := fun x =>
    hN.2.1 _ _ (norm_nonneg _) (DLe_of_Le_of_zero_mem (linearExponent_zero hL) (Set.mem_univ _) (gaussLe_C x))
  have h1 : ν 1 = 1 := by rw [← bracket_zero_eq_one (linearExponent_zero hL), hb]
  have nC : ∀ x, ν (C x) = ‖x‖ := fun x => by
    refine le_antisymm (hle x) ?_
    by_cases hx : x = 0
    · rw [hx, norm_zero]; exact (hN.1 _ (hC _)).1
    · have := ((hN.1 _ (hC x)).2 _ (hC x⁻¹)).1
      rw [← map_mul, mul_inv_cancel₀ hx, map_one, h1] at this
      have h2 := mul_le_mul_of_nonneg_left (hle x⁻¹) (hN.1 _ (hC x)).1
      rw [← this, norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 hx), one_mul] at h2
      exact h2
  obtain ⟨E, i1, i2, _, j, hj, -⟩ := fractionFieldNormCompletion_holds₂ (characterSumSubring₂ hr (linearExponent_add hL) ⊤) (fun f => ν f)
    (fun f g => ((hN.1 _ f.2).2 _ g.2).1) (fun f g => ((hN.1 _ f.2).2 _ g.2).2) (fun f => (hN.1 _ f.2).1)
    (fun f => ⟨fun e => Subtype.ext (hz _ f.2 e), fun e => by
      rw [e]; simpa using nC 0⟩)
    ⟨⟨C (io p), hC _⟩, by
      change ν (C (io p)) ≠ 0 ∧ ν (C (io p)) ≠ 1
      rw [nC, hL.1, padicComplex_norm_prime₅]
      have := one_lt_prime_real₆ (p := p)
      exact ⟨by positivity, (inv_lt_one_of_one_lt₀ this).ne⟩⟩
  exact ⟨@isometricFieldEmbedding.mk p _ CC _ m h β r ν (characterSumSubring₂ hr (linearExponent_add hL) ⊤) (fun _ => Iff.rfl) hC
    (fun a => bracket_mem_characterSumFunctions (AddSubgroup.mem_top a)) E _ i2 j hj nC hb⟩

lemma exists_pderiv_bound (hL : Lin io β) (hG : Gen β r) (hN : IsMultiplicativeSpectralNorm β r ν) (i : Fin (m + 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f ∈ CharacterSumFunctions β Set.univ r, pderiv (R := CC) i f ∈ CharacterSumFunctions β Set.univ r ∧ ν (pderiv (R := CC) i f) ≤ D * ν f := by
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  obtain ⟨C0, hC⟩ := hN.2.2
  set S := ∑ l, ‖β i (Pi.single l 1)‖ with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have hri := (hG i).1
  refine ⟨(S + (r i)⁻¹) * max C0 0, by positivity, fun f hf => ?_⟩
  have hν := (hN.1 f hf).1
  obtain ⟨T, g, -, e, hg⟩ := DLe_mono_bound₂ (hC f hf) (mul_le_mul_of_nonneg_right (le_max_left C0 0) hν)
  have hK : 0 ≤ max C0 0 * ν f := by positivity
  have : DLe β Set.univ r (pderiv (R := CC) i f) ((S + (r i)⁻¹) * max C0 0 * ν f) := by
    refine ⟨T, fun a => C (β i a) * g a + pderiv (R := CC) i (g a), fun _ _ => trivial, ?_, fun a ha => ?_⟩
    · conv_lhs => rw [e]
      rw [map_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Derivation.leibniz, br, pderiv_expSeries, smul_eq_mul, smul_eq_mul]
      ring
    · refine gaussLe_mono (gaussLe_add hr (gaussLe_mul hr (gaussLe_C _) (hg a ha)) (Le_pderiv hr i hri (hg a ha))) ?_
      have h1 := norm_linearExponent_le hL i a (t := 1) fun l => PadicInt.norm_le_one _
      rw [one_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hK
      have h3 : 0 ≤ (r i)⁻¹ * (max C0 0 * ν f) := by positivity
      have h4 : 0 ≤ S * (max C0 0 * ν f) := by positivity
      rw [mul_assoc, add_mul, div_eq_inv_mul]
      exact max_le (by linarith) (by linarith)
  exact ⟨⟨_, this⟩, hN.2.1 _ _ (by positivity) this⟩

lemma nf_ps (hL : Lin io β) {F : Set CC} {k : ℕ} {w : PS m CC} (hw : w ∈ GroupRingImage₂ β F (pA p h k)) :
    ∃ (s : Finset (Fin h → ℤ_[p])) (x : (Fin h → ℤ_[p]) → CC),
      (∀ a ∈ s, a ∈ pA p h k) ∧ (∀ a, x a ∈ Subring.closure F) ∧ w = ∑ a ∈ s, C (x a) * br β a := by
  obtain ⟨s, x, hx, e⟩ := exists_sum_of_mem_closure_union_image ((Subring.closure F).map (C : CC →+* PS m CC)) (br β) (bracket_zero_eq_one (linearExponent_zero hL))
    (fun a b => (bracket_mul_bracket (linearExponent_add hL) a b).symm) (primePowMultiples₂ p h k) (w := w) (Subring.closure_mono (by
      rintro _ (⟨c, hc, rfl⟩ | hc)
      · exact Or.inl ⟨c, Subring.subset_closure hc, rfl⟩
      · exact Or.inr hc) hw)
  have : ∀ a, ∃ y ∈ Subring.closure F, a ∈ s → C y = x a := fun a => by
    by_cases ha : a ∈ s
    · obtain ⟨y, hy, e⟩ := (hx a ha).2
      exact ⟨y, hy, fun _ => e⟩
    · exact ⟨0, Subring.zero_mem _, fun h => absurd h ha⟩
  choose y hy e' using this
  exact ⟨s, y, fun a ha => (hx a ha).1, hy, e.trans (sum_congr rfl fun a ha => by rw [e' a ha])⟩

namespace isometricFieldEmbedding
variable (M : isometricFieldEmbedding β r ν)
def c : CC →+* M.E := M.j.comp ((C : CC →+* PS m CC).codRestrict M.Rg M.hC)
def b (a : Fin h → ℤ_[p]) : M.E := M.j ⟨br β a, M.hb a⟩

omit [IsUltrametricDist CC] [CharZero CC] in
lemma norm_c (x : CC) : ‖M.c x‖ = ‖x‖ := (M.hj _).trans (M.nC x)

omit [IsUltrametricDist CC] [CharZero CC] in
lemma gp (F : Set CC) (A' : Set (Fin h → ℤ_[p])) : GroupRingImage₂ β F A' ≤ M.Rg := by
  rw [GroupRingImage₂, Subring.closure_le]
  rintro _ (⟨c, -, rfl⟩ | ⟨a, -, rfl⟩)
  · exact M.hC c
  · exact M.hb a

omit [IsUltrametricDist CC] [CharZero CC] in
lemma j_sum {ι : Type} (s : Finset ι) (x : ι → CC) (a : ι → Fin h → ℤ_[p]) (f : M.Rg)
    (hf : (f : PS m CC) = ∑ t ∈ s, C (x t) * br β (a t)) : M.j f = ∑ t ∈ s, M.c (x t) * M.b (a t) := by
  have : f = ∑ t ∈ s, (⟨C (x t), M.hC _⟩ * ⟨br β (a t), M.hb _⟩ : M.Rg) := by
    apply Subtype.ext
    rw [hf, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [this, map_sum]
  exact sum_congr rfl fun t _ => map_mul _ _ _

omit [IsUltrametricDist CC] [CharZero CC] in
lemma nu_sum {ι : Type} (s : Finset ι) (x : ι → CC) (a : ι → Fin h → ℤ_[p]) :
    ν (∑ t ∈ s, C (x t) * br β (a t)) = ‖∑ t ∈ s, M.c (x t) * M.b (a t)‖ := by
  rw [← M.j_sum s x a ⟨_, M.Rg.sum_mem fun t _ => M.Rg.mul_mem (M.hC _) (M.hb _)⟩ rfl, M.hj]

lemma ch [CompleteSpace CC] (hL : Lin io β) (hG : Gen β r) (hN : IsMultiplicativeSpectralNorm β r ν) : isContinuousUnitCharacter M.b where
  add a a' := by
    rw [b, b, b, ← map_mul]
    exact congrArg _ (Subtype.ext (bracket_mul_bracket (linearExponent_add hL) a a').symm)
  one a := (M.hj _).trans (M.nb a)
  cont η hη := by
    have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
    have hp := one_lt_prime_real₆ (p := p)
    have hom : 0 < AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.expConvergenceRadius p := Real.rpow_pos_of_pos (by linarith) _
    set Q := min η (1 / 2) with hQ
    have hQ0 : 0 < Q := lt_min hη (by norm_num)
    set S := ∑ i, r i * ∑ l, ‖β i (Pi.single l 1)‖ with hS
    have hS1 : ∀ i, 0 ≤ r i * ∑ l, ‖β i (Pi.single l 1)‖ := fun i =>
      mul_nonneg (hr i) (sum_nonneg fun _ _ => norm_nonneg _)
    have hS0 : 0 ≤ S := sum_nonneg fun i _ => hS1 i
    obtain ⟨N, hN'⟩ := exists_pow_lt_of_lt_one (x := Q * AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.expConvergenceRadius p / (S + 1)) (by positivity)
      (inv_lt_one_of_one_lt₀ hp)
    refine ⟨N, fun a ha => ?_⟩
    have hle : HasGaussNormLe r (br β a - 1) Q := Le_ex_sub_one (W71.Fn.fn_padic io hL.1) hr hQ0.le
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) fun i => by
        have h1 := norm_linearExponent_le hL i a (t := ((p : ℝ)⁻¹) ^ N) fun l => by
          rw [inv_pow, ← zpow_natCast, ← zpow_neg]
          exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 (ha l))
        have h2 := mul_le_mul_of_nonneg_left h1 (hr i)
        have h3 : r i * ∑ l, ‖β i (Pi.single l 1)‖ ≤ S := single_le_sum (fun i _ => hS1 i) (mem_univ i)
        rw [lt_div_iff₀ (by positivity)] at hN'
        have h4 : 0 ≤ ((p : ℝ)⁻¹) ^ N := by positivity
        have h5 := mul_le_mul_of_nonneg_left h3 h4
        nlinarith
    have e1 : M.b a - 1 = M.j ⟨br β a - 1, M.Rg.sub_mem (M.hb a) M.Rg.one_mem⟩ := by
      rw [b, ← M.j.map_one, ← map_sub]; rfl
    rw [e1, M.hj]
    exact (hN.2.1 _ _ hQ0.le (DLe_of_Le_of_zero_mem (linearExponent_zero hL) (Set.mem_univ _) hle)).trans (min_le_left _ _)

end isometricFieldEmbedding
end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
