import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Smoothing
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.IteratedDifferences
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.EmptyWord
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.LevelSubgroup
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ArchimedeanSmoothing
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField EisensteinContinuation.K UnitaryConverseTheorem.A TwistedTraceFormula.S.BlockUnipotentRadical
def T {X Y : Type} : List (X × Y) → List (List X × List Y)
  | [] => [([], [])]
  | e :: L => (T L).flatMap fun c => [(e.1 :: c.1, c.2), (c.1, e.2 :: c.2), (e.1 :: c.1, e.2 :: c.2)]
theorem T_length {X Y : Type} (L : List (X × Y)) : (T L).length = 3 ^ L.length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have : ∀ E : List (List X × List Y), (E.flatMap fun c => [(e.1 :: c.1, c.2), (c.1, e.2 :: c.2), (e.1 :: c.1, e.2 :: c.2)]).length = 3 * E.length := by
      intro E
      induction E with
      | nil => rfl
      | cons c E ih2 => simp only [List.flatMap_cons, List.length_append, ih2]; simp; omega
    simp only [T, this, ih, List.length_cons, pow_succ]
    ring
theorem T_mem {X Y : Type} (L : List (X × Y)) : ∀ c ∈ T L, (∀ x ∈ c.1, x ∈ L.map Prod.fst) ∧ (∀ y ∈ c.2, y ∈ L.map Prod.snd) ∧
    c.1.length ≤ L.length ∧ c.2.length ≤ L.length ∧ L.length ≤ c.1.length + c.2.length := by
  induction L with
  | nil => intro c hc; simp [T] at hc; subst hc; simp
  | cons e L ih =>
    intro c hc
    simp only [T, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨c', h', rfl | rfl | rfl⟩ := hc
    all_goals
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih c' h'
      refine ⟨fun x hx => ?_, fun y hy => ?_, ?_, ?_, ?_⟩
      all_goals simp only [List.length_cons, List.map_cons, List.mem_cons] at *
      all_goals first | omega | skip
    all_goals first
      | exact .inr (h1 _ hx)
      | exact .inr (h2 _ hy)
      | (rcases hx with rfl | hx; exact .inl rfl; exact .inr (h1 _ hx))
      | (rcases hy with rfl | hy; exact .inl rfl; exact .inr (h2 _ hy))
theorem GD_mul_prod_eq_sum {G₁ G₂ : Type} [Group G₁] [Group G₂] (L : List (G₁ × G₂)) (A : G₁ → ℂ) (Ψ : G₂ → ℂ) (v : G₁) (u : G₂) :
    IteratedDifference₅ (sm L) (fun w => A w.1 * Ψ w.2) (v, u) = ((T L).map fun c => IteratedDifference₅ (sm c.1) A v * IteratedDifference₅ (sm c.2) Ψ u).sum := by
  induction L generalizing v u with
  | nil => simp [T, IteratedDifference₅]
  | cons e L ih =>
    have key : ∀ E : List (List G₁ × List G₂),
        (E.map fun c => IteratedDifference₅ (sm c.1) A (v * e.1) * IteratedDifference₅ (sm c.2) Ψ (u * e.2)).sum - (E.map fun c => IteratedDifference₅ (sm c.1) A v * IteratedDifference₅ (sm c.2) Ψ u).sum =
        ((E.flatMap fun c => [(e.1 :: c.1, c.2), (c.1, e.2 :: c.2), (e.1 :: c.1, e.2 :: c.2)]).map
          fun c => IteratedDifference₅ (sm c.1) A v * IteratedDifference₅ (sm c.2) Ψ u).sum := by
      intro E
      induction E with
      | nil => simp
      | cons c E ih2 =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ← ih2]
        simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, IteratedDifference₅]
        ring
    simp only [List.map_cons, IteratedDifference₅, T]
    rw [← key]
    have e1 : ((v, u) : G₁ × G₂) * e = (v * e.1, u * e.2) := rfl
    rw [e1, ih, ih]
theorem GD_mul_right_eq_mul_left_of_commute {G : Type} [Group G] (ψ : G → ℂ) (c : G) (l : List G) (h : ∀ y ∈ l, y * c = c * y) (u : G) (hu : u * c = c * u) :
    IteratedDifference₅ (sm l) (fun u => ψ (u * c)) u = IteratedDifference₅ (sm l) (fun u => ψ (c * u)) u := by
  induction l generalizing u with
  | nil => simp only [List.map_nil, IteratedDifference₅]; rw [hu]
  | cons y l ih =>
    have h' : ∀ y ∈ l, y * c = c * y := fun z hz => h z (.tail _ hz)
    have e : (u * y) * c = c * (u * y) := by
      rw [mul_assoc, h y (.head _), ← mul_assoc, hu, mul_assoc]
    simp only [List.map_cons, IteratedDifference₅, ih h' _ e, ih h' _ hu]
theorem lsum_le {X : Type} (E : List X) (F : X → ℂ) (M : ℝ) (h : ∀ e ∈ E, ‖F e‖ ≤ M) : ‖(E.map F).sum‖ ≤ E.length * M := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih fun x hx => h x (.tail _ hx)
    have h2 := h e (.head _)
    push_cast
    refine (norm_add_le _ _).trans ?_
    linarith
theorem small_all (a b : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (J : ℕ) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 ≤ 1 ∧ ∀ i ≤ J, ε0 ≤ a i ∧ ε0 ≤ b i := by
  induction J with
  | zero =>
    refine ⟨min 1 (min (a 0) (b 0)), by have := ha 0; have := hb 0; positivity, min_le_left _ _, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  | succ J ih =>
    obtain ⟨e, e0, e1, h⟩ := ih
    refine ⟨min e (min (a (J + 1)) (b (J + 1))), by have := ha (J + 1); have := hb (J + 1); positivity,
      (min_le_left _ _).trans e1, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (J + 1) with h1 | h1
    · exact ⟨(min_le_left _ _).trans (h i (by omega)).1, (min_le_left _ _).trans (h i (by omega)).2⟩
    · obtain rfl : i = J + 1 := by omega
      exact ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
def HasDifferenceBoundsAlong (A : Set (GL ι (R × B))) (f : GL ι (R × B) → ℂ) : Prop :=
  ∀ Ω₁ Ω₂ : Set (GL ι (R × B)), IsCompact Ω₁ → IsCompact Ω₂ → ∃ p : ℝ, 0 ≤ p ∧ ∀ J : ℕ, ∃ C ε0 : ℝ,
    0 ≤ C ∧ 0 < ε0 ∧ ∀ x ∈ Ω₁, ∀ k ∈ Ω₂, ∀ t h, IsArchimedeanOfSize t h → ∀ (ε : ℝ) (l : List (GL ι (R × B))), 0 ≤ ε → ε ≤ ε0 →
      l.length = J → (∀ y ∈ l, y ∈ A ∧ dL y ≤ ε) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => f (x * t * k * y)) 1‖ ≤ C * ε ^ J * Real.exp (p * h)
theorem SA_one {f : GL ι (R × B) → ℂ} (h : Mod f) : HasDifferenceBoundsAlong {1} f := by
  intro Ω₁ Ω₂ h1 h2
  obtain ⟨C, p, C0, p0, H⟩ := h Ω₁ Ω₂ h1 h2
  refine ⟨p, p0, fun J => ⟨C, 1, C0, one_pos, fun x hx k hk t r ht ε l a1 a2 a3 a4 => ?_⟩⟩
  cases l with
  | nil =>
    obtain rfl : J = 0 := by simpa using a3.symm
    simpa [IteratedDifference₅] using H x hx k hk t r ht
  | cons y l =>
    have hy : y = 1 := (a4 y (.head _)).1
    subst hy
    simp only [List.map_cons, IteratedDifference₅, mul_one, sub_self, norm_zero]
    have := Real.exp_pos (p * r)
    positivity
theorem HasDifferenceBoundsAlong.add {A : Set (GL ι (R × B))} {f g : GL ι (R × B) → ℂ} (hf : HasDifferenceBoundsAlong A f) (hg : HasDifferenceBoundsAlong A g) : HasDifferenceBoundsAlong A fun x => f x + g x := by
  intro Ω₁ Ω₂ h1 h2
  obtain ⟨p, p0, hp⟩ := hf Ω₁ Ω₂ h1 h2
  obtain ⟨q, q0, hq⟩ := hg Ω₁ Ω₂ h1 h2
  refine ⟨max p q, le_max_of_le_left p0, fun J => ?_⟩
  obtain ⟨C, e, C0, e0, H⟩ := hp J
  obtain ⟨D, e', D0, e0', H'⟩ := hq J
  refine ⟨C + D, min e e', by positivity, by positivity, fun x hx k hk t r ht ε l a1 a2 a3 a4 => ?_⟩
  have s1 := H x hx k hk t r ht ε l a1 (a2.trans (min_le_left _ _)) a3 a4
  have s2 := H' x hx k hk t r ht ε l a1 (a2.trans (min_le_right _ _)) a3 a4
  have e1 := iteratedDiff_finset_sum (l.map fun y u => u * y) (Finset.univ : Finset (Fin 2))
    (fun i y => if i = 0 then f (x * t * k * y) else g (x * t * k * y)) 1
  simp only [Fin.sum_univ_two, if_true, one_ne_zero, if_false, Fin.isValue] at e1
  rw [e1]
  have ep : Real.exp (p * r) ≤ Real.exp (max p q * r) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.2.1)
  have eq' : Real.exp (q * r) ≤ Real.exp (max p q * r) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.2.1)
  have ee : 0 ≤ ε ^ J := by positivity
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ C * ε ^ J * Real.exp (p * r) + D * ε ^ J * Real.exp (q * r) := add_le_add s1 s2
    _ ≤ C * ε ^ J * Real.exp (max p q * r) + D * ε ^ J * Real.exp (max p q * r) := by gcongr
    _ = _ := by ring
theorem HasDifferenceBoundsAlong.const_mul {A : Set (GL ι (R × B))} {f : GL ι (R × B) → ℂ} (c : ℂ) (hf : HasDifferenceBoundsAlong A f) : HasDifferenceBoundsAlong A fun x => f x * c := by
  intro Ω₁ Ω₂ h1 h2
  obtain ⟨p, p0, hp⟩ := hf Ω₁ Ω₂ h1 h2
  refine ⟨p, p0, fun J => ?_⟩
  obtain ⟨C, e, C0, e0, H⟩ := hp J
  refine ⟨C * ‖c‖, e, by positivity, e0, fun x hx k hk t r ht ε l a1 a2 a3 a4 => ?_⟩
  rw [iteratedDifference_mul_const, norm_mul]
  have := H x hx k hk t r ht ε l a1 a2 a3 a4
  calc _ ≤ C * ε ^ J * Real.exp (p * r) * ‖c‖ := by gcongr
    _ = _ := by ring
theorem HasDifferenceBoundsAlong.zero (A : Set (GL ι (R × B))) : HasDifferenceBoundsAlong A fun _ => 0 := by
  intro Ω₁ Ω₂ h1 h2
  refine ⟨0, le_rfl, fun J => ⟨0, 1, le_rfl, one_pos, fun x hx k hk t r ht ε l a1 a2 a3 a4 => ?_⟩⟩
  simp [iteratedDifference_zero₃]
theorem HasDifferenceBoundsAlong.sum {X : Type} (s : Finset X) {A : Set (GL ι (R × B))} {f : X → GL ι (R × B) → ℂ} (hf : ∀ i ∈ s, HasDifferenceBoundsAlong A (f i)) :
    HasDifferenceBoundsAlong A fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasDifferenceBoundsAlong.zero A
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
end TwistedTraceFormula.S.ArchimedeanSmoothing
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ArchimedeanSmoothing
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField EisensteinContinuation.K UnitaryConverseTheorem.A TwistedTraceFormula.S.BlockUnipotentRadical
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
theorem SA_step {j : H →* GL ι (R × B)} (hj : Continuous j) {μ : Measure H} [μ.IsHaarMeasure] {Rr : Subgroup H} {α : H → ℂ}
    (ka : LocalHarmonicAnalysis.CuspFormDecay.Ker M Rr (fun g => dL (j g)) α) {A A' : Set (GL ι (R × B))} (comm : ∀ a ∈ A, ∀ β, a * j β = j β * a)
    (dec : ∀ y ∈ A', ∃ a β, a ∈ A ∧ β ∈ Rr ∧ y = a * j β ∧ dL a ≤ dL y ∧ dL (j β) ≤ dL y)
    {f : GL ι (R × B) → ℂ} (fc : Continuous f) (hf : HasDifferenceBoundsAlong A f) : HasDifferenceBoundsAlong A' (cj j μ α f) := by
  intro Ω₁ Ω₂ h1 h2
  obtain ⟨K2, hK2, -, Hk⟩ := LocalHarmonicAnalysis.CuspFormDecay.kernel ka
  have hO : IsCompact (Ω₂ * j '' K2) := h2.mul (hK2.image hj)
  obtain ⟨p, p0, hp⟩ := hf Ω₁ _ h1 hO
  refine ⟨p, p0, fun J => ?_⟩
  choose Bb ε1 B0 e1 Hk' using Hk
  choose C ε2 C0 e2 Hf' using hp
  obtain ⟨ε0, e0, e01, hε⟩ := small_all ε1 ε2 e1 e2 J
  set Bm : ℝ := ∑ i ∈ Finset.range (J + 1), Bb i with hBm
  set Cm : ℝ := ∑ i ∈ Finset.range (J + 1), C i with hCm
  have Bm0 : 0 ≤ Bm := Finset.sum_nonneg fun i _ => B0 i
  have Cm0 : 0 ≤ Cm := Finset.sum_nonneg fun i _ => C0 i
  have hB : ∀ i ≤ J, Bb i ≤ Bm := fun i hi =>
    Finset.single_le_sum (f := Bb) (fun i _ => B0 i) (Finset.mem_range.2 (by omega))
  have hC : ∀ i ≤ J, C i ≤ Cm := fun i hi =>
    Finset.single_le_sum (f := C) (fun i _ => C0 i) (Finset.mem_range.2 (by omega))
  refine ⟨3 ^ J * (Bm * Cm) * (μ K2).toReal, ε0, by positivity, e0, fun x hx k hk t h ht ε l a1 a2 a3 a4 => ?_⟩
  set g := x * t * k with hg
  choose! a β ha hβ hy hda hdb using dec
  let L : List (H × GL ι (R × B)) := l.map fun y => (β y, a y)
  have hL : L.length = J := by simp [L, a3]
  have tr : IteratedDifference₅ (l.map fun y u => u * y) (fun y => cj j μ α f (g * y)) 1 =
      IteratedDifference₅ (sm L) (fun w : H × GL ι (R × B) => cj j μ α f (g * (w.2 * j w.1))) (1, 1) := by
    refine iteratedDifference_eq_of_forall2 (fun _ y w => y = w.2 * j w.1) l.length (fun _ _ _ h => h) (fun _ u y _ h => by rw [h]) ?_ 0 1 (1, 1)
      (by simp) (by simp)
    simp only [L, sm]
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    rintro y hy' i u w rfl
    have c := comm _ (ha y (a4 y hy').1) w.1
    show w.2 * j w.1 * y = w.2 * a y * j (w.1 * β y)
    conv_lhs => rw [hy y (a4 y hy').1]
    rw [map_mul, mul_assoc, ← mul_assoc (j w.1), ← c]
    simp only [mul_assoc]
  let kk : H × GL ι (R × B) → H → ℂ := fun w z => α (w.1⁻¹ * z) * f (g * (w.2 * j z))
  have e2 : (fun w : H × GL ι (R × B) => cj j μ α f (g * (w.2 * j w.1))) = fun w => ∫ z, kk w z ∂μ := by
    funext w
    simp only [cj, kk]
    rw [← integral_mul_left_eq_self (fun z => α (w.1⁻¹ * z) * f (g * (w.2 * j z))) w.1]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [map_mul, mul_assoc]
  have hint : ∀ w, Integrable (kk w) μ := fun w => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := ka.1
      exact (this.comp (continuous_const.mul continuous_id)).mul (fc.comp (by fun_prop))
    · exact (ka.2.1.comp_homeomorph (Homeomorph.mulLeft w.1⁻¹)).mul_right
  rw [tr, e2, (iteratedDifference_integral hint _ _).2]
  set M0 : ℝ := 3 ^ J * (Bm * Cm * ε ^ J * Real.exp (p * h)) with hM0
  have M00 : 0 ≤ M0 := by positivity
  have pt : ∀ z, ‖IteratedDifference₅ (sm L) (kk · z) (1, 1)‖ ≤ K2.indicator (fun _ => M0) z := fun z => by
    have e3 : IteratedDifference₅ (sm L) (kk · z) (1, 1) = ((T L).map fun c => IteratedDifference₅ (sm c.1) (fun v => α (v⁻¹ * z)) 1 *
        IteratedDifference₅ (sm c.2) (fun u => f (g * (u * j z))) 1).sum :=
      GD_mul_prod_eq_sum L (fun v => α (v⁻¹ * z)) (fun u => f (g * (u * j z))) 1 1
    rw [e3]
    by_cases hz : z ∈ K2
    · rw [Set.indicator_of_mem hz]
      have := lsum_le (T L) (fun c => IteratedDifference₅ (sm c.1) (fun v => α (v⁻¹ * z)) 1 * IteratedDifference₅ (sm c.2) (fun u => f (g * (u * j z))) 1)
        (Bm * Cm * ε ^ J * Real.exp (p * h)) fun c hc => by
          obtain ⟨m1, m2, l1, l2, l3⟩ := T_mem L c hc
          rw [hL] at l1 l2 l3
          have b1 := (Hk' c.1.length z ε c.1 a1 (a2.trans (hε _ l1).1) rfl fun y hy' => by
            obtain ⟨⟨y', u'⟩, hm, rfl⟩ := List.mem_map.1 (m1 y hy')
            obtain ⟨y0, h0, e⟩ := List.mem_map.1 hm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            refine ⟨hβ _ (a4 _ h0).1, ?_⟩
            have := (hdb y0 (a4 _ h0).1).trans (a4 _ h0).2
            simpa [dL, max_comm] using this).1
          have hcm : ∀ y ∈ c.2, y ∈ A ∧ dL y ≤ ε := fun y hy' => by
            obtain ⟨⟨y', u'⟩, hm, rfl⟩ := List.mem_map.1 (m2 y hy')
            obtain ⟨y0, h0, e⟩ := List.mem_map.1 hm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            exact ⟨ha _ (a4 _ h0).1, (hda y0 (a4 _ h0).1).trans (a4 _ h0).2⟩
          have b2 := Hf' c.2.length x hx (k * j z) (Set.mul_mem_mul hk ⟨z, hz, rfl⟩) t h ht ε c.2 a1 (a2.trans (hε _ l2).2) rfl hcm
          have e4 : IteratedDifference₅ (sm c.2) (fun u => f (g * (u * j z))) 1 =
              IteratedDifference₅ (c.2.map fun y u => u * y) (fun y => f (x * t * (k * j z) * y)) 1 := by
            rw [GD_mul_right_eq_mul_left_of_commute (fun w => f (g * w)) (j z) c.2 (fun y hy' => comm y (hcm y hy').1 z) 1 (by simp)]
            simp only [hg, mul_assoc]
          rw [e4, norm_mul]
          have eJ : ε ^ (c.1.length + c.2.length) ≤ ε ^ J := pow_le_pow_of_le_one a1 (a2.trans e01) l3
          have ex := Real.exp_pos (p * h)
          have ε1' : 0 ≤ ε ^ c.1.length := by positivity
          have ε2' : 0 ≤ ε ^ c.2.length := by positivity
          calc _ ≤ (Bb c.1.length * ε ^ c.1.length) * (C c.2.length * ε ^ c.2.length * Real.exp (p * h)) :=
                mul_le_mul b1 b2 (norm_nonneg _) (mul_nonneg (B0 _) ε1')
            _ = Bb c.1.length * C c.2.length * ε ^ (c.1.length + c.2.length) * Real.exp (p * h) := by rw [pow_add]; ring
            _ ≤ Bm * Cm * ε ^ J * Real.exp (p * h) := by
                have := hB _ l1
                have := hC _ l2
                have := B0 c.1.length
                have := C0 c.2.length
                gcongr
      rw [T_length, hL] at this
      simpa [hM0] using this
    · rw [Set.indicator_of_notMem hz]
      have := lsum_le (T L) (fun c => IteratedDifference₅ (sm c.1) (fun v => α (v⁻¹ * z)) 1 * IteratedDifference₅ (sm c.2) (fun u => f (g * (u * j z))) 1)
        0 fun c hc => by
          obtain ⟨m1, m2, l1, l2, l3⟩ := T_mem L c hc
          rw [hL] at l1 l2 l3
          have b1 := (Hk' c.1.length z ε c.1 a1 (a2.trans (hε _ l1).1) rfl fun y hy' => by
            obtain ⟨⟨y', u'⟩, hm, rfl⟩ := List.mem_map.1 (m1 y hy')
            obtain ⟨y0, h0, e⟩ := List.mem_map.1 hm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            refine ⟨hβ _ (a4 _ h0).1, ?_⟩
            have := (hdb y0 (a4 _ h0).1).trans (a4 _ h0).2
            simpa [dL, max_comm] using this).2 hz
          simp only [sm]
          rw [b1]
          simp
      simpa using this
  have := norm_integral_le_of_norm_le (μ := μ) (g := K2.indicator fun _ => M0)
    ((integrable_indicator_iff hK2.measurableSet).2 (integrableOn_const hK2.measure_lt_top.ne)) (.of_forall pt)
  refine this.trans (le_of_eq ?_)
  rw [integral_indicator hK2.measurableSet, setIntegral_const, smul_eq_mul, hM0]
  simp only [Measure.real]
  ring
end TwistedTraceFormula.S.ArchimedeanSmoothing
end
end
section
open Matrix Set Filter Topology MeasureTheory NumberField
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ArchimedeanSmoothing
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField EisensteinContinuation.K UnitaryConverseTheorem.A TwistedTraceFormula.S.BlockUnipotentRadical
theorem exists_contDiff_matrix_extension {N : ℕ} (k : GL (Fin N) ℂ → ℂ)
    (h : ∀ x, ∃ F : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, k y = F (y : Matrix (Fin N) (Fin N) ℂ))
    (cs : HasCompactSupport k) : ∃ a : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) a ∧ ∀ x : GL (Fin N) ℂ, a x.val = k x := by
  classical
  let a : Matrix (Fin N) (Fin N) ℂ → ℂ := fun m => if h : IsUnit m then k h.unit else 0
  have av : ∀ x : GL (Fin N) ℂ, a x.val = k x := fun x => by
    simp only [a, dif_pos x.isUnit, IsUnit.unit_of_val_units]
  refine ⟨a, contDiff_iff_contDiffAt.2 fun m => ?_, av⟩
  by_cases hm : IsUnit m
  · obtain ⟨u, rfl⟩ := hm
    obtain ⟨F, hF, he⟩ := h u
    refine hF.contDiffAt.congr_of_eventuallyEq ?_
    have he2 : ∀ᶠ y in map Units.val (𝓝 u), a y = F y := eventually_map.2 (he.mono fun y hy => (av y).trans hy)
    have key := (Units.isOpenEmbedding_val (R := Matrix (Fin N) (Fin N) ℂ)).map_nhds_eq u
    exact key.ge he2
  · have cC : IsClosed (Units.val '' tsupport k) := (cs.image Units.continuous_val).isClosed
    have hmC : m ∉ Units.val '' tsupport k := by rintro ⟨u, -, rfl⟩; exact hm u.isUnit
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [cC.isOpen_compl.mem_nhds hmC] with m' h'
    by_cases hu : IsUnit m'
    · obtain ⟨u, rfl⟩ := hu
      rw [av]
      exact image_eq_zero_of_notMem_tsupport fun hs => h' ⟨u, hs, rfl⟩
    · simp [a, hu]
section gen
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
theorem ker_of {j : H →* GL ι (R × B)} (hj : Continuous j) (pj : ∀ x, pF (j x) = 1) {α : H → ℂ} (ac : Continuous α)
    (as : HasCompactSupport α) (near : ∀ V ∈ 𝓝 (1 : H), ∃ V' ∈ 𝓝 (1 : GL ι (R × B)), j ⁻¹' V' ⊆ V)
    (a : (ι → ι → R) → ℂ) (sa : ContDiff ℝ (⊤ : ℕ∞) a) (e : ∀ x, α x = a (matL (j x))) :
    LocalHarmonicAnalysis.CuspFormDecay.Ker (ι → ι → R) ⊤ (fun g => dL (j g)) α := by
  have mc : Continuous fun g => matL (j g) := continuous_archimedeanMatrix₂.comp hj
  refine ⟨ac, as, fun V hV => ?_, fun g => matL (j g), fun g => lL (matL (j g) - matL (1 : GL ι (R × B))), Fintype.card ι, 1, a,
    fun _ => 1, mc, by positivity, fun g x => by simp only [step_leftMul_archimedeanMatrix, map_mul],
    fun g => (norm_leftMul_le _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)), sa, fun g => by simp,
    fun y _ g => by simp [e]⟩
  obtain ⟨V', a1, b1⟩ := near V hV
  obtain ⟨δ, d0, hδ⟩ := near_L a1
  exact ⟨δ, d0, fun y _ hd => b1 (hδ _ (pj y) (le_trans (by simp [dL]) hd))⟩
end gen
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ}
abbrev complexPlaceComponent₃ (w : AutomorphicRepresentationsGL.CP K) : GL (Fin n) (AdeleRingProduct K) →* GL (Fin n) ℂ := GeneralLinearGroup.map (eC w)
def jw (w : AutomorphicRepresentationsGL.CP K) : GL (Fin n) ℂ →* GL (Fin n) (AdeleRingProduct K) := jG.comp (AutomorphicRepresentationsGL.jC w)
theorem continuous_complexPlace_embedding (w : AutomorphicRepresentationsGL.CP K) : Continuous (jw (n := n) w) := by
  classical
  refine isClosedEmbedding_jG.continuous.comp ?_
  have c : Continuous fun x : GL (Fin n) ℂ => (Pi.mulSingle w x : AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ) :=
    continuous_mulSingle (A := fun _ : AutomorphicRepresentationsGL.CP K => GL (Fin n) ℂ) w
  exact (continuous_const.prodMk c).prodMk continuous_const
theorem pF_apply_jw (w : AutomorphicRepresentationsGL.CP K) (x : GL (Fin n) ℂ) : pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jw w x) = 1 := by
  show (AutomorphicRepresentationsGL.jC w x).2 = 1
  simp [AutomorphicRepresentationsGL.jC]
theorem pC_jw_self (w : AutomorphicRepresentationsGL.CP K) (x : GL (Fin n) ℂ) : complexPlaceComponent₃ w (jw w x) = x := by
  show (AutomorphicRepresentationsGL.jC w x).1.2 w = x
  simp [AutomorphicRepresentationsGL.jC]
theorem pC_jw_eq_one_of_ne {w v : AutomorphicRepresentationsGL.CP K} (h : v ≠ w) (x : GL (Fin n) ℂ) : complexPlaceComponent₃ v (jw w x) = 1 := by
  classical
  show (AutomorphicRepresentationsGL.jC w x).1.2 v = 1
  simp [AutomorphicRepresentationsGL.jC, Pi.mulSingle_eq_of_ne h]
theorem gl_ext {g h : GL (Fin n) (AdeleRingProduct K)} (h1 : ∀ w, complexPlaceComponent₃ w g = complexPlaceComponent₃ w h)
    (h2 : pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) g = pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) h) : g = h := by
  rw [← jG_tG_eq_self g, ← jG_tG_eq_self h]
  congr 1
  exact Prod.ext (Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (funext h1)) h2
theorem d1_le {g y : GL (Fin n) (AdeleRingProduct K)} (h : ∀ w, complexPlaceComponent₃ w g = 1 ∨ complexPlaceComponent₃ w g = complexPlaceComponent₃ w y) :
    d1 (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) g ≤ d1 (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) y := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => absurd (IsTotallyComplex.isComplex w.1)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_)
  have e1 : ∀ z : GL (Fin n) (AdeleRingProduct K), ((matL z - matL (1 : GL (Fin n) (AdeleRingProduct K))) a b).2 w =
      (complexPlaceComponent₃ w z).val a b - (complexPlaceComponent₃ w (1 : GL (Fin n) (AdeleRingProduct K))).val a b := fun z => rfl
  rw [e1]
  rcases h w with e | e
  · rw [e, map_one, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [e, ← e1]
    exact (norm_le_pi_norm (((matL y - matL (1 : GL (Fin n) (AdeleRingProduct K))) a b).2) w).trans
      ((norm_snd_le _).trans ((norm_le_pi_norm _ b).trans (norm_le_pi_norm _ a)))
theorem archSize_le_of_component_eq_one_or_eq {g y : GL (Fin n) (AdeleRingProduct K)} (h : ∀ w, complexPlaceComponent₃ w g = 1 ∨ complexPlaceComponent₃ w g = complexPlaceComponent₃ w y) :
    dL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) g ≤ dL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) y := by
  refine max_le_max (d1_le h) (d1_le fun w => ?_)
  rcases h w with e | e
  · exact .inl (by rw [map_inv, e, inv_one])
  · exact .inr (by rw [map_inv, e, map_inv])
def ArchElementsSupportedOn (S : Finset (AutomorphicRepresentationsGL.CP K)) : Set (GL (Fin n) (AdeleRingProduct K)) :=
  {y | pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) y = 1 ∧ ∀ w ∉ S, complexPlaceComponent₃ w y = 1}
theorem AS_empty : (ArchElementsSupportedOn (K := K) (n := n) ∅) ⊆ {1} := fun y hy =>
  gl_ext (fun w => by rw [hy.2 w (by simp), map_one]) (by rw [hy.1, map_one])
theorem mul_complexPlace_embedding_comm {S : Finset (AutomorphicRepresentationsGL.CP K)} {i : AutomorphicRepresentationsGL.CP K} (hi : i ∉ S) (a : GL (Fin n) (AdeleRingProduct K)) (ha : a ∈ ArchElementsSupportedOn S) (β : GL (Fin n) ℂ) :
    a * jw i β = jw i β * a := by
  refine gl_ext (fun w => ?_) (by simp only [map_mul, pF_apply_jw, ha.1, mul_one])
  rw [map_mul, map_mul]
  by_cases e : w = i
  · subst e
    rw [ha.2 _ hi]
    simp
  · rw [pC_jw_eq_one_of_ne e]
    simp
theorem exists_decomposition_of_mem_insert [DecidableEq (AutomorphicRepresentationsGL.CP K)] {S : Finset (AutomorphicRepresentationsGL.CP K)} {i : AutomorphicRepresentationsGL.CP K} (hi : i ∉ S) (y : GL (Fin n) (AdeleRingProduct K)) (hy : y ∈ ArchElementsSupportedOn (insert i S)) :
    ∃ a β, a ∈ ArchElementsSupportedOn S ∧ β ∈ (⊤ : Subgroup (GL (Fin n) ℂ)) ∧ y = a * jw i β ∧
      dL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) a ≤ dL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) y ∧
      dL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jw i β) ≤ dL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) y := by
  refine ⟨y * (jw i (complexPlaceComponent₃ i y))⁻¹, complexPlaceComponent₃ i y, ⟨?_, fun w hw => ?_⟩, trivial, by simp, archSize_le_of_component_eq_one_or_eq fun w => ?_, archSize_le_of_component_eq_one_or_eq fun w => ?_⟩
  · simp only [map_mul, map_inv, pF_apply_jw, hy.1, inv_one, mul_one]
  · rw [map_mul, map_inv]
    by_cases e : w = i
    · subst e
      rw [pC_jw_self, mul_inv_cancel]
    · rw [pC_jw_eq_one_of_ne e, hy.2 w (by simp [e, hw])]
      simp
  · rw [map_mul, map_inv]
    by_cases e : w = i
    · subst e
      left
      rw [pC_jw_self, mul_inv_cancel]
    · right
      rw [pC_jw_eq_one_of_ne e]
      simp
  · by_cases e : w = i
    · subst e
      right
      rw [pC_jw_self]
    · left
      exact pC_jw_eq_one_of_ne e _
theorem isKernel_complexPlace (w : AutomorphicRepresentationsGL.CP K) (k : GL (Fin n) ℂ → ℂ)
    (h : ∀ x, ∃ F : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, k y = F (y : Matrix (Fin n) (Fin n) ℂ))
    (ac : Continuous k) (cs : HasCompactSupport k) :
    LocalHarmonicAnalysis.CuspFormDecay.Ker (Fin n → Fin n → ArchimedeanCompletionProduct K) ⊤ (fun g => dL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jw w g)) k := by
  obtain ⟨a, sa, ea⟩ := exists_contDiff_matrix_extension k h cs
  let P : (Fin n → Fin n → ArchimedeanCompletionProduct K) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun m => of fun a b => (m a b).2 w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ker_of (continuous_complexPlace_embedding w) (pF_apply_jw w) ac cs (fun V hV => ?_) (a ∘ P)
    (sa.comp (LinearMap.toContinuousLinearMap P).contDiff) fun x => ?_
  · refine ⟨complexPlaceComponent₃ w ⁻¹' V, ?_, fun x hx => ?_⟩
    · have pc : Continuous (complexPlaceComponent₃ (n := n) w) := SymplecticTransfer.glMap_cont (continuous_complexComponent w)
      exact pc.continuousAt.preimage_mem_nhds (by simpa using hV)
    · simpa [pC_jw_self] using hx
  · have : P (matL (jw w x)) = x.val := by
      have := congrArg Units.val (pC_jw_self w x)
      exact this
    simp only [Function.comp, this, ea]
end TwistedTraceFormula.S.ArchimedeanSmoothing
end
end
section
open Matrix Set Filter Topology MeasureTheory NumberField
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ArchimedeanSmoothing
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField EisensteinContinuation.K UnitaryConverseTheorem.A TwistedTraceFormula.S.BlockUnipotentRadical
theorem SA_mono {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
    [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {A A' : Set (GL ι (R × B))} (h : A ⊆ A')
    {f : GL ι (R × B) → ℂ} (hf : HasDifferenceBoundsAlong A' f) : HasDifferenceBoundsAlong A f := fun Ω₁ Ω₂ h1 h2 => by
  obtain ⟨p, p0, hp⟩ := hf Ω₁ Ω₂ h1 h2
  refine ⟨p, p0, fun J => ?_⟩
  obtain ⟨C, e, C0, e0, H⟩ := hp J
  exact ⟨C, e, C0, e0, fun x hx k hk t r ht ε l a1 a2 a3 a4 =>
    H x hx k hk t r ht ε l a1 a2 a3 fun y hy => ⟨h (a4 y hy).1, (a4 y hy).2⟩⟩
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ}
theorem coord0 [DecidableEq (AutomorphicRepresentationsGL.CP K)] [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)] (μ : Measure (GL (Fin n) ℂ)) [μ.IsHaarMeasure]
    {X : AutomorphicRepresentationsGL.CP K → Type} [fi : ∀ i, Fintype (X i)] (F : AutomorphicRepresentationsGL.GA K (Fin n) → (∀ i, X i) → ℂ)
    (Q : ∀ i, GL (Fin n) ℂ → X i → X i → ℂ) (c : AutomorphicRepresentationsGL.CP K → ℂ) (hc : ∀ i, c i ≠ 0)
    (hsm : ∀ i P P' x, ∃ f : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ᶠ y in 𝓝 x, Q i y P P' = f (y : Matrix (Fin n) (Fin n) ℂ))
    (hcs : ∀ i P P', HasCompactSupport fun x => Q i x P P')
    (fc : ∀ p, Continuous fun a => F a p) (hm : ∀ p, UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := K) (n := n) fun a => F a p)
    (eig : ∀ i a p, ∫ x, ∑ q, Q i x (p i) q * F (a * AutomorphicRepresentationsGL.jC i x) (Function.update p i q) ∂μ = c i * F a p)
    (T : Finset (AutomorphicRepresentationsGL.CP K)) :
    ∀ p, HasDifferenceBoundsAlong (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (ArchElementsSupportedOn (K := K) (n := n) T) fun g => F (tG g) p := by
  have gc : ∀ p, Continuous fun g : GL (Fin n) (AdeleRingProduct K) => F (tG g) p := fun p => (fc p).comp continuous_toGLAdeles
  induction T using Finset.induction_on with
  | empty =>
    intro p
    have b0 : Mod (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) fun g => F (tG g) p := mod_of (hm p)
    have b1 : HasDifferenceBoundsAlong (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) {1} fun g => F (tG g) p := SA_one b0
    have b2 : ArchElementsSupportedOn (K := K) (n := n) ∅ ⊆ {1} := AS_empty
    exact SA_mono b2 b1
  | insert i T hi ih =>
    intro p
    have ac : ∀ q, Continuous fun x => Q i x (p i) q := fun q =>
      continuous_iff_continuousAt.2 fun x => by
        obtain ⟨f, hF, he⟩ := hsm i (p i) q x
        exact ContinuousAt.congr (hF.continuous.comp Units.continuous_val).continuousAt (he.mono fun _ h => h.symm)
    have e : (fun g : GL (Fin n) (AdeleRingProduct K) => F (tG g) p) = fun g =>
        (∑ q, cj (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jw i) μ (fun x => Q i x (p i) q) (fun g => F (tG g) (Function.update p i q)) g) * (c i)⁻¹ := by
      funext g
      have h1 := eig i (tG g) p
      have tj : ∀ x, tG g * AutomorphicRepresentationsGL.jC i x = tG (g * jw i x) := fun x => by rw [toGLAdeles_mul]; rfl
      have ci : ∀ q, Integrable (fun x => Q i x (p i) q * F (tG g * AutomorphicRepresentationsGL.jC i x) (Function.update p i q)) μ := fun q => by
        refine Continuous.integrable_of_hasCompactSupport ((ac q).mul ?_) (hcs i (p i) q).mul_right
        simp only [tj]
        exact (gc _).comp (continuous_const.mul (continuous_complexPlace_embedding i))
      rw [integral_finsetSum _ fun q _ => ci q] at h1
      have h2 : ∀ q, cj (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (jw i) μ (fun x => Q i x (p i) q) (fun g => F (tG g) (Function.update p i q)) g =
          ∫ x, Q i x (p i) q * F (tG g * AutomorphicRepresentationsGL.jC i x) (Function.update p i q) ∂μ := fun q =>
        integral_congr_ae (.of_forall fun x => by simp only [tj])
      simp only [h2]
      rw [h1, mul_comm, inv_mul_cancel_left₀ (hc i)]
    rw [e]
    refine HasDifferenceBoundsAlong.const_mul _ (HasDifferenceBoundsAlong.sum _ fun q _ => ?_)
    exact SA_step (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (j := jw i) (continuous_complexPlace_embedding i) (isKernel_complexPlace i _ (fun x => hsm i (p i) q x) (ac q) (hcs i (p i) q)) (fun a ha β => mul_complexPlace_embedding_comm hi a ha β)
      (exists_decomposition_of_mem_insert hi) (gc _) (ih _)
end TwistedTraceFormula.S.ArchimedeanSmoothing
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S.ArchimedeanSmoothing
open LocalHarmonicAnalysis.FlathNumberField UnitaryConverseTheorem.A EisensteinContinuation.K TwistedTraceFormula.S.BlockUnipotentRadical
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem detParameter_of_archComponent {w : GL (Fin (n + 1)) (AdeleRingProduct E)} (h : pI (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w = 1) :
    tG w = ((1, pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) := by
  refine Prod.ext (Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (funext fun v => Units.ext (Matrix.ext fun a b => ?_))) rfl
  have e := congrArg (fun g : GL (Fin (n + 1)) (ArchimedeanCompletionProduct E) => (g.val a b).2 v) h
  refine e.trans ?_
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]
theorem coord (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (μ : Measure (GC (n + 1))) (Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (x' : (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))) → ℂ)
    (G : d.g.H → IxR l → ℂ) (hy : S.Hy d l J V μ Q zQ) (rv : S.PointwiseEigenfunctionData d l J V μ Q zQ x' G)
    (hx : ∀ i, x' (Sum.inr (Sum.inl i)) ≠ 0) (hm : ∀ p, UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) fun a => G a p) (T : Finset (AutomorphicRepresentationsGL.CP E)) :
    ∀ p, HasDifferenceBoundsAlong (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ι := Fin (n + 1)) (ArchElementsSupportedOn (K := E) (n := n + 1) T) fun g : GL (Fin (n + 1)) (AdeleRingProduct E) => G (tG g) p := by
  have := hy.haar
  have hQ := hy.qz.1
  refine coord0 (K := E) (n := n + 1) μ (X := fun i => CochainIndex (n + 1) (Fin (l.d i) × Fin (l.d i))) (fi := fun i => inferInstance) G (fun i x P P' => Q i x P P')
    (fun i => x' (Sum.inr (Sum.inl i))) hx (fun i P P' x => (hQ i).sm P P' x)
    (fun i P P' => (hQ i).cs.comp_left (g := fun M : CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)) => M P P') rfl) rv.cont hm (fun i a p => ?_) T
  have h1 := rv.eig (Sum.inr (Sum.inl i)) a p
  refine Eq.trans ?_ h1
  change _ = placeKernelPointwise d μ i (Q i) G a p
  unfold placeKernelPointwise
  have e : ∀ x, jP d i x = AutomorphicRepresentationsGL.jC i x := fun x => BorelEquivariantFunctions.jP_eq_jC d i x
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun q _ => ?_
  show _ = _ * G (a * jP d i x) _
  rw [e x]
  congr
end S.ArchimedeanSmoothing
open S.ArchimedeanSmoothing LocalHarmonicAnalysis.FlathNumberField UnitaryConverseTheorem.A in
theorem S.regS : S.EigencochainUniformModerateGrowth := by
  intro E _ _ n d l J V μ Q zQ x' G hy rv hx hm p
  have fc : Continuous fun g : GL (Fin (n + 1)) (AdeleRingProduct E) => G (tG g) p := (rv.cont p).comp continuous_toGLAdeles
  refine ⟨fc, ?_, fun Ω₁ Ω₂ h1 h2 => ?_⟩
  · have hJo := TwistedTraceFormula.J.J0_open d.hS hy.lev
    have pc : Continuous (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) : GL (Fin (n + 1)) (AdeleRingProduct E) → _) := SymplecticTransfer.glMap_cont continuous_snd
    have m1 : (TwistedTraceFormula.J.J0 J : Set (SimpleTraceFormula.GF E (n + 1))) ∈ 𝓝 (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 : GL (Fin (n + 1)) (AdeleRingProduct E))) := by
      rw [map_one]
      exact hJo.mem_nhds (one_mem _)
    filter_upwards [pc.continuousAt.preimage_mem_nhds m1] with w hw h1 x
    have e : UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w)) =
        ((1, pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) := by
      apply (UnitaryTraceFormula.eH E n).injective
      refine ((UnitaryTraceFormula.eH E n).apply_symm_apply _).trans ?_
      exact Prod.ext (by simp [UnitaryTraceFormula.adelicEquiv_fst]) (by simp [UnitaryTraceFormula.adelicEquiv_snd])
    have := congrFun (rv.jinv _ (TwistedTraceFormula.J.mem_J0.1 hw) (tG x)) p
    rw [e] at this
    show G (tG (x * w)) p = G (tG x) p
    rw [toGLAdeles_mul, detParameter_of_archComponent h1]
    exact this
  · obtain ⟨r, r0, hr⟩ := coord d l J V μ Q zQ x' G hy rv hx hm Finset.univ p Ω₁ Ω₂ h1 h2
    refine ⟨r, r0, fun Jn => ?_⟩
    obtain ⟨C, e, C0, e0, H⟩ := hr Jn
    exact ⟨C, e, C0, e0, fun x hx k hk t h ht ε l a1 a2 a3 a4 => H x hx k hk t h ht ε l a1 a2 a3 fun y hy' =>
      ⟨⟨(a4 y hy').1, fun w hw => absurd (Finset.mem_univ w) hw⟩, (a4 y hy').2⟩⟩
end TwistedTraceFormula
end
end
