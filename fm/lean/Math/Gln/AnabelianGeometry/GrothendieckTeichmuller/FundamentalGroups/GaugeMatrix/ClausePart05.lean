import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Hypotheses

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem rowMul_apply (v : V) (g : SL(2, ℤ)) (k : Fin 2) :
    rm v g k = v 0 * (g.1 0 k : ℝ) + v 1 * (g.1 1 k : ℝ) := by
  simp [rm, vecMul, dotProduct, Fin.sum_univ_two]

private theorem lat_of {n c : ℤ} (hc : 2 = n * c) {u w : V} (g : SL(2, ℤ)) (ε : ℤ) (hε : ε * ε = 1)
    (t : Fin 2 → ℤ) (hu : Lat n u) (h : ∀ k, u k = ε * rm w g k + 2 * t k) : Lat n w := by
  obtain ⟨a, ha⟩ := hu 0
  obtain ⟨b, hb⟩ := hu 1
  have hd : (g.1 0 0 : ℝ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2; rw [det_fin_two] at this; exact_mod_cast this
  have hε' : (ε : ℝ) * ε = 1 := by exact_mod_cast hε
  have hc' : (2 : ℝ) = n * c := by exact_mod_cast hc
  rw [h, rowMul_apply, hc'] at ha hb
  push_cast at ha hb
  intro k
  fin_cases k
  · refine ⟨ε * ((a - c * t 0) * g.1 1 1 - (b - c * t 1) * g.1 1 0), ?_⟩
    push_cast
    change w 0 = _
    linear_combination (ε * g.1 1 1) * ha - (ε * g.1 1 0) * hb - w 0 * hε' - (w 0 * ε * ε) * hd
  · refine ⟨ε * ((b - c * t 1) * g.1 0 0 - (a - c * t 0) * g.1 0 1), ?_⟩
    push_cast
    change w 1 = _
    linear_combination (ε * g.1 0 0) * hb - (ε * g.1 0 1) * ha - w 1 * hε' - (w 1 * ε * ε) * hd

variable {K : Type}

theorem admissible_deck_image {A : K → V} (hA : IsAdmissibleTuple A) (g : SL(2, ℤ)) (s : K → ℤˣ) (t : K → Fin 2 → ℤ) :
    IsAdmissibleTuple fun i => ((s i : ℤ) : ℝ) • rm (A i) g + fun k => ((2 * t i k : ℤ) : ℝ) := by
  have hs : ∀ i, (s i : ℤ) * s i = 1 := fun i => by
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  refine ⟨fun i h => hA.1 i (lat_of (c := 2) rfl g _ (hs i) (t i) h fun k => by simp),
    fun i j ne => ?_⟩
  have hij : (s j : ℤ) = s i ∨ (s j : ℤ) = - s i := by
    rcases Int.units_eq_one_or (s i) with h | h <;>
      rcases Int.units_eq_one_or (s j) with h' | h' <;> simp [h, h']
  obtain ⟨h1, h2⟩ := hA.2 i j ne
  rcases hij with e | e
  · exact ⟨fun h => h1 (lat_of (c := 1) rfl g _ (hs i) (t i - t j) h fun k => by
        simp [e, rowMul_apply]; ring),
      fun h => h2 (lat_of (c := 1) rfl g _ (hs i) (t i + t j) h fun k => by
        simp [e, rowMul_apply]; ring)⟩
  · exact ⟨fun h => h2 (lat_of (c := 1) rfl g _ (hs i) (t i - t j) h fun k => by
        simp [e, rowMul_apply]; ring),
      fun h => h1 (lat_of (c := 1) rfl g _ (hs i) (t i + t j) h fun k => by
        simp [e, rowMul_apply]; ring)⟩

def affineDeckMap (g : SL(2, ℤ)) (s : K → ℤˣ) (t : K → Fin 2 → ℤ) : C(X K, X K) :=
  ⟨fun z => ⟨(g⁻¹ • z.1.1, fun i => ((s i : ℤ) : ℝ) • rm (z.1.2 i) g + fun k => ((2 * t i k : ℤ) : ℝ)),
    admissible_deck_image z.2 g s t⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_const_smul (((g⁻¹ : SL(2, ℤ)) : SL(2, ℝ)))).comp (by fun_prop)
    · refine continuous_pi fun i => continuous_pi fun k => ?_
      simp only [Pi.add_apply, Pi.smul_apply, rowMul_apply]
      fun_prop⟩

private theorem lat_div {n : ℤ} {L : ℕ} (hL : (L : ℝ) ≠ 0) {v : V} (h : Lat n ((L : ℝ)⁻¹ • v)) :
    Lat n v := fun k => by
  obtain ⟨m, hm⟩ := h k
  refine ⟨L * m, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul] at hm
  field_simp at hm
  push_cast at hm ⊢
  linear_combination hm

def divisionMap {L : ℕ} (hL : (L : ℝ) ≠ 0) : C(X K, X K) :=
  ⟨fun z => ⟨(z.1.1, (L : ℝ)⁻¹ • z.1.2), fun i h => z.2.1 i (lat_div hL h), fun i j ne =>
    ⟨fun h => (z.2.2 i j ne).1 (lat_div hL (by rw [smul_sub]; exact h)),
     fun h => (z.2.2 i j ne).2 (lat_div hL (by rw [smul_add]; exact h))⟩⟩, by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩

variable [Finite K] (e : El) {L : ℕ} (hL : (L : ℝ) ≠ 0)

theorem exists_selfMap_comp_wm_divisionMap_eq (y z : X K) (h : e.Wm K (divisionMap hL y) = e.Wm K (divisionMap hL z)) :
    ∃ h : C(X K, X K), (e.Wm K).comp h = e.Wm K ∧
      ((e.Wm K).comp (divisionMap hL)).comp h = (e.Wm K).comp (divisionMap hL) ∧ h y = z := by
  obtain ⟨g, s, t, h1, h2, h3⟩ := (e.cov.fib K _ _).1 h
  refine ⟨affineDeckMap g s fun i k => L * t i k, ContinuousMap.ext fun w => Eq.symm ?_,
    ContinuousMap.ext fun w => Eq.symm ?_, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (e.cov.fib K _ _).2 ⟨g, s, _, h1, (smul_inv_smul g _).symm, fun i => rfl⟩
  · refine (e.cov.fib K _ _).2 ⟨g, s, t, h1, (smul_inv_smul g _).symm, fun i => funext fun k => ?_⟩
    simp [affineDeckMap, divisionMap, rowMul_apply]
    field_simp
  · exact inv_smul_eq_iff.2 h2
  · funext i k
    have := congrFun (h3 i) k
    simp [affineDeckMap, divisionMap, rowMul_apply] at this ⊢
    field_simp at this
    linear_combination -this

theorem finite_divisionMap_image_fibre (x : X K) :
    ((e.Wm K).comp (divisionMap hL) '' {y | e.Wm K y = e.Wm K x}).Finite := by
  have hL' : (0 : ℤ) < L := by
    have : L ≠ 0 := by exact_mod_cast hL
    omega
  have : Finite (Set.Ico (0 : ℤ) L) := (Set.finite_Ico _ _).to_subtype
  refine (Set.finite_range fun r : K → Fin 2 → Set.Ico (0 : ℤ) L =>
    e.Wm K (divisionMap hL (affineDeckMap 1 1 (fun i k => r i k) x))).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨g, s, t, h1, h2, h3⟩ := (e.cov.fib K _ _).1 hy
  refine ⟨fun i k => ⟨(-t i k) % L, Int.emod_nonneg _ hL'.ne', Int.emod_lt_of_pos _ hL'⟩, Eq.symm ?_⟩
  refine (e.cov.fib K _ _).2 ⟨g, s, fun i k => -((-t i k) / L), h1, ?_, fun i => funext fun k => ?_⟩
  · simpa [affineDeckMap, divisionMap] using h2
  · have h4 : rm (x.1.2 i) 1 k = x.1.2 i k := by simp [rm]
    have h5 : (((-t i k) % L : ℤ) : ℝ) = -t i k - L * ((-t i k) / L : ℤ) := by
      rw [Int.emod_def]; push_cast; rfl
    have h6 := congrFun (h3 i) k
    change (L : ℝ)⁻¹ * (((1 : ℤ) : ℝ) * rm (x.1.2 i) 1 k + ((2 * ((-t i k) % L) : ℤ) : ℝ)) =
      ((s i : ℤ) : ℝ) * rm ((L : ℝ)⁻¹ • y.1.2 i) g k + ((2 * -((-t i k) / L) : ℤ) : ℝ)
    rw [h4, h6, Int.cast_mul, Int.cast_mul, h5, Int.cast_neg]
    generalize (((-t i k) / L : ℤ) : ℝ) = q
    simp [rowMul_apply]
    field_simp
    ring

end PadicSections.GrothendieckTeichmullerTheory.R
